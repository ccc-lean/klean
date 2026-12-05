//! 类型推导与检查。这是可信核心的主体。
//! 上下文 ctx 的第 k 项是索引 k 绑定变量的类型（de Bruijn，最近的绑定在末尾）。

use crate::defeq::defeq_ctx;
use crate::env::{Declaration, Env};
use crate::level::Level;
use crate::term::{instantiate, lift, open_pis, subst_fvar, Term};
use crate::whnf::whnf;
use std::rc::Rc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelError {
    UnknownVar(u32),
    FreeVariable(u32),
    UnknownConst(String),
    LevelArity { name: String, expected: u32, got: usize },
    UnboundLevelParam(u32),
    DuplicateDecl(String),
    NotASort(Term),
    NotAPi(Term),
    TypeMismatch { expected: Term, got: Term },
    /// 归纳类型声明结构不合法
    InvalidInductive(String),
    /// 构造子出现不正性（负性）的递归
    NotPositive(String),
    /// 构造子字段的宇宙超过归纳类型的宇宙
    UniverseTooLarge(String),
    /// 公理未在白名单中批准
    UnapprovedAxiom(String),
    /// 公理的类型与批准时的陈述不一致
    AxiomStatementMismatch(String),
    /// 同一个公理被重复批准
    AxiomAlreadyApproved(String),
}

/// 推导 ctx ⊢ t 的类型。
pub fn infer(env: &Env, ctx: &[Term], t: &Term) -> Result<Term, KernelError> {
    match t {
        Term::Var(i) => {
            let idx = *i as usize;
            if idx >= ctx.len() {
                return Err(KernelError::UnknownVar(*i));
            }
            let ty = &ctx[ctx.len() - 1 - idx];
            Ok(lift(ty, *i + 1, 0))
        }
        Term::FVar(i) => Err(KernelError::FreeVariable(*i)),
        // Sort u : Sort (u+1)
        Term::Sort(l) => Ok(Term::Sort(Level::succ(l.clone()))),
        Term::Const(name, levels) => match env.get(name) {
            None => Err(KernelError::UnknownConst(name.to_string())),
            Some(decl) => {
                if decl.num_levels() as usize != levels.len() {
                    return Err(KernelError::LevelArity {
                        name: name.to_string(),
                        expected: decl.num_levels(),
                        got: levels.len(),
                    });
                }
                Ok(decl.ty().instantiate_levels(levels))
            }
        },
        // Π (x:A). B : Sort (max u v)。predicative：没有 impredicative 的 Prop 规则
        Term::Pi(_, a, b) => {
            let la = ensure_sort(env, ctx, a)?;
            let mut ext = ctx.to_vec();
            ext.push((**a).clone());
            let lb = ensure_sort(env, &ext, b)?;
            Ok(Term::Sort(Level::max(la, lb)))
        }
        // λ (x:A). b : Π (x:A). typeof(b)
        Term::Lam(n, a, b) => {
            ensure_sort(env, ctx, a)?;
            let mut ext = ctx.to_vec();
            ext.push((**a).clone());
            let bty = infer(env, &ext, b)?;
            Ok(Term::Pi(n.clone(), a.clone(), Rc::new(bty)))
        }
        // f a : B[x := a]
        Term::App(f, a) => {
            let fty = infer(env, ctx, f)?;
            match whnf(env, &fty) {
                Term::Pi(_, dom, cod) => {
                    let aty = infer(env, ctx, a)?;
                    if !defeq_ctx(env, ctx, &aty, &dom) {
                        return Err(KernelError::TypeMismatch {
                            expected: (*dom).clone(),
                            got: aty,
                        });
                    }
                    Ok(instantiate(&cod, a))
                }
                other => Err(KernelError::NotAPi(other)),
            }
        }
        // s.field_i e : 字段 i 的型別。作用對象的型別必須是結構 s 的完整應用。
        Term::Proj(sname, idx, e) => {
            let ety = infer(env, ctx, e)?;
            let ety = whnf(env, &ety);
            let (head, args) = crate::term::spine(&ety);
            let levels = match &head {
                Term::Const(n, ls) if &**n == &**sname => ls.clone(),
                _ => {
                    return Err(KernelError::InvalidInductive(format!(
                        "投影的作用對象不是結構 `{sname}` 的值"
                    )))
                }
            };
            let (ctor, num_indices) = match env.get(sname) {
                Some(Declaration::Inductive { ctors, num_indices, .. }) => {
                    (ctors[0].to_string(), *num_indices)
                }
                _ => {
                    return Err(KernelError::InvalidInductive(format!(
                        "`{sname}` 不是歸納類型"
                    )))
                }
            };
            if num_indices != 0 {
                return Err(KernelError::InvalidInductive(format!(
                    "`{sname}` 帶索引，不能投影"
                )));
            }
            let (cty, num_fields) = match env.get(&ctor) {
                Some(Declaration::Constructor { ty, num_fields, .. }) => {
                    (ty.instantiate_levels(&levels), *num_fields as usize)
                }
                _ => {
                    return Err(KernelError::InvalidInductive(format!(
                        "內部錯誤：`{}` 缺失",
                        &ctor
                    )))
                }
            };
            if args.len() != infer_num_params(env, sname) as usize {
                return Err(KernelError::InvalidInductive(format!(
                    "投影的作用對象型別參數不完整"
                )));
            }
            if *idx as usize >= num_fields {
                return Err(KernelError::InvalidInductive(format!(
                    "`{sname}` 沒有第 {} 個字段",
                    idx
                )));
            }
            let mut fresh: u32 = 0;
            let (all, _result) = open_pis(&cty, &mut fresh);
            let np = infer_num_params(env, sname) as usize;
            if all.len() < np {
                return Err(KernelError::InvalidInductive(format!(
                    "內部錯誤：`{}` 的構造子綁定不足",
                    &ctor
                )));
            }
            let pbind = &all[..np];
            let fbind = &all[np..];
            // 字段型別：把參數 fvar 代成實際參數，之前的字段 fvar 代成對 e 的投影
            let mut fty = fbind[*idx as usize].2.clone();
            for (j, fb) in fbind.iter().enumerate().take(*idx as usize) {
                fty = subst_fvar(&fty, fb.0, &Term::proj(sname, j as u32, (**e).clone()));
            }
            for (k, pb) in pbind.iter().enumerate() {
                fty = subst_fvar(&fty, pb.0, &args[k]);
            }
            Ok(fty)
        }
    }
}

/// 結構的參數個數（供投影推導使用）。
fn infer_num_params(env: &Env, sname: &str) -> u32 {
    match env.get(sname) {
        Some(Declaration::Inductive { num_params, .. }) => *num_params,
        _ => 0,
    }
}

/// 确认 t 的类型归约后为某个 Sort，返回其层级。
pub fn ensure_sort(env: &Env, ctx: &[Term], t: &Term) -> Result<Level, KernelError> {
    let ty = infer(env, ctx, t)?;
    match whnf(env, &ty) {
        Term::Sort(l) => Ok(l),
        other => Err(KernelError::NotASort(other)),
    }
}

/// 检查 ctx ⊢ t : expected。
pub fn check(env: &Env, ctx: &[Term], t: &Term, expected: &Term) -> Result<(), KernelError> {
    let got = infer(env, ctx, t)?;
    if defeq_ctx(env, ctx, &got, expected) {
        Ok(())
    } else {
        Err(KernelError::TypeMismatch {
            expected: expected.clone(),
            got,
        })
    }
}
