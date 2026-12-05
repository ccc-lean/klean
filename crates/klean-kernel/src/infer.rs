//! 类型推导与检查。这是可信核心的主体。
//! 上下文 ctx 的第 k 项是索引 k 绑定变量的类型（de Bruijn，最近的绑定在末尾）。

use crate::defeq::defeq;
use crate::env::Env;
use crate::level::Level;
use crate::term::{instantiate, lift, Term};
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
                    if !defeq(env, &aty, &dom) {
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
    if defeq(env, &got, expected) {
        Ok(())
    } else {
        Err(KernelError::TypeMismatch {
            expected: expected.clone(),
            got,
        })
    }
}
