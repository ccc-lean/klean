//! 定义等值：结构比较、两侧 WHNF、η（函数）与结构 η。
//! 比较的是开放项（含自由的 de Bruijn 索引）。为了结构 η 需要知道
//! 中性项的类型，因此比较时携带上下文（与 infer 一致）。

use crate::env::{Declaration, Env};
use crate::infer::infer;
use crate::level::Level;
use crate::term::{lift, spine, Term};
use crate::whnf::whnf;

pub fn defeq(env: &Env, a: &Term, b: &Term) -> bool {
    defeq_ctx(env, &[], a, b)
}

pub fn defeq_ctx(env: &Env, ctx: &[Term], a: &Term, b: &Term) -> bool {
    if a == b {
        return true;
    }
    let a = whnf(env, a);
    let b = whnf(env, b);
    match (&a, &b) {
        (Term::Var(i), Term::Var(j)) => i == j,
        (Term::FVar(i), Term::FVar(j)) => i == j,
        (Term::Sort(l1), Term::Sort(l2)) => level_eq(l1, l2),
        (Term::Const(n1, ls1), Term::Const(n2, ls2)) => {
            n1 == n2 && ls1.len() == ls2.len() && ls1.iter().zip(ls2).all(|(x, y)| level_eq(x, y))
        }
        (Term::Pi(_, a1, b1), Term::Pi(_, a2, b2)) | (Term::Lam(_, a1, b1), Term::Lam(_, a2, b2)) => {
            let mut ext = ctx.to_vec();
            ext.push((**a1).clone());
            defeq_ctx(env, ctx, a1, a2) && defeq_ctx(env, &ext, b1, b2)
        }
        // η：λx. body 与 f 等值，当 body 与 f x 等值
        (Term::Lam(_, dom, body), other) => {
            let mut ext = ctx.to_vec();
            ext.push((**dom).clone());
            defeq_ctx(env, &ext, body, &Term::app(lift(other, 1, 0), Term::Var(0)))
        }
        (other, Term::Lam(_, dom, body)) => {
            let mut ext = ctx.to_vec();
            ext.push((**dom).clone());
            defeq_ctx(env, &ext, &Term::app(lift(other, 1, 0), Term::Var(0)), body)
        }
        (Term::App(f1, x1), Term::App(f2, x2)) => {
            defeq_ctx(env, ctx, f1, f2) && defeq_ctx(env, ctx, x1, x2)
        }
        (Term::Proj(s1, i1, e1), Term::Proj(s2, i2, e2)) => {
            s1 == s2 && i1 == i2 && defeq_ctx(env, ctx, e1, e2)
        }
        _ => {
            // 结构 η：单构造子、无索引的归纳类型 p ≡ mk (p.field_0) .. (p.field_{n-1})
            if struct_eta(env, ctx, &a, &b) || struct_eta(env, ctx, &b, &a) {
                return true;
            }
            false
        }
    }
}

/// 结构 η。`ctor_app` 是结构构造子的应用，`other` 是另一个（中性）项。
/// 若 other 的型別就是这个结构（单构造子、无索引），把它展开成
/// mk params (other.field_0) .. (other.field_{n-1})，再与 ctor_app 逐项比较。
/// 参数沿用 ctor_app 自己的参数，保证两侧 spine 对齐。
fn struct_eta(env: &Env, ctx: &[Term], ctor_app: &Term, other: &Term) -> bool {
    let (head, cargs) = spine(ctor_app);
    let Term::Const(cname, levels) = &head else {
        return false;
    };
    let Some(Declaration::Constructor {
        induct,
        num_fields,
        num_params,
        ..
    }) = env.get(cname)
    else {
        return false;
    };
    let Some(Declaration::Inductive {
        ctors, num_indices, ..
    }) = env.get(induct)
    else {
        return false;
    };
    if ctors.len() != 1 || *num_indices != 0 {
        return false;
    }
    let np = *num_params as usize;
    let nf = *num_fields as usize;
    // 必须是完整的结构值（参数 + 字段全部给出）
    if cargs.len() != np + nf {
        return false;
    }
    // other 必须是中性的：头不能是同一个构造子
    let (ohead, _) = spine(other);
    if let Term::Const(c, _) = &ohead {
        if &**c == &**cname {
            return false;
        }
    }
    // other 的型別必须就是这个结构的完整应用
    let ty = match infer(env, ctx, other) {
        Ok(ty) => ty,
        Err(_) => return false,
    };
    let ty = whnf(env, &ty);
    let (thead, _) = spine(&ty);
    match &thead {
        Term::Const(tname, _) if &**tname == &**induct => {}
        _ => return false,
    }
    let mut expanded = crate::term::mk_app(Term::Const(cname.clone(), levels.clone()), &cargs[..np]);
    for j in 0..nf {
        expanded = Term::app(expanded, Term::proj(induct, j as u32, other.clone()));
    }
    defeq_ctx(env, ctx, ctor_app, &expanded)
}

/// 层级相等：双向 ≤。
fn level_eq(a: &Level, b: &Level) -> bool {
    a.leq(b) && b.leq(a)
}
