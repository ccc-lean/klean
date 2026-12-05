//! 定义等值：结构比较、两侧 WHNF、η（函数）。
//! 比较的是开放项（含自由的 de Bruijn 索引），因此不需要上下文。

use crate::env::Env;
use crate::level::Level;
use crate::term::{lift, Term};
use crate::whnf::whnf;

pub fn defeq(env: &Env, a: &Term, b: &Term) -> bool {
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
            defeq(env, a1, a2) && defeq(env, b1, b2)
        }
        // η：λx. body 与 f 等值，当 body 与 f x 等值
        (Term::Lam(_, _, body), other) => {
            defeq(env, body, &Term::app(lift(other, 1, 0), Term::Var(0)))
        }
        (other, Term::Lam(_, _, body)) => {
            defeq(env, &Term::app(lift(other, 1, 0), Term::Var(0)), body)
        }
        (Term::App(f1, x1), Term::App(f2, x2)) => defeq(env, f1, f2) && defeq(env, x1, x2),
        _ => false,
    }
}

/// 层级相等：双向 ≤。
fn level_eq(a: &Level, b: &Level) -> bool {
    a.leq(b) && b.leq(a)
}
