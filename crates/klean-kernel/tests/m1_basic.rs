//! M1 基础测试：β、δ 归约、代换、上移、宇宙比较。

use klean_kernel::env::Env;
use klean_kernel::level::Level;
use klean_kernel::term::{instantiate, lift, subst, Term};
use klean_kernel::whnf::whnf;

fn type0() -> Term {
    Term::sort(Level::Zero)
}

#[test]
fn beta_reduction() {
    // (λ x : Type0. x) Type0 ⇒ Type0
    let id = Term::lam("x", type0(), Term::var(0));
    let t = Term::app(id, type0());
    assert_eq!(whnf(&Env::new(), &t), type0());
}

#[test]
fn delta_unfolding() {
    // 定义 myType := Sort 0，则 myType ⇒ Sort 0
    let mut env = Env::new();
    env.add_definition("myType", Term::sort(Level::succ(Level::Zero)), type0(), 0)
        .unwrap();
    assert_eq!(whnf(&env, &Term::constant("myType", vec![])), type0());
}

#[test]
fn whnf_stops_at_lambda() {
    // λ 已是 WHNF，不应继续归约
    let lam = Term::lam("x", type0(), Term::var(0));
    assert_eq!(whnf(&Env::new(), &lam), lam);
}

#[test]
fn nested_beta_through_head() {
    // ((λ f. f) (λ x. x)) Type0 ⇒ Type0
    let id = Term::lam("x", type0(), Term::var(0));
    let head = Term::lam("f", Term::sort(Level::Zero), Term::var(0));
    let t = Term::app(Term::app(head, id), type0());
    assert_eq!(whnf(&Env::new(), &t), type0());
}

#[test]
fn duplicate_declaration_rejected() {
    let mut env = Env::new();
    let sort1 = Term::sort(klean_kernel::level::Level::succ(klean_kernel::level::Level::Zero));
    env.add_definition("A", sort1.clone(), type0(), 0).unwrap();
    assert!(env.add_definition("A", sort1, type0(), 0).is_err());
}

#[test]
fn instantiate_under_binder() {
    // body = λ y. x（x 为外层 Var(1)，y 为 Var(0)）
    // 代入 x := Var(0) 后，内层的 x 应上移成 Var(1)
    let body = Term::lam("y", type0(), Term::var(1));
    let r = instantiate(&body, &Term::var(0));
    assert_eq!(r, Term::lam("y", type0(), Term::var(1)));
}

#[test]
fn subst_lowers_outer_indices() {
    // (Var 0, Var 1) 代入索引 0 := Sort 0 后，Var 1 应降为 Var 0
    let t = Term::app(Term::var(0), Term::var(1));
    let r = subst(&t, &type0(), 0);
    assert_eq!(r, Term::app(type0(), Term::var(0)));
}

#[test]
fn lift_respects_cutoff() {
    // 自由变量 Var(0) 上移，绑定内的 Var(0) 不动
    let t = Term::app(Term::var(0), Term::lam("y", type0(), Term::var(0)));
    let r = lift(&t, 2, 0);
    assert_eq!(
        r,
        Term::app(Term::var(2), Term::lam("y", type0(), Term::var(0)))
    );
}

#[test]
fn arrow_lifts_codomain() {
    // A → B，其中 B = Var(0)（指向外层 A 之外的变量）应上移成 Var(1)
    let a = type0();
    let b = Term::var(0);
    let arr = Term::arrow(a.clone(), b);
    assert_eq!(arr, Term::pi("_", a, Term::var(1)));
}

#[test]
fn level_leq_constants() {
    assert!(Level::Zero.leq(&Level::succ(Level::Zero)));
    assert!(!Level::succ(Level::Zero).leq(&Level::Zero));
}

#[test]
fn level_leq_with_params() {
    // u ≤ max(u, 0) 成立；u+1 ≤ u 不成立
    let u = Level::Param(0);
    assert!(u.leq(&Level::max(u.clone(), Level::Zero)));
    assert!(!Level::succ(u.clone()).leq(&u));
    // max(u, v) ≤ max(v, u)
    let v = Level::Param(1);
    assert!(Level::max(u.clone(), v.clone()).leq(&Level::max(v.clone(), u.clone())));
    // u ≤ v 对所有取值不成立
    assert!(!u.leq(&v));
}

#[test]
fn level_leq_succ_param() {
    // u ≤ u+1 成立，u+1 ≤ u+2 成立，u+2 ≤ u+1 不成立
    let u = Level::Param(0);
    let u1 = Level::succ(u.clone());
    let u2 = Level::succ(u1.clone());
    assert!(u.leq(&u1));
    assert!(u1.leq(&u2));
    assert!(!u2.leq(&u1));
}
