//! M1 类型系统测试：推导、检查、定义等值，以及端到端的 id 证明。
//! 每个负面测试都必须被拒绝，这是健全性的第一道防线。

use klean_kernel::defeq::defeq;
use klean_kernel::env::Env;
use klean_kernel::infer::{check, infer, KernelError};
use klean_kernel::level::Level;
use klean_kernel::term::Term;

/// Sort n：Sort 0 是最小的宇宙（即 Type 0）。
fn sort(n: u32) -> Term {
    let mut l = Level::Zero;
    for _ in 0..n {
        l = Level::succ(l);
    }
    Term::Sort(l)
}

fn c(name: &str) -> Term {
    Term::constant(name, vec![])
}

fn var(i: u32) -> Term {
    Term::Var(i)
}

/// id : Π (A : Type 0), A → A
fn id_type() -> Term {
    Term::pi("A", sort(0), Term::pi("x", var(0), var(1)))
}

/// id := λ (A : Type 0), λ (x : A), x
fn id_val() -> Term {
    Term::lam("A", sort(0), Term::lam("x", var(0), var(0)))
}

/// 环境中放入：P : Type 0（一个类型），p : P（P 的一个元素）
fn env_with_p() -> Env {
    let mut env = Env::new();
    env.approve_axiom("P", sort(0), 0).unwrap();
    env.add_axiom("P", sort(0), 0).unwrap();
    env.approve_axiom("p", c("P"), 0).unwrap();
    env.add_axiom("p", c("P"), 0).unwrap();
    env
}

// ---------- 正面 ----------

#[test]
fn sort_has_next_sort() {
    let env = Env::new();
    assert!(defeq(&env, &infer(&env, &[], &sort(0)).unwrap(), &sort(1)));
}

#[test]
fn id_has_type_id() {
    // 端到端：id 的值具有声明的类型
    let env = Env::new();
    check(&env, &[], &id_val(), &id_type()).unwrap();
}

#[test]
fn id_applied_returns_argument_type() {
    // id P p : P
    let env = env_with_p();
    let t = Term::app(Term::app(id_val(), c("P")), c("p"));
    let ty = infer(&env, &[], &t).unwrap();
    assert!(defeq(&env, &ty, &c("P")));
}

#[test]
fn id_applied_to_type_gives_function_type() {
    // id P : P → P
    let env = env_with_p();
    let t = Term::app(id_val(), c("P"));
    let ty = infer(&env, &[], &t).unwrap();
    let expected = Term::pi("x", c("P"), c("P"));
    assert!(defeq(&env, &ty, &expected));
}

#[test]
fn pi_type_is_inferred() {
    // Π (A : Type 0). Type 0 : Type 1
    let env = Env::new();
    let t = Term::pi("A", sort(0), sort(0));
    let ty = infer(&env, &[], &t).unwrap();
    assert!(defeq(&env, &ty, &sort(1)));
}

#[test]
fn universe_polymorphic_definition() {
    // idU.{u} : Π (A : Sort u). A → A。实例化 u := 0 后可用于 P : Type 0
    let u = Level::Param(0);
    let ty = Term::pi("A", Term::Sort(u.clone()), Term::pi("x", var(0), var(1)));
    let val = Term::lam("A", Term::Sort(u), Term::lam("x", var(0), var(0)));

    let mut env = env_with_p();
    env.add_definition("idU", ty, val, 1).unwrap();

    let t = Term::app(
        Term::app(Term::Const("idU".into(), vec![Level::Zero]), c("P")),
        c("p"),
    );
    let ty_t = infer(&env, &[], &t).unwrap();
    assert!(defeq(&env, &ty_t, &c("P")));
}

#[test]
fn delta_definition_is_defeq_to_value() {
    // 定义 myId := id 后，myId 与 id 定义等值
    let mut env = Env::new();
    env.add_definition("myId", id_type(), id_val(), 0).unwrap();
    assert!(defeq(&env, &c("myId"), &id_val()));
}

// ---------- 负面：必须被拒绝 ----------

#[test]
fn type_in_itself_rejected() {
    // Type 0 : Type 0 不成立（Sort 不能属于自己）
    let env = Env::new();
    let r = check(&env, &[], &sort(0), &sort(0));
    assert!(matches!(r, Err(KernelError::TypeMismatch { .. })));
}

#[test]
fn wrong_body_rejected() {
    // λ A. λ x. Type 0 不具有 id 的类型
    let env = Env::new();
    let bad = Term::lam("A", sort(0), Term::lam("x", var(0), sort(0)));
    let r = check(&env, &[], &bad, &id_type());
    assert!(matches!(r, Err(KernelError::TypeMismatch { .. })));
}

#[test]
fn argument_type_mismatch_rejected() {
    // id Type0 Type0：Type 0 的类型是 Type 1，不是 Type 0
    let env = Env::new();
    let t = Term::app(Term::app(id_val(), sort(0)), sort(0));
    assert!(matches!(
        infer(&env, &[], &t),
        Err(KernelError::TypeMismatch { .. })
    ));
}

#[test]
fn applying_non_function_rejected() {
    // Type 0 不是函数
    let env = Env::new();
    let t = Term::app(sort(0), sort(0));
    assert!(matches!(infer(&env, &[], &t), Err(KernelError::NotAPi(_))));
}

#[test]
fn unbound_variable_rejected() {
    let env = Env::new();
    assert_eq!(infer(&env, &[], &var(0)), Err(KernelError::UnknownVar(0)));
}

#[test]
fn unknown_constant_rejected() {
    let env = Env::new();
    assert!(matches!(
        infer(&env, &[], &c("nope")),
        Err(KernelError::UnknownConst(_))
    ));
}

#[test]
fn domain_must_be_a_type() {
    // λ (x : p). x，其中 p 是 P 的元素而不是类型
    let env = env_with_p();
    let t = Term::lam("x", c("p"), var(0));
    assert!(matches!(infer(&env, &[], &t), Err(KernelError::NotASort(_))));
}

#[test]
fn level_arity_mismatch_rejected() {
    let mut env = Env::new();
    env.add_definition(
        "idU",
        Term::pi("A", Term::Sort(Level::Param(0)), Term::pi("x", var(0), var(1))),
        Term::lam("A", Term::Sort(Level::Param(0)), Term::lam("x", var(0), var(0))),
        1,
    )
    .unwrap();
    assert!(matches!(
        infer(&env, &[], &Term::Const("idU".into(), vec![])),
        Err(KernelError::LevelArity { .. })
    ));
}

#[test]
fn unbound_universe_parameter_rejected() {
    // 声明中使用了 num_levels = 0 之外的宇宙参数
    let mut env = Env::new();
    let r = env.approve_axiom("bad", Term::Sort(Level::Param(0)), 0);
    assert_eq!(r, Err(KernelError::UnboundLevelParam(0)));
}

#[test]
fn ill_typed_definition_rejected() {
    // 声明 p : Type 0，但 p 实际是 P 的元素，类型不符
    let mut env = env_with_p();
    let r = env.add_definition("q", sort(0), c("p"), 0);
    assert!(matches!(r, Err(KernelError::TypeMismatch { .. })));
}

#[test]
fn distinct_sorts_not_defeq() {
    let env = Env::new();
    assert!(!defeq(&env, &sort(0), &sort(1)));
}
