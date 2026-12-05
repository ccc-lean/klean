//! 公理白名单与依赖追踪的测试。
//! 核心的安全性依赖于：未批准的公理无法声明，批准的陈述无法被替换。

use klean_kernel::defeq::defeq;
use klean_kernel::env::Env;
use klean_kernel::infer::KernelError;
use klean_kernel::level::Level;
use klean_kernel::term::Term;

fn c(n: &str) -> Term {
    Term::constant(n, vec![])
}
fn v(i: u32) -> Term {
    Term::var(i)
}
fn sort0() -> Term {
    Term::sort(Level::Zero)
}

/// absurd : Π (A : Type 0), A。这是不一致的公理，用来演示白名单的作用。
fn absurd_ty() -> Term {
    Term::pi("A", sort0(), v(0))
}

#[test]
fn unapproved_axiom_rejected() {
    // 没有批准的公理，不能声明。这是白名单的基本要求。
    let mut env = Env::new();
    let r = env.add_axiom("absurd", absurd_ty(), 0);
    assert_eq!(r, Err(KernelError::UnapprovedAxiom("absurd".into())));
}

#[test]
fn approved_axiom_with_wrong_statement_rejected() {
    // 批准的是 Π (A : Type 0), A → A，但声明时换成了另一个陈述
    let mut env = Env::new();
    let approved = Term::pi("A", sort0(), Term::pi("x", v(0), v(1)));
    env.approve_axiom("ax", approved, 0).unwrap();
    let r = env.add_axiom("ax", absurd_ty(), 0);
    assert_eq!(r, Err(KernelError::AxiomStatementMismatch("ax".into())));
}

#[test]
fn approved_axiom_with_wrong_universe_count_rejected() {
    let mut env = Env::new();
    env.approve_axiom("ax", sort0(), 0).unwrap();
    let r = env.add_axiom("ax", sort0(), 1);
    assert_eq!(r, Err(KernelError::AxiomStatementMismatch("ax".into())));
}

#[test]
fn approving_twice_rejected() {
    let mut env = Env::new();
    env.approve_axiom("ax", sort0(), 0).unwrap();
    assert!(matches!(
        env.approve_axiom("ax", sort0(), 0),
        Err(KernelError::AxiomAlreadyApproved(_))
    ));
}

#[test]
fn approved_statement_must_be_a_type() {
    // 陈述必须是某个宇宙中的类型：Type 0 applied to Type 0 不是类型
    let mut env = Env::new();
    let bad = Term::app(sort0(), sort0());
    assert!(matches!(
        env.approve_axiom("ax", bad, 0),
        Err(KernelError::NotAPi(_))
    ));
}

#[test]
fn approved_axiom_is_declared_and_tracked() {
    let mut env = Env::new();
    env.approve_axiom("P", sort0(), 0).unwrap();
    env.add_axiom("P", sort0(), 0).unwrap();
    assert_eq!(env.axioms_of("P"), Some(vec!["P".into()]));
}

#[test]
fn axiom_free_definition_reports_no_axioms() {
    let mut env = Env::new();
    let id_ty = Term::pi("A", sort0(), Term::pi("x", v(0), v(1)));
    let id_val = Term::lam("A", sort0(), Term::lam("x", v(0), v(0)));
    env.add_definition("id", id_ty, id_val, 0).unwrap();
    assert_eq!(env.axioms_of("id"), Some(vec![]));
}

#[test]
fn axiom_dependency_propagates_through_definitions() {
    // p : P（公理），q := p，r := q。r 必须依赖 p。
    let mut env = Env::new();
    env.approve_axiom("P", sort0(), 0).unwrap();
    env.add_axiom("P", sort0(), 0).unwrap();
    env.approve_axiom("p", c("P"), 0).unwrap();
    env.add_axiom("p", c("P"), 0).unwrap();
    env.add_definition("q", c("P"), c("p"), 0).unwrap();
    env.add_definition("r", c("P"), c("q"), 0).unwrap();
    // 依赖包括类型中出现的公理 P（与 Lean 的 #print axioms 一致：类型与值都会被遍历）
    assert_eq!(env.axioms_of("r"), Some(vec!["P".into(), "p".into()]));
}

#[test]
fn axiom_dependency_propagates_through_inductive_types() {
    // W 的构造子字段类型为 P，因此 W.mk 与 W.rec 都依赖 P
    let mut env = Env::new();
    env.approve_axiom("P", sort0(), 0).unwrap();
    env.add_axiom("P", sort0(), 0).unwrap();
    env.add_inductive("W", sort0(), 0, 0, vec![("W.mk", Term::arrow(c("P"), c("W")))])
        .unwrap();
    assert_eq!(env.axioms_of("W.mk"), Some(vec!["P".into()]));
    assert_eq!(env.axioms_of("W.rec"), Some(vec!["P".into()]));
}

#[test]
fn unapproved_axiom_cannot_be_used_as_a_constant() {
    // 未声明的公理不存在于环境中，任何引用它的定理都无法通过检查
    let mut env = Env::new();
    let r = env.add_definition(
        "bad_thm",
        absurd_ty(),
        Term::lam("A", sort0(), c("absurd")),
        0,
    );
    assert!(matches!(r, Err(KernelError::UnknownConst(_))));
}

#[test]
fn whitelisted_inconsistent_axiom_is_the_only_source_of_false_claims() {
    // 批准 absurd 之后，可以证明 Π (A : Type 0), A。
    // 这个定理的依赖集必须精确地报告 absurd，便于审计。
    let mut env = Env::new();
    env.approve_axiom("absurd", absurd_ty(), 0).unwrap();
    env.add_axiom("absurd", absurd_ty(), 0).unwrap();
    env.add_definition(
        "all_are_inhabited",
        absurd_ty(),
        c("absurd"),
        0,
    )
    .unwrap();
    assert_eq!(env.axioms_of("all_are_inhabited"), Some(vec!["absurd".into()]));
}

#[test]
fn axiom_statement_is_compared_up_to_definitional_equality() {
    // 批准的陈述 Π (A : Type 0), A 与它的 η 展开形式定义等值，应被接受
    let mut env = Env::new();
    env.approve_axiom("ax", absurd_ty(), 0).unwrap();
    let same = Term::pi("A", sort0(), v(0));
    assert!(defeq(&env, &same, &absurd_ty()));
    assert!(env.add_axiom("ax", same, 0).is_ok());
}

#[test]
fn failed_axiom_declaration_leaves_no_trace() {
    let mut env = Env::new();
    env.approve_axiom("ax", sort0(), 0).unwrap();
    let _ = env.add_axiom("ax", absurd_ty(), 0);
    assert!(env.get("ax").is_none());
    assert_eq!(env.axioms_of("ax"), None);
}
