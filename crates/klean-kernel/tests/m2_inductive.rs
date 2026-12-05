//! M2 测试：归纳类型、recursor、ι、η，以及端到端的 0 + n = n。
//! 归纳类型全部由同一套通用机制生成，核心不内建 Nat 或 Eq。

use klean_kernel::defeq::defeq;
use klean_kernel::env::Env;
use klean_kernel::infer::{check, infer, KernelError};
use klean_kernel::level::Level;
use klean_kernel::term::Term;

fn c(n: &str) -> Term {
    Term::constant(n, vec![])
}
fn cl(n: &str, ls: Vec<Level>) -> Term {
    Term::constant(n, ls)
}
fn v(i: u32) -> Term {
    Term::var(i)
}
fn app(f: Term, args: Vec<Term>) -> Term {
    args.into_iter().fold(f, Term::app)
}
fn sort0() -> Term {
    Term::sort(Level::Zero)
}
fn lvl0() -> Vec<Level> {
    vec![Level::Zero]
}
fn nat() -> Term {
    c("Nat")
}
fn zero() -> Term {
    c("Nat.zero")
}
fn succ(t: Term) -> Term {
    app(c("Nat.succ"), vec![t])
}
fn eq_nat(a: Term, b: Term) -> Term {
    app(cl("Eq", lvl0()), vec![nat(), a, b])
}
fn add(a: Term, b: Term) -> Term {
    app(c("Nat.add"), vec![a, b])
}

/// Nat : Type 0，zero : Nat，succ : Nat → Nat
fn env_nat() -> Env {
    let mut env = Env::new();
    env.add_inductive(
        "Nat",
        sort0(),
        0,
        0,
        vec![
            ("Nat.zero", nat()),
            ("Nat.succ", Term::arrow(nat(), nat())),
        ],
    )
    .unwrap();
    env
}

/// Eq.{u} : Π (A : Sort u) (a : A) (b : A), Sort u
/// Eq.refl : Π (A : Sort u) (a : A), Eq A a a
/// 参数 A，索引 a 与 b。
fn env_eq() -> Env {
    let mut env = env_nat();
    let u = Level::Param(0);
    let ind_ty = Term::pi(
        "A",
        Term::sort(u.clone()),
        Term::pi("a", v(0), Term::pi("b", v(1), Term::sort(u.clone()))),
    );
    let refl_ty = Term::pi(
        "A",
        Term::sort(u.clone()),
        Term::pi(
            "a",
            v(0),
            app(cl("Eq", vec![u.clone()]), vec![v(1), v(0), v(0)]),
        ),
    );
    env.add_inductive("Eq", ind_ty, 1, 1, vec![("Eq.refl", refl_ty)])
        .unwrap();
    env
}

/// Nat.add : Nat → Nat → Nat，对第二个参数递归
fn env_add() -> Env {
    let mut env = env_eq();
    let ty = Term::pi("n", nat(), Term::pi("m", nat(), nat()));
    let motive = Term::lam("_", nat(), nat());
    let succ_minor = Term::lam("k", nat(), Term::lam("ih", nat(), succ(v(0))));
    let val = Term::lam(
        "n",
        nat(),
        Term::lam(
            "m",
            nat(),
            app(cl("Nat.rec", lvl0()), vec![motive, v(1), succ_minor, v(0)]),
        ),
    );
    env.add_definition("Nat.add", ty, val, 0).unwrap();
    env
}

// ---------- 归纳类型的声明与 recursor 的类型 ----------

#[test]
fn nat_and_constructors_are_typed() {
    let env = env_nat();
    assert!(check(&env, &[], &zero(), &nat()).is_ok());
    assert!(check(&env, &[], &succ(zero()), &nat()).is_ok());
}

#[test]
fn nat_rec_has_a_type() {
    let env = env_nat();
    assert!(infer(&env, &[], &cl("Nat.rec", lvl0())).is_ok());
}

#[test]
fn rec_requires_its_universe_argument() {
    // Nat.rec 需要一个宇宙参数，不给就应被拒绝
    let env = env_nat();
    assert!(matches!(
        infer(&env, &[], &c("Nat.rec")),
        Err(KernelError::LevelArity { .. })
    ));
}

#[test]
fn eq_refl_is_typed() {
    // Eq.refl Nat zero : Eq Nat zero zero
    let env = env_eq();
    let t = app(cl("Eq.refl", lvl0()), vec![nat(), zero()]);
    check(&env, &[], &t, &eq_nat(zero(), zero())).unwrap();
}

#[test]
fn eq_rec_has_a_type() {
    let env = env_eq();
    assert!(infer(&env, &[], &cl("Eq.rec", vec![Level::Zero, Level::Zero])).is_ok());
}

// ---------- ι 归约 ----------

#[test]
fn nat_rec_iota_on_succ() {
    // Nat.rec (λ_. Nat) zero (λ k ih. succ ih) (succ zero) ≡ succ zero
    let env = env_nat();
    let motive = Term::lam("_", nat(), nat());
    let s = Term::lam("k", nat(), Term::lam("ih", nat(), succ(v(0))));
    let t = app(
        cl("Nat.rec", lvl0()),
        vec![motive, zero(), s, succ(zero())],
    );
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn eq_rec_iota_on_refl() {
    // Eq.rec Nat M (λa. succ a) zero zero (Eq.refl Nat zero) ≡ succ zero
    let env = env_eq();
    // M := λ a b (t : Eq Nat a b). Nat
    let motive = Term::lam(
        "a",
        nat(),
        Term::lam(
            "b",
            nat(),
            Term::lam("t", eq_nat(v(1), v(0)), nat()),
        ),
    );
    let minor = Term::lam("a", nat(), succ(v(0)));
    let refl_zero = app(cl("Eq.refl", lvl0()), vec![nat(), zero()]);
    let t = app(
        cl("Eq.rec", vec![Level::Zero, Level::Zero]),
        vec![nat(), motive, minor, zero(), zero(), refl_zero],
    );
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn iota_does_not_fire_on_variable_major() {
    // 主要前提不是构造子时，recursor 不应归约
    let env = env_nat();
    let motive = Term::lam("_", nat(), nat());
    let s = Term::lam("k", nat(), Term::lam("ih", nat(), succ(v(0))));
    let stuck = app(
        cl("Nat.rec", lvl0()),
        vec![motive, zero(), s, c("Nat.zero")],
    );
    // 这里 major 已是 zero，应归约到 zero（作为对照）
    assert!(defeq(&env, &stuck, &zero()));
    // 用一个未声明为构造子的常数作为 major，不应归约
    let mut env2 = env_nat();
    env2.approve_axiom("x", nat(), 0).unwrap();
    env2.add_axiom("x", nat(), 0).unwrap();
    let motive2 = Term::lam("_", nat(), nat());
    let s2 = Term::lam("k", nat(), Term::lam("ih", nat(), succ(v(0))));
    let stuck2 = app(cl("Nat.rec", lvl0()), vec![motive2, zero(), s2, c("x")]);
    assert!(!defeq(&env2, &stuck2, &zero()));
}

// ---------- 端到端：Nat.add 与 0 + n = n ----------

#[test]
fn add_computes_on_second_argument() {
    // 2 + 1 = 3
    let env = env_add();
    let two = succ(succ(zero()));
    let three = succ(succ(succ(zero())));
    assert!(defeq(&env, &add(two, succ(zero())), &three));
}

#[test]
fn add_zero_on_right_is_definitional() {
    // n + 0 ≡ n，因为对第二个参数递归
    let env = env_add();
    assert!(defeq(&env, &add(succ(zero()), zero()), &succ(zero())));
}

/// Π (n : Nat), Eq Nat (0 + n) n
fn add_zero_left_type() -> Term {
    Term::pi("n", nat(), eq_nat(add(zero(), v(0)), v(0)))
}

/// 归纳证明：motive(n) := Eq Nat (0 + n) n
///   base : Eq Nat (0 + 0) 0          ≡ Eq.refl Nat 0
///   step : Π k, (0 + k = k) → (0 + succ k = succ k)
///          由 Eq.rec 把 0 + k = k 推出 succ (0 + k) = succ k
fn add_zero_left_proof() -> Term {
    // motive := λ n. Eq Nat (0 + n) n
    let motive = Term::lam("n", nat(), eq_nat(add(zero(), v(0)), v(0)));

    let base = app(cl("Eq.refl", lvl0()), vec![nat(), zero()]);

    // Eq.rec 的动机：λ a b (t : a = b). succ a = succ b
    let motive_eq = Term::lam(
        "a",
        nat(),
        Term::lam(
            "b",
            nat(),
            Term::lam(
                "t",
                eq_nat(v(1), v(0)),
                eq_nat(succ(v(2)), succ(v(1))),
            ),
        ),
    );
    // refl 小前提：λ a. Eq.refl Nat (succ a)
    let refl_minor = Term::lam(
        "a",
        nat(),
        app(cl("Eq.refl", lvl0()), vec![nat(), succ(v(0))]),
    );
    // 上下文 [k, ih]：ih : 0 + k = k
    let e_step = app(
        cl("Eq.rec", vec![Level::Zero, Level::Zero]),
        vec![
            nat(),
            motive_eq,
            refl_minor,
            add(zero(), v(1)),
            v(1),
            v(0),
        ],
    );
    let step = Term::lam(
        "k",
        nat(),
        Term::lam("ih", eq_nat(add(zero(), v(0)), v(0)), e_step),
    );

    Term::lam(
        "n",
        nat(),
        app(cl("Nat.rec", lvl0()), vec![motive, base, step, v(0)]),
    )
}

#[test]
fn zero_plus_n_equals_n() {
    // 端到端：通过 Nat 的归纳原理证明 ∀ n, 0 + n = n
    let mut env = env_add();
    env.add_definition("Nat.add_zero_left", add_zero_left_type(), add_zero_left_proof(), 0)
        .unwrap();
    assert!(env.get("Nat.add_zero_left").is_some());
}

#[test]
fn wrong_statement_rejected() {
    // 0 + n = succ n 为假，同一个证明不能证明它
    let env = env_add();
    let false_stmt = Term::pi("n", nat(), eq_nat(add(zero(), v(0)), succ(v(0))));
    assert!(check(&env, &[], &add_zero_left_proof(), &false_stmt).is_err());
}

#[test]
fn wrong_base_case_rejected() {
    // 基础情形给出错误的证明：Eq.refl Nat (succ 0) 不能证明 0 + 0 = 0
    let mut env = env_add();
    let r = env.add_definition("bad", add_zero_left_type(), p_with_bad_base(), 0);
    assert!(matches!(r, Err(KernelError::TypeMismatch { .. })));
}

/// 与 add_zero_left_proof 相同，但基础情形换成 Eq.refl Nat (succ zero)。
fn p_with_bad_base() -> Term {
    let motive = Term::lam("n", nat(), eq_nat(add(zero(), v(0)), v(0)));
    let base = app(cl("Eq.refl", lvl0()), vec![nat(), succ(zero())]);
    let motive_eq = Term::lam(
        "a",
        nat(),
        Term::lam(
            "b",
            nat(),
            Term::lam("t", eq_nat(v(1), v(0)), eq_nat(succ(v(2)), succ(v(1)))),
        ),
    );
    let refl_minor = Term::lam(
        "a",
        nat(),
        app(cl("Eq.refl", lvl0()), vec![nat(), succ(v(0))]),
    );
    let e_step = app(
        cl("Eq.rec", vec![Level::Zero, Level::Zero]),
        vec![nat(), motive_eq, refl_minor, add(zero(), v(1)), v(1), v(0)],
    );
    let step = Term::lam(
        "k",
        nat(),
        Term::lam("ih", eq_nat(add(zero(), v(0)), v(0)), e_step),
    );
    Term::lam(
        "n",
        nat(),
        app(cl("Nat.rec", lvl0()), vec![motive, base, step, v(0)]),
    )
}

// ---------- η ----------

#[test]
fn eta_for_functions() {
    // λ x:Nat. f x ≡ f
    let mut env = env_nat();
    env.approve_axiom("f", Term::pi("x", nat(), nat()), 0).unwrap();
    env.add_axiom("f", Term::pi("x", nat(), nat()), 0).unwrap();
    let eta = Term::lam("x", nat(), app(c("f"), vec![v(0)]));
    assert!(defeq(&env, &eta, &c("f")));
    assert!(defeq(&env, &c("f"), &eta));
}

#[test]
fn eta_does_not_identify_different_functions() {
    // λ x. zero 与 λ x. succ x 不等价
    let env = env_nat();
    let a = Term::lam("x", nat(), zero());
    let b = Term::lam("x", nat(), succ(v(0)));
    assert!(!defeq(&env, &a, &b));
}

// ---------- 归纳声明的拒绝 ----------

#[test]
fn non_positive_inductive_rejected() {
    // Bad.mk : (Bad → False) → Bad 是负性的，必须拒绝
    let mut env = Env::new();
    env.add_inductive("False", sort0(), 0, 0, vec![]).unwrap();
    let r = env.add_inductive(
        "Bad",
        sort0(),
        0,
        0,
        vec![(
            "Bad.mk",
            Term::arrow(Term::arrow(c("Bad"), c("False")), c("Bad")),
        )],
    );
    assert!(matches!(r, Err(KernelError::NotPositive(_))));
}

#[test]
fn failed_declaration_leaves_env_unchanged() {
    // 失败的声明不应留下任何痕迹
    let mut env = Env::new();
    env.add_inductive("False", sort0(), 0, 0, vec![]).unwrap();
    let _ = env.add_inductive(
        "Bad",
        sort0(),
        0,
        0,
        vec![(
            "Bad.mk",
            Term::arrow(Term::arrow(c("Bad"), c("False")), c("Bad")),
        )],
    );
    assert!(env.get("Bad").is_none());
    assert!(env.get("Bad.mk").is_none());
    assert!(env.get("Bad.rec").is_none());
}

#[test]
fn higher_order_positive_inductive_accepted() {
    // Tree.node : (Nat → Tree) → Tree 是正性的（递归出现在函数的值域）
    let mut env = env_nat();
    let r = env.add_inductive(
        "Tree",
        sort0(),
        0,
        0,
        vec![(
            "Tree.node",
            Term::arrow(Term::arrow(nat(), c("Tree")), c("Tree")),
        )],
    );
    assert!(r.is_ok(), "{r:?}");
    assert!(infer(&env, &[], &cl("Tree.rec", lvl0())).is_ok());
}

#[test]
fn field_universe_too_large_rejected() {
    // Big : Type 0，但构造子字段是 Type 0 本身（属于 Type 1），必须拒绝
    let mut env = Env::new();
    let r = env.add_inductive(
        "Big",
        sort0(),
        0,
        0,
        vec![("Big.mk", Term::arrow(sort0(), c("Big")))],
    );
    assert!(matches!(r, Err(KernelError::UniverseTooLarge(_))));
}

#[test]
fn constructor_result_must_be_the_type() {
    // 构造子的结果类型不是被声明的类型，必须拒绝
    let mut env = env_nat();
    let r = env.add_inductive(
        "W",
        sort0(),
        0,
        0,
        vec![("W.mk", Term::arrow(nat(), nat()))],
    );
    assert!(matches!(r, Err(KernelError::InvalidInductive(_))));
}

#[test]
fn non_positive_in_argument_position_rejected() {
    // Bad2.mk : (Bad2 → Bad2) → Bad2
    // 结果确实是 Bad2，只有参数域中出现 Bad2 违反负性。
    // 这个测试专门隔离「函数参数域中不能出现 I」这条规则。
    let mut env = Env::new();
    let r = env.add_inductive(
        "Bad2",
        sort0(),
        0,
        0,
        vec![(
            "Bad2.mk",
            Term::arrow(Term::arrow(c("Bad2"), c("Bad2")), c("Bad2")),
        )],
    );
    assert!(matches!(r, Err(KernelError::NotPositive(_))), "{r:?}");
}
