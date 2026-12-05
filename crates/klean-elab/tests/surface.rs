//! 表層語法與 elaborator 的端到端測試。
//! 這些測試只透過核心的公開介面檢查結果，elaborator 本身不可信。

use klean_elab::{elaborate, ElabError, Elaborator};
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
fn sort(n: u32) -> Term {
    let mut l = Level::Zero;
    for _ in 0..n {
        l = Level::succ(l);
    }
    Term::sort(l)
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
fn add(a: Term, b: Term) -> Term {
    app(c("Nat.add"), vec![a, b])
}
fn eq_nat(a: Term, b: Term) -> Term {
    app(cl("Eq", lvl0()), vec![nat(), a, b])
}

// ---------- 基本：解析、建構子、recursor ----------

const NAT_ADD: &str = r#"
universe u

inductive Nat : Sort 0 where
  | zero : Nat
  | succ : Nat -> Nat

inductive Eq (A : Sort u) : (a : A) -> (b : A) -> Sort u where
  | refl : (a : A) -> Eq A a a

def Nat.add : Nat -> Nat -> Nat :=
  λ (n : Nat) (m : Nat),
    Nat.rec.{0} (λ (_ : Nat), Nat) m (λ (k : Nat) (ih : Nat), Nat.succ ih) n
"#;

fn env_nat_add() -> Env {
    let mut env = Env::new();
    Elaborator::new().run(&mut env, NAT_ADD).unwrap();
    env
}

#[test]
fn surface_inductive_registers_constructors_and_recursor() {
    let env = env_nat_add();
    check(&env, &[], &zero(), &nat()).unwrap();
    check(&env, &[], &succ(zero()), &nat()).unwrap();
    assert!(infer(&env, &[], &cl("Nat.rec", lvl0())).is_ok());
    assert!(infer(&env, &[], &cl("Eq.rec", vec![Level::Zero, Level::Zero])).is_ok());
}

#[test]
fn surface_definition_computes() {
    // 2 + 1 = 3，其中 Nat.add 是以表層語法寫的
    let env = env_nat_add();
    let two = succ(succ(zero()));
    let three = succ(succ(succ(zero())));
    assert!(defeq(&env, &add(two, succ(zero())), &three));
    assert!(defeq(&env, &add(succ(zero()), zero()), &succ(zero())));
}

/// 與 m2_inductive.rs 相同的 0 + n = n 證明，改在表層語法建立的環境上檢查。
fn add_zero_left_type() -> Term {
    Term::pi("n", nat(), eq_nat(add(zero(), v(0)), v(0)))
}

fn add_zero_left_proof() -> Term {
    let motive = Term::lam("n", nat(), eq_nat(add(zero(), v(0)), v(0)));
    let base = app(cl("Eq.refl", lvl0()), vec![nat(), zero()]);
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

#[test]
fn existing_proof_checks_on_surface_environment() {
    let env = env_nat_add();
    check(&env, &[], &add_zero_left_proof(), &add_zero_left_type()).unwrap();
}

#[test]
fn wrong_statement_still_rejected_on_surface_environment() {
    let env = env_nat_add();
    let false_stmt = Term::pi("n", nat(), eq_nat(add(zero(), v(0)), succ(v(0))));
    assert!(check(&env, &[], &add_zero_left_proof(), &false_stmt).is_err());
}

// ---------- Type / Prop 別名 ----------

#[test]
fn type_and_prop_aliases() {
    // `Type 0` = Sort 1，`Prop` = Sort 0。
    let mut env = Env::new();
    let src = r#"
def A : Type 0 := Sort 0
def B : Type 0 := Prop
def C : Sort 1 := Prop
"#;
    elaborate(&mut env, src).unwrap();
    assert!(defeq(&env, &infer(&env, &[], &c("A")).unwrap(), &sort(1)));
    assert!(defeq(&env, &infer(&env, &[], &c("B")).unwrap(), &sort(1)));
    // A 與 B 的值都是 Sort 0，因此定義等值
    assert!(defeq(&env, &c("A"), &c("B")));
}

#[test]
fn multi_name_binders_and_parentheses() {
    // λ (x y : Nat), (x) 取第一個參數
    let mut env = env_nat_add();
    let src = "def K : Nat -> Nat -> Nat := λ (x y : Nat), (x)";
    elaborate(&mut env, src).unwrap();
    let t = app(c("K"), vec![succ(zero()), zero()]);
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn de_bruijn_shadowing() {
    // 內層 x 遮蔽外層 x：λ (x : Nat), (λ (x : Nat), x) x 應等於 λ x. x
    let mut env = env_nat_add();
    let src = r#"
def shadow : Nat -> Nat :=
  λ (x : Nat), (λ (x : Nat), x) x
"#;
    elaborate(&mut env, src).unwrap();
    assert!(defeq(&env, &app(c("shadow"), vec![zero()]), &zero()));
    assert!(defeq(
        &env,
        &app(c("shadow"), vec![succ(zero())]),
        &succ(zero())
    ));
}

#[test]
fn level_arithmetic_parses_and_elaborates() {
    // `Sort (u + 1)` 是 u 的後繼；`max` 也在語法範圍內。
    let mut env = Env::new();
    let src = r#"
universe u v
def T (A : Sort u) : Sort (u + 1) := Sort u
"#;
    elaborate(&mut env, src).unwrap();
    // T 的型別是 Π (A : Sort u), Sort (u+1)
    let ty = infer(&env, &[], &cl("T", vec![Level::Zero])).unwrap();
    assert!(matches!(ty, Term::Pi(..)));
}

#[test]
fn level_max_parses() {
    use klean_elab::parser::parse;
    assert!(parse("def T : Sort (max u (v + 1)) := Sort 0").is_ok());
}

// ---------- 拒絕條件 ----------

#[test]
fn surface_rejects_non_positive() {
    let mut env = Env::new();
    let src = r#"
inductive False : Sort 0

inductive Bad : Sort 0 where
  | mk : (Bad -> False) -> Bad
"#;
    let err = elaborate(&mut env, src).unwrap_err();
    assert!(
        matches!(err, ElabError::Kernel(KernelError::NotPositive(_))),
        "{err:?}"
    );
    assert!(env.get("Bad").is_none());
    assert!(env.get("Bad.rec").is_none());
}

#[test]
fn surface_rejects_unapproved_axiom() {
    let mut env = Env::new();
    let err = elaborate(&mut env, "axiom ax : Sort 0").unwrap_err();
    assert!(
        matches!(err, ElabError::Kernel(KernelError::UnapprovedAxiom(_))),
        "{err:?}"
    );
    assert!(env.get("ax").is_none());
}

#[test]
fn surface_accepts_preapproved_axiom() {
    let mut env = Env::new();
    env.approve_axiom("ax", sort(0), 0).unwrap();
    elaborate(&mut env, "axiom ax : Sort 0").unwrap();
    assert_eq!(env.axioms_of("ax"), Some(vec!["ax".into()]));
}

#[test]
fn surface_unknown_constant_is_rejected() {
    let mut env = Env::new();
    let err = elaborate(&mut env, "def x : Nope := Nope.zero").unwrap_err();
    assert!(matches!(err, ElabError::Elab(_)), "{err:?}");
}

#[test]
fn surface_duplicate_declaration_rejected() {
    let mut env = Env::new();
    let src = r#"
inductive A : Sort 0
inductive A : Sort 0
"#;
    let err = elaborate(&mut env, src).unwrap_err();
    assert!(
        matches!(err, ElabError::Kernel(KernelError::DuplicateDecl(_))),
        "{err:?}"
    );
}

// ---------- 互遞迴與巢狀：計算行為 ----------

const NESTED: &str = r#"
universe u

inductive Nat : Sort 1 where
  | zero : Nat
  | succ : Nat -> Nat

inductive List (α : Type u) : Type u where
  | nil : List α
  | cons : α -> List α -> List α

inductive Tree : Sort 1 where
  | node : List Tree -> Tree

mutual
  inductive Even : Sort 1 where
    | zero : Even
    | succ : Odd -> Even
  inductive Odd : Sort 1 where
    | succ : Even -> Odd
end
"#;

fn env_nested() -> Env {
    let mut env = Env::new();
    elaborate(&mut env, NESTED).unwrap();
    env
}

#[test]
fn surface_nested_recursors_are_typed() {
    let env = env_nested();
    let one = vec![Level::succ(Level::Zero)];
    assert!(infer(&env, &[], &cl("Tree.rec", one.clone())).is_ok());
    assert!(infer(&env, &[], &cl("Tree.rec_1", one)).is_ok());
}

#[test]
fn surface_nested_iota_computes() {
    let env = env_nested();
    let one_l = vec![Level::succ(Level::Zero)];
    let list_tree = app(cl("List", lvl0()), vec![c("Tree")]);
    // 動機都映到 Nat
    let m_tree = Term::lam("_", c("Tree"), nat());
    let m_list = Term::lam("_", list_tree.clone(), nat());
    // node ↦ 1，nil ↦ 0，cons ↦ 1 + 尾部
    let m_node = Term::lam("a", list_tree.clone(), Term::lam("ih", nat(), succ(zero())));
    let m_nil = zero();
    let m_cons = Term::lam(
        "h",
        c("Tree"),
        Term::lam(
            "t",
            list_tree.clone(),
            Term::lam("ih1", nat(), Term::lam("ih2", nat(), succ(v(0)))),
        ),
    );
    let nil = app(cl("List.nil", lvl0()), vec![c("Tree")]);
    // Tree.rec_1 ... (List.cons Tree (Tree.node nil) nil) ≡ 1
    let tree = app(c("Tree.node"), vec![nil.clone()]);
    let list = app(cl("List.cons", lvl0()), vec![c("Tree"), tree, nil]);
    let t = app(
        cl("Tree.rec_1", one_l),
        vec![m_tree, m_list, m_node, m_nil, m_cons, list],
    );
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn surface_mutual_iota_computes() {
    let env = env_nested();
    let one_l = vec![Level::succ(Level::Zero)];
    let m_e = Term::lam("_", c("Even"), nat());
    let m_o = Term::lam("_", c("Odd"), nat());
    let mz = zero();
    let ms = Term::lam("o", c("Odd"), Term::lam("ih", nat(), v(0)));
    let mos = Term::lam("e", c("Even"), Term::lam("ih", nat(), succ(v(0))));
    let major = app(c("Odd.succ"), vec![c("Even.zero")]);
    let t = app(cl("Odd.rec", one_l), vec![m_e, m_o, mz, ms, mos, major]);
    // Odd.succ Even.zero ↦ 1 + Even.rec Even.zero = 1
    assert!(defeq(&env, &t, &succ(zero())));
}

// ---------- 語法錯誤 ----------

#[test]
fn parse_error_is_reported() {
    let mut env = Env::new();
    assert!(matches!(
        elaborate(&mut env, "inductive"),
        Err(ElabError::Parse(_))
    ));
    assert!(matches!(
        elaborate(&mut env, "def x : Sort 0 :="),
        Err(ElabError::Parse(_))
    ));
}

#[test]
fn lexer_rejects_unknown_character() {
    let mut env = Env::new();
    assert!(matches!(
        elaborate(&mut env, "def x : Sort 0 := $"),
        Err(ElabError::Lex(_))
    ));
}
