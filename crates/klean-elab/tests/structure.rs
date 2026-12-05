//! M9 表层结构测试：`structure` 产生建構子、投影與 recursor；
//! 投影的 ι 計算、結構 η，以及負面測試。

use klean_elab::Elaborator;
use klean_kernel::defeq::defeq;
use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::infer;
use klean_kernel::level::Level;
use klean_kernel::term::{mk_app, Term};

const BASE: &str = r#"
universe u

inductive Nat : Sort 0 where
  | zero : Nat
  | succ : Nat -> Nat

inductive Bool : Sort 0 where
  | false : Bool
  | true : Bool

inductive Eq (α : Sort u) (a : α) : (b : α) -> Sort 0 where
  | refl : Eq α a a

structure Point : Sort 0 where
  x : Nat ;
  y : Nat ;

structure Pair (α : Sort 0) (β : Sort 0) : Sort 0 where
  fst : α ;
  snd : β ;

-- 依賴欄位：snd 的型別用到 fst
structure Sig (α : Sort 0) (β : α -> Sort 0) : Sort 0 where
  fst : α ;
  snd : β fst ;
"#;

fn setup() -> (Env, Elaborator) {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    elab.run(&mut env, BASE).unwrap();
    (env, elab)
}

fn c(name: &str) -> Term {
    Term::constant(name, vec![])
}

// ---------- 產生建構子、投影與 recursor ----------

#[test]
fn structure_declares_ctor_projections_recursor() {
    let (env, _) = setup();
    assert!(matches!(
        env.get("Point"),
        Some(Declaration::Inductive { .. })
    ));
    assert!(matches!(
        env.get("Point.mk"),
        Some(Declaration::Constructor { .. })
    ));
    assert!(matches!(
        env.get("Point.rec"),
        Some(Declaration::Recursor { .. })
    ));
    assert!(matches!(
        env.get("Point.x"),
        Some(Declaration::Definition { .. })
    ));
    assert!(matches!(
        env.get("Point.y"),
        Some(Declaration::Definition { .. })
    ));
    // recursor 是良型的（動機多一個宇宙參數）
    let n = match env.get("Point.rec") {
        Some(Declaration::Recursor { num_levels, .. }) => *num_levels as usize,
        _ => panic!("Point.rec 缺失"),
    };
    infer(
        &env,
        &[],
        &Term::constant("Point.rec", vec![Level::Zero; n]),
    )
    .unwrap();
}

// ---------- 投影計算（ι） ----------

#[test]
fn projection_computes_on_mk() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def px : Nat := Point.x (Point.mk Nat.zero (Nat.succ Nat.zero))",
    )
    .unwrap();
    let value = match env.get("px").unwrap() {
        Declaration::Definition { value, .. } => value,
        _ => panic!("px 應為定義"),
    };
    assert!(defeq(&env, value, &c("Nat.zero")), "Point.x (mk a b) ≡ a");
    elab.run(
        &mut env,
        "def py : Nat := Point.y (Point.mk Nat.zero (Nat.succ Nat.zero))",
    )
    .unwrap();
    let value = match env.get("py").unwrap() {
        Declaration::Definition { value, .. } => value,
        _ => panic!("py 應為定義"),
    };
    let succ = mk_app(c("Nat.succ"), &[c("Nat.zero")]);
    assert!(defeq(&env, value, &succ), "Point.y (mk a b) ≡ b");
}

#[test]
fn parameterized_structure_projection() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def p1 : Pair Nat Bool := Pair.mk Nat.zero Bool.true",
    )
    .unwrap();
    elab.run(&mut env, "def p1f : Nat := Pair.fst p1").unwrap();
    let value = match env.get("p1f").unwrap() {
        Declaration::Definition { value, .. } => value,
        _ => panic!("p1f 應為定義"),
    };
    assert!(defeq(&env, value, &c("Nat.zero")));
}

#[test]
fn dependent_field_projection() {
    let (mut env, mut elab) = setup();
    // β : α := Nat, β := λ _, Bool
    // 註記：從期望型別反推依賴欄位的 β 尚未支援（M8 已延後 pattern
    // unification），因此這裡用 `@` 顯式給出參數。
    elab.run(
        &mut env,
        "def s1 : Sig Nat (λ (_ : Nat), Bool) :=
           @Sig.mk Nat (λ (_ : Nat), Bool) Nat.zero Bool.true",
    )
    .unwrap();
    elab.run(&mut env, "def s1f : Nat := Sig.fst s1").unwrap();
    elab.run(&mut env, "def s1s : Bool := Sig.snd s1").unwrap();
    let value = match env.get("s1s").unwrap() {
        Declaration::Definition { value, .. } => value,
        _ => panic!("s1s 應為定義"),
    };
    assert!(defeq(&env, value, &c("Bool.true")));
}

// ---------- 結構 η ----------

#[test]
fn structure_eta_proof_by_refl() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def eta : (p : Point) -> Eq Point p (Point.mk (Point.x p) (Point.y p)) :=
           λ (p : Point), Eq.refl _ (Point.mk (Point.x p) (Point.y p))",
    )
    .unwrap();
    assert!(matches!(
        env.get("eta"),
        Some(Declaration::Definition { .. })
    ));
}

#[test]
fn parameterized_structure_eta() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def eta2 : (p : Pair Nat Bool) ->
             Eq (Pair Nat Bool) p (Pair.mk (Pair.fst p) (Pair.snd p)) :=
           λ (p : Pair Nat Bool),
             Eq.refl _ (Pair.mk (Pair.fst p) (Pair.snd p))",
    )
    .unwrap();
    assert!(matches!(
        env.get("eta2"),
        Some(Declaration::Definition { .. })
    ));
}

#[test]
fn eta_uses_projections_in_types() {
    let (mut env, mut elab) = setup();
    // η 也適用於型別層面：以 p 的投影重建 p 並作為 Eq 的參數
    elab.run(
        &mut env,
        "def eta3 : (p : Point) -> Eq Nat (Point.x p) (Point.x (Point.mk (Point.x p) (Point.y p))) :=
           λ (p : Point), Eq.refl _ (Point.x (Point.mk (Point.x p) (Point.y p)))",
    )
    .unwrap();
    assert!(env.get("eta3").is_some());
}

// ---------- 負面測試 ----------

#[test]
fn duplicate_field_rejected() {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    let src = "structure Bad : Sort 0 where x : Nat; x : Nat";
    assert!(elab.run(&mut env, src).is_err());
    assert!(env.get("Bad").is_none());
}

#[test]
fn wrong_field_type_rejected() {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    let src = "inductive Nat : Sort 0 where | zero : Nat\nstructure Bad : Sort 0 where x : Nat; y : Unknown";
    assert!(elab.run(&mut env, src).is_err());
    assert!(env.get("Bad").is_none());
}

#[test]
fn universe_overflow_rejected() {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    // 欄位的宇宙超過結構本身的宇宙
    let src = "universe u\nstructure Big : Sort 0 where f : Sort u";
    assert!(elab.run(&mut env, src).is_err());
    assert!(env.get("Big").is_none());
}

#[test]
fn projection_type_mismatch_rejected() {
    let (mut env, mut elab) = setup();
    assert!(elab
        .run(
            &mut env,
            "def bad : Bool := Point.x (Point.mk Nat.zero Nat.zero)"
        )
        .is_err());
    assert!(env.get("bad").is_none());
}

#[test]
fn field_of_structure_type() {
    // 結構的欄位可以是另一個結構，投影鏈也會計算
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "structure Line : Sort 0 where a : Point; b : Point",
    )
    .unwrap();
    elab.run(
        &mut env,
        "def l : Line := Line.mk (Point.mk Nat.zero Nat.zero) (Point.mk Nat.zero Nat.zero)",
    )
    .unwrap();
    elab.run(&mut env, "def lx : Nat := Point.x (Line.a l)")
        .unwrap();
    let value = match env.get("lx").unwrap() {
        Declaration::Definition { value, .. } => value,
        _ => panic!("lx 應為定義"),
    };
    assert!(defeq(&env, value, &c("Nat.zero")));
    assert!(matches!(
        env.get("Line.rec"),
        Some(Declaration::Recursor { .. })
    ));
}
