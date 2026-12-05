//! M8：隱式參數、`_`、`@`、`let` 與簡單合一。

use klean_elab::{ElabError, Elaborator};
use klean_kernel::defeq::defeq;
use klean_kernel::env::{Declaration, Env};

const BASE: &str = r#"
universe u

inductive Nat : Sort 0 where
  | zero : Nat
  | succ : Nat -> Nat

inductive Bool : Sort 0 where
  | false : Bool
  | true : Bool

inductive Eq (α : Sort u) : α -> α -> Sort u where
  | refl : (a : α) -> Eq α a a

def id {A : Sort u} (x : A) : A := x

def const {A B : Sort u} (a : A) (b : B) : A := a

def f {A : Sort u} : A -> A := λ (x : A), x

def amb {A : Sort u} : Nat := Nat.zero

def dep {A : Sort u} (a : A) (f : A -> A) : A := f a

inductive Box {A : Sort u} : Sort u where
  | mk : A -> Box A
"#;

fn setup() -> (Env, Elaborator) {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    elab.run(&mut env, BASE).unwrap();
    (env, elab)
}

#[test]
fn implicit_parameter_solved_by_explicit_argument() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def n1 : Nat := id Nat.zero").unwrap();
    elab.run(&mut env, "def n2 : Nat := const Nat.zero Bool.true")
        .unwrap();
    assert!(env.get("n1").is_some());
    assert!(env.get("n2").is_some());
}

#[test]
fn implicit_parameter_solved_by_result_type() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def g1 : Nat -> Nat := f").unwrap();
    assert!(env.get("g1").is_some());
}

#[test]
fn implicit_constructor_parameter_is_inserted() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def b1 : @Box Nat := Box.mk Nat.zero")
        .unwrap();
    elab.run(&mut env, "def b2 : @Box Nat := Box.mk.{0} Nat.zero")
        .unwrap();
    assert!(matches!(
        env.get("b1"),
        Some(Declaration::Definition { .. })
    ));
    assert!(matches!(
        env.get("b2"),
        Some(Declaration::Definition { .. })
    ));
}

#[test]
fn at_disables_implicit_insertion() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def n3 : Nat := @id Nat Nat.zero")
        .unwrap();
    elab.run(&mut env, "def b3 : @Box Nat := @Box.mk Nat Nat.zero")
        .unwrap();
    assert!(env.get("n3").is_some());
    assert!(env.get("b3").is_some());

    // `@id Nat.zero` 把第一個顯式參數當成 `A`，型別不符。
    assert!(elab.run(&mut env, "def bad : Nat := @id Nat.zero").is_err());
}

#[test]
fn underscore_is_solved_from_expected_type() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def e1 : Eq Nat Nat.zero Nat.zero := Eq.refl _ Nat.zero",
    )
    .unwrap();
    assert!(env.get("e1").is_some());
}

#[test]
fn nested_implicit_application_is_solved() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def d1 : @Box Nat := Box.mk (id Nat.zero)")
        .unwrap();
    assert!(env.get("d1").is_some());
}

#[test]
fn let_is_accepted_and_computes() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def l1 : Nat := let x : Nat := Nat.zero; Nat.succ x",
    )
    .unwrap();
    let value = match env.get("l1").unwrap() {
        Declaration::Definition { value, .. } => value.clone(),
        _ => panic!("l1 應為定義"),
    };
    let direct = Term::app(
        Term::constant("Nat.succ", vec![]),
        Term::constant("Nat.zero", vec![]),
    );
    assert!(defeq(&env, &value, &direct), "let 應以 β 計算");
}

#[test]
fn let_can_use_implicit_arguments() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def l2 : Nat := let x : Nat := id Nat.zero; x")
        .unwrap();
    assert!(env.get("l2").is_some());
}

#[test]
fn ambiguous_implicit_is_an_error() {
    let (mut env, mut elab) = setup();
    match elab.run(&mut env, "def bad : Nat := amb") {
        Err(ElabError::Elab(m)) => assert!(m.contains("無法推斷"), "{m}"),
        other => panic!("預期無法推斷，得到 {other:?}"),
    }
    assert!(env.get("bad").is_none());
}

#[test]
fn unsolved_hole_is_an_error() {
    let (mut env, mut elab) = setup();
    match elab.run(&mut env, "def bad : Nat := _") {
        Err(ElabError::Elab(m)) => assert!(m.contains("無法推斷"), "{m}"),
        other => panic!("預期無法推斷，得到 {other:?}"),
    }
    match elab.run(&mut env, "def bad : Nat := Nat.succ _") {
        Err(ElabError::Elab(m)) => assert!(m.contains("無法推斷"), "{m}"),
        other => panic!("預期無法推斷，得到 {other:?}"),
    }
}

#[test]
fn implicit_result_mismatch_is_rejected() {
    let (mut env, mut elab) = setup();
    assert!(elab
        .run(&mut env, "def bad : @Box Bool := Box.mk Nat.zero")
        .is_err());
    assert!(env.get("bad").is_none());
}

use klean_kernel::term::Term;

#[test]
fn implicit_depends_on_previous_argument() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def dep1 : Nat := dep Nat.zero (λ (x : Nat), x)")
        .unwrap();
    assert!(env.get("dep1").is_some());
}

#[test]
fn at_can_supply_implicit_argument_in_result_type() {
    let (mut env, mut elab) = setup();
    elab.run(&mut env, "def g2 : Nat -> Nat := @f Nat").unwrap();
    assert!(env.get("g2").is_some());
}

#[test]
fn at_with_too_few_arguments_fails() {
    let (mut env, mut elab) = setup();
    assert!(elab.run(&mut env, "def bad : Nat := @id Nat").is_err());
    assert!(env.get("bad").is_none());
}

#[test]
fn let_body_type_is_checked() {
    let (mut env, mut elab) = setup();
    match elab.run(&mut env, "def bad : Nat := let x : Bool := Nat.zero; x") {
        Err(ElabError::Elab(m)) => {
            assert!(m.contains("型別不符") || m.contains("常數不一致"), "{m}")
        }
        other => panic!("預期型別不符，得到 {other:?}"),
    }
    assert!(env.get("bad").is_none());
}

#[test]
fn let_shadowing_uses_nearest_binding() {
    let (mut env, mut elab) = setup();
    elab.run(
        &mut env,
        "def sh : Nat := let x : Nat := Nat.zero; let x : Nat := Nat.succ x; x",
    )
    .unwrap();
    let value = match env.get("sh").unwrap() {
        Declaration::Definition { value, .. } => value.clone(),
        _ => panic!("sh 應為定義"),
    };
    let direct = Term::app(
        Term::constant("Nat.succ", vec![]),
        Term::constant("Nat.zero", vec![]),
    );
    assert!(defeq(&env, &value, &direct), "遮蔽後應取內層綁定");
}
