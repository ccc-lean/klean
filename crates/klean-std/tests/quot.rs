//! M7：`Quot` 以白名單公理提供，且沒有 ι 計算規則。

use klean_elab::{ElabError, Elaborator};
use klean_kernel::defeq::defeq;
use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::{infer, KernelError};
use klean_kernel::level::Level;
use klean_kernel::term::Term;
use klean_std::{prelude, quot};

fn setup() -> (Env, Elaborator) {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    prelude::install(&mut env, &mut elab).unwrap();
    (env, elab)
}

fn deps(env: &Env, name: &str) -> Vec<String> {
    env.axioms_of(name)
        .unwrap()
        .iter()
        .map(|n| n.to_string())
        .collect()
}

#[test]
fn install_adds_all_quot_axioms() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();
    for spec in quot::SPECS {
        assert!(
            matches!(env.get(spec.name), Some(Declaration::Axiom { .. })),
            "{} 不是公理",
            spec.name
        );
    }
}

#[test]
fn quot_dependencies_are_exact() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();

    assert_eq!(deps(&env, "Quot"), ["Quot"]);
    assert_eq!(deps(&env, "Quot.mk"), ["Quot", "Quot.mk"]);
    assert_eq!(deps(&env, "Quot.sound"), ["Quot", "Quot.mk", "Quot.sound"]);
    assert_eq!(deps(&env, "Quot.lift"), ["Quot", "Quot.lift"]);
    assert_eq!(deps(&env, "Quot.ind"), ["Quot", "Quot.ind", "Quot.mk"]);
}

#[test]
fn quot_level_arities_are_enforced() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();

    let z = || Level::Zero;
    assert!(infer(&env, &[], &Term::constant("Quot", vec![z(), z()])).is_ok());
    assert!(matches!(
        infer(&env, &[], &Term::constant("Quot", vec![z()])),
        Err(KernelError::LevelArity { .. })
    ));
    assert!(infer(&env, &[], &Term::constant("Quot.lift", vec![z(), z(), z()])).is_ok());
    assert!(infer(&env, &[], &Term::constant("Quot.ind", vec![z(), z()])).is_err());
}

#[test]
fn quot_requires_approval() {
    let (mut env, mut elab) = setup();
    match elab.run(&mut env, &format!("axiom Quot : {}", quot::QUOT)) {
        Err(ElabError::Kernel(KernelError::UnapprovedAxiom(n))) => assert_eq!(n, "Quot"),
        other => panic!("預期 UnapprovedAxiom，得到 {other:?}"),
    }
}

#[test]
fn quot_statement_must_match_approval() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();

    let (wrong, k) = elab
        .elaborate_type(&env, "Π (α : Sort u) (r : α -> α -> Sort w), Sort u")
        .unwrap();
    match env.add_axiom("Quot", wrong, k) {
        Err(KernelError::AxiomStatementMismatch(n)) => assert_eq!(n, "Quot"),
        other => panic!("預期 AxiomStatementMismatch，得到 {other:?}"),
    }
}

const EXAMPLES: &str = r#"
def qrel (a b : Bool) : Sort 0 := Eq.{0} Bool a b

def qtrue : Quot.{0 0} Bool qrel :=
  Quot.mk.{0 0} Bool qrel Bool.true

def qnot : Quot.{0 0} Bool qrel -> Bool :=
  Quot.lift.{0 0 0} Bool qrel Bool (λ (b : Bool), b)
    (λ (a b : Bool) (h : Eq.{0} Bool a b), h)

def qlifted : Bool :=
  Quot.lift.{0 0 0} Bool qrel Bool (λ (b : Bool), b)
    (λ (a b : Bool) (h : Eq.{0} Bool a b), h)
    (Quot.mk.{0 0} Bool qrel Bool.true)

def qrefl (q : Quot.{0 0} Bool qrel) :
    Eq.{0} (Quot.{0 0} Bool qrel) q q :=
  Quot.ind.{0 0 0} Bool qrel
    (λ (q : Quot.{0 0} Bool qrel), Eq.{0} (Quot.{0 0} Bool qrel) q q)
    (λ (a : Bool), Eq.refl.{0} (Quot.{0 0} Bool qrel) (Quot.mk.{0 0} Bool qrel a))
    q
"#;

#[test]
fn surface_can_use_the_quotient_api() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();
    elab.run(&mut env, EXAMPLES).unwrap();

    assert_eq!(deps(&env, "qtrue"), ["Quot", "Quot.mk"]);
    assert_eq!(deps(&env, "qnot"), ["Quot", "Quot.lift"]);
    // 值本身只提到 Quot.lift 與 Quot.mk；`Quot` 出現在它們的型別裡，
    // 但依賴追蹤只遍歷宣告自己的型別與值，所以不會遞迴常數的型別。
    assert_eq!(deps(&env, "qlifted"), ["Quot.lift", "Quot.mk"]);
    assert_eq!(deps(&env, "qrefl"), ["Quot", "Quot.ind", "Quot.mk"]);
}

#[test]
fn lift_does_not_compute_on_mk() {
    let (mut env, mut elab) = setup();
    quot::install(&mut env, &mut elab).unwrap();
    elab.run(&mut env, EXAMPLES).unwrap();

    let value = match env.get("qlifted").unwrap() {
        Declaration::Definition { value, .. } => value.clone(),
        _ => panic!("qlifted 應為定義"),
    };
    let direct = Term::constant("Bool.true", vec![]);
    assert!(
        !defeq(&env, &value, &direct),
        "Quot.lift 對 Quot.mk 不應有 ι 計算規則"
    );
}
