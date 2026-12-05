//! M6：標準公理的白名單、依賴追蹤與表層使用。

use klean_elab::{ElabError, Elaborator};
use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::{infer, KernelError};
use klean_kernel::level::Level;
use klean_kernel::term::Term;
use klean_std::{axioms, prelude};

fn setup() -> (Env, Elaborator) {
    let mut env = Env::new();
    let mut elab = Elaborator::new();
    prelude::install(&mut env, &mut elab).unwrap();
    (env, elab)
}

#[test]
fn prelude_is_checked_and_axiom_free() {
    let (env, _) = setup();
    for n in [
        "Nat", "Bool", "Eq", "Nonempty", "And", "Iff", "Nat.rec", "Eq.rec",
    ] {
        assert!(env.get(n).is_some(), "缺少 {n}");
    }
    assert!(env.axioms_of("Iff").unwrap().is_empty());
}

#[test]
fn install_adds_standard_axioms_with_expected_arity() {
    let (mut env, mut elab) = setup();
    axioms::install(&mut env, &mut elab).unwrap();

    for spec in axioms::STANDARD {
        assert!(
            matches!(env.get(spec.name), Some(Declaration::Axiom { .. })),
            "{} 不是公理",
            spec.name
        );
        let deps = env.axioms_of(spec.name).unwrap();
        assert_eq!(deps.len(), 1);
        assert_eq!(&*deps[0], spec.name);
    }

    let fe = |ls: Vec<Level>| Term::constant("funext", ls);
    assert!(infer(&env, &[], &fe(vec![Level::Zero, Level::Zero])).is_ok());
    assert!(matches!(
        infer(&env, &[], &fe(vec![Level::Zero])),
        Err(KernelError::LevelArity { .. })
    ));
    assert!(infer(&env, &[], &Term::constant("choice", vec![Level::Zero])).is_ok());
    assert!(infer(&env, &[], &Term::constant("propext", vec![])).is_ok());
}

#[test]
fn approve_then_surface_axiom_matches() {
    let (mut env, mut elab) = setup();
    axioms::approve(&mut env, &mut elab).unwrap();
    let src = format!("axiom funext : {}", axioms::STANDARD[0].ty);
    elab.run(&mut env, &src).unwrap();
    assert!(matches!(env.get("funext"), Some(Declaration::Axiom { .. })));
}

#[test]
fn surface_axiom_rejected_without_approval() {
    let (mut env, mut elab) = setup();
    let src = format!("axiom funext : {}", axioms::STANDARD[0].ty);
    match elab.run(&mut env, &src) {
        Err(ElabError::Kernel(KernelError::UnapprovedAxiom(n))) => assert_eq!(n, "funext"),
        other => panic!("預期 UnapprovedAxiom，得到 {other:?}"),
    }
    assert!(env.get("funext").is_none());
}

#[test]
fn surface_axiom_statement_must_match() {
    let (mut env, mut elab) = setup();
    axioms::approve(&mut env, &mut elab).unwrap();
    let wrong = "Π (α : Sort u) (β : α -> Sort v) (f g : Π (x : α), β x), \
                 (Π (x : α), Eq.{v} (β x) (f x) (g x)) -> \
                 Eq.{max u v} (Π (x : α), β x) g f";
    match elab.run(&mut env, &format!("axiom funext : {wrong}")) {
        Err(ElabError::Kernel(KernelError::AxiomStatementMismatch(n))) => {
            assert_eq!(n, "funext")
        }
        other => panic!("預期 AxiomStatementMismatch，得到 {other:?}"),
    }
    assert!(env.get("funext").is_none());
}

#[test]
fn surface_definitions_can_use_installed_axioms() {
    let (mut env, mut elab) = setup();
    axioms::install(&mut env, &mut elab).unwrap();

    let src = r#"
def my_funext (α : Sort u) (β : α -> Sort v) (f g : Π (x : α), β x)
    (h : Π (x : α), Eq.{v} (β x) (f x) (g x)) :
    Eq.{max u v} (Π (x : α), β x) f g :=
  funext α β f g h

def my_propext (a b : Sort 0) (h : And.{0} (a -> b) (b -> a)) :
    Eq.{1} (Sort 0) a b :=
  propext a b h

def my_choice (α : Sort u) (h : Nonempty.{u} α) : α :=
  choice α h
"#;
    elab.run(&mut env, &src).unwrap();

    let expect = [
        ("my_funext", "funext"),
        ("my_propext", "propext"),
        ("my_choice", "choice"),
    ];
    for (def, ax) in expect {
        assert!(matches!(env.get(def), Some(Declaration::Definition { .. })));
        let deps = env.axioms_of(def).unwrap();
        assert_eq!(deps.len(), 1, "{def} 的依賴：{deps:?}");
        assert_eq!(&*deps[0], ax);
    }
}

#[test]
fn axiom_dependencies_helper_sees_all_three() {
    let (mut env, mut elab) = setup();
    axioms::install(&mut env, &mut elab).unwrap();
    let deps = axioms::axiom_dependencies(&env);
    assert_eq!(deps.len(), axioms::STANDARD.len());
    for (name, ds) in deps {
        assert_eq!(&*ds[0], name);
    }
}
