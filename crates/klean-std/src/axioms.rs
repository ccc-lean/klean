//! 標準公理：函數外延、命題外延、選擇。
//!
//! 這些陳述是**人工審閱過的可信設定**。`approve` 會把它們加進環境的公理白名單，
//! `install` 則進一步實際加入。之後表層程式可以用 `axiom` 重新宣告同一陳述
//! （kernel 會要求 defeq），或直接引用已安裝的常數。
//!
//! 目前刻意不提供 `propext` 在任意 `Sort u` 的版本，只提供 `Sort 0`，也就是
//! 命題層。這是 M6 的保守選擇；是否引入獨立的 `Prop` 見 `doc/adr/0001-prop.md`。

use klean_elab::{ElabError, Elaborator};
use klean_kernel::env::Env;
use klean_kernel::term::Term;

/// 一條標準公理的規格。
#[derive(Debug, Clone, Copy)]
pub struct AxiomSpec {
    pub name: &'static str,
    pub ty: &'static str,
}

/// M6 的三條標準公理。
pub const STANDARD: &[AxiomSpec] = &[
    AxiomSpec {
        name: "funext",
        ty: "Π (α : Sort u) (β : α -> Sort v) (f g : Π (x : α), β x), \
             (Π (x : α), Eq.{v} (β x) (f x) (g x)) -> \
             Eq.{max u v} (Π (x : α), β x) f g",
    },
    AxiomSpec {
        name: "propext",
        ty: "Π (a b : Sort 0), And.{0} (a -> b) (b -> a) -> \
             Eq.{1} (Sort 0) a b",
    },
    AxiomSpec {
        name: "choice",
        ty: "Π (α : Sort u), Nonempty.{u} α -> α",
    },
];

fn elaborate_all(
    env: &Env,
    elab: &mut Elaborator,
) -> Result<Vec<(&'static str, Term, u32)>, ElabError> {
    let mut out = Vec::with_capacity(STANDARD.len());
    for spec in STANDARD {
        let (ty, k) = elab.elaborate_type(env, spec.ty)?;
        out.push((spec.name, ty, k));
    }
    Ok(out)
}

/// 只批准，不加入。之後可由表層 `axiom` 或 `Env::add_axiom` 加入。
pub fn approve(env: &mut Env, elab: &mut Elaborator) -> Result<(), ElabError> {
    for (name, ty, k) in elaborate_all(env, elab)? {
        env.approve_axiom(name, ty, k)?;
    }
    Ok(())
}

/// 批准並加入所有標準公理。
pub fn install(env: &mut Env, elab: &mut Elaborator) -> Result<(), ElabError> {
    let specs = elaborate_all(env, elab)?;
    for (name, ty, k) in &specs {
        env.approve_axiom(name, ty.clone(), *k)?;
    }
    for (name, ty, k) in specs {
        env.add_axiom(name, ty, k)?;
    }
    Ok(())
}

/// 檢查已安裝的公理是否如預期依賴自身（代表確實是公理）。
pub fn axiom_dependencies(env: &Env) -> Vec<(&'static str, Vec<klean_kernel::term::Name>)> {
    STANDARD
        .iter()
        .filter_map(|spec| env.axioms_of(spec.name).map(|deps| (spec.name, deps)))
        .collect()
}
