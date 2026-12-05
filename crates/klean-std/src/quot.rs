//! 商類型 `Quot`（M7）。
//!
//! 依 `doc/adr/0002-quot.md` 的選項 A，`Quot` 家族以**白名單公理**提供，
//! 不加入核心歸約規則。因此 `Quot.lift` 對 `Quot.mk` **不會**自動計算，
//! `rfl` 無法直接證明 `Quot.lift f h (Quot.mk r a) = f a`。
//!
//! 陳述順序即安裝順序：`Quot` 必須先存在，其餘陳述才能被 elaborate。

use crate::axioms::AxiomSpec;
use klean_elab::{ElabError, Elaborator};
use klean_kernel::env::Env;

/// `Quot` 本身的型別。關係 `r` 位於 `Sort w`，商位於 `Sort (max u w)`。
pub const QUOT: &str = "Π (α : Sort u) (r : α -> α -> Sort w), Sort (max u w)";

/// 等價類的建構子。
pub const MK: &str = "Π (α : Sort u) (r : α -> α -> Sort w) (a : α), Quot.{u w} α r";

/// 相關的元素在商中相等。
pub const SOUND: &str = "Π (α : Sort u) (r : α -> α -> Sort w) (a b : α), \
     r a b -> Eq.{max u w} (Quot.{u w} α r) \
     (Quot.mk.{u w} α r a) (Quot.mk.{u w} α r b)";

/// 從商消去到任意型別；需要相容性證明。
pub const LIFT: &str = "Π (α : Sort u) (r : α -> α -> Sort w) (β : Sort v) \
     (f : α -> β), \
     (Π (a b : α), r a b -> Eq.{v} β (f a) (f b)) -> \
     Quot.{u w} α r -> β";

/// 對商證明的消去子；動機可到任意 `Sort v`。
pub const IND: &str = "Π (α : Sort u) (r : α -> α -> Sort w) \
     (β : Quot.{u w} α r -> Sort v), \
     (Π (a : α), β (Quot.mk.{u w} α r a)) -> \
     Π (q : Quot.{u w} α r), β q";

/// 依賴順序排列的 `Quot` 家族。
pub const SPECS: &[AxiomSpec] = &[
    AxiomSpec {
        name: "Quot",
        ty: QUOT,
    },
    AxiomSpec {
        name: "Quot.mk",
        ty: MK,
    },
    AxiomSpec {
        name: "Quot.sound",
        ty: SOUND,
    },
    AxiomSpec {
        name: "Quot.lift",
        ty: LIFT,
    },
    AxiomSpec {
        name: "Quot.ind",
        ty: IND,
    },
];

/// 批准並加入整個 `Quot` 家族。需要先安裝前奏（至少要有 `Eq`）。
pub fn install(env: &mut Env, elab: &mut Elaborator) -> Result<(), ElabError> {
    // 固定宇宙參數順序，避免同一個 Elaborator 在不同呼叫間得到不同編號。
    elab.run(env, "universe u v w")?;
    for spec in SPECS {
        let (ty, k) = elab.elaborate_type(env, spec.ty)?;
        env.approve_axiom(spec.name, ty.clone(), k)?;
        env.add_axiom(spec.name, ty, k)?;
    }
    Ok(())
}
