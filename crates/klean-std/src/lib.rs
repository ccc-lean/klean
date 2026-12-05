//! klean 的標準前奏與標準公理。
//!
//! 這個 crate 本身**不在可信核心內**：它產生的每個定義與公理仍然會經過 kernel
//! 重新檢查。不過 `axioms` 會呼叫 `Env::approve_axiom`，而「批准哪些陳述」是
//! 環境配置者的信任決定，因此本 crate 的原始碼（尤其是 `axioms.rs` 裡的陳述）
//! 必須當成人類審閱過的可信設定來看待，而不是任意使用者輸入。
//!
//! 典型的啟動流程：
//!
//! ```ignore
//! let mut env = Env::new();
//! let mut elab = Elaborator::new();
//! klean_std::prelude::install(&mut env, &mut elab)?;
//! klean_std::axioms::install(&mut env, &mut elab)?;
//! ```
//!
//! 之後使用者用表層語法撰寫的程式就可以直接引用這些公理。

pub mod axioms;
pub mod prelude;
pub mod quot;
