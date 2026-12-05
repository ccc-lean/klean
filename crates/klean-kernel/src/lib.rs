//! klean 可信核心。
//! 不可信部分（解析器、elaborator、tactic）不得被本 crate 依赖。

pub mod defeq;
pub mod env;
pub mod infer;
pub mod inductive;
pub mod level;
pub mod term;
pub mod whnf;
