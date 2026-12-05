//! klean 的表層語法與 elaborator。
//!
//! 這個 crate 是**不可信**的：解析器與 elaborator 可能出錯，但它們只能透過
//! 可信核心的公開介面（`Env::add_definition`、`Env::add_inductives`、
//! `Env::add_axiom`）產生宣告，所有宣告仍會由 `klean-kernel` 重新檢查。
//! 反過來，`klean-kernel` 不依賴本 crate。
//!
//! ```no_run
//! use klean_kernel::env::Env;
//! use klean_elab::Elaborator;
//!
//! let mut env = Env::new();
//! Elaborator::new()
//!     .run(
//!         &mut env,
//!         "inductive Nat : Sort 1 where\n\
//!            | zero : Nat\n\
//!            | succ : Nat -> Nat",
//!     )
//!     .unwrap();
//! assert!(env.get("Nat.rec").is_some());
//! ```

pub mod ast;
pub mod elab;
pub mod lexer;
pub mod parser;

use std::fmt;

use klean_kernel::env::Env;
use klean_kernel::infer::KernelError;

pub use elab::Elaborator;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElabError {
    Lex(String),
    Parse(String),
    Elab(String),
    Kernel(KernelError),
}

impl From<KernelError> for ElabError {
    fn from(e: KernelError) -> Self {
        ElabError::Kernel(e)
    }
}

impl fmt::Display for ElabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ElabError::Lex(m) => write!(f, "詞法錯誤：{m}"),
            ElabError::Parse(m) => write!(f, "語法錯誤：{m}"),
            ElabError::Elab(m) => write!(f, "elaboration 錯誤：{m}"),
            ElabError::Kernel(e) => write!(f, "核心檢查失敗：{e:?}"),
        }
    }
}

impl std::error::Error for ElabError {}

/// 便利函式：用一個新的 elaborator 處理一份來源。
pub fn elaborate(env: &mut Env, src: &str) -> Result<(), ElabError> {
    Elaborator::new().run(env, src)
}
