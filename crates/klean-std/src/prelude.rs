//! 極簡前奏：足夠陳述標準公理，且 `Nat` 可供簡單範例使用。

use klean_elab::{ElabError, Elaborator};
use klean_kernel::env::Env;

/// 前奏的原始碼。所有宣告都會由 kernel 重新檢查。
pub const SOURCE: &str = r#"
universe u

inductive Nat : Sort 0 where
  | zero : Nat
  | succ : Nat -> Nat

inductive Bool : Sort 0 where
  | false : Bool
  | true : Bool

inductive Eq (α : Sort u) : α -> α -> Sort u where
  | refl : (a : α) -> Eq α a a

inductive Nonempty (α : Sort u) : Sort u where
  | intro : α -> Nonempty α

inductive And (a : Sort u) (b : Sort u) : Sort u where
  | intro : a -> b -> And a b

def Iff (a b : Sort u) : Sort u := And (a -> b) (b -> a)
"#;

/// 安裝前奏。`elab` 會被沿用，以便宇宙參數的命名保持一致。
pub fn install(env: &mut Env, elab: &mut Elaborator) -> Result<(), ElabError> {
    elab.run(env, SOURCE)
}
