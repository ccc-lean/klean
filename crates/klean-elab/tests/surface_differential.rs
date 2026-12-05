//! 端到端差分測試：完全用表層語法重建 M3 的環境，再把 klean 生成的
//! 11 個 recursor 序列化成與 Lean 相同的格式，逐行比對黃金檔。
//!
//! 這同時驗證解析器、宇宙參數編號、名稱解析、de Bruijn 轉換、
//! 歸納類型族生成，以及巢狀與互遞迴的成員順序。

use klean_elab::elaborate;
use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::infer;
use klean_kernel::level::Level;
use klean_kernel::term::Term;

fn cl(n: &str, ls: Vec<Level>) -> Term {
    Term::constant(n, ls)
}

fn ser_level(l: &Level) -> String {
    match l {
        Level::Zero => "0".into(),
        Level::Succ(x) => format!("(S {})", ser_level(x)),
        Level::Max(a, b) => format!("(max {} {})", ser_level(a), ser_level(b)),
        Level::Param(i) => {
            if *i == 0 {
                "M".into()
            } else {
                format!("P{}", i - 1)
            }
        }
    }
}

fn ser(t: &Term) -> String {
    match t {
        Term::Var(i) => format!("#{i}"),
        Term::FVar(i) => panic!("差分測試中出現自由變數 {i}"),
        Term::Sort(l) => format!("(Sort {})", ser_level(l)),
        Term::Const(n, ls) => {
            let mut s = format!("({n}");
            for l in ls {
                s.push(' ');
                s.push_str(&ser_level(l));
            }
            s.push(')');
            s
        }
        Term::Pi(_, a, b) => format!("(Π {} {})", ser(a), ser(b)),
        Term::Lam(_, a, b) => format!("(λ {} {})", ser(a), ser(b)),
        Term::App(f, a) => format!("({} {})", ser(f), ser(a)),
        Term::Proj(..) => panic!("差分測試的 recursor 中不應出現投影"),
    }
}

fn dump_rec(env: &Env, name: &str) -> String {
    let Some(Declaration::Recursor { ty, rule, .. }) = env.get(name) else {
        panic!("{name} 不是 recursor");
    };
    let mut out = format!("REC {name}\n");
    out += &format!(
        "params {} indices {} motives {} minors {}\n",
        rule.num_params, rule.num_indices, rule.num_motives, rule.num_minors
    );
    out += &format!("type {}\n", ser(ty));
    for r in &rule.rules {
        out += &format!("rule {} {} {}\n", r.ctor, r.num_fields, ser(&r.rhs));
    }
    out
}

/// 與 Dump.lean / m3_differential.rs 中的宣告形狀一一對應，但全部寫成表層語法。
const MIRROR: &str = r#"
inductive Nat : Sort 1 where
  | zero : Nat
  | succ : Nat -> Nat

inductive Bool : Sort 1 where
  | false : Bool
  | true : Bool

universe u

inductive Eq {α : Sort u} (a : α) : (b : α) -> Sort 0 where
  | refl : Eq α a a

inductive Vec (α : Type u) : Nat -> Type u where
  | nil : Vec α Nat.zero
  | cons : Π (n : Nat), α -> Vec α n -> Vec α (Nat.succ n)

inductive FT : Sort 1 where
  | node : (Nat -> FT) -> FT

inductive List (α : Type u) : Type u where
  | nil : List α
  | cons : α -> List α -> List α

inductive Tree : Sort 1 where
  | node : List Tree -> Tree

inductive Rose (α : Type u) : Type u where
  | node : α -> List (Rose α) -> Rose α

mutual
  inductive Even : Sort 1 where
    | zero : Even
    | succ : Odd -> Even
  inductive Odd : Sort 1 where
    | succ : Even -> Odd
end

structure Point : Sort 1 where
  x : Nat ;
  y : Nat ;

structure Pair (α : Type u) (β : Type u) : Type u where
  fst : α ;
  snd : β ;
"#;

const DUMP_ORDER: [&str; 13] = [
    "Nat.rec",
    "Bool.rec",
    "Eq.rec",
    "Vec.rec",
    "Tree.rec",
    "Tree.rec_1",
    "Rose.rec",
    "Rose.rec_1",
    "Even.rec",
    "Odd.rec",
    "FT.rec",
    "Point.rec",
    "Pair.rec",
];

#[test]
fn surface_program_matches_lean_recursors() {
    let mut env = Env::new();
    elaborate(&mut env, MIRROR).unwrap();

    // 先確認每個 recursor 都是良型的
    for r in DUMP_ORDER {
        let n = match env.get(r) {
            Some(Declaration::Recursor { num_levels, .. }) => *num_levels as usize,
            _ => panic!("{r} 缺失"),
        };
        infer(&env, &[], &cl(r, vec![Level::Zero; n])).expect("recursor 型別應可推導");
    }

    let mut got = String::new();
    for r in DUMP_ORDER {
        got += &dump_rec(&env, r);
    }
    let golden = include_str!("../../../tests/differential/golden.txt");
    if got != golden {
        for (i, (g, l)) in got.lines().zip(golden.lines()).enumerate() {
            if g != l {
                panic!("第 {} 行不一致\n  klean: {g}\n  lean : {l}", i + 1);
            }
        }
        panic!(
            "行數不一致：klean {} 行，lean {} 行",
            got.lines().count(),
            golden.lines().count()
        );
    }
}
