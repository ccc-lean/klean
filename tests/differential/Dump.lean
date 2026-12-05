import Lean
open Lean

/-! 差分测试的参照。以下声明的形状必须与 klean 测试中的声明一致。
    Nat、Eq、Bool 使用 Lean 内建的版本。 -/

universe u

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α Nat.zero
  | cons : {n : Nat} → α → Vec α n → Vec α n.succ

inductive FT : Type where
  | node : (Nat → FT) → FT

/-- M9：结构（单构造子、无索引） -/
structure Point : Type where
  x : Nat
  y : Nat

structure Pair (α : Type u) (β : Type u) : Type u where
  fst : α
  snd : β

/-- 嵌套：递归出现在 List 的参数中 -/
inductive Tree : Type where
  | node : List Tree → Tree

/-- 带参数的嵌套 -/
inductive Rose (α : Type u) : Type u where
  | node : α → List (Rose α) → Rose α

-- 互递归
mutual
inductive Even : Type where
  | zero : Even
  | succ : Odd → Even
inductive Odd : Type where
  | succ : Even → Odd
end

/-- 把层级序列化。动机的宇宙记为 M，归纳类型的第 i 个宇宙参数记为 Pi。 -/
partial def serL (tag : Name → String) : Level → String
  | .zero => "0"
  | .succ l => s!"(S {serL tag l})"
  | .max a b => s!"(max {serL tag a} {serL tag b})"
  | .imax a b => s!"(imax {serL tag a} {serL tag b})"
  | .param n => tag n
  | .mvar _ => "?mvar"

partial def serE (tag : Name → String) : Expr → String
  | .bvar i => s!"#{i}"
  | .sort l => s!"(Sort {serL tag l})"
  | .const n ls => "(" ++ toString n ++ String.join (ls.map fun l => " " ++ serL tag l) ++ ")"
  | .app f a => s!"({serE tag f} {serE tag a})"
  | .lam _ t b _ => s!"(λ {serE tag t} {serE tag b})"
  | .forallE _ t b _ => s!"(Π {serE tag t} {serE tag b})"
  | .mdata _ e => serE tag e
  | e => s!"?{e}"

def dumpRec (n : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.recInfo r) := env.find? n | throwError s!"不是 recursor：{n}"
  let some (.inductInfo iv) := env.find? n.getPrefix | throwError s!"找不到归纳类型：{n.getPrefix}"
  let motive? := r.levelParams.find? (fun p => !(iv.levelParams.contains p))
  let tag : Name → String := fun p =>
    if some p == motive? then "M" else s!"P{iv.levelParams.idxOf p}"
  IO.println s!"REC {n}"
  IO.println s!"params {r.numParams} indices {r.numIndices} motives {r.numMotives} minors {r.numMinors}"
  IO.println s!"type {serE tag r.type}"
  for rule in r.rules do
    IO.println s!"rule {rule.ctor} {rule.nfields} {serE tag rule.rhs}"

#eval dumpRec `Nat.rec
#eval dumpRec `Bool.rec
#eval dumpRec `Eq.rec
#eval dumpRec `Vec.rec
#eval dumpRec `Tree.rec
#eval dumpRec `Tree.rec_1
#eval dumpRec `Rose.rec
#eval dumpRec `Rose.rec_1
#eval dumpRec `Even.rec
#eval dumpRec `Odd.rec
#eval dumpRec `FT.rec
#eval dumpRec `Point.rec
#eval dumpRec `Pair.rec
