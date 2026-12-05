# klean

用 Rust 实现的可证明数学系统（predicative，独立于 Lean）。

## 目前状态：…、商类型（M7）、隐式参数与 metavariable（M8）、结构与结构 η（M9）已实现

`klean-elab`（不可信，依赖可信核心）：

- `lexer.rs` / `parser.rs`：精简的表层语法，支援 `inductive`（含 `mutual`）、`def`、`axiom`、`universe`、`@`、`let`
- `elab.rs`：名称解析、de Bruijn 转换、宇宙参数编号，最后经 `Env` 的公开介面加入
- `elab.rs`：隐式参数自动插入与求解（metavariable + 简单合一），`@` 关闭隐式，
  `_` 从期望型别求解，无法求解时报错而不是 panic
- `elab.rs`：`structure` 语法，自动生成 `Name.mk`（结构参数为隐式）与投影定义
- 解析器与 elaborator **不被** `klean-kernel` 依赖；它们只能产生会被核心重新检查的宣告

`klean-kernel`（可信核心，无 unsafe、无外部依赖）：

- `level.rs`：宇宙层级，精确的 `≤` 判定，宇宙参数代入
- `term.rs`：de Bruijn 索引的项，代换、上移、telescope 构造、结构投影 `Proj`
- `env.rs`：全局环境。声明只能经检查后加入；公理只能由白名单批准的陈述实例化；记录每个声明的公理依赖
- `whnf.rs`：弱头正规化，β、δ、ι
- `infer.rs`：类型推导与检查
- `defeq.rs`：定义等值，结构比较、两侧 WHNF、η（函数）、结构 η（单构造子、无索引）
- `term.rs`：de Bruijn 索引的项，代换、上移、telescope 构造、结构投影 `Proj`
- `inductive.rs`：归纳类型族（互递归与嵌套）。检查构造子，生成 recursor 与 ι 规则

## 归纳类型

所有归纳类型都由同一套通用机制生成，核心不内建 `Nat`、`Eq` 或 `List`。
目前支持：

- 带参数与索引的归纳类型，递归字段（包括 `Nat → T` 这类递归出现在函数值域的情形）
- **互递归**：`add_inductives` 接受一组类型，它们共享参数与宇宙。每个类型都有自己的 recursor，所有 recursor 共享全部动机与小前提
- **嵌套**：构造子字段中出现 `J As`（J 为已有的归纳类型，如 `List`），且 As 中含有族中的类型，如 `Tree` 中的 `List Tree`。
  嵌套出现被直接当作族的一员，用它的原始形式表示，不引入辅助常数。嵌套成员的 recursor 命名为 `第一个主类型.rec_1`、`rec_2`……
  这些嵌套参数可以带有族的参数（如 `Rose α` 中的 `List (Rose α)`）。

嵌套的限制（与 Lean 一致）：嵌套的参数 As 不能依赖构造子的字段；嵌套出现不能出现在 J 的索引中。
不支持 Lean 中更一般的嵌套形式，例如嵌套出现在函数的参数域中（会被正性检查拒绝）。

检查项目：

- 构造子的参数必须与归纳类型的参数一致
- 构造子结果必须是 `I params indices`，索引中不能再出现 `I`
- 正性：`I` 不能出现在函数参数的域中，递归出现必须是直接应用
- 字段宇宙不能超过归纳类型的宇宙

失败时环境保持不变（在副本上构建，成功才替换）。

生成的 recursor 会被检查：类型必须良型，每条 ι 规则都必须可推导。

## 公理白名单

核心默认不接受任何公理。公理的使用分两步：

1. `approve_axiom(name, 陈述, 宇宙个数)`：登记批准的陈述。这是可信的环境配置，证明代码不应调用它。
2. `add_axiom(name, 类型, 宇宙个数)`：只有名称已批准、宇宙个数一致、类型与批准的陈述定义等值时才会成功，且实际存入的是批准的陈述。

检查项目：

- 未批准的公理无法声明（`UnapprovedAxiom`）
- 类型与批准的陈述不一致时拒绝（`AxiomStatementMismatch`）
- 批准的陈述必须是良型的类型
- 同一公理不能重复批准

依赖追踪：每个声明记录它传递依赖的公理集合（`axioms_of`）。
与 Lean 的 `#print axioms` 一致，类型与值中出现的常数都会被遍历。
因此审计一个定理时，可以确认它只依赖预期的公理。

注意：白名单只保证"公理只能是被批准的陈述"，**不保证被批准的陈述本身是一致的**。
批准哪些陈述是环境配置者的责任。核心不内建 `funext`、`propext`、`Quot`、`choice` 等公理；
其中 `funext`、`propext`、`choice`、`Quot` 由 `klean-std` 以白名单方式提供（见下两节），是否启用由配置者决定。

## 标准公理（`klean-std`，M6）

`crates/klean-std` 提供最小前奏与三条标准公理，示范「可信配置 + 表层使用」的流程：

- `prelude::install`：定义 `Nat`、`Bool`、`Eq`、`Nonempty`、`And`、`Iff`
- `axioms::approve`：只登记白名单，不加入环境
- `axioms::install`：批准并加入 `funext`、`propext`（只对 `Sort 0`）、`choice`
- `axioms::axiom_dependencies`：回报名单中各公理自身记录的依赖

`axioms.rs` 里的陈述必须当成人工审阅过的可信配置；`klean-std` 本身仍不可信，
所有宣告仍由核心重新检查。表层程式可以在安装后直接引用这些常数，也可以用 `axiom`
重新宣告同一陈述（核心会要求定义等值）。

## 商类型（`klean-std::quot`，M7）

`Quot` 依 ADR 0002 以**白名单公理**提供，加入核心归约规则：

- `quot::install`：依序批准并加入 `Quot`、`Quot.mk`、`Quot.sound`、`Quot.lift`、`Quot.ind`
- 关系 `r : α -> α -> Sort w`，商 `Quot α r : Sort (max u w)`
- `Quot.lift` 与 `Quot.ind` 可消去到任意 `Sort v`

限制：**没有 ι 计算规则**。`Quot.lift f h (Quot.mk r a)` 不会自动化为 `f a`，
`rfl` 无法直接证明两者相等。这是「先求健全、再求计算」的保守选择；若日后需要，
可依 ADR 0002 重新评估核心原语方案。

`doc/adr/0002-quot.md` 记录选项、风险与实作结果。`crates/klean-std/tests/quot.rs`
包含端到端例子（对 `Bool` 取商、`lift`、`ind`）与「不具计算规则」的检查。

## 表层语法与 elaborator（`klean-elab`）

`crates/klean-elab` 是**不可信**的：解析器与 elaborator 可能出错，但它们只能透过
`Env::add_definition`、`Env::add_inductives`、`Env::add_axiom` 产生宣告，所有结果仍由
`klean-kernel` 重新检查。`klean-kernel` 不依赖这个 crate。

```text
universe u

inductive Nat : Sort 1 where
  | zero : Nat
  | succ : Nat -> Nat

inductive List (α : Type u) : Type u where
  | nil : List α
  | cons : α -> List α -> List α

-- M8：隐式参数自动插入与求解
def id {A : Sort u} (x : A) : A := x

def one : Nat := Nat.succ (id Nat.zero)

-- M9：结构与投影、结构 η
structure Point : Sort 0 where
  x : Nat ;
  y : Nat ;

def origin : Point := Point.mk Nat.zero Nat.zero

def ox : Nat := Point.x origin

inductive Tree : Sort 1 where
  | node : List Tree -> Tree

def Nat.add : Nat -> Nat -> Nat :=
  λ (n : Nat) (m : Nat),
    Nat.rec.{0} (λ (_ : Nat), Nat) m (λ (k : Nat) (ih : Nat), Nat.succ ih) n

mutual
  inductive Even : Sort 1 where
    | zero : Even
    | succ : Odd -> Even
  inductive Odd : Sort 1 where
    | succ : Even -> Odd
end
```

语法要点：

- 表达式：`Sort u`、`Type u`（= `Sort (u+1)`）、`Prop`（= `Sort 0`）、
  `Π/∀ (x : A), B`、`λ (x : A), b`、应用、右结合箭头 `A -> B`（也可用 `→`）。
  Lean 风格的 `(x : A) -> B` 也接受。
- 常数可用 `Name.{u v}` 指定宇宙层级。
- `inductive` 的构造子写不带前缀的名字，elaborator 补成 `類型.構造子`。
- `mutual` 目前只接受一組 `inductive`，共享参数与宇宙。
- 宇宙参数按「这個宣告实际用到的名字」重新编号，因此别处多宣告 `universe`
  不会让 recursor 多出参数。
- `def` 只是型别与值的配对，**没有** pattern matching；递回函数要自己写 recursor。
- `axiom` 仍走白名单：elaborator 只呼叫 `Env::add_axiom`，不会自行批准。

限制（尚未支持）：

- 没有隐式参数、没有 metavariable 或型别推断的合一；`λ`/`Π` 的绑定子必须写型别。
- 没有定义方程 / pattern matching 语法。
- 未指定宇宙层级的常数会套用启发式预设（见 `elab.rs` 的 `default_levels`）；
  必要时请明确写 `.{...}`。

## 差分测试（对照 Lean 4.14.0）

`tests/differential/golden.txt` 是 Lean 4.14.0 导出的 recursor 类型与 ι 规则。
`tests/m3_differential.rs` 用 klean 生成同样的声明，序列化成相同的规范格式，然后逐行比较。

覆盖的 recursor：`Nat.rec`、`Bool.rec`、`Eq.rec`（带参数与索引）、
`Vec.rec`（索引依赖、递归字段带索引）、`FT.rec`（递归出现在函数值域中）。

规范格式：de Bruijn 索引；忽略绑定名；宇宙参数按角色记为 `M`（动机）与 `Pi`（归纳类型的第 i 个参数）。

覆盖的 recursor 还包括嵌套与互递归：`Tree.rec`、`Tree.rec_1`（`Tree` 含 `List Tree`）、
`Rose.rec`、`Rose.rec_1`（带参数的嵌套）、`Even.rec`、`Odd.rec`（互递归）。
共 11 个 recursor，与 Lean 逐行一致。

`crates/klean-elab/tests/surface_differential.rs` 进一步**完全用表层语法**重建同一个环境
（`Nat`、`Bool`、`Eq`、`Vec`、`FT`、`List`、`Tree`、`Rose`、互递归 `Even`/`Odd`），
再序列化成相同格式与黄金档逐行比对。这同时验证解析、宇宙参数编号、名称解析、
de Bruijn 转换与族生成。

差分测试发现并修正的问题：klean 原本把动机的宇宙参数放在最后，而 Lean 放在第一位。
这会改变 `X.rec.{...}` 的参数含义，因此已改为 Lean 的约定。

重新生成黄金文件：`sh tests/differential/regen.sh`（需要 Lean 4.14.0）。

## 约定

- `Sort 0` 是最小宇宙，相当于 `Type 0`。`Sort u : Sort (u+1)`
- Π 的宇宙为 `max(u, v)`（predicative）。没有单独的 Prop
- 归纳类型的 recursor 带一个额外宇宙参数（动机的宇宙），总是可以消去到任意宇宙（large elimination）

## 已证明的内容

`tests/m2_inductive.rs` 中的端到端证明：

    Nat.add_zero_left : Π (n : Nat), Eq Nat (Nat.add Nat.zero n) n

证明通过 `Nat.rec` 与 `Eq.rec` 构造，由核心检查通过。

## 与 Lean 的已知差异

- **没有 Prop。** Lean 的 `Prop` 对消去（elimination）有限制，例如 `Or` 不能消去到 `Type`。
  klean 没有 impredicative 的 `Prop`，因此所有归纳类型都允许大消去（large elimination）。
  差分测试只覆盖 Lean 中同样允许大消去的类型（`Nat`、`Bool`、`Eq` 等），不覆盖有消去限制的 Prop 类型。
- 只比较 recursor 的形状与 ι 规则，不比较 Lean 的完整环境。

## 尚未支持

- Lean 中更一般的嵌套形式（如嵌套出现在索引中，或参数依赖于字段）
- 族中各类型的参数必须相同（Lean 的互递归同样要求）
- 命题的 Prop 区分（predicative 下不需要）
- proof irrelevance 与独立 `Prop`（目前仍采 predicative `Sort 0`）
- `Quot` 的 ι 计算规则（M7 只提供无计算的白名单公理）
- 宇宙层级的推断（省略 `.{...}` 时仍用启发式预设，未由合一决定）
- token 位置（span）与行列 diagnostic；基本 coercion
- 归纳类型的 Σ 类型等内建结构（它们目前也走同一套通用机制，尚未实例化）

## 测试

```bash
cargo test
```

- `m1_basic.rs`：归约、代换、上移、宇宙比较（12）
- `m1_typing.rs`：类型推导、id 证明、负面测试（18）
- `m2_inductive.rs`：归纳类型、ι、η、0 + n = n、拒绝负性与宇宙溢出（21）
- `m3_differential.rs`：与 Lean 的 recursor 逐项比对（含结构，1）
- `axioms.rs`：公理白名单、陈述一致性、依赖追踪（13）
- `m4_nested.rs`：嵌套与互递归的计算（ι）与拒绝条件（10）
- `surface.rs`（`klean-elab`）：表层语法的解析、计算、证明、拒绝与语法边界（19）
- `structure.rs`（`klean-elab`）：结构、投影、结构 η 与拒绝条件（12）
- `implicit.rs`（`klean-elab`）：隐式参数、`_`、`@`、`let` 的求解与拒绝（16）
- `surface_differential.rs`（`klean-elab`）：用表层语法（含隐式参数与结构）重建环境并与 Lean 黄金档比对（1）
- `axioms.rs`（`klean-std`）：标准公理白名单、错误陈述、表层重宣告与依赖追踪（7）
- `quot.rs`（`klean-std`）：`Quot` 白名单、精确依赖、层级元数、端到端使用与「无 ι」检查（7）

共 150 个测试，另含 1 个 doctest（`cargo test` 全部通过）。

变异测试：关闭正性检查、关闭 ι、关闭 η、恢复旧的宇宙顺序、删除归纳假设、
去掉批准检查、去掉陈述一致性检查、去掉依赖传播、关闭嵌套发现、归纳假设指向错误的成员、
去掉依赖字段的检查、去掉嵌套路径上的负性检查，都会有对应测试失败。
elaborator 也做了变异：把 de Bruijn 索引方向弄反、把未指定层级的预设改成全 `0`、
构造子不加类型名称前缀，分别会让表层测试与差分测试失败。

## 设计原则

- 核心不使用 `unsafe`（`forbid`），不依赖外部 crate
- 核心不依赖任何不可信 crate；解析器与 elaborator 在独立的 `klean-elab` 中
- 只有通过检查的声明会进入环境，没有绕过检查的入口
- 表层语法再怎么出错，也只能产生被核心重新检查（或拒绝）的宣告
- FVar 只在生成器内部使用，类型推导遇到它会报错
