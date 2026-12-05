# klean

用 Rust 实现的可证明数学系统（predicative，独立于 Lean）。

## 目前状态：嵌套与互递归归纳类型已实现（M4），公理白名单已实现

`klean-kernel`（可信核心，无 unsafe、无外部依赖）：

- `level.rs`：宇宙层级，精确的 `≤` 判定，宇宙参数代入
- `term.rs`：de Bruijn 索引的项，代换、上移、telescope 构造
- `env.rs`：全局环境。声明只能经检查后加入；公理只能由白名单批准的陈述实例化；记录每个声明的公理依赖
- `whnf.rs`：弱头正规化，β、δ、ι
- `infer.rs`：类型推导与检查
- `defeq.rs`：定义等值，结构比较、两侧 WHNF、η（函数）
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
批准哪些陈述是环境配置者的责任。核心不内建 `funext`、`propext`、`Quot`、`choice` 等公理。

## 差分测试（对照 Lean 4.14.0）

`tests/differential/golden.txt` 是 Lean 4.14.0 导出的 recursor 类型与 ι 规则。
`tests/m3_differential.rs` 用 klean 生成同样的声明，序列化成相同的规范格式，然后逐行比较。

覆盖的 recursor：`Nat.rec`、`Bool.rec`、`Eq.rec`（带参数与索引）、
`Vec.rec`（索引依赖、递归字段带索引）、`FT.rec`（递归出现在函数值域中）。

规范格式：de Bruijn 索引；忽略绑定名；宇宙参数按角色记为 `M`（动机）与 `Pi`（归纳类型的第 i 个参数）。

覆盖的 recursor 还包括嵌套与互递归：`Tree.rec`、`Tree.rec_1`（`Tree` 含 `List Tree`）、
`Rose.rec`、`Rose.rec_1`（带参数的嵌套）、`Even.rec`、`Odd.rec`（互递归）。
共 11 个 recursor，与 Lean 逐行一致。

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
- 标准公理（`funext`、`propext`、`Quot`、`choice`）的内建陈述
- 结构（structure）的 η 规则（目前只有函数 η）
- 归纳类型的 Σ 类型等内建结构（它们目前也走同一套通用机制，尚未实例化）

## 测试

```bash
cargo test
```

- `m1_basic.rs`：归约、代换、上移、宇宙比较（12）
- `m1_typing.rs`：类型推导、id 证明、负面测试（18）
- `m2_inductive.rs`：归纳类型、ι、η、0 + n = n、拒绝负性与宇宙溢出（21）
- `m3_differential.rs`：与 Lean 4.14.0 的 recursor 逐项比对（1）
- `axioms.rs`：公理白名单、陈述一致性、依赖追踪（13）
- `m4_nested.rs`：嵌套与互递归的计算（ι）与拒绝条件（10）

共 75 个测试。

变异测试：关闭正性检查、关闭 ι、关闭 η、恢复旧的宇宙顺序、删除归纳假设、
去掉批准检查、去掉陈述一致性检查、去掉依赖传播、关闭嵌套发现、归纳假设指向错误的成员、
去掉依赖字段的检查、去掉嵌套路径上的负性检查，都会有对应测试失败。

## 设计原则

- 核心不使用 `unsafe`（`forbid`），不依赖外部 crate
- 核心不依赖任何不可信 crate
- 只有通过检查的声明会进入环境，没有绕过检查的入口
- FVar 只在生成器内部使用，类型推导遇到它会报错
