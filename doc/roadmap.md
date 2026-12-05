# klean 路線圖

本文件規劃 klean 接下來幾個版本。它是**參考用**的：優先順序、範圍與里程碑都可以
隨實作與研究結果調整。每次調整請更新「版本總覽」與相關里程碑的驗收標準。

- 最後更新：2026-12-05
- 現況：里程碑 M1–M9 已完成（可信核心、歸納類型、差分測試、巢狀與互遞迴、表層語法、標準公理、商類型、隱式參數與 metavariable、結構與投影與結構 η）。
- 目前版本：`v0.9.0`（對應 M9）。
- 主要文件：`README.md`。本文件只談「接下來做什麼」與「怎麼判斷做完」。

---

## 1. 指導原則

這些原則不隨版本改變，任何新功能都必須符合：

1. **核心小、可審計。** `klean-kernel` 不使用 `unsafe`、不依賴外部 crate，也不依賴
   不可信的 `klean-elab`。新功能若需要核心讓步，必須先寫決策紀錄（ADR）。
2. **沒有繞過檢查的入口。** 所有宣告都只能經 `Env` 的公開介面加入，且加入前重新檢查。
   解析器、elaborator、tactic 都在核心之外。
3. **每一步都有可執行的驗收。** 每個里程碑至少要有：正面測試、負面測試、對 Lean 的
   差分測試（若 Lean 有對應功能），以及必要時的變異測試。
4. **失敗不留下痕跡。** 宣告被拒絕時，環境必須維持原狀。
5. **誠實記錄限制。** 不支援的形式要寫進 README 與本文件，而不是默默接受或默默拒絕。
6. **優先做能被驗證的事。** 寧可先做窄而正確的子集，也不要先做廣而無法驗證的功能。

---

## 2. 版本總覽

| 里程碑 | 版本 | 主題 | 狀態 |
| --- | --- | --- | --- |
| M1 | `v0.1.0` | 核心歸約、型別檢查、宇宙 | ✅ 完成 |
| M2 | `v0.2.0` | 歸納類型、recursor、ι、η | ✅ 完成 |
| M3 | `v0.3.0` | 與 Lean 4.14.0 的 recursor 差分測試 | ✅ 完成 |
| M4 | `v0.4.0` | 互遞迴與巢狀歸納類型 | ✅ 完成 |
| M5 | `v0.5.0` | 表層語法與 elaborator（`klean-elab`） | ✅ 完成 |
| M6 | `v0.6.0` | 標準公理：`funext`、`propext`、`choice` | ✅ 完成 |
| M7 | `v0.7.0` | 商類型（`Quot`）與 proof irrelevance 決策 | ✅ 完成 |
| M8 | `v0.8.0` | Elaborator 進階：隱式參數、metavariable、合一 | ✅ 完成 |
| M9 | `v0.9.0` | 結構、投影、結構 η | ✅ 完成 |
| M10 | `v0.10.0` | 遞迴定義與終止檢查 | 規劃中 |
| M11 | `v0.11.0` | 策略框架與基本自動化 | 規劃中 |
| M12 | `v0.12.0` | 標準庫與大規模差分測試 | 規劃中 |
| v1.0 | `v1.0.0` | 核心凍結、審計、效能基線 | 遠期 |

里程碑不一定要照編號做：若某個決策（例如 Prop）提前確定，後面的工作可以重排。
但**不要同時進行兩個會改動核心計算規則的里程碑**。

---

## 3. 已完成里程碑（摘要）

### M1–M2：核心與歸納類型

- de Bruijn 項、代換、上移、宇宙階層與精確的 `≤`。
- β、δ、ι 歸約；型別推導與檢查；定義等值（含函數 η）。
- 通用歸納類型機制：參數、索引、遞迴字段、recursor 生成與 ι 規則。
- 端到端證明：`Nat.add_zero_left`。

### M3：差分測試

- 以 Lean 4.14.0 匯出的 canonical 格式逐行比對 recursor 型別與 ι 規則。
- 發現並修正「動機宇宙參數位置」與 Lean 不一致的問題。

### M4：互遞迴與巢狀

- `add_inductives` 支援互遞迴族；所有 recursor 共享動機與小前提。
- 巢狀 `J As` 直接當作族成員，recursor 命名為 `T.rec_1`、`rec_2`……
- 巢狀計算、負性拒絕、依賴字段拒絕等測試。

### M5：表層語法與 elaborator

- 新 crate `klean-elab`：lexer、parser、AST、elaborator。
- 支援 `inductive`、`mutual`、`def`、`axiom`、`universe`、`Sort/Type/Prop`、`Π/λ`、箭頭、`Name.{...}`。
- 用表層語法重建 M3 環境，11 個 recursor 與 Lean 逐行一致。

**M5 的已知限制（後續里程碑處理）**：

- 無隱式參數、無 metavariable／合一；`λ`/`Π` 綁定子必須寫型別。
- 無 pattern matching／定義方程。
- 未指定宇宙層級的常數使用啟發式預設。
- 無 `structure`、無 `let`、無 namespace／notation。

---

## 4. 後續里程碑

### M6（`v0.6.0`）：標準公理陳述與審計

**動機。** 目前核心不內建任何公理，白名單機制已就緒，但還沒有實際的公理陳述。
先把最常用、風險最低的標準公理做成「經檢查的陳述 + 白名單 + 依賴追蹤」的範例。

**範圍。**

- 用表層語法或 builder 寫出並批准（approve）以下陳述：
  - `funext`：函數外延。
  - `propext`：命題外延（在目前「無獨立 Prop」的設定下，明確說明它是對 `Sort 0` 的陳述）。
  - `choice`：需要先有 `Nonempty` 歸納類型。
- 提供 `axioms` 範例檔案或測試，示範：
  - 未批准 → 拒絕；
  - 陳述不一致 → 拒絕；
  - 批准後可用，且 `axioms_of` 精確回報依賴。
- 與 Lean 的 `#print axioms` 做差分（只比對公理集合，不比對完整環境）。

**驗收標準。**

- [x] `funext`、`propext`、`choice` 三條陳述都能被核心接受。
- [x] 每條都有「未批准被拒」「錯誤陳述被拒」「正確使用成功」三類測試。
- [x] `axioms_of` 對使用到它們的定理回報正確集合。
- [x] README 說明「批准哪些陳述是環境配置者的責任」。
- [x] 全套測試維持綠色，且沒有新增警告。

**實作結果（v0.6.0）。**

- 新增 `crates/klean-std` 雛形：`prelude` 提供 `Nat`、`Bool`、`Eq`、`Nonempty`、`And`、`Iff`；
  `axioms` 提供 `STANDARD`、`approve`、`install`、`axiom_dependencies`。
- `klean-elab` 新增 `parse_expr` 與 `Elaborator::elaborate_type`，供可信配置在批准前取得陳述。
- `propext` 保守地只做 `Sort 0`；`funext` 在 `max u v`；`choice` 依賴 `Nonempty`。
- 新增 7 個測試（`klean-std/tests/axioms.rs`），涵蓋白名單、錯誤陳述、表層重新宣告與依賴追蹤。
- 未與 Lean 做自動化 `#print axioms` 差分；目前以人工審閱的陳述與測試代替，留待 M12 擴大。

**風險／替代方案。**

- 若 `propext` 在無 Prop 的系統中語意不理想，先只做 `funext` 與 `choice`，把 `propext`
  移到 M7 的 Prop 決策之後。此風險已記錄於 `doc/adr/0001-prop.md`。

---

### M7（`v0.7.0`）：商類型與 proof irrelevance 決策

**動機。** `Quot` 是 Lean/Mathlib 的關鍵原語，但它不是普通的歸納類型：需要
`Quot.mk`、`Quot.sound`、`Quot.lift`、`Quot.ind` 與對應的計算規則。這會觸及核心，
因此必須先做決策紀錄（ADR）。

**需要回答的問題。**

1. `Quot` 要做成**核心原語**（有 ι 計算規則）還是**純公理**（有 `Quot.lift` 但無計算）？
2. 是否需要 proof irrelevance？`Quot` 的健全性與 `lift` 的計算通常需要相關假設。
3. 與現有「所有歸納類型都允許大消去」的規則如何互動？
4. 是否要在這個版本引入獨立的 `Prop`（見「開放決策」）？

**建議路線。**

- 先寫 ADR，列出三種方案與成本：
  - (A) 純公理：最快，但失去 `Quot` 的計算行為；
  - (B) 核心原語 + 最小 proof irrelevance：最接近 Lean，但改動核心；
  - (C) 以等價關係的 `Setoid` 編碼 + 公理，暫不追求與 Lean 相同的計算。
- 預設先做 (A) 或 (C) 的小規模版本，把 (B) 留給有明確需求時。

**驗收標準（依所選方案）。**

- [x] ADR 完成，並在 README 記錄限制。
- [ ] 若選核心原語：`Quot` 的型別、建構子、eliminator 與 ι 規則都有測試，且與 Lean 差分。
- [x] 若選公理：明確測試「不具計算規則」的行為，避免誤導使用者。
- [x] 負面測試：未批准的 `Quot` 公理不能被使用。

**實作結果（v0.7.0，採 ADR 0002 選項 A）。**

- `crates/klean-std/src/quot.rs`：依賴順序安裝 `Quot`、`Quot.mk`、`Quot.sound`、
  `Quot.lift`、`Quot.ind` 五條白名單公理；關係位於 `Sort w`，商位於 `Sort (max u w)`。
- 前奏的宇宙宣告改為 `universe u v w`，固定後續陳述的參數編號。
- 新增 7 個測試（`klean-std/tests/quot.rs`）：白名單、精確依賴、層級元數、
  未批准拒絕、錯誤陳述拒絕、表層 `mk`/`lift`/`ind` 使用，以及「`lift` 對 `mk` 不計算」。
- 沒有 ι：`Quot.lift f h (Quot.mk r a)` 是停住的項，`rfl` 不能證明它等於 `f a`。
- 未引入 proof irrelevance，也未引入獨立 `Prop`；ADR 0001 維持原決策。

**風險。**

- 這是目前最可能迫使核心讓步的項目，寧可延後，也不要倉促加入不健全的規則。
- 無 ι 會讓標準庫的商類型證明比 Lean 囉唆；若後續需求明確，再評估升級為核心原語（選項 B）。

---

### M8（`v0.8.0`）：Elaborator 進階

**動機。** M5 的 elaborator 要求所有綁定子寫型別，且常數要明確寫宇宙層級，
這在寫實際程式時仍然囉唆。下一步是補上「Lean 日常會用到的 elaboration」。

**範圍（建議由小到大）。**

- 隱式參數：`{x : A}`、`[inst : C]`（先只做隱式，不做 typeclass 解析）。
- Metavariable 與合一：`_`、隱式參數的求解、簡單的型別推斷。
- 宇宙層級的推斷：常數省略 `.{...}` 時由合一決定，而不是啟發式預設。
- 基本 diagnostic：為 token 記錄位置（span），錯誤訊息指出來源範圍。
- `let` 與 `@`（關閉隱式）。
- 可選：基本 coercion（若時間允許，否則延後）。

**驗收標準。**

- [x] 函數應用會自動插入隱式參數，並能用 `@` 關閉。
- [x] `_` 能被求解；無法求解時給出清楚的錯誤，而不是 panic。
- [x] 原本 M5 的所有測試仍以相同語意通過（可接受語法小幅調整）。
- [x] 新增至少 15 個測試：成功求解、歧義、無法求解、宇宙約束、隱式與顯式混用。
- [x] 差分測試：用隱式語法重建至少一個既有環境，recursor 仍與 Lean 一致。

**實作結果（`v0.8.0`）。**

- 語法：`{x : A}` 隱式綁定子、`@e`（關閉隱式插入）、`let x : A := v; body`
  （以 β-let 展開，不新增核心規則）。
- Metavariable 以 `?m{id}` 常數表示，附期望型別與建立深度；
  求解限制：metavariable 不得依賴比建立時更深的局部變數，跨深度求解時右側必須封閉。
- 合一只覆蓋常數/應用/Sort 與「已求解的 metavariable」，不做 pattern unification。
- 表層 `definition` / `axiom` / 型別改走新的 elaborator；inductive 宣告仍走舊路徑，
  但會記錄參數與建構子的隱式旗標。
- 新增 16 個測試（`klean-elab/tests/implicit.rs`）；差分測試的 `Eq` 改為隱式參數語法，
  recursor 仍與 Lean 黃金檔一致。

**延後項。**

- 宇宙層級的推斷：省略 `.{...}` 仍用「預期宇宙個數」的啟發式，未由合一決定。
- token 的位置（span）與行列 diagnostic。
- 基本 coercion。

**風險。**

- 合一與 metavariable 容易變成一個無底洞。先限定在「隱式參數 + 宇宙層級」，
  不要一開始就做 dependent pattern matching 的合一。

---

### M9（`v0.9.0`）：結構、投影與結構 η

**動機。** `structure` 是 Lean 日常使用的核心語法；核心已能用一般歸納類型表示
單一建構子的結構，但還缺投影、η 與表層語法。

**範圍。**

- 核心：Σ 類型的定義等值（投影與 η）或至少為單建構子結構加入 η。
- 表層：`structure Point where x : Nat; y : Nat`，自動產生建構子與投影。
- 投影的 ι 規則；`{ field := value, .. }` 基本語法（可延後）。
- 與 Lean 差分：結構的 recursor／投影行為。

**驗收標準。**

- [x] `structure` 宣告能產生建構子、投影與 recursor。
- [x] 投影計算：`Point.x (Point.mk a b) ≡ a`。
- [x] 結構 η：`p ≡ Point.mk (Point.x p) (Point.y p)`（至少對單一結構）。
- [x] 負面測試：重複字段、錯誤字段型別、宇宙溢出。
- [x] 差分測試：與 Lean 的結構 recursor 形狀一致。

**實作結果（`v0.9.0`）。**

- 核心新增 `Proj(結構名, 字段序號, e)` 項：whnf 有投影的 ι 規則，
  infer 能推導欄位型別（依賴欄位以較早欄位的投影代入）。
- defeq 改為攜帶上下文（`defeq_ctx`），新增結構 η：對「單建構子、無索引」的
  歸納類型，`p ≡ mk params (p.field_0) .. (p.field_{n-1})`；η 會先確認中性項
  的型別就是該結構，避免跨型別誤判（有負面測試）。
- 表層 `structure Name params : Sort l where x : A; y : B`：合成單一建構子
  `Name.mk`（結構參數為隱式，Lean 同款）與投影 `Name.x`（定義，值為 `Proj`）。
- 差分測試加入 `Point` 與 `Pair` 的 recursor，與 Lean 逐項一致；
  golden 改以 Lean 4.36.0 重新生成（輸出與 4.14.0 逐位元組一致，`indexOf`→`idxOf`）。
- 新增 12 個核心測試（`m9_structure.rs`）與 12 個表層測試（`structure.rs`）。
- 附帶修正 Elab2：`unify` 攜帶上下文並先 zonk（已解開的 metavariable），
  Pi 型別不再把含 metavariable 的項交給核心推導。

**延後項。**

- `{ field := value, .. }` 匿名建構子語法。
- 從期望型別反推依賴欄位（`Sig.mk a b` 不寫 β）：需要 pattern unification，M8 已延後。

**風險。**

- 結構 η 會影響 `defeq`，必須確認不會造成非終止或破壞既有差分測試。
  （實作以「另一側必須是完整結構值、中性項型別一致」把 η 限制到安全範圍，
  既有差分測試全數通過。）

---

### M10（`v0.10.0`）：遞迴定義與終止檢查

**動機。** 目前 `def` 不能自我引用，使用者必須手寫 recursor。要寫實際程式，
需要結構遞迴與（可選的）良基遞迴。

**範圍。**

- 表層定義方程（pattern matching）：`def add : Nat → Nat → Nat | zero, m => m | succ n, m => succ (add n m)`。
- 編譯到 recursor；先只支援**結構遞迴**（遞迴參數是構造子的子項）。
- 互遞迴定義（`mutual ... end` 也接受 `def`）。
- 終止檢查失敗時拒絕，並給出清楚的訊息。
- 可選：`termination_by` 與良基遞迴（需要 `Acc`、`WellFounded`，工作量大，可延後）。

**驗收標準。**

- [ ] 結構遞迴的 `Nat.add`、`List.map`、`Tree.size` 能編譯並計算。
- [ ] 非結構遞迴（例如 `f n = f n`）被拒絕，且不留下宣告。
- [ ] 互遞迴的 `Even`/`Odd` 函數能編譯。
- [ ] 差分測試：編譯出的項與手寫 recursor 版本定義等值。
- [ ] 至少 10 個負面測試：缺少基底、參數不在子項、遞迴不在終止位置等。

**風險。**

- 依賴型 pattern matching 是難點。先限定在「非依賴、單一參數遞減」的子集，
  逐步擴充。

---

### M11（`v0.11.0`）：策略框架與基本自動化

**動機。** 有了表層語法與遞迴，下一個生產力瓶頸是寫證明的體驗。先做最小可用的
tactic 框架，不追求 `simp` 的完整能力。

**範圍。**

- 證明狀態（goal list）、tactic 執行器、錯誤處理。
- 基本 tactic：`intro`、`apply`、`exact`、`assumption`、`constructor`、`rw`、`rfl`。
- `simp` 的簡化版本：以標記的等式 lemma 做定向重寫（先不做條件重寫）。
- 表層：`theorem`/`example` 與 `by ...` 語法、tactic 區塊。
- 可選：簡單的 `induction` tactic（展開 recursor）。

**驗收標準。**

- [ ] 能用 tactic 重寫 `Nat.add_zero_left` 的證明。
- [ ] 失敗的 tactic 會留下可讀的錯誤，且不會產生未檢查的宣告。
- [ ] `rw`/`simp` 只使用已檢查的 lemma。
- [ ] 至少 15 個 tactic 測試（成功與失敗）。

**風險。**

- Tactic 是使用者體驗的核心，但也是不可信程式碼的大來源。所有 tactic 只能產生
  `Term`，最後仍交給核心檢查；不要為了方便而在核心加入「tactic 專用」的信任入口。

---

### M12（`v0.12.0`）：標準庫與大規模差分

**動機。** 目前每個型別都要在測試裡手工重建。要有實際用處，需要一個小而可審計的
標準庫，並用差分測試確保它與 Lean 的行為一致。

**範圍。**

- 擴充 M6 建立的 `crates/klean-std`（不可信，僅提供陳述與已檢查的證明）。
- 基本型別：`Nat`、`Bool`、`List`、`Option`、`Prod`、`Sum`、`Eq`、`Order`、`Decidable`。
- 基本 lemma：加乘性質、`List.map` 的 functor 定律、`Eq` 的基本引理。
- 大規模差分：從 Lean 匯出更多內建型別的 recursor（例如 `Array`、`Fin`、`Subtype`，
  視核心支援程度），以及標準庫 lemma 的陳述形狀。
- 效能：為 `defeq`、`whnf` 建立基準；必要時引入 NbE 或快取，但**不得**改變可觀察語意。

**驗收標準。**

- [ ] 標準庫全部由核心檢查通過。
- [ ] 關鍵型別的 recursor 與 Lean 逐行一致。
- [ ] 至少 30 個標準庫 lemma，且其中 10 個與 Lean 的陳述等價（差分或人工比對）。
- [ ] 效能基準可重現，且沒有明顯的回歸。

**風險。**

- 標準庫容易膨胀。先以「測試需要」與「後續里程碑需要」為準，不急著完整。

---

### v1.0：穩定化與審計

**目標。** 把核心與語言凍結到可長期維護的狀態。

- 核心規格文件：宇宙、歸約、型別規則、歸納類型、公理白名單。
- 完整審計清單：所有 `Env` 入口、所有可能影響健全性的程式碼路徑。
- 屬性測試／模糊測試：隨機項的 WHNF、代換、宇宙比較；解析器的 robustness。
- 效能基線與記憶體基準。
- 錯誤訊息與文件整理。
- 版本相容性承諾：核心 API 穩定；表層語法可有 minor 變動。

---

## 5. 跨版本工程議題

### 5.1 測試策略

- **差分測試**：與 Lean 4.14.0 比對 recursor/公理/標準庫陳述。每個新功能若 Lean 有
  對應行為，都應加入。
- **變異測試**：對核心與 elaborator 的關鍵規則做人工變異，確認測試會失敗。
  目前已測：正性、ι、η、宇宙順序、歸納假設、公理白名單、巢狀發現、
  de Bruijn 方向、預設宇宙層級、構造子命名。
- **負面測試**：每個接受規則都要有對應的拒絕測試。
- **屬性測試 / fuzzing**：M8 之後逐步加入，重點在 parser 與 `whnf`。

### 5.2 信任邊界

- 核心 API 不新增「跳過檢查」的入口。
- Tactic 與 elaborator 只能建構 `Term`；最終仍由核心檢查。
- 標準庫是普通的使用者程式碼，不享有特殊信任。

### 5.3 效能

- 先以「正確、可審計」為主；效能問題在有基準後再處理。
- 若引入 NbE 或快取，必須保持 `defeq` 的可觀察結果不變，並保留現有差分測試。

### 5.4 文件

- README 維持「目前狀態 + 限制 + 測試數量」。
- 本文件維持「版本總覽 + 每個里程碑的驗收」。
- 重大設計選擇（Prop、Quot、遞迴、typeclass）各寫一份 ADR，放在 `doc/adr/`。

---

## 6. 開放決策

以下問題會影響多個里程碑，應優先討論並留下決策紀錄。

1. **是否加入獨立的 `Prop`？**
   - 目前系統是 predicative，`Sort 0` 是最低宇宙，沒有 impredicative Prop。
   - 加入 Prop 會影響：宇宙規則、大消去、proof irrelevance、`Quot`、差分測試。
   - 建議：在 M7 之前做一次 spike，評估成本後再決定；不要為了 `propext` 倉促加入。

2. **`Quot` 的實作方式**：核心原語 vs 公理（見 M7）。

3. **Proof irrelevance**：若加入，是否需要對所有 `Prop` 或只對特定型別？如何與 `defeq` 互動？

4. **遞迴的範圍**：只做結構遞迴，還是要良基遞迴？是否需要 `termination_by`？

5. **Typeclass / coercion**：是否納入語言，還是用一般參數模擬？這會大幅影響 elaborator 複雜度。

6. **Namespace / notation**：是否需要 `namespace`、`infix`、`notation`？可在 M8/M9 逐步加入。

7. **並行與效能**：核心是否要保持單執行緒、`Rc` 為基礎？若要 `Send/Sync`，會影響設計。

---

## 7. 近期行動（Next）

建議的下一個工作週期：

- [x] 完成 M6：`funext`、`propext`、`choice` 的陳述與測試。
- [x] 為 `Quot` 寫 ADR（M7 的前置）。
- [x] 在 `doc/adr/` 建立 `0001-prop.md`、`0002-quot.md` 草稿。
- [ ] 整理 M5 的 diagnostic：為 lexer/parser 加上位置（span），讓語法錯誤能指出行列。
  （延後至 M8，與 elaborator 的錯誤訊息一起處理。）
- [x] 把 M5 的限制寫進 README 的「尚未支援」。

---

## 8. 版本命名與發佈

- 每個里程碑完成後打一個 tag：`v0.5.0`、`v0.6.0`……
- 若里程碑只增加測試或文件，發佈為 patch（例如 `v0.6.1`）。
- 若改動核心計算規則（例如 Prop、Quot），必須是 minor 以上，並在 CHANGELOG 說明。
- 壓縮包命名沿用 `klean-mN.tar.gz`；內容為原始碼與測試，不含 `target/`。
