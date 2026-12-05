//! 表层语法的抽象语法树。尚未解析名称，也尚未转成 de Bruijn。

/// 表层宇宙层级。参数以名字表示，elaborator 再把它们编成索引。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SLevel {
    Zero,
    Succ(Box<SLevel>),
    Max(Box<SLevel>, Box<SLevel>),
    Param(String),
}

/// 绑定子 `(x : A)`。`None` 表示匿名（`_`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: Option<String>,
    pub ty: SExpr,
    /// `{x : A}` 形式的隱式綁定子。
    pub implicit: bool,
}

/// 表层项。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExpr {
    /// 常数或局部变量。`Some(ls)` 对应 `Name.{...}` 的显式宇宙层级。
    Ident(String, Option<Vec<SLevel>>),
    /// `Sort l`、`Type l`、`Prop`（解析时已翻译成 Sort）。
    Sort(SLevel),
    /// 应用 `f a b`
    App(Box<SExpr>, Vec<SExpr>),
    /// `Π (x : A) (y : B), C` 或箭头 `A → B`（解析成匿名 Π）
    Pi(Vec<Binder>, Box<SExpr>),
    /// `λ (x : A) (y : B), b`
    Lam(Vec<Binder>, Box<SExpr>),
    /// `@f a`：關閉這一層應用的隱式參數插入。
    At(Box<SExpr>),
    /// `let x : A := v; body`
    Let(String, Box<SExpr>, Box<SExpr>, Box<SExpr>),
}

/// 一个表层程式：一串项目。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// `universe u v`。只影响宇宙参数的编号顺序，可省略（用到的参数会自动登记）。
    Universe(Vec<String>),
    Inductive(IndDecl),
    /// `mutual ... end` 中的一组归纳类型。
    Mutual(Vec<IndDecl>),
    /// `structure Name params : Sort where field : Type; ...`
    Structure(StructDecl),
    Def(DefDecl),
    Axiom(AxiomDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndDecl {
    pub name: String,
    /// `inductive Vec (α : Type u) ...` 的参数
    pub params: Vec<Binder>,
    /// 冒号之后的部分：索引的 telescope，末端必须是 `Sort`/`Type`/`Prop`
    pub result: SExpr,
    pub ctors: Vec<CtorDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDecl {
    /// 不带前缀的构造子名，例如 `zero`（实际常数名为 `Nat.zero`）
    pub name: String,
    pub ty: SExpr,
}

/// 结构宣告：欄位會合成單一建構子 `Name.mk`，並自動產生投影。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructDecl {
    pub name: String,
    pub params: Vec<Binder>,
    /// 冒号之后的部分：末端必须是 `Sort`/`Type`/`Prop`
    pub result: SExpr,
    pub fields: Vec<Binder>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefDecl {
    pub name: String,
    pub params: Vec<Binder>,
    pub ty: SExpr,
    pub value: SExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomDecl {
    pub name: String,
    pub ty: SExpr,
}
