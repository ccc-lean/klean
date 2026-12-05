//! 递回下降解析器。语法刻意保持精简：
//!
//! ```text
//! universe u v
//! inductive Nat : Sort 1 where
//!   | zero : Nat
//!   | succ : Nat -> Nat
//! def f (x : A) : B := body
//! axiom ax : T
//! mutual
//!   inductive Even : Sort 1 where ...
//!   inductive Odd  : Sort 1 where ...
//! end
//! ```
//!
//! 表达式支援 `Sort u`、`Type u`、`Prop`、`Π/∀ (x : A), B`、`λ (x : A), b`、
//! 应用与右结合的箭头 `A -> B`。常数可用 `Name.{u v}` 指定宇宙层级。

use crate::ast::*;
use crate::lexer::{lex, Tok};
use crate::ElabError;

const KEYWORDS: &[&str] = &[
    "universe",
    "inductive",
    "structure",
    "mutual",
    "end",
    "def",
    "axiom",
    "where",
    "let",
];

fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

pub fn parse(src: &str) -> Result<Program, ElabError> {
    let toks = lex(src)?;
    let mut p = Parser { toks, pos: 0 };
    p.program()
}

/// 解析單一運算式（型別或值），必須正好消耗完整份輸入。
pub fn parse_expr(src: &str) -> Result<SExpr, ElabError> {
    let toks = lex(src)?;
    let mut p = Parser { toks, pos: 0 };
    let e = p.expr()?;
    if *p.peek() != Tok::Eof {
        return p.err("運算式之後有多餘的 token");
    }
    Ok(e)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }

    fn peek2(&self) -> &Tok {
        self.toks.get(self.pos + 1).unwrap_or(&Tok::Eof)
    }

    fn peek_is_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == kw)
    }

    fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T, ElabError> {
        Err(ElabError::Parse(format!(
            "{}（遇到 {}）",
            msg.into(),
            self.peek().describe()
        )))
    }

    fn expect(&mut self, want: Tok) -> Result<(), ElabError> {
        if *self.peek() == want {
            self.bump();
            Ok(())
        } else {
            self.err(format!("預期 {}", want.describe()))
        }
    }

    fn expect_ident(&mut self) -> Result<String, ElabError> {
        match self.peek().clone() {
            Tok::Ident(s) if !is_keyword(&s) => {
                self.bump();
                Ok(s)
            }
            _ => self.err("預期識別符"),
        }
    }

    fn program(&mut self) -> Result<Program, ElabError> {
        let mut items = Vec::new();
        loop {
            let Tok::Ident(kw) = self.peek().clone() else {
                if *self.peek() == Tok::Eof {
                    break;
                }
                return self.err("預期宣告");
            };
            match kw.as_str() {
                "universe" => {
                    self.bump();
                    let mut names = Vec::new();
                    while let Tok::Ident(s) = self.peek().clone() {
                        if is_keyword(&s) {
                            break;
                        }
                        self.bump();
                        names.push(s);
                    }
                    items.push(Item::Universe(names));
                }
                "inductive" => items.push(Item::Inductive(self.inductive()?)),
                "structure" => items.push(Item::Structure(self.structure()?)),
                "mutual" => {
                    self.bump();
                    let mut group = Vec::new();
                    while *self.peek() != Tok::Eof && !self.peek_is_kw("end") {
                        if self.peek_is_kw("inductive") {
                            group.push(self.inductive()?);
                        } else {
                            return self.err("`mutual` 中只能有 `inductive`");
                        }
                    }
                    self.expect(Tok::Ident("end".into()))?;
                    if group.is_empty() {
                        return self.err("`mutual` 不能是空的");
                    }
                    items.push(Item::Mutual(group));
                }
                "def" => items.push(Item::Def(self.definition()?)),
                "axiom" => items.push(Item::Axiom(self.axiom()?)),
                other => return self.err(format!("未知的宣告關鍵字 `{other}`")),
            }
        }
        Ok(Program { items })
    }

    fn inductive(&mut self) -> Result<IndDecl, ElabError> {
        self.expect(Tok::Ident("inductive".into()))?;
        let name = self.expect_ident()?;
        let mut params = Vec::new();
        while matches!(self.peek(), Tok::LParen | Tok::LBrace) {
            params.extend(self.binder_group()?);
        }
        self.expect(Tok::Colon)?;
        let result = self.expr()?;
        let mut ctors = Vec::new();
        if self.peek_is_kw("where") {
            self.bump();
        }
        while *self.peek() == Tok::Pipe {
            self.bump();
            let cname = self.expect_ident()?;
            self.expect(Tok::Colon)?;
            let ty = self.expr()?;
            ctors.push(CtorDecl { name: cname, ty });
        }
        Ok(IndDecl {
            name,
            params,
            result,
            ctors,
        })
    }

    /// `structure Name params : Sort where x : A; y : B`
    /// 欄位以 `;` 分隔（語法不感知換行）。
    fn structure(&mut self) -> Result<StructDecl, ElabError> {
        self.expect(Tok::Ident("structure".into()))?;
        let name = self.expect_ident()?;
        let mut params = Vec::new();
        while matches!(self.peek(), Tok::LParen | Tok::LBrace) {
            params.extend(self.binder_group()?);
        }
        self.expect(Tok::Colon)?;
        let result = self.expr()?;
        if self.peek_is_kw("where") {
            self.bump();
        }
        let mut fields = Vec::new();
        loop {
            // 欄位：識別符 + `:`（下一個宣告會以關鍵字開頭，不會誤判）
            if let (Tok::Ident(fname), Tok::Colon) = (self.peek().clone(), self.peek2().clone()) {
                if is_keyword(&fname) {
                    break;
                }
                self.bump();
                self.bump();
                let ty = self.expr()?;
                fields.push(Binder {
                    name: Some(fname),
                    ty,
                    implicit: false,
                });
                if *self.peek() == Tok::Semi {
                    self.bump();
                    continue;
                }
                break;
            }
            break;
        }
        if fields.is_empty() {
            return self.err("結構至少需要一個欄位");
        }
        Ok(StructDecl {
            name,
            params,
            result,
            fields,
        })
    }

    fn definition(&mut self) -> Result<DefDecl, ElabError> {
        self.expect(Tok::Ident("def".into()))?;
        let name = self.expect_ident()?;
        let mut params = Vec::new();
        while matches!(self.peek(), Tok::LParen | Tok::LBrace) {
            params.extend(self.binder_group()?);
        }
        self.expect(Tok::Colon)?;
        let ty = self.expr()?;
        self.expect(Tok::ColonEq)?;
        let value = self.expr()?;
        Ok(DefDecl {
            name,
            params,
            ty,
            value,
        })
    }

    fn axiom(&mut self) -> Result<AxiomDecl, ElabError> {
        self.expect(Tok::Ident("axiom".into()))?;
        let name = self.expect_ident()?;
        self.expect(Tok::Colon)?;
        let ty = self.expr()?;
        Ok(AxiomDecl { name, ty })
    }

    /// 一或多個 `(x : A)` / `{x : A}`，可寫 `(x y : A)`。
    fn binder_group(&mut self) -> Result<Vec<Binder>, ElabError> {
        let close = match self.peek() {
            Tok::LParen => Tok::RParen,
            Tok::LBrace => Tok::RBrace,
            _ => return self.err("預期綁定子"),
        };
        self.bump();
        let mut names = Vec::new();
        while let Tok::Ident(s) = self.peek().clone() {
            if is_keyword(&s) {
                break;
            }
            self.bump();
            names.push(s);
        }
        if names.is_empty() {
            return self.err("綁定子缺少名稱");
        }
        self.expect(Tok::Colon)?;
        let ty = self.expr()?;
        let implicit = close == Tok::RBrace;
        self.expect(close)?;
        Ok(names
            .into_iter()
            .map(|n| Binder {
                name: if n == "_" { None } else { Some(n) },
                ty: ty.clone(),
                implicit,
            })
            .collect())
    }

    // ---------- 表達式 ----------

    fn expr(&mut self) -> Result<SExpr, ElabError> {
        match self.peek() {
            Tok::Lambda => {
                self.bump();
                let bs = self.binders()?;
                self.expect(Tok::Comma)?;
                let body = self.expr()?;
                Ok(SExpr::Lam(bs, Box::new(body)))
            }
            Tok::Forall => {
                self.bump();
                let bs = self.binders()?;
                self.expect(Tok::Comma)?;
                let body = self.expr()?;
                Ok(SExpr::Pi(bs, Box::new(body)))
            }
            Tok::Ident(s) if s == "let" => {
                self.bump();
                let name = self.expect_ident()?;
                self.expect(Tok::Colon)?;
                let ty = self.expr()?;
                self.expect(Tok::ColonEq)?;
                let value = self.expr()?;
                self.expect(Tok::Semi)?;
                let body = self.expr()?;
                Ok(SExpr::Let(
                    name,
                    Box::new(ty),
                    Box::new(value),
                    Box::new(body),
                ))
            }
            // Lean 風格的 `(x : A) -> B`：把帶型別的括號視為匿名 Π。
            _ if self.binder_ahead() => {
                let bs = self.binders()?;
                self.expect(Tok::Arrow)?;
                let body = self.expr()?;
                Ok(SExpr::Pi(bs, Box::new(body)))
            }
            _ => self.arrow(),
        }
    }

    /// 從目前位置往前看，判斷接下來的一或多個括號是否是 `(x : A)` 形式的綁定子。
    /// 只做淺層掃描：最外層括號內若在名稱之後出現 `:`，就視為綁定子。
    fn binder_ahead(&self) -> bool {
        let Some(first) = self.toks.get(self.pos) else {
            return false;
        };
        if !matches!(first, Tok::LParen | Tok::LBrace) {
            return false;
        }
        let mut depth: i32 = 0;
        let mut saw_name = false;
        let mut saw_colon = false;
        let mut j = self.pos;
        loop {
            let Some(tok) = self.toks.get(j) else {
                return false;
            };
            match tok {
                Tok::LParen | Tok::LBrace => depth += 1,
                Tok::RParen | Tok::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return saw_colon;
                    }
                }
                Tok::Ident(s) if depth == 1 => {
                    if is_keyword(s) {
                        return false;
                    }
                    if !saw_colon {
                        saw_name = true;
                    }
                }
                Tok::Colon if depth == 1 => {
                    if !saw_name {
                        return false;
                    }
                    saw_colon = true;
                }
                Tok::Eof => return false,
                _ => {}
            }
            j += 1;
        }
    }

    fn binders(&mut self) -> Result<Vec<Binder>, ElabError> {
        let mut out = Vec::new();
        while matches!(self.peek(), Tok::LParen | Tok::LBrace) {
            out.extend(self.binder_group()?);
        }
        if out.is_empty() {
            return self.err("預期綁定子");
        }
        Ok(out)
    }

    /// 箭頭右結合；匿名箭頭化成匿名 Π。
    fn arrow(&mut self) -> Result<SExpr, ElabError> {
        let lhs = self.application()?;
        if *self.peek() == Tok::Arrow {
            self.bump();
            let rhs = self.expr()?;
            Ok(SExpr::Pi(
                vec![Binder {
                    name: None,
                    ty: lhs,
                    implicit: false,
                }],
                Box::new(rhs),
            ))
        } else {
            Ok(lhs)
        }
    }

    fn application(&mut self) -> Result<SExpr, ElabError> {
        let head = self.atom()?;
        let mut args = Vec::new();
        while self.atom_starts() {
            args.push(self.atom()?);
        }
        if args.is_empty() {
            Ok(head)
        } else {
            Ok(SExpr::App(Box::new(head), args))
        }
    }

    fn atom_starts(&self) -> bool {
        match self.peek() {
            Tok::Ident(s) => !is_keyword(s),
            Tok::LParen => !self.binder_ahead(),
            Tok::At => true,
            _ => false,
        }
    }

    fn atom(&mut self) -> Result<SExpr, ElabError> {
        match self.peek().clone() {
            Tok::Ident(name) if !is_keyword(&name) => {
                self.bump();
                match name.as_str() {
                    "Sort" => {
                        let l = if self.level_starts() {
                            self.level()?
                        } else {
                            SLevel::Zero
                        };
                        Ok(SExpr::Sort(l))
                    }
                    "Type" => {
                        let l = if self.level_starts() {
                            self.level()?
                        } else {
                            SLevel::Zero
                        };
                        Ok(SExpr::Sort(SLevel::Succ(Box::new(l))))
                    }
                    "Prop" => Ok(SExpr::Sort(SLevel::Zero)),
                    _ => {
                        let levels = if *self.peek() == Tok::Dot && *self.peek2() == Tok::LBrace {
                            self.bump();
                            self.bump();
                            let mut ls = Vec::new();
                            while *self.peek() != Tok::RBrace {
                                ls.push(self.level()?);
                            }
                            self.expect(Tok::RBrace)?;
                            Some(ls)
                        } else {
                            None
                        };
                        Ok(SExpr::Ident(name, levels))
                    }
                }
            }
            Tok::At => {
                self.bump();
                let e = self.application()?;
                Ok(SExpr::At(Box::new(e)))
            }
            Tok::LParen => {
                self.bump();
                let e = self.expr()?;
                self.expect(Tok::RParen)?;
                Ok(e)
            }
            _ => self.err("預期表達式"),
        }
    }

    // ---------- 宇宙層級 ----------

    fn level_starts(&self) -> bool {
        matches!(self.peek(), Tok::Num(_) | Tok::LParen)
            || matches!(self.peek(), Tok::Ident(s) if !is_keyword(s))
    }

    fn level(&mut self) -> Result<SLevel, ElabError> {
        let mut l = self.level_atom()?;
        while *self.peek() == Tok::Plus {
            self.bump();
            let n = match self.bump() {
                Tok::Num(n) => n,
                other => {
                    return Err(ElabError::Parse(format!(
                        "`+` 之後預期數字（遇到 {}）",
                        other.describe()
                    )))
                }
            };
            for _ in 0..n {
                l = SLevel::Succ(Box::new(l));
            }
        }
        Ok(l)
    }

    fn level_atom(&mut self) -> Result<SLevel, ElabError> {
        match self.peek().clone() {
            Tok::Num(n) => {
                self.bump();
                let mut l = SLevel::Zero;
                for _ in 0..n {
                    l = SLevel::Succ(Box::new(l));
                }
                Ok(l)
            }
            Tok::Ident(name) if !is_keyword(&name) => {
                self.bump();
                if name == "max" {
                    let mut m =
                        SLevel::Max(Box::new(self.level_atom()?), Box::new(self.level_atom()?));
                    while self.level_starts() {
                        m = SLevel::Max(Box::new(m), Box::new(self.level_atom()?));
                    }
                    Ok(m)
                } else {
                    Ok(SLevel::Param(name))
                }
            }
            Tok::LParen => {
                self.bump();
                let l = self.level()?;
                self.expect(Tok::RParen)?;
                Ok(l)
            }
            _ => self.err("預期宇宙層級"),
        }
    }
}
