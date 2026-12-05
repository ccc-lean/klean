//! Elaborator：把表层 AST 轉成核心的 de Bruijn 項，並經檢查後加入環境。
//!
//! 設計重點：
//! - 直接以 de Bruijn 索引處理區域變數，不經由自由變數。
//! - 宇宙參數按「這一個宣告用到的名字」重新編號，因此不會因為別處宣告了
//!   多餘的 `universe` 而讓 recursor 多出宇宙參數。
//! - 歸納類型族（`mutual` 或單一 `inductive`）先算出共同的宇宙參數，
//!   再逐一把標頭與建構子編成核心項，最後交給 `Env::add_inductives`，
//!   因此所有巢狀與互遞迴檢查仍由可信核心負責。
//! - 公理仍走白名單：這裡只呼叫 `Env::add_axiom`，不會自行批准。

use std::collections::HashMap;
use std::rc::Rc;

use klean_kernel::env::Env;
use klean_kernel::inductive::IndSpec;
use klean_kernel::level::Level;
use klean_kernel::term::{mk_app, Name, Term};

use crate::ast::*;
use crate::parser::{parse, parse_expr};
use crate::ElabError;

pub struct Elaborator {
    /// 已宣告的宇宙參數，決定編號順序。
    universes: Vec<String>,
}

impl Default for Elaborator {
    fn default() -> Self {
        Self::new()
    }
}

impl Elaborator {
    pub fn new() -> Self {
        Self {
            universes: Vec::new(),
        }
    }

    /// 解析並逐一加入宣告。失敗時，已成功加入的宣告會留在環境中，
    /// 但失敗的那個宣告本身不會留下任何痕跡（核心的保證）。
    pub fn run(&mut self, env: &mut Env, src: &str) -> Result<(), ElabError> {
        let program = parse(src)?;
        for item in program.items {
            self.item(env, item)?;
        }
        Ok(())
    }

    /// 把單一型別運算式編譯成核心項，回傳 `(term, 用到的宇宙參數個數)`。
    ///
    /// 這是給「可信配置」用的：例如標準公理在 `approve_axiom` 之前需要先取得
    /// 陳述本身。elaborator 仍不可信，因此呼叫端應把這裡的輸入當成人類審閱過的
    /// 陳述，而不是任意使用者輸入。
    pub fn elaborate_type(&mut self, env: &Env, src: &str) -> Result<(Term, u32), ElabError> {
        let e = parse_expr(src)?;
        let mut used = Vec::new();
        collect_expr_levels(&e, &mut used);
        let (k, lmap) = self.levels_from_used(used);
        let ctx = ElabCtx {
            env,
            k,
            lmap: &lmap,
            group: &[],
        };
        let t = ctx.expr(&e, &[])?;
        Ok((t, k))
    }

    fn item(&mut self, env: &mut Env, item: Item) -> Result<(), ElabError> {
        match item {
            Item::Universe(names) => {
                for n in names {
                    self.declare_universe(&n);
                }
                Ok(())
            }
            Item::Inductive(d) => self.group(env, vec![d]),
            Item::Mutual(ds) => self.group(env, ds),
            Item::Def(d) => self.definition(env, &d),
            Item::Axiom(a) => self.axiom(env, &a),
        }
    }

    fn declare_universe(&mut self, name: &str) {
        if !self.universes.iter().any(|u| u == name) {
            self.universes.push(name.to_string());
        }
    }

    /// 由用到的宇宙名決定 (k, 名字→索引)。
    fn levels_from_used(&mut self, used: Vec<String>) -> (u32, HashMap<String, u32>) {
        for u in &used {
            self.declare_universe(u);
        }
        let mut ordered: Vec<String> = Vec::new();
        for u in &self.universes {
            if used.iter().any(|x| x == u) && !ordered.iter().any(|x| x == u) {
                ordered.push(u.clone());
            }
        }
        let map = ordered
            .iter()
            .enumerate()
            .map(|(i, u)| (u.clone(), i as u32))
            .collect();
        (ordered.len() as u32, map)
    }

    // ---------- 歸納類型 ----------

    fn group(&mut self, env: &mut Env, decls: Vec<IndDecl>) -> Result<(), ElabError> {
        if decls.is_empty() {
            return Err(ElabError::Elab("空的歸納類型族".into()));
        }
        let np = decls[0].params.len();
        for d in &decls {
            if d.params.len() != np {
                return Err(ElabError::Elab(format!(
                    "族中各類型的參數個數必須相同（{} 有 {} 個）",
                    d.name,
                    d.params.len()
                )));
            }
        }
        let mut used = Vec::new();
        for d in &decls {
            collect_ind_levels(d, &mut used);
        }
        let (k, lmap) = self.levels_from_used(used);
        let names: Vec<String> = decls.iter().map(|d| d.name.clone()).collect();

        let mut specs = Vec::new();
        for d in &decls {
            specs.push(elab_ind(env, d, k, &lmap, &names)?);
        }
        env.add_inductives(k, np as u32, specs)?;
        Ok(())
    }

    // ---------- 定義 ----------

    fn definition(&mut self, env: &mut Env, d: &DefDecl) -> Result<(), ElabError> {
        let mut used = Vec::new();
        for b in &d.params {
            collect_expr_levels(&b.ty, &mut used);
        }
        collect_expr_levels(&d.ty, &mut used);
        collect_expr_levels(&d.value, &mut used);
        let (k, lmap) = self.levels_from_used(used);

        let ctx = ElabCtx {
            env,
            k,
            lmap: &lmap,
            group: &[],
        };
        let mut scope = Vec::new();
        let doms = ctx.binders(&d.params, &mut scope)?;
        let ty_body = ctx.expr(&d.ty, &scope)?;
        let val_body = ctx.expr(&d.value, &scope)?;
        let ty = build_pi(doms.clone(), ty_body);
        let val = build_lam(doms, val_body);
        env.add_definition(&d.name, ty, val, k)?;
        Ok(())
    }

    // ---------- 公理 ----------

    fn axiom(&mut self, env: &mut Env, a: &AxiomDecl) -> Result<(), ElabError> {
        let mut used = Vec::new();
        collect_expr_levels(&a.ty, &mut used);
        let (k, lmap) = self.levels_from_used(used);

        let ty = ElabCtx {
            env,
            k,
            lmap: &lmap,
            group: &[],
        }
        .expr(&a.ty, &[])?;
        env.add_axiom(&a.name, ty, k)?;
        Ok(())
    }
}

// ---------- 單一歸納類型的編譯 ----------

fn elab_ind(
    env: &Env,
    d: &IndDecl,
    k: u32,
    lmap: &HashMap<String, u32>,
    group: &[String],
) -> Result<IndSpec, ElabError> {
    let ctx = ElabCtx {
        env,
        k,
        lmap,
        group,
    };

    // 參數：型別依序在先前參數的環境下編譯。
    let mut scope = Vec::new();
    let param_doms = ctx.binders(&d.params, &mut scope)?;
    let param_scope = scope.clone();

    // 冒號後：索引 telescope，末端是 Sort。
    let mut res_scope = scope;
    let (index_doms, sort_level) = ctx.result_telescope(&d.result, &mut res_scope)?;
    let ty = build_pi(
        param_doms.clone(),
        build_pi(index_doms, Term::sort(sort_level)),
    );

    // 建構子型別在「參數」的環境下編譯，之後把參數重新包成 Π。
    let mut ctors = Vec::new();
    for c in &d.ctors {
        let body = ctx.expr(&c.ty, &param_scope)?;
        let full = build_pi(param_doms.clone(), body);
        ctors.push((format!("{}.{}", d.name, c.name), full));
    }

    Ok(IndSpec {
        name: d.name.clone(),
        ty,
        ctors,
    })
}

// ---------- 編譯時的環境 ----------

struct ElabCtx<'a> {
    env: &'a Env,
    k: u32,
    lmap: &'a HashMap<String, u32>,
    group: &'a [String],
}

impl<'a> ElabCtx<'a> {
    fn expr(&self, e: &SExpr, scope: &[String]) -> Result<Term, ElabError> {
        match e {
            SExpr::Ident(name, levels) => match scope.iter().rposition(|n| n == name) {
                Some(pos) => {
                    if levels.is_some() {
                        return Err(elab(format!("區域變數 `{name}` 不能帶宇宙層級")));
                    }
                    Ok(Term::Var((scope.len() - 1 - pos) as u32))
                }
                None => self.constant(name, levels.as_deref()),
            },
            SExpr::Sort(l) => Ok(Term::sort(self.level(l)?)),
            SExpr::App(f, args) => {
                let head = self.expr(f, scope)?;
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(self.expr(a, scope)?);
                }
                Ok(mk_app(head, &out))
            }
            SExpr::Pi(bs, body) => {
                let mut inner = scope.to_vec();
                let doms = self.binders(bs, &mut inner)?;
                let body = self.expr(body, &inner)?;
                Ok(build_pi(doms, body))
            }
            SExpr::Lam(bs, body) => {
                let mut inner = scope.to_vec();
                let doms = self.binders(bs, &mut inner)?;
                let body = self.expr(body, &inner)?;
                Ok(build_lam(doms, body))
            }
        }
    }

    /// 編譯一串綁定子，並把它們推進 `scope`。
    fn binders(
        &self,
        bs: &[Binder],
        scope: &mut Vec<String>,
    ) -> Result<Vec<(Name, Term)>, ElabError> {
        let mut out = Vec::with_capacity(bs.len());
        for b in bs {
            let dom = self.expr(&b.ty, scope)?;
            let name = b.name.clone().unwrap_or_else(|| "_".to_string());
            out.push((Rc::from(name.as_str()), dom));
            scope.push(name);
        }
        Ok(out)
    }

    /// 把「索引 telescope + 末端 Sort」拆成綁定子與層級。
    fn result_telescope(
        &self,
        e: &SExpr,
        scope: &mut Vec<String>,
    ) -> Result<(Vec<(Name, Term)>, Level), ElabError> {
        match e {
            SExpr::Pi(bs, body) => {
                let doms = self.binders(bs, scope)?;
                let (rest, sort) = self.result_telescope(body, scope)?;
                let mut all = doms;
                all.extend(rest);
                Ok((all, sort))
            }
            SExpr::Sort(l) => Ok((Vec::new(), self.level(l)?)),
            _ => Err(elab(
                "歸納類型的結果必須是 `... -> Sort/Type/Prop`".to_string(),
            )),
        }
    }

    fn level(&self, l: &SLevel) -> Result<Level, ElabError> {
        Ok(match l {
            SLevel::Zero => Level::Zero,
            SLevel::Succ(x) => Level::succ(self.level(x)?),
            SLevel::Max(a, b) => Level::max(self.level(a)?, self.level(b)?),
            SLevel::Param(n) => match self.lmap.get(n) {
                Some(i) => Level::Param(*i),
                None => return Err(elab(format!("未知的宇宙參數 `{n}`"))),
            },
        })
    }

    fn constant(&self, name: &str, levels: Option<&[SLevel]>) -> Result<Term, ElabError> {
        let expected = if self.group.iter().any(|g| g == name) {
            self.k
        } else {
            match self.env.get(name) {
                Some(d) => d.num_levels(),
                None => return Err(elab(format!("未知的常數 `{name}`"))),
            }
        };
        let ls = match levels {
            Some(ls) => {
                if ls.len() as u32 != expected {
                    return Err(elab(format!(
                        "`{name}` 需要 {expected} 個宇宙層級，得到 {} 個",
                        ls.len()
                    )));
                }
                let mut out = Vec::with_capacity(ls.len());
                for l in ls {
                    out.push(self.level(l)?);
                }
                out
            }
            None => default_levels(expected, self.k),
        };
        Ok(Term::Const(Rc::from(name), ls))
    }
}

/// 未指定層級時的預設：若常數的層級數不超過本宣告用到的宇宙數，
/// 就依序用本宣告的宇宙參數；否則（例如沒有宇宙參數的宣告引用
/// 多型常數）退而使用 `0`。這足以涵蓋巢狀例子（`List Tree` 用 `0`，
/// `Rose α` 中的 `List` 用 `u`）。
fn default_levels(n: u32, k: u32) -> Vec<Level> {
    if n == 0 {
        Vec::new()
    } else if n <= k {
        (0..n).map(Level::Param).collect()
    } else {
        vec![Level::Zero; n as usize]
    }
}

// ---------- telescope 構造 ----------

fn build_pi(doms: Vec<(Name, Term)>, body: Term) -> Term {
    let mut t = body;
    for (name, dom) in doms.into_iter().rev() {
        t = Term::Pi(name, Rc::new(dom), Rc::new(t));
    }
    t
}

fn build_lam(doms: Vec<(Name, Term)>, body: Term) -> Term {
    let mut t = body;
    for (name, dom) in doms.into_iter().rev() {
        t = Term::Lam(name, Rc::new(dom), Rc::new(t));
    }
    t
}

// ---------- 收集用到的宇宙參數 ----------

fn collect_ind_levels(d: &IndDecl, out: &mut Vec<String>) {
    for b in &d.params {
        collect_expr_levels(&b.ty, out);
    }
    collect_expr_levels(&d.result, out);
    for c in &d.ctors {
        collect_expr_levels(&c.ty, out);
    }
}

fn collect_expr_levels(e: &SExpr, out: &mut Vec<String>) {
    match e {
        SExpr::Ident(_, levels) => {
            if let Some(ls) = levels {
                for l in ls {
                    collect_level(l, out);
                }
            }
        }
        SExpr::Sort(l) => collect_level(l, out),
        SExpr::App(f, args) => {
            collect_expr_levels(f, out);
            for a in args {
                collect_expr_levels(a, out);
            }
        }
        SExpr::Pi(bs, body) | SExpr::Lam(bs, body) => {
            for b in bs {
                collect_expr_levels(&b.ty, out);
            }
            collect_expr_levels(body, out);
        }
    }
}

fn collect_level(l: &SLevel, out: &mut Vec<String>) {
    match l {
        SLevel::Zero => {}
        SLevel::Succ(x) => collect_level(x, out),
        SLevel::Max(a, b) => {
            collect_level(a, out);
            collect_level(b, out);
        }
        SLevel::Param(n) => out.push(n.clone()),
    }
}

fn elab(msg: String) -> ElabError {
    ElabError::Elab(msg)
}
