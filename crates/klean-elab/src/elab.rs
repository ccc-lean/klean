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

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use klean_kernel::env::Declaration;
use klean_kernel::env::Env;
use klean_kernel::inductive::IndSpec;
use klean_kernel::infer::infer as kernel_infer;
use klean_kernel::level::Level;
use klean_kernel::term::{
    instantiate, lam_telescope, lift, mk_app, open_pis, pi_telescope, subst_fvar, Name, Term,
};
use klean_kernel::whnf::whnf;

use crate::ast::*;
use crate::parser::{parse, parse_expr};
use crate::ElabError;

pub struct Elaborator {
    /// 已宣告的宇宙參數，決定編號順序。
    universes: Vec<String>,
    /// 每個常數的頂層 Pi 綁定子是否為隱式（`{x : A}`）。
    /// 核心不記錄隱式性，這是 elaborator 自己的提示表。
    implicits: HashMap<String, Vec<bool>>,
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
            implicits: HashMap::new(),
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
        let mut ctx = Elab2::new(env, k, &lmap, self.implicits.clone());
        let mut scope = Scope::new();
        let (t, _) = ctx.infer_ex(&e, &mut scope, false)?;
        let t = ctx.finish(&t, 0)?;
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
            Item::Structure(sd) => self.structure(env, &sd),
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

        for d in &decls {
            self.record_implicits(&d.name, binder_flags(&d.params));
            for c in &d.ctors {
                let mut flags = binder_flags(&d.params);
                flags.extend(pi_flags(&c.ty));
                self.record_implicits(&format!("{}.{}", d.name, c.name), flags);
            }
        }
        Ok(())
    }

    fn record_implicits(&mut self, name: &str, flags: Vec<bool>) {
        self.implicits.insert(name.to_string(), flags);
    }

    // ---------- 結構 ----------

    /// `structure`：合成單一建構子 `Name.mk` 的歸納類型，再用核心的
    /// 投影項（`Proj`）為每個欄位加入投影定義。
    fn structure(&mut self, env: &mut Env, sd: &StructDecl) -> Result<(), ElabError> {
        // 欄位名稱不得重複
        let mut seen = HashSet::new();
        for f in &sd.fields {
            let Some(n) = &f.name else {
                return Err(elab("結構欄位必須有名稱".to_string()));
            };
            if !seen.insert(n.clone()) {
                return Err(elab(format!("重複的欄位 `{n}`")));
            }
        }
        // 建構子型別：Π fields, Name params（參數必須有名稱才能被引用）
        let mut param_idents = Vec::new();
        for p in &sd.params {
            match &p.name {
                Some(n) => param_idents.push(SExpr::Ident(n.clone(), None)),
                None => return Err(elab("結構的參數必須有名稱".to_string())),
            }
        }
        let head = SExpr::App(Box::new(SExpr::Ident(sd.name.clone(), None)), param_idents);
        // 參數由 elab_ind 統一包成 Π；mk 只帶欄位
        let mk_ty = SExpr::Pi(sd.fields.clone(), Box::new(head));
        let ind = IndDecl {
            name: sd.name.clone(),
            params: sd.params.clone(),
            result: sd.result.clone(),
            ctors: vec![CtorDecl {
                name: "mk".to_string(),
                ty: mk_ty,
            }],
        };
        self.group(env, vec![ind])?;
        // 建構子的參數是隱式的（Lean 同款）：Pair.mk {α β} (fst : α) (snd : β)
        let mut mk_flags = vec![true; sd.params.len()];
        mk_flags.extend(sd.fields.iter().map(|f| f.implicit));
        self.record_implicits(&format!("{}.mk", sd.name), mk_flags);
        self.add_projections(env, &sd.name)?;
        Ok(())
    }

    /// 由構造子型別推導欄位望遠鏡，為每個欄位加入投影定義：
    /// `Name.field_j {params} (self : Name params) : T_j := Proj(Name, j, self)`
    /// 其中 T_j 中較早的欄位以對 `self` 的投影代入。
    fn add_projections(&mut self, env: &mut Env, sname: &str) -> Result<(), ElabError> {
        let (cty, num_levels, num_params) = match env.get(sname) {
            Some(Declaration::Inductive {
                ctors,
                num_levels,
                num_params,
                ..
            }) => {
                let cname = ctors[0].to_string();
                let cty = match env.get(&cname) {
                    Some(Declaration::Constructor { ty, .. }) => ty.clone(),
                    _ => return Err(elab(format!("內部錯誤：`{cname}` 缺失"))),
                };
                (cty, *num_levels, *num_params as usize)
            }
            _ => return Err(elab(format!("內部錯誤：`{sname}` 不是歸納類型"))),
        };
        let mut fresh: u32 = 0;
        let (all, result) = open_pis(&cty, &mut fresh);
        if all.len() < num_params {
            return Err(elab("內部錯誤：結構構造子綁定不足".to_string()));
        }
        let pbind = &all[..num_params];
        let fbind = &all[num_params..];
        for (j, fb) in fbind.iter().enumerate() {
            let pid = fresh;
            fresh += 1;
            // self 的型別：結構應用到參數
            let self_ty = result.clone();
            // 欄位型別：較早的欄位代成對 self 的投影
            let mut body = fb.2.clone();
            for (k, prev) in fbind.iter().enumerate().take(j) {
                body = subst_fvar(&body, prev.0, &Term::proj(sname, k as u32, Term::FVar(pid)));
            }
            let mut binders: Vec<(u32, Name, Term)> = pbind
                .iter()
                .map(|(id, n, t)| (*id, n.clone(), t.clone()))
                .collect();
            binders.push((pid, Rc::from("self"), self_ty));
            let ty = pi_telescope(&binders, &body);
            let val = lam_telescope(&binders, &Term::proj(sname, j as u32, Term::FVar(pid)));
            let pname = format!("{sname}.{}", fb.1);
            env.add_definition(&pname, ty, val, num_levels)?;
            // 隱式旗標：結構參數隱式，self 顯式
            let mut flags = vec![true; num_params];
            flags.push(false);
            self.record_implicits(&pname, flags);
        }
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

        let mut ctx = Elab2::new(env, k, &lmap, self.implicits.clone());
        let mut scope = Scope::new();
        let doms = ctx.binders2(&d.params, &mut scope)?;
        let (ty_body, _) = ctx.infer_ex(&d.ty, &mut scope, false)?;
        let val_body = ctx.check_expr(&d.value, &ty_body, &mut scope)?;
        let ty = build_pi(doms.clone(), ty_body);
        let val = build_lam(doms, val_body);
        let ty = ctx.finish(&ty, 0)?;
        let val = ctx.finish(&val, 0)?;
        env.add_definition(&d.name, ty, val, k)?;

        let mut flags = binder_flags(&d.params);
        flags.extend(pi_flags(&d.ty));
        self.record_implicits(&d.name, flags);
        Ok(())
    }

    // ---------- 公理 ----------

    fn axiom(&mut self, env: &mut Env, a: &AxiomDecl) -> Result<(), ElabError> {
        let mut used = Vec::new();
        collect_expr_levels(&a.ty, &mut used);
        let (k, lmap) = self.levels_from_used(used);

        let mut ctx = Elab2::new(env, k, &lmap, self.implicits.clone());
        let (ty, _) = ctx.infer_ex(&a.ty, &mut Scope::new(), false)?;
        let ty = ctx.finish(&ty, 0)?;
        env.add_axiom(&a.name, ty, k)?;
        self.record_implicits(&a.name, pi_flags(&a.ty));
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
            // 歸納類型宣告沿用舊路徑；`@` 在型別中沒有意義，直接展開。
            SExpr::At(inner) => self.expr(inner, scope),
            SExpr::Let(..) => Err(elab("歸納類型宣告中不支援 `let`".to_string())),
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

// ---------- M8：隱式參數、metavariable 與合一 ----------

#[derive(Clone, Default)]
struct Scope {
    entries: Vec<(String, Term)>,
}

impl Scope {
    fn new() -> Self {
        Self::default()
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn push(&mut self, name: String, ty: Term) {
        self.entries.push((name, ty));
    }

    /// 回傳 (de Bruijn 索引, 型別)。型別已提升到目前 scope。
    fn resolve(&self, name: &str) -> Option<(u32, Term)> {
        let pos = self.entries.iter().rposition(|(n, _)| n == name)?;
        let idx = (self.entries.len() - 1 - pos) as u32;
        let ty = lift(&self.entries[pos].1, idx + 1, 0);
        Some((idx, ty))
    }

    fn ctx_types(&self) -> Vec<Term> {
        self.entries.iter().map(|(_, t)| t.clone()).collect()
    }
}

struct MetaStore {
    next: u32,
    sols: HashMap<u32, Term>,
    depths: HashMap<u32, u32>,
    tys: HashMap<u32, Option<Term>>,
}

impl Default for MetaStore {
    fn default() -> Self {
        Self {
            next: 0,
            sols: HashMap::new(),
            depths: HashMap::new(),
            tys: HashMap::new(),
        }
    }
}

fn meta_id(t: &Term) -> Option<u32> {
    if let Term::Const(n, ls) = t {
        if ls.is_empty() {
            if let Some(rest) = n.strip_prefix("?m") {
                return rest.parse().ok();
            }
        }
    }
    None
}

impl MetaStore {
    fn fresh(&mut self, depth: u32, ty: Option<Term>) -> Term {
        let id = self.next;
        self.next += 1;
        self.depths.insert(id, depth);
        self.tys.insert(id, ty);
        Term::Const(Rc::from(format!("?m{id}").as_str()), Vec::new())
    }

    fn force_top(&self, t: &Term, depth: u32) -> Result<Term, ElabError> {
        let mut cur = t.clone();
        for _ in 0..100_000 {
            let Some(id) = meta_id(&cur) else {
                return Ok(cur);
            };
            let Some(sol) = self.sols.get(&id) else {
                return Ok(cur);
            };
            let md = *self.depths.get(&id).unwrap_or(&0);
            if depth < md {
                return Err(elab("內部錯誤：metavariable 的深度不一致".to_string()));
            }
            cur = if depth > md {
                lift(sol, depth - md, 0)
            } else {
                sol.clone()
            };
        }
        Err(elab("metavariable 求解不終止".to_string()))
    }

    fn occurs(&self, id: u32, t: &Term, seen: &mut HashSet<u32>) -> bool {
        match t {
            Term::Var(_) | Term::FVar(_) | Term::Sort(_) => false,
            Term::Const(n, ls) => {
                if !ls.is_empty() {
                    return false;
                }
                let Some(rest) = n.strip_prefix("?m") else {
                    return false;
                };
                let Ok(mid) = rest.parse::<u32>() else {
                    return false;
                };
                if mid == id {
                    return true;
                }
                if !seen.insert(mid) {
                    return false;
                }
                match self.sols.get(&mid) {
                    Some(sol) => self.occurs(id, sol, seen),
                    None => false,
                }
            }
            Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
                self.occurs(id, a, seen) || self.occurs(id, b, seen)
            }
            Term::App(f, a) => self.occurs(id, f, seen) || self.occurs(id, a, seen),
            Term::Proj(_, _, e) => self.occurs(id, e, seen),
        }
    }

    fn contains_var(t: &Term) -> bool {
        match t {
            Term::Var(_) => true,
            Term::FVar(_) | Term::Sort(_) | Term::Const(_, _) => false,
            Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
                Self::contains_var(a) || Self::contains_var(b)
            }
            Term::App(f, a) => Self::contains_var(f) || Self::contains_var(a),
            Term::Proj(_, _, e) => Self::contains_var(e),
        }
    }

    fn assign(&mut self, id: u32, rhs: &Term, depth: u32) -> Result<(), ElabError> {
        let mut seen = HashSet::new();
        if self.occurs(id, rhs, &mut seen) {
            return Err(elab("無法推斷隱式參數：會造成遞迴".to_string()));
        }
        let md = *self.depths.get(&id).unwrap_or(&0);
        if depth != md && Self::contains_var(rhs) {
            return Err(elab(
                "無法推斷隱式參數：解會依賴目前作用域中的綁定變數".to_string(),
            ));
        }
        if depth < md {
            return Err(elab(
                "內部錯誤：metavariable 在更淺的深度被求解".to_string(),
            ));
        }
        self.sols.insert(id, rhs.clone());
        Ok(())
    }

    fn unify(
        &mut self,
        env: &Env,
        ctx: &[Term],
        a: &Term,
        b: &Term,
        depth: u32,
    ) -> Result<(), ElabError> {
        let a = self.force_top(a, depth)?;
        let b = self.force_top(b, depth)?;
        // 已解開的 metavariable 先代換掉，kernel 的 whnf 才能繼續 β/δ。
        let a = self.zonk(&a, depth)?;
        let b = self.zonk(&b, depth)?;
        let a = whnf(env, &a);
        let b = whnf(env, &b);

        if let Some(id) = meta_id(&a) {
            return self.assign(id, &b, depth);
        }
        if let Some(id) = meta_id(&b) {
            return self.assign(id, &a, depth);
        }

        match (&a, &b) {
            (Term::Sort(l1), Term::Sort(l2)) => {
                if l1 == l2 || (l1.leq(l2) && l2.leq(l1)) {
                    Ok(())
                } else {
                    Err(elab(format!("宇宙層級不一致：{a:?} 與 {b:?}")))
                }
            }
            (Term::Pi(_, d1, c1), Term::Pi(_, d2, c2))
            | (Term::Lam(_, d1, c1), Term::Lam(_, d2, c2)) => {
                self.unify(env, ctx, d1, d2, depth)?;
                let mut ext = ctx.to_vec();
                ext.push((**d1).clone());
                self.unify(env, &ext, c1, c2, depth + 1)
            }
            (Term::App(f1, x1), Term::App(f2, x2)) => {
                self.unify(env, ctx, f1, f2, depth)?;
                self.unify(env, ctx, x1, x2, depth)
            }
            (Term::Const(n1, l1), Term::Const(n2, l2)) => {
                let same_levels = l1.len() == l2.len()
                    && l1
                        .iter()
                        .zip(l2)
                        .all(|(x, y)| x == y || (x.leq(y) && y.leq(x)));
                if n1 == n2 && same_levels {
                    Ok(())
                } else {
                    Err(elab(format!("常數不一致：{a:?} 與 {b:?}")))
                }
            }
            (Term::Var(i), Term::Var(j)) if i == j => Ok(()),
            (Term::Proj(s1, i1, e1), Term::Proj(s2, i2, e2)) => {
                if s1 == s2 && i1 == i2 {
                    self.unify(env, ctx, e1, e2, depth)
                } else {
                    Err(elab(format!("型別不一致：{a:?} 與 {b:?}")))
                }
            }
            _ => {
                // 結構 η 等核心的定義等值規則交給可信核心判斷
                if klean_kernel::defeq::defeq_ctx(env, ctx, &a, &b) {
                    Ok(())
                } else {
                    Err(elab(format!("型別不一致：{a:?} 與 {b:?}")))
                }
            }
        }
    }

    fn zonk(&self, t: &Term, depth: u32) -> Result<Term, ElabError> {
        if let Some(id) = meta_id(t) {
            if let Some(sol) = self.sols.get(&id) {
                let md = *self.depths.get(&id).unwrap_or(&0);
                if depth < md {
                    return Err(elab("內部錯誤：metavariable 的深度不一致".to_string()));
                }
                let sol = if depth > md {
                    lift(sol, depth - md, 0)
                } else {
                    sol.clone()
                };
                return self.zonk(&sol, depth);
            }
            return Ok(t.clone());
        }
        match t {
            Term::Pi(n, a, b) => Ok(Term::Pi(
                n.clone(),
                Rc::new(self.zonk(a, depth)?),
                Rc::new(self.zonk(b, depth + 1)?),
            )),
            Term::Lam(n, a, b) => Ok(Term::Lam(
                n.clone(),
                Rc::new(self.zonk(a, depth)?),
                Rc::new(self.zonk(b, depth + 1)?),
            )),
            Term::App(f, a) => Ok(Term::app(self.zonk(f, depth)?, self.zonk(a, depth)?)),
            Term::Proj(n, i, e) => Ok(Term::Proj(n.clone(), *i, Rc::new(self.zonk(e, depth)?))),
            _ => Ok(t.clone()),
        }
    }

    fn ensure_no_metas(&self, t: &Term) -> Result<(), ElabError> {
        if let Some(id) = meta_id(t) {
            let ty = self.tys.get(&id).and_then(|x| x.clone());
            return Err(match ty {
                Some(ty) => elab(format!("無法推斷的隱式參數或 `_`（期望型別 {ty:?}）")),
                None => elab("無法推斷的隱式參數或 `_`".to_string()),
            });
        }
        match t {
            Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
                self.ensure_no_metas(a)?;
                self.ensure_no_metas(b)
            }
            Term::App(f, a) => {
                self.ensure_no_metas(f)?;
                self.ensure_no_metas(a)
            }
            Term::Proj(_, _, e) => self.ensure_no_metas(e),
            _ => Ok(()),
        }
    }
}

struct Elab2<'a> {
    env: &'a Env,
    k: u32,
    lmap: &'a HashMap<String, u32>,
    implicits: HashMap<String, Vec<bool>>,
    metas: MetaStore,
}

impl<'a> Elab2<'a> {
    fn new(
        env: &'a Env,
        k: u32,
        lmap: &'a HashMap<String, u32>,
        implicits: HashMap<String, Vec<bool>>,
    ) -> Self {
        Self {
            env,
            k,
            lmap,
            implicits,
            metas: MetaStore::default(),
        }
    }

    fn fresh_meta(&mut self, depth: u32, ty: Option<Term>) -> Term {
        self.metas.fresh(depth, ty)
    }

    fn finish(&self, t: &Term, depth: u32) -> Result<Term, ElabError> {
        let t = self.metas.zonk(t, depth)?;
        self.metas.ensure_no_metas(&t)?;
        Ok(t)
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
        let expected = match self.env.get(name) {
            Some(d) => d.num_levels(),
            None => return Err(elab(format!("未知的常數 `{name}`"))),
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

    fn binders2(
        &mut self,
        bs: &[Binder],
        scope: &mut Scope,
    ) -> Result<Vec<(Name, Term)>, ElabError> {
        let mut out = Vec::with_capacity(bs.len());
        for b in bs {
            let (dom, _) = self.infer_ex(&b.ty, scope, false)?;
            let name = b.name.clone().unwrap_or_else(|| "_".to_string());
            out.push((Rc::from(name.as_str()), dom.clone()));
            scope.push(name, dom);
        }
        Ok(out)
    }

    fn infer_ex(
        &mut self,
        e: &SExpr,
        scope: &mut Scope,
        explicit_only: bool,
    ) -> Result<(Term, Term), ElabError> {
        match e {
            SExpr::Ident(name, levels) => {
                if name == "_" {
                    return Err(elab("`_` 需要期望型別才能推斷".to_string()));
                }
                if let Some((idx, ty)) = scope.resolve(name) {
                    if levels.is_some() {
                        return Err(elab(format!("區域變數 `{name}` 不能帶宇宙層級")));
                    }
                    return Ok((Term::var(idx), ty));
                }
                let t = self.constant(name, levels.as_deref())?;
                let ty = kernel_infer(self.env, &scope.ctx_types(), &t)?;
                Ok((t, ty))
            }
            SExpr::Sort(l) => {
                let lv = self.level(l)?;
                Ok((Term::sort(lv.clone()), Term::sort(Level::succ(lv))))
            }
            SExpr::App(f, args) => self.elab_app(f, args, scope, explicit_only, None),
            SExpr::Pi(bs, body) => {
                let ctx_before = scope.ctx_types();
                let depth = scope.len() as u32;
                let mut inner = scope.clone();
                let doms = self.binders2(bs, &mut inner)?;
                let (body_t, _) = self.infer_ex(body, &mut inner, false)?;
                let pi = build_pi(doms, body_t);
                // 先把已解開的 metavariable 換成解，核心才能推導。
                // 仍有未解的 metavariable 時，最終會被 ensure_no_metas 拒絕，
                // 這裡先不交給核心（核心不認得 ?mN）。
                let pi_z = self.metas.zonk(&pi, depth)?;
                if meta_id_first(&pi_z).is_none() {
                    let ty = kernel_infer(self.env, &ctx_before, &pi_z)?;
                    Ok((pi, ty))
                } else {
                    Ok((pi, self.fresh_meta(depth, None)))
                }
            }
            SExpr::Lam(bs, body) => {
                let mut inner = scope.clone();
                let doms = self.binders2(bs, &mut inner)?;
                let (body_t, body_ty) = self.infer_ex(body, &mut inner, false)?;
                let lam = build_lam(doms.clone(), body_t);
                let ty = build_pi(doms, body_ty);
                Ok((lam, ty))
            }
            SExpr::At(inner) => self.infer_ex(inner, scope, true),
            SExpr::Let(name, ty_e, val_e, body_e) => {
                let (ty_t, _) = self.infer_ex(ty_e, scope, false)?;
                let val_t = self.check_expr(val_e, &ty_t, scope)?;
                let mut inner = scope.clone();
                inner.push(name.clone(), ty_t.clone());
                let (body_t, body_ty) = self.infer_ex(body_e, &mut inner, false)?;
                let lam = Term::Lam(Rc::from(name.as_str()), Rc::new(ty_t), Rc::new(body_t));
                let app = Term::app(lam, val_t.clone());
                let ty = instantiate(&body_ty, &val_t);
                Ok((app, ty))
            }
        }
    }

    fn head_term_type(
        &mut self,
        e: &SExpr,
        scope: &mut Scope,
    ) -> Result<(Term, Term, Vec<bool>), ElabError> {
        if let SExpr::Ident(name, levels) = e {
            if let Some((idx, ty)) = scope.resolve(name) {
                if levels.is_some() {
                    return Err(elab(format!("區域變數 `{name}` 不能帶宇宙層級")));
                }
                return Ok((Term::var(idx), ty, Vec::new()));
            }
            let t = self.constant(name, levels.as_deref())?;
            let ty = kernel_infer(self.env, &scope.ctx_types(), &t)?;
            let flags = self.implicits.get(name).cloned().unwrap_or_default();
            return Ok((t, ty, flags));
        }
        let (t, ty) = self.infer_ex(e, scope, false)?;
        Ok((t, ty, Vec::new()))
    }

    fn elab_app(
        &mut self,
        head: &SExpr,
        args: &[SExpr],
        scope: &mut Scope,
        explicit_only: bool,
        expected: Option<&Term>,
    ) -> Result<(Term, Term), ElabError> {
        let (mut term, mut ty, flags) = self.head_term_type(head, scope)?;
        let base_depth = scope.len() as u32;
        let mut fi = 0usize;
        let mut ai = 0usize;

        while ai < args.len() {
            let ty_f = self.metas.force_top(&ty, base_depth)?;
            match whnf(self.env, &ty_f) {
                Term::Pi(_, dom, cod) => {
                    let implicit = !explicit_only && flags.get(fi).copied().unwrap_or(false);
                    if implicit {
                        let m = self.fresh_meta(base_depth, Some((*dom).clone()));
                        term = Term::app(term, m.clone());
                        ty = instantiate(&cod, &m);
                        fi += 1;
                    } else {
                        let at = self.check_expr(&args[ai], &dom, scope)?;
                        term = Term::app(term, at.clone());
                        ty = instantiate(&cod, &at);
                        fi += 1;
                        ai += 1;
                    }
                }
                _ => return Err(elab("參數過多：嘗試套用到非函數型別".to_string())),
            }
        }

        loop {
            let ty_f = self.metas.force_top(&ty, base_depth)?;
            match whnf(self.env, &ty_f) {
                Term::Pi(_, dom, cod) => {
                    let implicit = !explicit_only && flags.get(fi).copied().unwrap_or(false);
                    if !implicit {
                        break;
                    }
                    let m = self.fresh_meta(base_depth, Some((*dom).clone()));
                    term = Term::app(term, m.clone());
                    ty = instantiate(&cod, &m);
                    fi += 1;
                }
                _ => break,
            }
        }

        if let Some(e) = expected {
            let ctx = scope.ctx_types();
            self.metas.unify(self.env, &ctx, &ty, e, base_depth)?;
        }
        Ok((term, ty))
    }

    fn check_expr(
        &mut self,
        e: &SExpr,
        expected: &Term,
        scope: &mut Scope,
    ) -> Result<Term, ElabError> {
        let depth = scope.len() as u32;
        match e {
            SExpr::Ident(name, None) if name == "_" => {
                Ok(self.fresh_meta(depth, Some(expected.clone())))
            }
            SExpr::Ident(name, Some(_)) if name == "_" => {
                Err(elab("`_` 不能帶宇宙層級".to_string()))
            }
            SExpr::App(f, args) => {
                let (t, _) = self.elab_app(f, args, scope, false, Some(expected))?;
                Ok(t)
            }
            SExpr::At(inner) => match &**inner {
                SExpr::App(f, args) => {
                    let (t, _) = self.elab_app(f, args, scope, true, Some(expected))?;
                    Ok(t)
                }
                _ => {
                    let (t, ty) = self.infer_ex(inner, scope, true)?;
                    let ctx = scope.ctx_types();
                    self.metas.unify(self.env, &ctx, &ty, expected, depth)?;
                    Ok(t)
                }
            },
            SExpr::Ident(name, _) => {
                if scope.resolve(name).is_some() {
                    let (t, ty) = self.infer_ex(e, scope, false)?;
                    let ctx = scope.ctx_types();
                    self.metas.unify(self.env, &ctx, &ty, expected, depth)?;
                    Ok(t)
                } else {
                    let (t, _) = self.elab_app(e, &[], scope, false, Some(expected))?;
                    Ok(t)
                }
            }
            SExpr::Let(name, ty_e, val_e, body_e) => {
                let (ty_t, _) = self.infer_ex(ty_e, scope, false)?;
                let val_t = self.check_expr(val_e, &ty_t, scope)?;
                let mut inner = scope.clone();
                inner.push(name.clone(), ty_t.clone());
                let body_t = self.check_expr(body_e, expected, &mut inner)?;
                let lam = Term::Lam(Rc::from(name.as_str()), Rc::new(ty_t), Rc::new(body_t));
                Ok(Term::app(lam, val_t))
            }
            _ => {
                let (t, ty) = self.infer_ex(e, scope, false)?;
                let ctx = scope.ctx_types();
                self.metas.unify(self.env, &ctx, &ty, expected, depth)?;
                Ok(t)
            }
        }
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
        SExpr::At(inner) => collect_expr_levels(inner, out),
        SExpr::Let(_, ty, value, body) => {
            collect_expr_levels(ty, out);
            collect_expr_levels(value, out);
            collect_expr_levels(body, out);
        }
    }
}

fn binder_flags(bs: &[Binder]) -> Vec<bool> {
    bs.iter().map(|b| b.implicit).collect()
}

/// 收集一個型別最外層 Pi/箭頭的隱式旗標。
fn pi_flags(e: &SExpr) -> Vec<bool> {
    let mut out = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            SExpr::Pi(bs, body) => {
                out.extend(bs.iter().map(|b| b.implicit));
                cur = body;
            }
            _ => break,
        }
    }
    out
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

/// 項中是否還有 metavariable（未解開）。
fn meta_id_first(t: &Term) -> Option<()> {
    let mut found = None;
    fn go(t: &Term, found: &mut Option<()>) {
        if found.is_some() {
            return;
        }
        if meta_id(t).is_some() {
            *found = Some(());
            return;
        }
        match t {
            Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
                go(a, found);
                go(b, found);
            }
            Term::App(f, a) => {
                go(f, found);
                go(a, found);
            }
            Term::Proj(_, _, e) => go(e, found),
            _ => {}
        }
    }
    go(t, &mut found);
    found
}

fn elab(msg: String) -> ElabError {
    ElabError::Elab(msg)
}
