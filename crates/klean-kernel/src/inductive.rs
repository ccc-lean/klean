//! 归纳类型族：互递归（mutual）与嵌套（nested）。
//!
//! 嵌套出现 `J As`（J 是已有的归纳类型，As 的参数中含有族中的类型）时，
//! 直接把 `J As` 当作族的一员，用它的原始形式表示，不引入辅助常数。
//! 因此生成的 recursor 类型与 Lean 4 的形式一致：动机与小前提中直接出现 `List Tree`。
//! 嵌套成员的 recursor 命名为 `第一个主类型.rec_1`、`rec_2`……，与 Lean 相同。
//!
//! 检查：参数一致、构造子结果形式、正性（含嵌套）、字段宇宙层级。
//! 生成后对每个 recursor 类型与每条 ι 规则做类型检查。

use std::rc::Rc;

use crate::defeq::defeq;
use crate::env::{check_header, Declaration, Env, IotaRule, RecRule};
use crate::infer::{ensure_sort, infer, KernelError};
use crate::level::Level;
use crate::term::{
    contains_const, instantiate, lam_telescope, mk_app, open_pis, pi_telescope, spine, Binder,
    Name, Term,
};

/// 族中的一个主类型。
#[derive(Clone, Debug)]
pub struct IndSpec {
    pub name: String,
    pub ty: Term,
    pub ctors: Vec<(String, Term)>,
}

/// 构造子的原始数据（参数已代入）。
struct Raw {
    cname: Name,
    /// 构造子常数（带层级）
    chead: Term,
    fields: Vec<Binder>,
    /// 结果类型，形如 成员头 params indices
    body: Term,
}

/// 族中的一个成员：主类型，或嵌套出现的 J As。
struct Member {
    /// 类型的头：Const(名称, 层级)
    head: Term,
    /// 类型的参数（以自由变量表示）
    pargs: Vec<Term>,
    /// 类型的索引绑定
    indices: Vec<Binder>,
    rec_name: String,
    raws: Vec<Raw>,
    main: bool,
}

struct RecField {
    field: u32,
    ys: Vec<Binder>,
    member: usize,
    idx: Vec<Term>,
}

struct CtorInfo {
    fields: Vec<Binder>,
    recs: Vec<RecField>,
    result_idx: Vec<Term>,
}

fn bad(msg: impl Into<String>) -> KernelError {
    KernelError::InvalidInductive(msg.into())
}

fn not_positive(msg: impl Into<String>) -> KernelError {
    KernelError::NotPositive(msg.into())
}

fn fvars(bs: &[Binder]) -> Vec<Term> {
    bs.iter().map(|b| Term::FVar(b.0)).collect()
}

/// 失败时环境保持不变：在副本上构建，成功后才替换。
pub(crate) fn add_inductives(
    env: &mut Env,
    k: u32,
    np: u32,
    specs: Vec<IndSpec>,
) -> Result<(), KernelError> {
    let mut tmp = env.clone();
    build(&mut tmp, k, np, specs)?;
    *env = tmp;
    Ok(())
}

/// 依次代入 Π 绑定。
fn inst_pis(t: &Term, args: &[Term]) -> Result<Term, KernelError> {
    let mut cur = t.clone();
    for a in args {
        let next = match &cur {
            Term::Pi(_, _, b) => instantiate(b, a),
            _ => return Err(bad("参数个数超过 Π 绑定个数")),
        };
        cur = next;
    }
    Ok(cur)
}

/// 前 np 个绑定换成 params（检查类型一致），其余打开为新的自由变量。
fn open_with_params(
    env: &Env,
    ty: &Term,
    params: &[Binder],
    fresh: &mut u32,
) -> Result<(Vec<Binder>, Term), KernelError> {
    let mut body = ty.clone();
    for p in params {
        let (dom, next) = match &body {
            Term::Pi(_, a, b) => ((**a).clone(), instantiate(b, &Term::FVar(p.0))),
            _ => return Err(bad("参数少于归纳类型的参数")),
        };
        if !defeq(env, &dom, &p.2) {
            return Err(bad("参数类型不一致"));
        }
        body = next;
    }
    Ok(open_pis(&body, fresh))
}

/// 若 t 是某个成员的应用（头与参数匹配），返回成员编号与索引。
fn match_member(t: &Term, members: &[Member]) -> Option<(usize, Vec<Term>)> {
    let (h, args) = spine(t);
    for (j, m) in members.iter().enumerate() {
        let n = m.pargs.len();
        if h == m.head && args.len() >= n && args[..n] == m.pargs[..] {
            return Some((j, args[n..].to_vec()));
        }
    }
    None
}

/// t 中是否提到了族的成员。
fn mentions(t: &Term, members: &[Member], mains: &[Name]) -> bool {
    if match_member(t, members).is_some() {
        return true;
    }
    match t {
        Term::Const(n, _) => mains.iter().any(|m| m == n),
        Term::Var(_) | Term::FVar(_) | Term::Sort(_) => false,
        Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
            mentions(a, members, mains) || mentions(b, members, mains)
        }
        Term::App(f, a) => mentions(f, members, mains) || mentions(a, members, mains),
        Term::Proj(_, _, e) => mentions(e, members, mains),
    }
}

/// 找出嵌套出现：J As，J 是已有的归纳类型（不属于族），As 的参数中含有主类型。
fn find_nested(
    t: &Term,
    env: &Env,
    mains: &[Name],
    out: &mut Vec<(Name, Vec<Level>, Vec<Term>)>,
) {
    match t {
        Term::App(f, a) => {
            let (h, args) = spine(t);
            if let Term::Const(n, ls) = &h {
                if !mains.iter().any(|m| m == n) {
                    if let Some(Declaration::Inductive { num_params, .. }) = env.get(n) {
                        let pj = *num_params as usize;
                        if args.len() >= pj
                            && args[..pj]
                                .iter()
                                .any(|x| mains.iter().any(|m| contains_const(x, m)))
                        {
                            let cand = (n.clone(), ls.clone(), args[..pj].to_vec());
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                }
            }
            find_nested(f, env, mains, out);
            find_nested(a, env, mains, out);
        }
        Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
            find_nested(a, env, mains, out);
            find_nested(b, env, mains, out);
        }
        _ => {}
    }
}

fn fvar_ids(t: &Term, out: &mut Vec<u32>) {
    match t {
        Term::FVar(i) => out.push(*i),
        Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
            fvar_ids(a, out);
            fvar_ids(b, out);
        }
        Term::App(f, a) => {
            fvar_ids(f, out);
            fvar_ids(a, out);
        }
        _ => {}
    }
}

/// 构造嵌套成员 J As：J 的索引与构造子都由 As 代入得到。
fn make_nested(
    env: &Env,
    jn: &Name,
    ls: &[Level],
    pargs: &[Term],
    params: &[Binder],
    u: &Level,
    np: usize,
    fresh: &mut u32,
) -> Result<Member, KernelError> {
    let (jty, ctors) = match env.get(jn) {
        Some(Declaration::Inductive { ty, ctors, .. }) => (ty.clone(), ctors.clone()),
        _ => return Err(bad(format!("{jn} 不是归纳类型"))),
    };
    let jty_i = jty.instantiate_levels(ls);
    let (indices, _) = open_pis(&inst_pis(&jty_i, pargs)?, fresh);
    let mut raws = Vec::new();
    for cn in &ctors {
        let cty = match env.get(cn) {
            Some(d) => d.ty().instantiate_levels(ls),
            None => return Err(bad(format!("找不到构造子 {cn}"))),
        };
        let body0 = inst_pis(&cty, pargs)?;
        let (fields, res) = open_pis(&body0, fresh);
        // 字段宇宙检查在闭合形式上进行
        let mut closed_bs = params.to_vec();
        closed_bs.extend(fields.iter().cloned());
        check_field_universes(env, &pi_telescope(&closed_bs, &res), np, u)?;
        raws.push(Raw {
            cname: cn.clone(),
            chead: Term::Const(cn.clone(), ls.to_vec()),
            fields,
            body: res,
        });
    }
    Ok(Member {
        head: Term::Const(jn.clone(), ls.to_vec()),
        pargs: pargs.to_vec(),
        indices,
        rec_name: String::new(),
        raws,
        main: false,
    })
}

fn build(env: &mut Env, k: u32, np_u: u32, specs: Vec<IndSpec>) -> Result<(), KernelError> {
    let np = np_u as usize;
    if specs.is_empty() {
        return Err(bad("空的归纳类型族"));
    }
    for s in &specs {
        check_header(&s.ty, k)?;
        ensure_sort(env, &[], &s.ty)?;
    }

    let mut fresh: u32 = 0;
    let (first_bs, _) = open_pis(&specs[0].ty, &mut fresh);
    if first_bs.len() < np {
        return Err(bad("参数个数超过类型的 Π 绑定个数"));
    }
    let params: Vec<Binder> = first_bs[..np].to_vec();
    let p_terms = fvars(&params);
    let ind_levels: Vec<Level> = (0..k).map(Level::Param).collect();

    // 主类型：参数一致，结果宇宙一致
    let mut u: Option<Level> = None;
    let mut main_idx: Vec<Vec<Binder>> = Vec::new();
    for s in &specs {
        let (idx, res) = open_with_params(env, &s.ty, &params, &mut fresh)?;
        let l = match res {
            Term::Sort(l) => l,
            _ => return Err(bad("归纳类型的结果必须是 Sort")),
        };
        if let Some(u0) = u.clone() {
            if !(l.leq(&u0) && u0.leq(&l)) {
                return Err(bad("族中各类型的结果宇宙必须相同"));
            }
        } else {
            u = Some(l);
        }
        main_idx.push(idx);
    }
    let u = u.ok_or_else(|| bad("空的归纳类型族"))?;

    // 先注册主类型，构造子的检查需要它们
    let mains: Vec<Name> = specs.iter().map(|s| Rc::from(s.name.as_str())).collect();
    for (s, idx) in specs.iter().zip(main_idx.iter()) {
        env.insert(
            &s.name,
            Declaration::Inductive {
                ty: s.ty.clone(),
                num_levels: k,
                num_params: np_u,
                num_indices: idx.len() as u32,
                ctors: s.ctors.iter().map(|(n, _)| Rc::from(n.as_str())).collect(),
            },
        )?;
    }

    // 主类型成员与其构造子
    let mut members: Vec<Member> = Vec::new();
    for (i, s) in specs.iter().enumerate() {
        let mut raws = Vec::new();
        for (cn, cty) in &s.ctors {
            check_header(cty, k)?;
            ensure_sort(env, &[], cty)?;
            check_field_universes(env, cty, np, &u)?;
            let (fields, body) = open_with_params(env, cty, &params, &mut fresh)?;
            let cname: Name = Rc::from(cn.as_str());
            env.insert(
                cn,
                Declaration::Constructor {
                    ty: cty.clone(),
                    num_levels: k,
                    induct: mains[i].clone(),
                    num_params: np_u,
                    num_fields: fields.len() as u32,
                },
            )?;
            raws.push(Raw {
                cname: cname.clone(),
                chead: Term::Const(cname, ind_levels.clone()),
                fields,
                body,
            });
        }
        members.push(Member {
            head: Term::Const(mains[i].clone(), ind_levels.clone()),
            pargs: p_terms.clone(),
            indices: main_idx[i].clone(),
            rec_name: format!("{}.rec", s.name),
            raws,
            main: true,
        });
    }

    // 发现嵌套成员（处理新加入的成员，直到不再增加）
    let mut m = 0;
    while m < members.len() {
        let mut found: Vec<(Name, Vec<Level>, Vec<Term>)> = Vec::new();
        for r in &members[m].raws {
            for f in &r.fields {
                find_nested(&f.2, env, &mains, &mut found);
            }
            find_nested(&r.body, env, &mains, &mut found);
        }
        for (jn, ls, pargs) in found {
            let head = Term::Const(jn.clone(), ls.clone());
            if members.iter().any(|mm| mm.head == head && mm.pargs == pargs) {
                continue;
            }
            let mut ids = Vec::new();
            for p in &pargs {
                fvar_ids(p, &mut ids);
            }
            if !ids.iter().all(|id| params.iter().any(|p| p.0 == *id)) {
                return Err(bad(format!("嵌套出现 {jn} 的参数不能依赖构造子的字段")));
            }
            let mem = make_nested(env, &jn, &ls, &pargs, &params, &u, np, &mut fresh)?;
            members.push(mem);
        }
        m += 1;
    }

    // 嵌套成员的 recursor 名称：第一个主类型.rec_1, rec_2, ...
    let first = specs[0].name.clone();
    let mut nested_count = 0;
    for mem in members.iter_mut() {
        if !mem.main {
            nested_count += 1;
            mem.rec_name = format!("{first}.rec_{nested_count}");
        }
    }

    // 每个构造子的字段分类：递归字段属于哪个成员，正性检查
    let mut infos: Vec<Vec<CtorInfo>> = Vec::new();
    for m in 0..members.len() {
        let mut v = Vec::new();
        for r in &members[m].raws {
            let mut recs = Vec::new();
            for f in &r.fields {
                if mentions(&f.2, &members, &mains) {
                    let (ys, res) = open_pis(&f.2, &mut fresh);
                    if ys.iter().any(|y| mentions(&y.2, &members, &mains)) {
                        return Err(not_positive(format!(
                            "构造子 {}：归纳类型不能出现在函数参数的域中（负性）",
                            r.cname
                        )));
                    }
                    let (j, idx) = match_member(&res, &members).ok_or_else(|| {
                        not_positive(format!(
                            "构造子 {}：递归出现必须是族中类型的直接应用（不支持该形式的嵌套）",
                            r.cname
                        ))
                    })?;
                    if idx.iter().any(|t| mentions(t, &members, &mains)) {
                        return Err(not_positive(format!(
                            "构造子 {}：索引中不能出现归纳类型",
                            r.cname
                        )));
                    }
                    recs.push(RecField {
                        field: f.0,
                        ys,
                        member: j,
                        idx,
                    });
                }
            }
            let (_, idx) = match_member(&r.body, &members)
                .filter(|(j, _)| *j == m)
                .ok_or_else(|| bad(format!("构造子 {} 的结果必须是它所属类型的应用", r.cname)))?;
            if idx.iter().any(|t| mentions(t, &members, &mains)) {
                return Err(not_positive(format!("构造子 {} 的结果索引中不能出现归纳类型", r.cname)));
            }
            v.push(CtorInfo {
                fields: r.fields.clone(),
                recs,
                result_idx: idx,
            });
        }
        infos.push(v);
    }

    // ---------- recursor 生成 ----------
    // 生成阶段：动机为 Param(k)，归纳类型参数为 Param(0..k)。
    // 最终按 perm 重排为 Lean 的约定（动机在前）。
    let m_level = Level::Param(k);
    let rec_levels: Vec<Level> = std::iter::once(Level::Param(k))
        .chain((0..k).map(Level::Param))
        .collect();
    let rec_consts: Vec<Term> = members
        .iter()
        .map(|mem| Term::Const(Rc::from(mem.rec_name.as_str()), rec_levels.clone()))
        .collect();

    // 每个成员一个动机：Π indices, (t : 成员 indices), Sort m
    let mut motive_ids: Vec<u32> = Vec::new();
    let mut t_ids: Vec<u32> = Vec::new();
    let mut t_tys: Vec<Term> = Vec::new();
    let mut motive_bs: Vec<Binder> = Vec::new();
    for mem in &members {
        let mid = fresh;
        fresh += 1;
        let tid = fresh;
        fresh += 1;
        let mut targs = mem.pargs.clone();
        targs.extend(fvars(&mem.indices));
        let t_ty = mk_app(mem.head.clone(), &targs);
        let mut bs = mem.indices.clone();
        bs.push((tid, Rc::from("t"), t_ty.clone()));
        let mty = pi_telescope(&bs, &Term::Sort(m_level.clone()));
        motive_ids.push(mid);
        t_ids.push(tid);
        t_tys.push(t_ty);
        motive_bs.push((mid, Rc::from("motive"), mty));
    }

    // 小前提：每个成员的每个构造子一个
    let mut minor_bs: Vec<Binder> = Vec::new();
    let mut minor_ids: Vec<Vec<u32>> = Vec::new();
    for (m, mem) in members.iter().enumerate() {
        let mut ids = Vec::new();
        for (ci, info) in infos[m].iter().enumerate() {
            let mut ih_bs: Vec<Binder> = Vec::new();
            for r in &info.recs {
                let h = fresh;
                fresh += 1;
                let mut margs = r.idx.clone();
                margs.push(mk_app(Term::FVar(r.field), &fvars(&r.ys)));
                let ih_ty = pi_telescope(
                    &r.ys,
                    &mk_app(Term::FVar(motive_ids[r.member]), &margs),
                );
                ih_bs.push((h, Rc::from("ih"), ih_ty));
            }
            let mut c_args = mem.pargs.clone();
            c_args.extend(fvars(&info.fields));
            let c_app = mk_app(mem.raws[ci].chead.clone(), &c_args);
            let mut bs = info.fields.clone();
            bs.extend(ih_bs);
            let mut res_args = info.result_idx.clone();
            res_args.push(c_app);
            let minor_ty = pi_telescope(&bs, &mk_app(Term::FVar(motive_ids[m]), &res_args));
            let mid = fresh;
            fresh += 1;
            ids.push(mid);
            let mname: Name = Rc::from(format!("minor_{}", mem.raws[ci].cname).as_str());
            minor_bs.push((mid, mname, minor_ty));
        }
        minor_ids.push(ids);
    }
    let flat_minors: Vec<u32> = minor_ids.iter().flatten().cloned().collect();

    // 每个成员一个 recursor，共享全部动机与小前提
    let mut rec_decls: Vec<(String, Term, RecRule)> = Vec::new();
    for (m, mem) in members.iter().enumerate() {
        let mut rec_bs = params.clone();
        rec_bs.extend(motive_bs.iter().cloned());
        rec_bs.extend(minor_bs.iter().cloned());
        rec_bs.extend(mem.indices.iter().cloned());
        rec_bs.push((t_ids[m], Rc::from("t"), t_tys[m].clone()));
        let mut body_args = fvars(&mem.indices);
        body_args.push(Term::FVar(t_ids[m]));
        let rec_ty = pi_telescope(&rec_bs, &mk_app(Term::FVar(motive_ids[m]), &body_args));

        // ι 规则：rhs = λ params motives minors fields, minor fields ihs
        let mut rules: Vec<IotaRule> = Vec::new();
        for (ci, info) in infos[m].iter().enumerate() {
            let mut ih_terms: Vec<Term> = Vec::new();
            for r in &info.recs {
                let mut rargs = p_terms.clone();
                rargs.extend(motive_ids.iter().map(|id| Term::FVar(*id)));
                rargs.extend(flat_minors.iter().map(|id| Term::FVar(*id)));
                rargs.extend(r.idx.iter().cloned());
                rargs.push(mk_app(Term::FVar(r.field), &fvars(&r.ys)));
                ih_terms.push(lam_telescope(
                    &r.ys,
                    &mk_app(rec_consts[r.member].clone(), &rargs),
                ));
            }
            let mut body_args = fvars(&info.fields);
            body_args.extend(ih_terms);
            let body = mk_app(Term::FVar(minor_ids[m][ci]), &body_args);
            let mut lam_bs = params.clone();
            lam_bs.extend(motive_bs.iter().cloned());
            lam_bs.extend(minor_bs.iter().cloned());
            lam_bs.extend(info.fields.iter().cloned());
            rules.push(IotaRule {
                ctor: mem.raws[ci].cname.clone(),
                num_fields: info.fields.len() as u32,
                rhs: lam_telescope(&lam_bs, &body),
            });
        }
        let rule = RecRule {
            num_params: np_u,
            num_motives: members.len() as u32,
            num_minors: flat_minors.len() as u32,
            num_indices: mem.indices.len() as u32,
            rules,
        };
        rec_decls.push((mem.rec_name.clone(), rec_ty, rule));
    }

    // 宇宙参数重排为 Lean 的约定：动机在前
    let perm: Vec<Level> = (1..=k)
        .map(Level::Param)
        .chain(std::iter::once(Level::Param(0)))
        .collect();
    let mut names: Vec<String> = Vec::new();
    for (name, ty, rule) in rec_decls {
        let ty = ty.instantiate_levels(&perm);
        let rules = rule
            .rules
            .into_iter()
            .map(|r| IotaRule {
                rhs: r.rhs.instantiate_levels(&perm),
                ..r
            })
            .collect();
        let rule = RecRule { rules, ..rule };
        env.insert(
            &name,
            Declaration::Recursor {
                ty,
                num_levels: k + 1,
                rule,
            },
        )?;
        names.push(name);
    }

    // 自我检查：每个 recursor 类型良型，每条规则可推导
    for name in &names {
        let (ty, rules) = match env.get(name) {
            Some(Declaration::Recursor { ty, rule, .. }) => (ty.clone(), rule.rules.clone()),
            _ => return Err(bad("内部错误：recursor 缺失")),
        };
        ensure_sort(env, &[], &ty)?;
        for r in &rules {
            infer(env, &[], &r.rhs)?;
        }
    }
    Ok(())
}

/// 字段的宇宙必须不超过 u。参数不受此限制。在 de Bruijn 上下文中检查，不需要自由变量。
fn check_field_universes(env: &Env, cty: &Term, np: usize, u: &Level) -> Result<(), KernelError> {
    let mut ctx: Vec<Term> = Vec::new();
    let mut cur = cty.clone();
    let mut i = 0usize;
    loop {
        let next = match &cur {
            Term::Pi(_, a, b) => {
                let dom = (**a).clone();
                if i >= np {
                    let l = ensure_sort(env, &ctx, &dom)?;
                    if !l.leq(u) {
                        return Err(KernelError::UniverseTooLarge(format!(
                            "字段的宇宙 {l:?} 超过归纳类型的宇宙 {u:?}"
                        )));
                    }
                }
                ctx.push(dom);
                (**b).clone()
            }
            _ => break,
        };
        cur = next;
        i += 1;
    }
    Ok(())
}
