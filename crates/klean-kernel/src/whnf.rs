//! 弱头正规化（WHNF）：β、δ、ι。

use crate::env::{Declaration, Env, RecRule};
use std::rc::Rc;
use crate::level::Level;
use crate::term::{instantiate, mk_app, spine, Term};

pub fn whnf(env: &Env, t: &Term) -> Term {
    let mut cur = t.clone();
    loop {
        match step(env, &cur) {
            Some(next) => cur = next,
            None => return cur,
        }
    }
}

/// 单步归约。None 表示已是 WHNF。
fn step(env: &Env, t: &Term) -> Option<Term> {
    match t {
        Term::App(..) => {
            let (head, args) = spine(t);
            let head_w = whnf(env, &head);
            let changed = head_w != head;
            match &head_w {
                // β：(λx. b) a ... → b[x := a] ...
                Term::Lam(_, _, body) => {
                    let first = instantiate(body, &args[0]);
                    Some(mk_app(first, &args[1..]))
                }
                // ι：recursor 作用于构造子
                Term::Const(name, levels) => {
                    if let Some(Declaration::Recursor { rule, .. }) = env.get(name) {
                        if let Some(r) = reduce_rec(env, rule, levels, &args) {
                            return Some(r);
                        }
                    }
                    if changed {
                        Some(mk_app(head_w.clone(), &args))
                    } else {
                        None
                    }
                }
                _ => {
                    if changed {
                        Some(mk_app(head_w.clone(), &args))
                    } else {
                        None
                    }
                }
            }
        }
        // δ：展开定义，并代入宇宙参数
        Term::Const(name, levels) => match env.get(name) {
            Some(Declaration::Definition { value, .. }) => Some(value.instantiate_levels(levels)),
            _ => None,
        },
        // 投影的 ι：s.field_i (mk a_0 .. a_{n-1}) → a_i
        Term::Proj(sname, idx, e) => {
            let e_w = whnf(env, e);
            let (head, args) = spine(&e_w);
            let mut reduced = None;
            if let Term::Const(cname, _) = &head {
                if let Some(Declaration::Constructor {
                    induct,
                    num_params,
                    num_fields,
                    ..
                }) = env.get(cname)
                {
                    if &**induct == &**sname {
                        let nf = *num_fields as usize;
                        let np = *num_params as usize;
                        // 结构没有索引，完整应用是 params + fields
                        if args.len() == np + nf && (*idx as usize) < nf {
                            reduced = Some(args[args.len() - nf + *idx as usize].clone());
                        }
                    }
                }
            }
            match reduced {
                Some(r) => Some(r),
                None => {
                    if e_w != **e {
                        Some(Term::Proj(sname.clone(), *idx, Rc::new(e_w)))
                    } else {
                        None
                    }
                }
            }
        }
        _ => None,
    }
}

/// recursor 的 ι 归约。
/// 参数顺序：params, motives, minors, indices, major, 额外参数。
/// 构造子的参数可能多于族的参数（嵌套时），因此字段取构造子参数的末尾部分。
fn reduce_rec(env: &Env, rule: &RecRule, levels: &[Level], args: &[Term]) -> Option<Term> {
    let np = rule.num_params as usize;
    let nmot = rule.num_motives as usize;
    let nm = rule.num_minors as usize;
    let prefix = np + nmot + nm;
    let major_idx = prefix + rule.num_indices as usize;
    if args.len() <= major_idx {
        return None;
    }
    let major = whnf(env, &args[major_idx]);
    let (mhead, margs) = spine(&major);
    let cname = match &mhead {
        Term::Const(n, _) => n.clone(),
        _ => return None,
    };
    let r = rule.rules.iter().find(|r| r.ctor == cname)?;
    let nf = r.num_fields as usize;
    if margs.len() < nf {
        return None;
    }
    let fields = &margs[margs.len() - nf..];
    // rhs 接受 params, motives, minors, fields
    let rhs = r.rhs.instantiate_levels(levels);
    let mut new_args: Vec<Term> = args[..prefix].to_vec();
    new_args.extend_from_slice(fields);
    new_args.extend_from_slice(&args[major_idx + 1..]);
    Some(mk_app(rhs, &new_args))
}
