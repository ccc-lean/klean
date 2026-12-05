//! 项。采 de Bruijn 索引：Var(0) 指向最近的绑定。
//! FVar 是自由变量，只在构造归纳类型的生成器内部使用。
//! 类型推导遇到 FVar 会报错，因此它不会进入被接受的声明。

use crate::level::Level;
use std::rc::Rc;

pub type Name = Rc<str>;
/// (自由变量编号, 名称, 类型)
pub type Binder = (u32, Name, Term);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// de Bruijn 索引
    Var(u32),
    /// 自由变量（仅供生成器使用）
    FVar(u32),
    /// 宇宙 Sort u
    Sort(Level),
    /// 全局常数（定义、归纳类型、构造子、recursor）
    Const(Name, Vec<Level>),
    /// Π (x : A), B。B 在多一层绑定下解读
    Pi(Name, Rc<Term>, Rc<Term>),
    /// λ (x : A), t
    Lam(Name, Rc<Term>, Rc<Term>),
    /// 应用 f a
    App(Rc<Term>, Rc<Term>),
    /// 结构投影：结构名、字段序号、被投影的项。
    /// 只对「单构造子、无索引」的归纳类型（结构）有意义。
    Proj(Name, u32, Rc<Term>),
}

impl Term {
    pub fn var(i: u32) -> Term {
        Term::Var(i)
    }
    pub fn fvar(i: u32) -> Term {
        Term::FVar(i)
    }
    pub fn sort(l: Level) -> Term {
        Term::Sort(l)
    }
    pub fn constant(n: &str, levels: Vec<Level>) -> Term {
        Term::Const(Rc::from(n), levels)
    }
    pub fn pi(n: &str, a: Term, b: Term) -> Term {
        Term::Pi(Rc::from(n), Rc::new(a), Rc::new(b))
    }
    pub fn lam(n: &str, a: Term, b: Term) -> Term {
        Term::Lam(Rc::from(n), Rc::new(a), Rc::new(b))
    }
    pub fn app(f: Term, a: Term) -> Term {
        Term::App(Rc::new(f), Rc::new(a))
    }
    /// 结构投影 s.field_i(e)
    pub fn proj(n: &str, i: u32, e: Term) -> Term {
        Term::Proj(Rc::from(n), i, Rc::new(e))
    }
    /// 非依赖函数类型 A → B。B 的自由变量需要上移一层。
    pub fn arrow(a: Term, b: Term) -> Term {
        Term::pi("_", a, shift(&b, 1, 0))
    }

    /// 将宇宙参数代入项中所有 Sort 与 Const 的层级。
    pub fn instantiate_levels(&self, ps: &[Level]) -> Term {
        match self {
            Term::Var(_) | Term::FVar(_) => self.clone(),
            Term::Sort(l) => Term::Sort(l.instantiate(ps)),
            Term::Const(n, ls) => {
                Term::Const(n.clone(), ls.iter().map(|l| l.instantiate(ps)).collect())
            }
            Term::Pi(n, a, b) => Term::Pi(
                n.clone(),
                Rc::new(a.instantiate_levels(ps)),
                Rc::new(b.instantiate_levels(ps)),
            ),
            Term::Lam(n, a, b) => Term::Lam(
                n.clone(),
                Rc::new(a.instantiate_levels(ps)),
                Rc::new(b.instantiate_levels(ps)),
            ),
            Term::App(f, a) => Term::App(
                Rc::new(f.instantiate_levels(ps)),
                Rc::new(a.instantiate_levels(ps)),
            ),
            Term::Proj(n, i, e) => Term::Proj(n.clone(), *i, Rc::new(e.instantiate_levels(ps))),
        }
    }

    /// 项中出现的最大宇宙参数索引。None 表示不含参数。
    pub fn max_level_param(&self) -> Option<u32> {
        match self {
            Term::Var(_) | Term::FVar(_) => None,
            Term::Sort(l) => l.max_param(),
            Term::Const(_, ls) => ls.iter().map(|l| l.max_param()).fold(None, Option::max),
            Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
                a.max_level_param().max(b.max_level_param())
            }
            Term::App(f, a) => f.max_level_param().max(a.max_level_param()),
            Term::Proj(_, _, e) => e.max_level_param(),
        }
    }
}

/// 项中是否出现名为 name 的常数。
pub fn contains_const(t: &Term, name: &str) -> bool {
    match t {
        Term::Const(n, _) => &**n == name,
        Term::Var(_) | Term::FVar(_) | Term::Sort(_) => false,
        Term::Pi(_, a, b) | Term::Lam(_, a, b) => contains_const(a, name) || contains_const(b, name),
        Term::App(f, a) => contains_const(f, name) || contains_const(a, name),
        Term::Proj(_, _, e) => contains_const(e, name),
    }
}

/// 在 cutoff 以上的自由变量索引加上 d。
pub fn lift(t: &Term, d: u32, cutoff: u32) -> Term {
    shift(t, d, cutoff)
}

/// 代换：subst(t, s, k) 将索引 k 替换为 s，高于 k 的索引降一。
pub fn subst(t: &Term, s: &Term, k: u32) -> Term {
    match t {
        Term::Var(i) => {
            if *i == k {
                lift(s, k, 0)
            } else if *i > k {
                Term::Var(*i - 1)
            } else {
                Term::Var(*i)
            }
        }
        Term::FVar(_) | Term::Sort(_) | Term::Const(..) => t.clone(),
        Term::Pi(n, a, b) => Term::Pi(
            n.clone(),
            Rc::new(subst(a, s, k)),
            Rc::new(subst(b, s, k + 1)),
        ),
        Term::Lam(n, a, b) => Term::Lam(
            n.clone(),
            Rc::new(subst(a, s, k)),
            Rc::new(subst(b, s, k + 1)),
        ),
        Term::App(f, a) => Term::App(Rc::new(subst(f, s, k)), Rc::new(subst(a, s, k))),
        Term::Proj(n, i, e) => Term::Proj(n.clone(), *i, Rc::new(subst(e, s, k))),
    }
}

/// 上移：只增加不减少，因此使用无符号数，类型层面排除负偏移。
fn shift(t: &Term, d: u32, cutoff: u32) -> Term {
    match t {
        Term::Var(i) => Term::Var(if *i >= cutoff { i + d } else { *i }),
        Term::FVar(_) | Term::Sort(_) | Term::Const(..) => t.clone(),
        Term::Pi(n, a, b) => Term::Pi(
            n.clone(),
            Rc::new(shift(a, d, cutoff)),
            Rc::new(shift(b, d, cutoff + 1)),
        ),
        Term::Lam(n, a, b) => Term::Lam(
            n.clone(),
            Rc::new(shift(a, d, cutoff)),
            Rc::new(shift(b, d, cutoff + 1)),
        ),
        Term::App(f, a) => Term::App(Rc::new(shift(f, d, cutoff)), Rc::new(shift(a, d, cutoff))),
        Term::Proj(n, i, e) => Term::Proj(n.clone(), *i, Rc::new(shift(e, d, cutoff))),
    }
}

/// 实例化 Π 或 λ 的主体：body[0 := arg]
pub fn instantiate(body: &Term, arg: &Term) -> Term {
    subst(body, arg, 0)
}

/// 把 f 应用到一串参数上。
pub fn mk_app(head: Term, args: &[Term]) -> Term {
    args.iter().fold(head, |f, a| Term::app(f, a.clone()))
}

/// 拆开应用的头与参数。
pub fn spine(t: &Term) -> (Term, Vec<Term>) {
    let mut args = Vec::new();
    let mut cur = t.clone();
    loop {
        let next = match &cur {
            Term::App(f, a) => {
                args.push((**a).clone());
                (**f).clone()
            }
            _ => break,
        };
        cur = next;
    }
    args.reverse();
    (cur, args)
}

/// 依次打开 Π 绑定，每个绑定换成新的自由变量。
pub fn open_pis(t: &Term, fresh: &mut u32) -> (Vec<Binder>, Term) {
    let mut binders = Vec::new();
    let mut cur = t.clone();
    loop {
        let next = match &cur {
            Term::Pi(n, a, b) => {
                let id = *fresh;
                *fresh += 1;
                binders.push((id, n.clone(), (**a).clone()));
                instantiate(b, &Term::FVar(id))
            }
            _ => break,
        };
        cur = next;
    }
    (binders, cur)
}

/// 把自由变量 ids[k] 换成约束变量。ids 中最后一个对应最近的绑定。
pub fn abstract_fvars(t: &Term, ids: &[u32]) -> Term {
    abs_go(t, ids, 0)
}

fn abs_go(t: &Term, ids: &[u32], d: u32) -> Term {
    match t {
        Term::FVar(x) => match ids.iter().position(|y| y == x) {
            Some(k) => Term::Var(d + (ids.len() - 1 - k) as u32),
            None => t.clone(),
        },
        Term::Var(_) | Term::Sort(_) | Term::Const(..) => t.clone(),
        Term::Pi(n, a, b) => Term::Pi(
            n.clone(),
            Rc::new(abs_go(a, ids, d)),
            Rc::new(abs_go(b, ids, d + 1)),
        ),
        Term::Lam(n, a, b) => Term::Lam(
            n.clone(),
            Rc::new(abs_go(a, ids, d)),
            Rc::new(abs_go(b, ids, d + 1)),
        ),
        Term::App(f, a) => Term::App(Rc::new(abs_go(f, ids, d)), Rc::new(abs_go(a, ids, d))),
        Term::Proj(n, i, e) => Term::Proj(n.clone(), *i, Rc::new(abs_go(e, ids, d))),
    }
}

/// 把自由变量 id 代换为 v（v 相对这些自由变量是封闭的，不需要移位）。
pub fn subst_fvar(t: &Term, id: u32, v: &Term) -> Term {
    match t {
        Term::FVar(x) if *x == id => v.clone(),
        Term::Var(_) | Term::FVar(_) | Term::Sort(_) | Term::Const(..) => t.clone(),
        Term::Pi(n, a, b) => Term::Pi(
            n.clone(),
            Rc::new(subst_fvar(a, id, v)),
            Rc::new(subst_fvar(b, id, v)),
        ),
        Term::Lam(n, a, b) => Term::Lam(
            n.clone(),
            Rc::new(subst_fvar(a, id, v)),
            Rc::new(subst_fvar(b, id, v)),
        ),
        Term::App(f, a) => {
            Term::App(Rc::new(subst_fvar(f, id, v)), Rc::new(subst_fvar(a, id, v)))
        }
        Term::Proj(n, i, e) => Term::Proj(n.clone(), *i, Rc::new(subst_fvar(e, id, v))),
    }
}

/// Π (binders), body。binders[i] 的类型只依赖 binders[..i]。
pub fn pi_telescope(binders: &[Binder], body: &Term) -> Term {
    telescope(binders, body, true)
}

/// λ (binders), body。
pub fn lam_telescope(binders: &[Binder], body: &Term) -> Term {
    telescope(binders, body, false)
}

fn telescope(binders: &[Binder], body: &Term, is_pi: bool) -> Term {
    let ids: Vec<u32> = binders.iter().map(|b| b.0).collect();
    let mut acc = abstract_fvars(body, &ids);
    for i in (0..binders.len()).rev() {
        let (_, name, ty) = &binders[i];
        let dom = Rc::new(abstract_fvars(ty, &ids[..i]));
        acc = if is_pi {
            Term::Pi(name.clone(), dom, Rc::new(acc))
        } else {
            Term::Lam(name.clone(), dom, Rc::new(acc))
        };
    }
    acc
}
