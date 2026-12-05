//! 全局环境。声明只能经过检查后进入环境，核心不信任任何未检查的声明。
//!
//! 公理白名单：只有事先批准的公理可以被声明，且声明时的类型必须与批准的陈述一致。
//! 每个声明都记录它传递依赖的公理，因此可以检查一个定理究竟依赖了哪些公理。

use crate::defeq::defeq;
use crate::inductive::IndSpec;
use crate::infer::{check, ensure_sort, KernelError};
use crate::term::{Name, Term};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Declaration {
    /// 公理。只能由白名单中的批准陈述实例化。
    Axiom { ty: Term, num_levels: u32 },
    /// 定义（δ 归约可展开）
    Definition { ty: Term, value: Term, num_levels: u32 },
    /// 归纳类型。ty = Π params, Π indices, Sort u
    Inductive {
        ty: Term,
        num_levels: u32,
        num_params: u32,
        num_indices: u32,
        ctors: Vec<Name>,
    },
    /// 构造子。ty = Π params, Π fields, I params indices
    Constructor {
        ty: Term,
        num_levels: u32,
        induct: Name,
        num_params: u32,
        num_fields: u32,
    },
    /// recursor。ι 归约依赖 rule。
    Recursor { ty: Term, num_levels: u32, rule: RecRule },
}

impl Declaration {
    pub fn ty(&self) -> &Term {
        match self {
            Declaration::Axiom { ty, .. }
            | Declaration::Definition { ty, .. }
            | Declaration::Inductive { ty, .. }
            | Declaration::Constructor { ty, .. }
            | Declaration::Recursor { ty, .. } => ty,
        }
    }

    pub fn num_levels(&self) -> u32 {
        match self {
            Declaration::Axiom { num_levels, .. }
            | Declaration::Definition { num_levels, .. }
            | Declaration::Inductive { num_levels, .. }
            | Declaration::Constructor { num_levels, .. }
            | Declaration::Recursor { num_levels, .. } => *num_levels,
        }
    }

    /// 声明中所有需要检查依赖的项。
    fn terms(&self) -> Vec<&Term> {
        match self {
            Declaration::Axiom { ty, .. }
            | Declaration::Inductive { ty, .. }
            | Declaration::Constructor { ty, .. } => vec![ty],
            Declaration::Definition { ty, value, .. } => vec![ty, value],
            Declaration::Recursor { ty, rule, .. } => {
                let mut v = vec![ty];
                v.extend(rule.rules.iter().map(|r| &r.rhs));
                v
            }
        }
    }
}

/// recursor 的 ι 规则所需的信息。
#[derive(Clone, Debug)]
pub struct RecRule {
    pub num_params: u32,
    /// 族中动机的个数（互递归与嵌套时大于 1）
    pub num_motives: u32,
    pub num_minors: u32,
    pub num_indices: u32,
    pub rules: Vec<IotaRule>,
}

/// 对每个构造子：rec params motive minors (ctor params fields) ⇒ rhs params motive minors fields
#[derive(Clone, Debug)]
pub struct IotaRule {
    pub ctor: Name,
    pub num_fields: u32,
    pub rhs: Term,
}

#[derive(Clone, Default)]
pub struct Env {
    decls: HashMap<Name, Declaration>,
    /// 批准的公理：名称 → (陈述, 宇宙参数个数)。只有这里的公理能被声明。
    approved: HashMap<Name, (Term, u32)>,
    /// 每个声明传递依赖的公理集合。
    deps: HashMap<Name, BTreeSet<Name>>,
}

impl Env {
    /// 空环境：没有任何批准的公理。
    pub fn new() -> Self {
        Self::default()
    }

    /// 批准一条公理的陈述。这是环境的可信配置，证明代码不应调用它。
    pub fn approve_axiom(&mut self, name: &str, ty: Term, num_levels: u32) -> Result<(), KernelError> {
        let key: Name = Rc::from(name);
        if self.approved.contains_key(&key) {
            return Err(KernelError::AxiomAlreadyApproved(name.to_string()));
        }
        check_header(&ty, num_levels)?;
        ensure_sort(self, &[], &ty)?;
        self.approved.insert(key, (ty, num_levels));
        Ok(())
    }

    /// 声明一个公理。它必须已批准，且类型与批准的陈述定义等值。
    pub fn add_axiom(&mut self, name: &str, ty: Term, num_levels: u32) -> Result<(), KernelError> {
        let (approved_ty, approved_levels) = match self.approved.get(name) {
            Some(entry) => entry.clone(),
            None => return Err(KernelError::UnapprovedAxiom(name.to_string())),
        };
        if approved_levels != num_levels || !defeq(self, &ty, &approved_ty) {
            return Err(KernelError::AxiomStatementMismatch(name.to_string()));
        }
        self.insert(name, Declaration::Axiom { ty: approved_ty, num_levels })
    }

    /// 加入定义：检查类型合法，且值的类型与声明一致。
    pub fn add_definition(
        &mut self,
        name: &str,
        ty: Term,
        value: Term,
        num_levels: u32,
    ) -> Result<(), KernelError> {
        check_header(&ty, num_levels)?;
        check_header(&value, num_levels)?;
        ensure_sort(self, &[], &ty)?;
        check(self, &[], &value, &ty)?;
        self.insert(name, Declaration::Definition { ty, value, num_levels })
    }

    /// 加入归纳类型及其构造子、recursor。失败时环境保持不变。
    pub fn add_inductive(
        &mut self,
        name: &str,
        ty: Term,
        num_levels: u32,
        num_params: u32,
        ctors: Vec<(&str, Term)>,
    ) -> Result<(), KernelError> {
        let spec = IndSpec {
            name: name.to_string(),
            ty,
            ctors: ctors.into_iter().map(|(n, t)| (n.to_string(), t)).collect(),
        };
        crate::inductive::add_inductives(self, num_levels, num_params, vec![spec])
    }

    /// 加入一个归纳类型族（互递归）。嵌套出现会被自动识别。失败时环境保持不变。
    pub fn add_inductives(
        &mut self,
        num_levels: u32,
        num_params: u32,
        specs: Vec<IndSpec>,
    ) -> Result<(), KernelError> {
        crate::inductive::add_inductives(self, num_levels, num_params, specs)
    }

    /// 一个声明传递依赖的公理（已排序）。None 表示该名称不存在。
    pub fn axioms_of(&self, name: &str) -> Option<Vec<Name>> {
        self.deps.get(name).map(|s| s.iter().cloned().collect())
    }

    pub(crate) fn insert(&mut self, name: &str, decl: Declaration) -> Result<(), KernelError> {
        let key: Name = Rc::from(name);
        if self.decls.contains_key(&key) {
            return Err(KernelError::DuplicateDecl(name.to_string()));
        }
        let mut used: BTreeSet<Name> = BTreeSet::new();
        if let Declaration::Axiom { .. } = decl {
            used.insert(key.clone());
        }
        for t in decl.terms() {
            collect_axioms(t, self, &mut used);
        }
        self.deps.insert(key.clone(), used);
        self.decls.insert(key, decl);
        Ok(())
    }

    pub fn get(&self, name: &str) -> Option<&Declaration> {
        self.decls.get(name)
    }
}

/// 收集项中出现的常数所依赖的公理。
fn collect_axioms(t: &Term, env: &Env, out: &mut BTreeSet<Name>) {
    match t {
        Term::Const(n, _) => {
            if let Some(Declaration::Axiom { .. }) = env.decls.get(n) {
                out.insert(n.clone());
            } else if let Some(ds) = env.deps.get(n) {
                out.extend(ds.iter().cloned());
            }
        }
        Term::Var(_) | Term::FVar(_) | Term::Sort(_) => {}
        Term::Pi(_, a, b) | Term::Lam(_, a, b) => {
            collect_axioms(a, env, out);
            collect_axioms(b, env, out);
        }
        Term::Proj(_, _, e) => collect_axioms(e, env, out),
        Term::App(f, a) => {
            collect_axioms(f, env, out);
            collect_axioms(a, env, out);
        }
    }
}

/// 声明中的宇宙参数必须都在 num_levels 之内。
pub(crate) fn check_header(t: &Term, num_levels: u32) -> Result<(), KernelError> {
    match t.max_level_param() {
        Some(p) if p >= num_levels => Err(KernelError::UnboundLevelParam(p)),
        _ => Ok(()),
    }
}
