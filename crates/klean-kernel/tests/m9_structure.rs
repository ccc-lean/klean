//! M9 结构测试：投影项（Proj）的 ι 归约、类型推导与结构 η。
//! 结构在核心层面是「单构造子、无索引」的归纳类型；
//! 投影是核心项 `Proj(结构名, 字段序号, e)`，η 是 defeq 的新规则。

use klean_kernel::defeq::{defeq, defeq_ctx};
use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::{check, infer, KernelError};
use klean_kernel::level::Level;
use klean_kernel::term::{
    lam_telescope, mk_app, open_pis, pi_telescope, subst_fvar, Term,
};
use klean_kernel::whnf::whnf;

fn c(name: &str) -> Term {
    Term::constant(name, Vec::new())
}

fn var(i: u32) -> Term {
    Term::Var(i)
}

fn proj(s: &str, i: u32, e: Term) -> Term {
    Term::proj(s, i, e)
}

fn sort1() -> Term {
    Term::sort(Level::succ(Level::Zero))
}

fn app(f: Term, a: Term) -> Term {
    Term::app(f, a)
}

/// 环境：
/// - Nat（归纳类型，zero/succ）
/// - Point : Sort 1，单构造子 Point.mk : Nat -> Nat -> Point
/// - Point.x / Point.y 投影（定义，值为 Proj）
fn env_point() -> Env {
    let mut env = Env::new();
    env.add_inductive(
        "Nat",
        sort1(),
        0,
        0,
        vec![
            ("Nat.zero", c("Nat")),
            ("Nat.succ", Term::pi("_", c("Nat"), c("Nat"))),
        ],
    )
    .unwrap();
    let nat = c("Nat");
    env.add_inductive(
        "Point",
        sort1(),
        0,
        0,
        vec![(
            "Point.mk",
            Term::pi("x", nat.clone(), Term::pi("y", nat, c("Point"))),
        )],
    )
    .unwrap();
    add_projections(&mut env, "Point", 2);
    env
}

/// 与 elaborator 生成投影定义相同的方式：由构造子类型推导字段望远镜。
/// 参数个数取自归纳类型声明本身（Point 有 0 个参数、2 个字段）。
fn add_projections(env: &mut Env, sname: &str, nfields: u32) {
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
                _ => panic!("构造子缺失"),
            };
            (cty, *num_levels, *num_params as usize)
        }
        _ => panic!("结构缺失"),
    };
    let mut fresh: u32 = 0;
    let (all, result) = open_pis(&cty, &mut fresh);
    let split = all.len() - nfields as usize;
    assert_eq!(split, num_params);
    let pbind = &all[..split];
    let fbind = &all[split..];
    for j in 0..nfields as usize {
        let pid = fresh;
        fresh += 1;
        let self_ty = result.clone();
        let mut body = fbind[j].2.clone();
        for (k, fb) in fbind.iter().enumerate().take(j) {
            body = subst_fvar(&body, fb.0, &Term::proj(sname, k as u32, Term::FVar(pid)));
        }
        let mut binders = pbind.to_vec();
        binders.push((pid, "self".into(), self_ty));
        let ty = pi_telescope(&binders, &body);
        let val = lam_telescope(&binders, &Term::proj(sname, j as u32, Term::FVar(pid)));
        let name = format!("{sname}.{}", fbind[j].1);
        env.add_definition(&name, ty, val, num_levels).unwrap();
    }
}

/// 依赖结构：Sig (A : Sort 1) (B : A -> Sort 1)，字段 fst : A、snd : B fst。
fn env_sig() -> Env {
    let mut env = Env::new();
    let ty = Term::pi(
        "A",
        sort1(),
        Term::pi("B", Term::pi("_", var(0), sort1()), sort1()),
    );
    let mk = Term::pi(
        "A",
        sort1(),
        Term::pi(
            "B",
            Term::pi("_", var(0), sort1()),
            Term::pi("fst", var(1), Term::pi("snd", app(var(1), var(0)), mk_app(c("Sig"), &[var(3), var(2)]))),
        ),
    );
    env.add_inductive("Sig", ty, 0, 2, vec![("Sig.mk", mk)]).unwrap();
    add_projections(&mut env, "Sig", 2);
    env
}

// ---------- ι：投影在构造子上计算 ----------

#[test]
fn proj_iota_reduces_on_ctor() {
    let env = env_point();
    let a = app(c("Nat.succ"), c("Nat.zero"));
    let b = c("Nat.zero");
    let pt = mk_app(c("Point.mk"), &[a.clone(), b.clone()]);
    assert!(defeq(&env, &proj("Point", 0, pt.clone()), &a));
    assert!(defeq(&env, &proj("Point", 1, pt), &b));
    // WHNF 直接归约
    let reduced = whnf(
        &env,
        &proj("Point", 0, mk_app(c("Point.mk"), &[c("Nat.zero"), c("Nat.zero")])),
    );
    assert_eq!(reduced, c("Nat.zero"));
}

#[test]
fn proj_stuck_on_neutral_but_typed() {
    let env = env_point();
    // 对变量投影不会归约，但类型可推导
    let ty = infer(&env, &[c("Point")], &proj("Point", 0, var(0))).unwrap();
    assert_eq!(ty, c("Nat"));
}

// ---------- infer：投影的类型 ----------

#[test]
fn proj_infers_field_type() {
    let env = env_point();
    let ty = infer(&env, &[c("Point")], &proj("Point", 1, var(0))).unwrap();
    assert_eq!(ty, c("Nat"));
}

#[test]
fn proj_rejects_wrong_structure() {
    let env = env_point();
    // 对 Nat 的值做 Point 投影：类型不匹配
    let err = infer(&env, &[c("Nat")], &proj("Point", 0, var(0))).unwrap_err();
    assert!(matches!(err, KernelError::InvalidInductive(_)));
}

#[test]
fn proj_rejects_out_of_range_field() {
    let env = env_point();
    let err = infer(&env, &[c("Point")], &proj("Point", 5, var(0))).unwrap_err();
    assert!(matches!(err, KernelError::InvalidInductive(_)));
}

#[test]
fn proj_on_dependent_structure() {
    let env = env_sig();
    // ctx = [A, B, self : Sig A B]；self.fst : A
    let ctx = vec![
        sort1(),
        Term::pi("_", var(0), sort1()),
        mk_app(c("Sig"), &[var(1), var(0)]),
    ];
    let ty_fst = infer(&env, &ctx, &proj("Sig", 0, var(0))).unwrap();
    assert_eq!(ty_fst, var(2));
    // self.snd : B (self.fst)
    let ty_snd = infer(&env, &ctx, &proj("Sig", 1, var(0))).unwrap();
    let expected = app(var(1), proj("Sig", 0, var(0)));
    assert_eq!(ty_snd, expected);
}

// ---------- η：p ≡ mk (p.x) (p.y) ----------

#[test]
fn structure_eta_holds() {
    let env = env_point();
    // 上下文 [p : Point]：p ≡ Point.mk (Point.x p) (Point.y p)
    let lhs = var(0);
    let rhs = mk_app(
        c("Point.mk"),
        &[proj("Point", 0, var(0)), proj("Point", 1, var(0))],
    );
    assert!(defeq_ctx(&env, &[c("Point")], &lhs, &rhs));
    assert!(defeq_ctx(&env, &[c("Point")], &rhs, &lhs));
}

/// Eq (α : Sort 1) (a : α) : (b : α) -> Sort 1，构造子 refl。
fn add_eq(env: &mut Env) {
    let eq_ty = Term::pi(
        "α",
        sort1(),
        Term::pi("a", var(0), Term::pi("_", var(1), sort1())),
    );
    let refl_ty = Term::pi(
        "α",
        sort1(),
        Term::pi(
            "a",
            var(0),
            mk_app(c("Eq"), &[var(1), var(0), var(0)]),
        ),
    );
    env.add_inductive("Eq", eq_ty, 0, 1, vec![("Eq.refl", refl_ty)])
        .unwrap();
}

#[test]
fn structure_eta_via_rfl_proof() {
    let mut env = env_point();
    add_eq(&mut env);
    // rfl 说明：∀ p : Point, Eq Point p (Point.mk (Point.x p) (Point.y p))
    let point_fields = || {
        mk_app(
            c("Point.mk"),
            &[proj("Point", 0, var(0)), proj("Point", 1, var(0))],
        )
    };
    let statement = Term::pi("p", c("Point"), mk_app(c("Eq"), &[c("Point"), var(0), point_fields()]));
    let proof = Term::lam("p", c("Point"), mk_app(c("Eq.refl"), &[c("Point"), point_fields()]));
    check(&env, &[], &proof, &statement).unwrap();
}

#[test]
fn no_eta_for_multi_ctor_types() {
    let mut env = env_point();
    env.add_inductive(
        "Bool",
        sort1(),
        0,
        0,
        vec![("Bool.false", c("Bool")), ("Bool.true", c("Bool"))],
    )
    .unwrap();
    // Bool 有两个构造子：b ≢ Bool.true 不成立
    assert!(!defeq_ctx(&env, &[c("Bool")], &var(0), &c("Bool.true")));
}

#[test]
fn no_eta_across_different_types() {
    let env = env_point();
    // x : Nat 与 Point.mk ... 不同型別，η 不得误判
    let rhs = mk_app(c("Point.mk"), &[c("Nat.zero"), c("Nat.zero")]);
    assert!(!defeq_ctx(&env, &[c("Nat")], &var(0), &rhs));
}

#[test]
fn eta_requires_correct_type() {
    let env = env_point();
    // p : Point 与 Nat.succ ... 不同型別
    let rhs = app(c("Nat.succ"), c("Nat.zero"));
    assert!(!defeq_ctx(&env, &[c("Point")], &var(0), &rhs));
}

#[test]
fn projections_are_checked_definitions() {
    let env = env_point();
    assert!(matches!(env.get("Point.x"), Some(Declaration::Definition { .. })));
    assert!(matches!(env.get("Point.y"), Some(Declaration::Definition { .. })));
}
