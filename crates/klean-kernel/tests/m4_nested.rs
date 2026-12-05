//! M4 测试：嵌套与互递归的归纳类型。
//! 差分测试已确认 recursor 的形状与 Lean 一致；这里验证它们的计算行为与拒绝条件。

use klean_kernel::defeq::defeq;
use klean_kernel::env::Env;
use klean_kernel::infer::{check, infer, KernelError};
use klean_kernel::inductive::IndSpec;
use klean_kernel::level::Level;
use klean_kernel::term::Term;

fn c(n: &str) -> Term {
    Term::constant(n, vec![])
}
fn cl(n: &str, ls: Vec<Level>) -> Term {
    Term::constant(n, ls)
}
fn v(i: u32) -> Term {
    Term::var(i)
}
fn app(f: Term, args: Vec<Term>) -> Term {
    args.into_iter().fold(f, Term::app)
}
fn sort_n(n: u32) -> Term {
    let mut l = Level::Zero;
    for _ in 0..n {
        l = Level::succ(l);
    }
    Term::sort(l)
}
fn zero_l() -> Vec<Level> {
    vec![Level::Zero]
}
fn nat() -> Term {
    c("Nat")
}
fn zero() -> Term {
    c("Nat.zero")
}
fn succ(t: Term) -> Term {
    app(c("Nat.succ"), vec![t])
}
/// List Tree（List 在 Type 0 上）
fn list_of(a: Term) -> Term {
    app(cl("List", zero_l()), vec![a])
}

/// Nat、List（Type 0 上的多态列表）。与差分测试中的声明形状一致。
fn env_base() -> Env {
    let mut env = Env::new();
    env.add_inductive(
        "Nat",
        sort_n(1),
        0,
        0,
        vec![("Nat.zero", nat()), ("Nat.succ", Term::arrow(nat(), nat()))],
    )
    .unwrap();
    // List.{u} (α : Type u) : Type u，这里只需要 u = 0 的实例
    let t = sort_n(1);
    let nil_ty = Term::pi("α", t.clone(), app(cl("List", vec![Level::Param(0)]), vec![v(0)]));
    let cons_ty = Term::pi(
        "α",
        t.clone(),
        Term::pi(
            "head",
            v(0),
            Term::pi(
                "tail",
                app(cl("List", vec![Level::Param(0)]), vec![v(1)]),
                app(cl("List", vec![Level::Param(0)]), vec![v(2)]),
            ),
        ),
    );
    let list_ty = Term::pi("α", t.clone(), t.clone());
    env.add_inductive(
        "List",
        list_ty,
        1,
        1,
        vec![("List.nil", nil_ty), ("List.cons", cons_ty)],
    )
    .unwrap();
    env
}

/// Tree : Type，node : List Tree → Tree
fn env_tree() -> Env {
    let mut env = env_base();
    env.add_inductive(
        "Tree",
        sort_n(1),
        0,
        0,
        vec![("Tree.node", Term::arrow(list_of(c("Tree")), c("Tree")))],
    )
    .unwrap();
    env
}

#[test]
fn nested_recursors_are_typed() {
    let env = env_tree();
    let one = vec![Level::succ(Level::Zero)];
    assert!(infer(&env, &[], &cl("Tree.rec", one.clone())).is_ok());
    assert!(infer(&env, &[], &cl("Tree.rec_1", one)).is_ok());
}

/// 用常值动机计算：Tree.rec_1 作用在 List 上。
/// 动机：Tree 与 List Tree 都映到 Nat，节点映到 1，nil 映到 0，cons 映到 1 + 尾部的值。
fn nested_motives_and_minors() -> (Term, Term, Term, Term, Term) {
    let tree_motive = Term::lam("_", c("Tree"), nat());
    let list_motive = Term::lam("_", list_of(c("Tree")), nat());
    // 节点：λ (a : List Tree) (ih : Nat), 1
    let minor_node = Term::lam("a", list_of(c("Tree")), Term::lam("ih", nat(), succ(zero())));
    // nil：0
    let minor_nil = zero();
    // cons：λ (h : Tree) (t : List Tree) (ih1 : Nat) (ih2 : Nat), 1 + ih2
    let minor_cons = Term::lam(
        "h",
        c("Tree"),
        Term::lam(
            "t",
            list_of(c("Tree")),
            Term::lam("ih1", nat(), Term::lam("ih2", nat(), succ(v(0)))),
        ),
    );
    (tree_motive, list_motive, minor_node, minor_nil, minor_cons)
}

fn tree_rec_1(
    tm: Term,
    lm: Term,
    mnode: Term,
    mnil: Term,
    mcons: Term,
    major: Term,
) -> Term {
    // rec_1 的参数顺序：motive(Tree), motive(List), minors (node, nil, cons), 索引（无）, 主要前提
    app(
        cl("Tree.rec_1", vec![Level::succ(Level::Zero)]),
        vec![tm, lm, mnode, mnil, mcons, major],
    )
}

#[test]
fn iota_on_nested_nil() {
    // Tree.rec_1 ... (List.nil Tree) ≡ 0
    let env = env_tree();
    let (tm, lm, mnode, mnil, mcons) = nested_motives_and_minors();
    let nil = app(cl("List.nil", zero_l()), vec![c("Tree")]);
    let t = tree_rec_1(tm, lm, mnode, mnil, mcons, nil);
    assert!(defeq(&env, &t, &zero()));
}

#[test]
fn iota_on_nested_cons_uses_the_tail_recursively() {
    // Tree.rec_1 ... (List.cons Tree (Tree.node nil) nil) ≡ 1 + 0 = 1
    let env = env_tree();
    let (tm, lm, mnode, mnil, mcons) = nested_motives_and_minors();
    let nil = app(cl("List.nil", zero_l()), vec![c("Tree")]);
    let tree = app(c("Tree.node"), vec![nil.clone()]);
    let list = app(cl("List.cons", zero_l()), vec![c("Tree"), tree, nil]);
    let t = tree_rec_1(tm, lm, mnode, mnil, mcons, list);
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn iota_on_main_type_through_nested_motive() {
    // Tree.rec 作用在 Tree.node nil 上：节点的小前提使用 List 动机的结果（这里为 0）
    let env = env_tree();
    let (tm, lm, mnode, mnil, mcons) = nested_motives_and_minors();
    let nil = app(cl("List.nil", zero_l()), vec![c("Tree")]);
    let tree = app(c("Tree.node"), vec![nil]);
    let t = app(
        cl("Tree.rec", vec![Level::succ(Level::Zero)]),
        vec![tm, lm, mnode, mnil, mcons, tree],
    );
    // node 的小前提：λ a ih, 1，与 ih 无关，因此结果为 1
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn well_typed_use_of_nested_recursor() {
    // 用 Tree.rec_1 证明一个小定理的类型检查：对任意 List Tree 的元素，动机给出 Nat
    let env = env_tree();
    let (tm, lm, mnode, mnil, mcons) = nested_motives_and_minors();
    let nil = app(cl("List.nil", zero_l()), vec![c("Tree")]);
    let t = tree_rec_1(tm, lm, mnode, mnil, mcons, nil);
    check(&env, &[], &t, &nat()).unwrap();
}

#[test]
fn nested_non_positive_rejected() {
    // Bad.mk : List (Bad → Nat) → Bad。Bad 出现在函数的参数域中，必须拒绝。
    let mut env = env_base();
    let r = env.add_inductive(
        "Bad",
        sort_n(1),
        0,
        0,
        vec![(
            "Bad.mk",
            Term::arrow(list_of(Term::arrow(c("Bad"), nat())), c("Bad")),
        )],
    );
    assert!(matches!(r, Err(KernelError::NotPositive(_))), "{r:?}");
    assert!(env.get("Bad").is_none());
}

#[test]
fn nested_occurrence_depending_on_a_field_rejected() {
    // Dep : Π (n : Nat) (X : Type 0), Type 0 := λ n X, X
    // Bad3.mk : Π (n : Nat), List (Dep n Bad3) → Bad3
    // 嵌套参数 Dep n Bad3 既依赖字段 n，又提到了 Bad3，Lean 与这里都不支持，必须拒绝。
    let mut env = env_base();
    let dep_ty = Term::pi("n", nat(), Term::pi("X", sort_n(1), sort_n(1)));
    let dep_val = Term::lam("n", nat(), Term::lam("X", sort_n(1), v(0)));
    env.add_definition("Dep", dep_ty, dep_val, 0).unwrap();
    let list_field = app(
        cl("List", zero_l()),
        vec![app(c("Dep"), vec![v(0), c("Bad3")])],
    );
    let ctor_ty = Term::pi("n", nat(), Term::pi("xs", list_field, c("Bad3")));
    let r = env.add_inductive("Bad3", sort_n(1), 0, 0, vec![("Bad3.mk", ctor_ty)]);
    assert!(matches!(r, Err(KernelError::InvalidInductive(_))), "{r:?}");
    assert!(env.get("Bad3").is_none());
}

#[test]
fn mutual_inductive_iota() {
    // Even : Type, Odd : Type。Odd.rec 作用在 Odd.succ Even.zero 上。
    let mut env = env_base();
    env.add_inductives(
        0,
        0,
        vec![
            IndSpec {
                name: "Even".into(),
                ty: sort_n(1),
                ctors: vec![
                    ("Even.zero".into(), c("Even")),
                    ("Even.succ".into(), Term::arrow(c("Odd"), c("Even"))),
                ],
            },
            IndSpec {
                name: "Odd".into(),
                ty: sort_n(1),
                ctors: vec![("Odd.succ".into(), Term::arrow(c("Even"), c("Odd")))],
            },
        ],
    )
    .unwrap();

    let one = vec![Level::succ(Level::Zero)];
    // 动机都映到 Nat；Even.zero ↦ 0；Even.succ 的小前提 λ o ih, ih（取子项的值）；
    // Odd.succ 的小前提 λ e ih, 1 + ih
    let m_e = Term::lam("_", c("Even"), nat());
    let m_o = Term::lam("_", c("Odd"), nat());
    let mz = zero();
    let ms = Term::lam("o", c("Odd"), Term::lam("ih", nat(), v(0)));
    let mos = Term::lam("e", c("Even"), Term::lam("ih", nat(), succ(v(0))));
    let major = app(c("Odd.succ"), vec![c("Even.zero")]);
    let t = app(cl("Odd.rec", one), vec![m_e, m_o, mz, ms, mos, major]);
    // Odd.succ Even.zero ↦ 1 + (Even.rec ... Even.zero) = 1 + 0 = 1
    assert!(defeq(&env, &t, &succ(zero())));
}

#[test]
fn mutual_group_rejects_mismatched_universe() {
    // Even : Type（结果宇宙 1），Odd : Sort 0（结果宇宙 0）。同一个族的结果宇宙必须一致，应拒绝。
    let mut env = env_base();
    let r = env.add_inductives(
        0,
        0,
        vec![
            IndSpec {
                name: "Even".into(),
                ty: sort_n(1),
                ctors: vec![("Even.mk".into(), Term::arrow(c("Odd"), c("Even")))],
            },
            IndSpec {
                name: "Odd".into(),
                ty: sort_n(0),
                ctors: vec![],
            },
        ],
    );
    assert!(r.is_err(), "{r:?}");
}

#[test]
fn nested_negative_argument_isolated() {
    // Bad6.mk : List (Bad6 → Bad6) → Bad6
    // 嵌套成员 List (Bad6 → Bad6) 的构造子 cons 的头字段是 Bad6 → Bad6，
    // Bad6 出现在函数参数的域中（负性）。结果类型恰好是 Bad6，
    // 因此只有"参数域不能含成员"这条规则能拒绝它。
    let mut env = env_base();
    let field = list_of(Term::arrow(c("Bad6"), c("Bad6")));
    let r = env.add_inductive(
        "Bad6",
        sort_n(1),
        0,
        0,
        vec![("Bad6.mk", Term::arrow(field, c("Bad6")))],
    );
    assert!(matches!(r, Err(KernelError::NotPositive(_))), "{r:?}");
    assert!(env.get("Bad6").is_none());
}
