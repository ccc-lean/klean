//! M3 差分测试：klean 生成的 recursor 必须与 Lean 4.14.0 的 recursor 逐项一致。
//!
//! 黄金文件 tests/differential/golden.txt 由 tests/differential/Dump.lean 导出。
//! 两边都使用同一种规范格式：de Bruijn 索引、忽略绑定名，
//! 宇宙参数按角色记为 M（动机）与 Pi（归纳类型的第 i 个宇宙参数）。
//!
//! 为了让形状与 Lean 完全一致，这里的声明要与 Dump.lean 中的一一对应。
//! 注意 Eq 的结果宇宙为 Prop（Sort 0），Nat/Bool/Vec/FT 为 Type（Sort 1）。

use klean_kernel::env::{Declaration, Env};
use klean_kernel::infer::infer;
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
fn p(i: u32) -> Level {
    Level::Param(i)
}

// ---------- 规范格式（与 Dump.lean 的 serL/serE 一致） ----------

fn ser_level(l: &Level, k: u32) -> String {
    match l {
        Level::Zero => "0".into(),
        Level::Succ(x) => format!("(S {})", ser_level(x, k)),
        Level::Max(a, b) => format!("(max {} {})", ser_level(a, k), ser_level(b, k)),
        // 动机为 Param(0)，归纳类型的第 j 个宇宙参数为 Param(j+1)
        Level::Param(i) => {
            let _ = k;
            if *i == 0 {
                "M".into()
            } else {
                format!("P{}", i - 1)
            }
        }
    }
}

fn ser(t: &Term, k: u32) -> String {
    match t {
        Term::Var(i) => format!("#{i}"),
        Term::FVar(i) => panic!("差分测试中出现自由变量 {i}"),
        Term::Sort(l) => format!("(Sort {})", ser_level(l, k)),
        Term::Const(n, ls) => {
            let mut s = format!("({n}");
            for l in ls {
                s.push(' ');
                s.push_str(&ser_level(l, k));
            }
            s.push(')');
            s
        }
        Term::Pi(_, a, b) => format!("(Π {} {})", ser(a, k), ser(b, k)),
        Term::Lam(_, a, b) => format!("(λ {} {})", ser(a, k), ser(b, k)),
        Term::App(f, a) => format!("({} {})", ser(f, k), ser(a, k)),
        Term::Proj(..) => panic!("差分测试的 recursor 中不应出现投影"),
    }
}

/// 导出一个 recursor，格式与 Dump.lean 的输出逐行一致。
fn dump_rec(env: &Env, name: &str) -> String {
    let Some(Declaration::Recursor { ty, num_levels, rule }) = env.get(name) else {
        panic!("{name} 不是 recursor");
    };
    let k = num_levels - 1; // 仅用于一致性，序列化不再依赖它
    let mut out = format!("REC {name}\n");
    out += &format!(
        "params {} indices {} motives {} minors {}\n",
        rule.num_params, rule.num_indices, rule.num_motives, rule.num_minors
    );
    out += &format!("type {}\n", ser(ty, k));
    for r in &rule.rules {
        out += &format!("rule {} {} {}\n", r.ctor, r.num_fields, ser(&r.rhs, k));
    }
    out
}

/// 与 Dump.lean 中的声明形状一一对应。
fn lean_mirror_env() -> Env {
    let mut env = Env::new();

    // Nat : Type（Sort 1）
    let nat = || c("Nat");
    env.add_inductive(
        "Nat",
        sort_n(1),
        0,
        0,
        vec![
            ("Nat.zero", nat()),
            ("Nat.succ", Term::arrow(nat(), nat())),
        ],
    )
    .unwrap();

    // Bool : Type
    env.add_inductive(
        "Bool",
        sort_n(1),
        0,
        0,
        vec![("Bool.false", c("Bool")), ("Bool.true", c("Bool"))],
    )
    .unwrap();

    // Eq.{u} : {α : Sort u} → α → α → Prop，参数 α 与 a，索引 b
    // Prop 在 klean 中记为 Sort 0，结果宇宙不影响 recursor 的形状。
    let u = p(0);
    let eq_ty = Term::pi(
        "α",
        Term::sort(u.clone()),
        Term::pi("a", v(0), Term::pi("b", v(1), sort_n(0))),
    );
    let eq_refl_ty = Term::pi(
        "α",
        Term::sort(u.clone()),
        Term::pi(
            "a",
            v(0),
            app(cl("Eq", vec![u.clone()]), vec![v(1), v(0), v(0)]),
        ),
    );
    env.add_inductive("Eq", eq_ty, 1, 2, vec![("Eq.refl", eq_refl_ty)])
        .unwrap();

    // Vec.{u} (α : Type u) : Nat → Type u
    let type_u = Term::sort(Level::succ(p(0)));
    let vec_ty = Term::pi(
        "α",
        type_u.clone(),
        Term::pi("n", nat(), type_u.clone()),
    );
    let vec_of = |a: Term, n: Term| app(cl("Vec", vec![p(0)]), vec![a, n]);
    // nil : {α} → Vec α Nat.zero
    let nil_ty = Term::pi("α", type_u.clone(), vec_of(v(0), c("Nat.zero")));
    // cons : {α} → {n : Nat} → α → Vec α n → Vec α n.succ
    // 上下文依次为 α, n, a, v
    let cons_ty = Term::pi(
        "α",
        type_u.clone(),
        Term::pi(
            "n",
            nat(),
            Term::pi(
                "a",
                v(1),
                Term::pi(
                    "v",
                    vec_of(v(2), v(1)),
                    vec_of(v(3), Term::app(c("Nat.succ"), v(2))),
                ),
            ),
        ),
    );
    env.add_inductive(
        "Vec",
        vec_ty,
        1,
        1,
        vec![("Vec.nil", nil_ty), ("Vec.cons", cons_ty)],
    )
    .unwrap();

    // FT : Type，node : (Nat → FT) → FT。递归出现在函数的值域中。
    env.add_inductive(
        "FT",
        sort_n(1),
        0,
        0,
        vec![(
            "FT.node",
            Term::arrow(Term::arrow(nat(), c("FT")), c("FT")),
        )],
    )
    .unwrap();

    // List.{u} (α : Type u) : Type u，与 Lean 的 List 形状一致
    let list_ty = Term::pi("α", Term::sort(Level::succ(p(0))), Term::sort(Level::succ(p(0))));
    let list_of = |a: Term| app(cl("List", vec![p(0)]), vec![a]);
    let nil_ty = Term::pi("α", Term::sort(Level::succ(p(0))), list_of(v(0)));
    let cons_ty = Term::pi(
        "α",
        Term::sort(Level::succ(p(0))),
        Term::pi("head", v(0), Term::pi("tail", list_of(v(1)), list_of(v(2)))),
    );
    env.add_inductive("List", list_ty, 1, 1, vec![("List.nil", nil_ty), ("List.cons", cons_ty)])
        .unwrap();

    // Tree : Type，node : List Tree → Tree。嵌套：递归出现在 List 的参数中。
    env.add_inductive(
        "Tree",
        sort_n(1),
        0,
        0,
        vec![("Tree.node", Term::arrow(app(cl("List", vec![Level::Zero]), vec![c("Tree")]), c("Tree")))],
    )
    .unwrap();

    // Rose.{u} (α : Type u) : Type u，node : α → List (Rose α) → Rose α。带参数的嵌套。
    let rose_ty = Term::pi("α", Term::sort(Level::succ(p(0))), Term::sort(Level::succ(p(0))));
    let rose_of = |a: Term| app(cl("Rose", vec![p(0)]), vec![a]);
    // 上下文 [α, a, xs]
    let rose_node_ty = Term::pi(
        "α",
        Term::sort(Level::succ(p(0))),
        Term::pi(
            "a",
            v(0),
            Term::pi(
                "xs",
                app(cl("List", vec![p(0)]), vec![rose_of(v(1))]),
                rose_of(v(2)),
            ),
        ),
    );
    env.add_inductive("Rose", rose_ty, 1, 1, vec![("Rose.node", rose_node_ty)])
        .unwrap();

    // 互递归：Even : Type，Odd : Type
    env.add_inductives(
        0,
        0,
        vec![
            klean_kernel::inductive::IndSpec {
                name: "Even".into(),
                ty: sort_n(1),
                ctors: vec![
                    ("Even.zero".into(), c("Even")),
                    ("Even.succ".into(), Term::arrow(c("Odd"), c("Even"))),
                ],
            },
            klean_kernel::inductive::IndSpec {
                name: "Odd".into(),
                ty: sort_n(1),
                ctors: vec![("Odd.succ".into(), Term::arrow(c("Even"), c("Odd")))],
            },
        ],
    )
    .unwrap();

    // M9：结构（单构造子、无索引）——Point : Type、Pair.{u} : Type u
    env.add_inductive(
        "Point",
        sort_n(1),
        0,
        0,
        vec![(
            "Point.mk",
            Term::pi("x", nat(), Term::pi("y", nat(), c("Point"))),
        )],
    )
    .unwrap();
    let type_u = Term::sort(Level::succ(p(0)));
    let pair_ty = Term::pi(
        "α",
        type_u.clone(),
        Term::pi("β", type_u.clone(), Term::sort(Level::succ(p(0)))),
    );
    // 上下文：α, β, fst, snd
    let pair_mk = Term::pi(
        "α",
        type_u.clone(),
        Term::pi(
            "β",
            type_u.clone(),
            Term::pi("fst", v(1), Term::pi("snd", v(1), app(cl("Pair", vec![p(0)]), vec![v(3), v(2)]))),
        ),
    );
    env.add_inductive("Pair", pair_ty, 1, 2, vec![("Pair.mk", pair_mk)])
        .unwrap();

    env
}

/// 与 Dump.lean 中 #eval 的顺序一致。
const DUMP_ORDER: [&str; 13] = [
    "Nat.rec",
    "Bool.rec",
    "Eq.rec",
    "Vec.rec",
    "Tree.rec",
    "Tree.rec_1",
    "Rose.rec",
    "Rose.rec_1",
    "Even.rec",
    "Odd.rec",
    "FT.rec",
    "Point.rec",
    "Pair.rec",
];

#[test]
fn recursors_match_lean() {
    let env = lean_mirror_env();
    // 生成的 recursor 必须能推导类型（比对前先确认它是良型的）
    for r in DUMP_ORDER {
        let n = match env.get(r) {
            Some(Declaration::Recursor { num_levels, .. }) => *num_levels as usize,
            _ => panic!("{r} 缺失"),
        };
        infer(&env, &[], &cl(r, vec![Level::Zero; n])).expect("recursor 类型应可推导");
    }
    let mut got = String::new();
    for r in DUMP_ORDER {
        got += &dump_rec(&env, r);
    }
    let golden = include_str!("../../../tests/differential/golden.txt");
    if got != golden {
        // 逐行给出第一处差异，便于定位
        for (i, (g, l)) in got.lines().zip(golden.lines()).enumerate() {
            if g != l {
                panic!("第 {} 行不一致\n  klean: {g}\n  lean : {l}", i + 1);
            }
        }
        panic!(
            "行数不一致：klean {} 行，lean {} 行",
            got.lines().count(),
            golden.lines().count()
        );
    }
}
