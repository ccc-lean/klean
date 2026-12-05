//! 宇宙层级。Predicative：没有 impredicative Prop。

use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    /// 宇宙参数，以索引表示
    Param(u32),
}

impl Level {
    pub fn succ(l: Level) -> Level {
        Level::Succ(Rc::new(l))
    }

    pub fn max(a: Level, b: Level) -> Level {
        Level::Max(Rc::new(a), Rc::new(b))
    }

    /// 标准形：常数底数 + 每个参数的最大偏移。
    pub fn normalize(&self) -> Normal {
        let mut out = Normal::default();
        collect(self, 0, &mut out);
        out
    }

    /// 将宇宙参数代入 ps[i]。未提供的参数保持不变，由调用端检查。
    pub fn instantiate(&self, ps: &[Level]) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Succ(l) => Level::succ(l.instantiate(ps)),
            Level::Max(a, b) => Level::max(a.instantiate(ps), b.instantiate(ps)),
            Level::Param(i) => ps.get(*i as usize).cloned().unwrap_or(Level::Param(*i)),
        }
    }

    /// 出现的最大参数索引。None 表示不含参数。
    pub fn max_param(&self) -> Option<u32> {
        match self {
            Level::Zero => None,
            Level::Succ(l) => l.max_param(),
            Level::Max(a, b) => a.max_param().max(b.max_param()),
            Level::Param(p) => Some(*p),
        }
    }

    /// self ≤ other 对所有参数取值（自然数）都成立。
    pub fn leq(&self, other: &Level) -> bool {
        self.normalize().leq(&other.normalize())
    }
}

/// 形如 max(base, p_1 + o_1, ..., p_k + o_k) 的标准形。
#[derive(Default, Debug, PartialEq, Eq, Clone)]
pub struct Normal {
    pub base: u32,
    /// (参数索引, 偏移量)，每个参数只保留最大偏移
    pub params: Vec<(u32, u32)>,
}

impl Normal {
    /// 精确判定：对所有参数取值，self(v) ≤ other(v)。
    ///
    /// 推导：
    /// - self 的常数项 c 必须不超过 other 在全零赋值下的值（other 单调，全零最小）。
    /// - self 的 p+o 项：令 p 趋于无穷而其余为零，other 必须含有参数 p 且偏移 ≥ o。
    fn leq(&self, other: &Normal) -> bool {
        let other_at_zero = other
            .params
            .iter()
            .map(|&(_, r)| r)
            .fold(other.base, u32::max);
        if self.base > other_at_zero {
            return false;
        }
        self.params.iter().all(|&(p, o)| {
            other
                .params
                .iter()
                .any(|&(q, r)| q == p && r >= o)
        })
    }
}

fn collect(l: &Level, offset: u32, out: &mut Normal) {
    match l {
        Level::Zero => out.base = out.base.max(offset),
        Level::Succ(inner) => collect(inner, offset + 1, out),
        Level::Max(a, b) => {
            collect(a, offset, out);
            collect(b, offset, out);
        }
        Level::Param(p) => match out.params.iter_mut().find(|(q, _)| q == p) {
            Some((_, o)) => *o = (*o).max(offset),
            None => out.params.push((*p, offset)),
        },
    }
}
