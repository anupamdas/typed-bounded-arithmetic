//! Multivariate polynomial size and work-cost bounds matching Theorem 2.11 in `Semantics.v`.

use std::collections::BTreeMap;
use std::fmt;

use crate::kernel::terms::KTm;
use crate::semantics::eval::{default_val, val_size};

/// Multivariate polynomial over non-negative integer size variables (`Semantics.mpoly`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MPoly {
    Const(usize),
    Var(usize),
    Add(Box<MPoly>, Box<MPoly>),
    Mul(Box<MPoly>, Box<MPoly>),
}

impl MPoly {
    pub fn c(n: usize) -> Self {
        MPoly::Const(n)
    }

    pub fn v(i: usize) -> Self {
        MPoly::Var(i)
    }

    pub fn add(a: MPoly, b: MPoly) -> Self {
        MPoly::Add(Box::new(a), Box::new(b))
    }

    pub fn mul(a: MPoly, b: MPoly) -> Self {
        MPoly::Mul(Box::new(a), Box::new(b))
    }
}

/// Evaluate `poly` on input constructor sizes `sizes` (`Semantics.eval_mpoly`).
pub fn eval_mpoly(sizes: &[usize], poly: &MPoly) -> usize {
    match poly {
        MPoly::Const(c) => *c,
        MPoly::Var(i) => sizes.get(*i).copied().unwrap_or(0),
        MPoly::Add(a, b) => eval_mpoly(sizes, a).saturating_add(eval_mpoly(sizes, b)),
        MPoly::Mul(a, b) => eval_mpoly(sizes, a).saturating_mul(eval_mpoly(sizes, b)),
    }
}

/// Substitute variable `0` by `q` and decrement remaining variables (`Semantics.mpoly_bind0`).
pub fn mpoly_bind0(q: &MPoly, p: &MPoly) -> MPoly {
    match p {
        MPoly::Const(c) => MPoly::Const(*c),
        MPoly::Var(0) => q.clone(),
        MPoly::Var(i) => MPoly::Var(i - 1),
        MPoly::Add(a, b) => MPoly::add(mpoly_bind0(q, a), mpoly_bind0(q, b)),
        MPoly::Mul(a, b) => MPoly::mul(mpoly_bind0(q, a), mpoly_bind0(q, b)),
    }
}

/// Bounding polynomial for constructor size `|eval_ktm eta t|` (`Semantics.size_poly`).
pub fn size_poly(tm: &KTm) -> MPoly {
    fn sum_branches(pv: &MPoly, bs: &[KTm]) -> MPoly {
        match bs.split_first() {
            None => MPoly::c(1),
            Some((b, rest)) => MPoly::add(mpoly_bind0(pv, &size_poly(b)), sum_branches(pv, rest)),
        }
    }

    match tm {
        KTm::Var(x) => MPoly::v(*x),
        KTm::Absurd(_, _) | KTm::Unit => MPoly::c(1),
        KTm::Pair(s1, t1) => MPoly::add(MPoly::c(1), MPoly::add(size_poly(s1), size_poly(t1))),
        KTm::Fst(r) | KTm::Snd(r) | KTm::Out(r) => size_poly(r),
        KTm::Inl(_, _, s0) | KTm::Inr(_, _, s0) | KTm::In(_, s0) => {
            MPoly::add(MPoly::c(1), size_poly(s0))
        }
        KTm::Case(r, u, v) => {
            let pr = size_poly(r);
            MPoly::add(
                MPoly::c(1),
                MPoly::add(
                    mpoly_bind0(&pr, &size_poly(u)),
                    mpoly_bind0(&pr, &size_poly(v)),
                ),
            )
        }
        KTm::Map { arg, branches, .. } => {
            let pv = size_poly(arg);
            MPoly::mul(pv.clone(), sum_branches(&pv, branches))
        }
        KTm::Norm(t0) => MPoly::add(MPoly::mul(MPoly::c(2), size_poly(t0)), MPoly::c(3)),
        KTm::Add(m, n) => MPoly::add(MPoly::add(size_poly(m), size_poly(n)), MPoly::c(3)),
        KTm::Mul(m, n) => MPoly::add(MPoly::mul(size_poly(m), size_poly(n)), MPoly::c(3)),
        KTm::Iter {
            target_ty, bound, ..
        } => MPoly::add(size_poly(bound), MPoly::c(val_size(&default_val(target_ty)))),
    }
}

/// Bounding polynomial for evaluation step work `eval_cost eta t` (`Semantics.cost_poly`).
pub fn cost_poly(tm: &KTm) -> MPoly {
    fn sum_branch_costs(pv: &MPoly, bs: &[KTm]) -> MPoly {
        match bs.split_first() {
            None => MPoly::c(1),
            Some((b, rest)) => {
                MPoly::add(mpoly_bind0(pv, &cost_poly(b)), sum_branch_costs(pv, rest))
            }
        }
    }

    match tm {
        KTm::Var(_) | KTm::Unit | KTm::Absurd(_, _) => MPoly::c(1),
        KTm::Pair(s1, t1) => MPoly::add(MPoly::c(1), MPoly::add(cost_poly(s1), cost_poly(t1))),
        KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r) => MPoly::add(MPoly::c(1), cost_poly(r)),
        KTm::Case(r, u, v) => {
            let pr = size_poly(r);
            MPoly::add(
                MPoly::c(1),
                MPoly::add(
                    cost_poly(r),
                    MPoly::add(
                        mpoly_bind0(&pr, &cost_poly(u)),
                        mpoly_bind0(&pr, &cost_poly(v)),
                    ),
                ),
            )
        }
        KTm::Map { arg, branches, .. } => {
            let pv = size_poly(arg);
            MPoly::add(
                MPoly::c(1),
                MPoly::add(
                    cost_poly(arg),
                    MPoly::mul(
                        pv.clone(),
                        MPoly::add(MPoly::c(1), sum_branch_costs(&pv, branches)),
                    ),
                ),
            )
        }
        KTm::Norm(t0) => MPoly::add(MPoly::c(1), MPoly::add(cost_poly(t0), size_poly(t0))),
        KTm::Add(m, n) => MPoly::add(
            MPoly::c(1),
            MPoly::add(
                MPoly::add(cost_poly(m), cost_poly(n)),
                MPoly::add(size_poly(m), size_poly(n)),
            ),
        ),
        KTm::Mul(m, n) => MPoly::add(
            MPoly::c(1),
            MPoly::add(
                MPoly::add(cost_poly(m), cost_poly(n)),
                MPoly::mul(size_poly(m), size_poly(n)),
            ),
        ),
        KTm::Iter {
            target_ty,
            scrut,
            step,
            bound,
            ..
        } => {
            let pu = size_poly(scrut);
            let c0 = MPoly::add(size_poly(bound), MPoly::c(val_size(&default_val(target_ty))));
            let pz = MPoly::mul(pu.clone(), MPoly::add(MPoly::c(1), MPoly::add(pu.clone(), c0)));
            let step_k = MPoly::add(
                mpoly_bind0(&pz, &cost_poly(step)),
                mpoly_bind0(&pz, &size_poly(step)),
            );
            MPoly::add(
                MPoly::c(1),
                MPoly::add(
                    MPoly::add(cost_poly(scrut), cost_poly(bound)),
                    MPoly::mul(pu, MPoly::add(MPoly::c(3), step_k)),
                ),
            )
        }
    }
}

/// Expand `MPoly` into canonical sum-of-monomials: map from sorted `(var_idx, power)` list to coefficient.
pub fn expand_monomials(p: &MPoly) -> BTreeMap<Vec<(usize, usize)>, usize> {
    match p {
        MPoly::Const(0) => BTreeMap::new(),
        MPoly::Const(c) => {
            let mut m = BTreeMap::new();
            m.insert(Vec::new(), *c);
            m
        }
        MPoly::Var(i) => {
            let mut m = BTreeMap::new();
            m.insert(vec![(*i, 1)], 1);
            m
        }
        MPoly::Add(a, b) => {
            let mut acc = expand_monomials(a);
            for (k, v) in expand_monomials(b) {
                let slot = acc.entry(k).or_insert(0);
                *slot = (*slot).saturating_add(v);
            }
            acc.retain(|_, v| *v > 0);
            acc
        }
        MPoly::Mul(a, b) => {
            let ma = expand_monomials(a);
            let mb = expand_monomials(b);
            let mut acc: BTreeMap<Vec<(usize, usize)>, usize> = BTreeMap::new();
            for (ka, va) in &ma {
                for (kb, vb) in &mb {
                    let key = mul_mono(ka, kb);
                    let prod = va.saturating_mul(*vb);
                    let slot = acc.entry(key).or_insert(0);
                    *slot = (*slot).saturating_add(prod);
                }
            }
            acc.retain(|_, v| *v > 0);
            acc
        }
    }
}

fn mul_mono(a: &[(usize, usize)], b: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut map: BTreeMap<usize, usize> = BTreeMap::new();
    for &(v, p) in a.iter().chain(b.iter()) {
        *map.entry(v).or_insert(0) += p;
    }
    map.into_iter().filter(|(_, p)| *p > 0).collect()
}

/// Format an `MPoly` as a simplified human-readable polynomial using `param_names` when present.
pub fn format_mpoly_named(p: &MPoly, param_names: &[String]) -> String {
    let monos = expand_monomials(p);
    if monos.is_empty() {
        return "0".to_string();
    }
    let mut terms = Vec::with_capacity(monos.len());
    for (vars, coeff) in monos {
        if vars.is_empty() {
            terms.push(coeff.to_string());
        } else {
            let mut var_parts = Vec::with_capacity(vars.len());
            for (v, pow) in vars {
                let label = match param_names.get(v) {
                    Some(name) if !name.is_empty() => name.clone(),
                    _ => format!("x_{}", v),
                };
                if pow == 1 {
                    var_parts.push(format!("|{}|", label));
                } else {
                    var_parts.push(format!("|{}|^{}", label, pow));
                }
            }
            let mono_str = var_parts.join("*");
            if coeff == 1 {
                terms.push(mono_str);
            } else {
                terms.push(format!("{}*{}", coeff, mono_str));
            }
        }
    }
    terms.join(" + ")
}

/// Format an `MPoly` as a simplified human-readable polynomial in `|x_0|, |x_1|, ...`.
pub fn format_mpoly(p: &MPoly) -> String {
    format_mpoly_named(p, &[])
}

impl fmt::Display for MPoly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", format_mpoly(self))
    }
}
