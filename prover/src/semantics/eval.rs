//! Standard-model semantics and Cobham cost model (`Semantics.v`).

use crate::kernel::formulas::{is_delta0, KFm};
use crate::kernel::terms::{def_ktm, infer_ktype, ktm_eq_erased, uses_var, KTm};
use crate::kernel::types::{is_closed, ty_n1, ty_two, unfold_mu, wf_ty, Ty};
use std::fmt;

/// Runtime values in the standard model (`Semantics.val`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Val {
    Unit,
    Inl(Box<Val>),
    Inr(Box<Val>),
    Pair(Box<Val>, Box<Val>),
    Fold(Box<Val>),
}

/// Constructor size `|v|` (`Semantics.val_size`).
pub fn val_size(v: &Val) -> usize {
    match v {
        Val::Unit => 1,
        Val::Inl(u) | Val::Inr(u) | Val::Fold(u) => 1 + val_size(u),
        Val::Pair(a, b) => 1 + val_size(a) + val_size(b),
    }
}

/// Structural depth (`Semantics.val_depth`).
pub fn val_depth(v: &Val) -> usize {
    match v {
        Val::Unit => 0,
        Val::Inl(u) | Val::Inr(u) | Val::Fold(u) => 1 + val_depth(u),
        Val::Pair(a, b) => 1 + val_depth(a).max(val_depth(b)),
    }
}

/// Type soundness predicate for values at closed sort `ty` (`Semantics.wf_val`).
pub fn wf_val(ty: &Ty, v: &Val) -> bool {
    match (ty, v) {
        (Ty::One, Val::Unit) => true,
        (Ty::Sum(a, _), Val::Inl(u)) => wf_val(a, u),
        (Ty::Sum(_, b), Val::Inr(u)) => wf_val(b, u),
        (Ty::Prod(a, b), Val::Pair(u1, u2)) => wf_val(a, u1) && wf_val(b, u2),
        (Ty::Mu(body), Val::Fold(u)) => wf_val(&unfold_mu(body), u),
        _ => false,
    }
}

/// Encode natural number as a tally integer `Val` of sort `N1`.
pub fn nat_to_tally(n: usize) -> Val {
    let mut acc = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    for _ in 0..n {
        acc = Val::Fold(Box::new(Val::Inr(Box::new(acc))));
    }
    acc
}

/// Decode a tally `Val` of sort `N1` to `usize`.
pub fn tally_to_nat(v: &Val) -> Option<usize> {
    let mut cur = v;
    let mut count = 0usize;
    loop {
        match cur {
            Val::Fold(inner) => match inner.as_ref() {
                Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => return Some(count),
                Val::Inr(next) => {
                    count += 1;
                    cur = next;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

/// Decode a boolean `Val` of sort `2`.
pub fn val_to_bool(v: &Val) -> Option<bool> {
    match v {
        Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => Some(false),
        Val::Inr(u) if matches!(u.as_ref(), Val::Unit) => Some(true),
        _ => None,
    }
}

/// Canonical default value for sort `ty` (`Semantics.default_val`).
///
/// Used when Cobham's bounded iteration cutoff exceeds `|b|`.
pub fn default_val(ty: &Ty) -> Val {
    match def_ktm(ty) {
        Some(t) => eval_ktm(&[], &t),
        None => Val::Unit,
    }
}

/// Substructure relation `a <=_{sub_ty, sup_ty} b` (`Semantics.sem_sub`).
pub fn sem_sub(a: &Val, sub_ty: &Ty, b: &Val, sup_ty: &Ty) -> bool {
    if sub_ty == sup_ty && a == b {
        return true;
    }
    match (b, sup_ty) {
        (Val::Unit, Ty::One) => false,
        (Val::Pair(y1, y2), Ty::Prod(t1, t2)) => {
            sem_sub(a, sub_ty, y1, t1) || sem_sub(a, sub_ty, y2, t2)
        }
        (Val::Inl(y1), Ty::Sum(t1, _)) => sem_sub(a, sub_ty, y1, t1),
        (Val::Inr(y2), Ty::Sum(_, t2)) => sem_sub(a, sub_ty, y2, t2),
        (Val::Fold(z), Ty::Mu(body)) => sem_sub(a, sub_ty, z, &unfold_mu(body)),
        _ => false,
    }
}

/// Enumerate all substructures `x : sub_ty` satisfying `x <= b : sup_ty` (`Semantics.enum_subs`).
pub fn enum_subs(b: &Val, sub_ty: &Ty, sup_ty: &Ty) -> Vec<Val> {
    let mut out = Vec::new();
    collect_subs(b, sub_ty, sup_ty, &mut out);
    out
}

fn collect_subs(b: &Val, sub_ty: &Ty, sup_ty: &Ty, out: &mut Vec<Val>) {
    if sub_ty == sup_ty && !out.contains(b) {
        out.push(b.clone());
    }
    match (b, sup_ty) {
        (Val::Pair(y1, y2), Ty::Prod(t1, t2)) => {
            collect_subs(y1, sub_ty, t1, out);
            collect_subs(y2, sub_ty, t2, out);
        }
        (Val::Inl(y1), Ty::Sum(t1, _)) => collect_subs(y1, sub_ty, t1, out),
        (Val::Inr(y2), Ty::Sum(_, t2)) => collect_subs(y2, sub_ty, t2, out),
        (Val::Fold(z), Ty::Mu(body)) => collect_subs(z, sub_ty, &unfold_mu(body), out),
        _ => {}
    }
}

/// Functorial map evaluation (`Semantics.eval_map`).
pub fn eval_map(fs: &dyn Fn(usize, &Val) -> Val, v: &Val, g: &Ty) -> Val {
    match g {
        Ty::Var(i) => fs(*i, v),
        Ty::Zero | Ty::One => Val::Unit,
        Ty::Sum(g1, g2) => match v {
            Val::Inl(u) => Val::Inl(Box::new(eval_map(fs, u, g1))),
            Val::Inr(u) => Val::Inr(Box::new(eval_map(fs, u, g2))),
            _ => Val::Unit,
        },
        Ty::Prod(g1, g2) => match v {
            Val::Pair(u1, u2) => Val::Pair(
                Box::new(eval_map(fs, u1, g1)),
                Box::new(eval_map(fs, u2, g2)),
            ),
            _ => Val::Unit,
        },
        Ty::Mu(body) => match v {
            Val::Fold(w) => Val::Fold(Box::new(eval_map(fs, w, &unfold_mu(body)))),
            _ => Val::Unit,
        },
    }
}

/// Cobham bounded structural iteration (`Semantics.eval_iter`).
pub fn eval_iter(
    f_body: &Ty,
    b_limit: usize,
    d0: &Val,
    step: &dyn Fn(&Val) -> Val,
    u: &Val,
) -> Val {
    match u {
        Val::Fold(v) => {
            let z = eval_map(
                &|i, x| {
                    if i == 0 {
                        eval_iter(f_body, b_limit, d0, step, x)
                    } else {
                        x.clone()
                    }
                },
                v,
                f_body,
            );
            let r = step(&z);
            if val_size(&r) <= b_limit {
                r
            } else {
                d0.clone()
            }
        }
        _ => d0.clone(),
    }
}

/// Standard-model evaluation of kernel terms (`Semantics.eval_tm`).
pub fn eval_ktm(env: &[Val], tm: &KTm) -> Val {
    match tm {
        KTm::Var(x) => env.get(*x).cloned().unwrap_or(Val::Unit),
        KTm::Absurd(_, _) | KTm::Unit => Val::Unit,
        KTm::Pair(a, b) => Val::Pair(
            Box::new(eval_ktm(env, a)),
            Box::new(eval_ktm(env, b)),
        ),
        KTm::Fst(r) => match eval_ktm(env, r) {
            Val::Pair(a, _) => *a,
            _ => Val::Unit,
        },
        KTm::Snd(r) => match eval_ktm(env, r) {
            Val::Pair(_, b) => *b,
            _ => Val::Unit,
        },
        KTm::Inl(_, _, r) => Val::Inl(Box::new(eval_ktm(env, r))),
        KTm::Inr(_, _, r) => Val::Inr(Box::new(eval_ktm(env, r))),
        KTm::Case(r, u, v) => match eval_ktm(env, r) {
            Val::Inl(a) => {
                let mut ext = Vec::with_capacity(env.len() + 1);
                ext.push(*a);
                ext.extend_from_slice(env);
                eval_ktm(&ext, u)
            }
            Val::Inr(b) => {
                let mut ext = Vec::with_capacity(env.len() + 1);
                ext.push(*b);
                ext.extend_from_slice(env);
                eval_ktm(&ext, v)
            }
            _ => Val::Unit,
        },
        KTm::In(_, r) => Val::Fold(Box::new(eval_ktm(env, r))),
        KTm::Out(r) => match eval_ktm(env, r) {
            Val::Fold(inner) => *inner,
            _ => Val::Unit,
        },
        KTm::Map {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let arg_v = eval_ktm(env, arg);
            eval_map(
                &|i, a| match branches.get(i) {
                    Some(b) => {
                        let mut ext = Vec::with_capacity(env.len() + 1);
                        ext.push(a.clone());
                        ext.extend_from_slice(env);
                        eval_ktm(&ext, b)
                    }
                    None => Val::Unit,
                },
                &arg_v,
                func_ty,
            )
        }
        KTm::Norm(r) => nat_to_tally(val_size(&eval_ktm(env, r))),
        KTm::Add(m, n) => {
            let vm = tally_to_nat(&eval_ktm(env, m)).unwrap_or(0);
            let vn = tally_to_nat(&eval_ktm(env, n)).unwrap_or(0);
            nat_to_tally(vm + vn)
        }
        KTm::Mul(m, n) => {
            let vm = tally_to_nat(&eval_ktm(env, m)).unwrap_or(0);
            let vn = tally_to_nat(&eval_ktm(env, n)).unwrap_or(0);
            nat_to_tally(vm * vn)
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let b_limit = val_size(&eval_ktm(env, bound));
            let d0 = default_val(target_ty);
            let u = eval_ktm(env, scrut);
            eval_iter(
                f_body,
                b_limit,
                &d0,
                &|z| {
                    let mut ext = Vec::with_capacity(env.len() + 1);
                    ext.push(z.clone());
                    ext.extend_from_slice(env);
                    eval_ktm(&ext, step)
                },
                &u,
            )
        }
    }
}

/// Functorial step work cost (`Semantics.map_work`).
pub fn map_work(cs: &dyn Fn(usize, &Val) -> usize, v: &Val, g: &Ty) -> usize {
    match g {
        Ty::Var(i) => 1 + cs(*i, v),
        Ty::Zero | Ty::One => 1,
        Ty::Sum(g1, g2) => match v {
            Val::Inl(u) => 1 + map_work(cs, u, g1),
            Val::Inr(u) => 1 + map_work(cs, u, g2),
            _ => 1,
        },
        Ty::Prod(g1, g2) => match v {
            Val::Pair(u1, u2) => 1 + map_work(cs, u1, g1) + map_work(cs, u2, g2),
            _ => 1,
        },
        Ty::Mu(body) => match v {
            Val::Fold(w) => 1 + map_work(cs, w, &unfold_mu(body)),
            _ => 1,
        },
    }
}

/// Cobham iteration work cost (`Semantics.iter_work`).
pub fn iter_work(
    f_body: &Ty,
    b_limit: usize,
    d0: &Val,
    step: &dyn Fn(&Val) -> Val,
    step_cost: &dyn Fn(&Val) -> usize,
    u: &Val,
) -> usize {
    match u {
        Val::Fold(v) => {
            let sub_w = map_work(
                &|i, a| {
                    if i == 0 {
                        iter_work(f_body, b_limit, d0, step, step_cost, a)
                    } else {
                        0
                    }
                },
                v,
                f_body,
            );
            let z = eval_map(
                &|i, x| {
                    if i == 0 {
                        eval_iter(f_body, b_limit, d0, step, x)
                    } else {
                        x.clone()
                    }
                },
                v,
                f_body,
            );
            let r = step(&z);
            1 + sub_w + step_cost(&z) + val_size(&r)
        }
        _ => 1,
    }
}

/// Step-cost evaluation matching `Semantics.eval_cost`.
pub fn eval_cost(env: &[Val], tm: &KTm) -> usize {
    match tm {
        KTm::Var(_) | KTm::Unit | KTm::Absurd(_, _) => 1,
        KTm::Pair(s1, t1) => 1 + eval_cost(env, s1) + eval_cost(env, t1),
        KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r) => 1 + eval_cost(env, r),
        KTm::Case(r, u, v) => {
            let base = 1 + eval_cost(env, r);
            match eval_ktm(env, r) {
                Val::Inl(a) => {
                    let mut ext = Vec::with_capacity(env.len() + 1);
                    ext.push(*a);
                    ext.extend_from_slice(env);
                    base + eval_cost(&ext, u)
                }
                Val::Inr(b) => {
                    let mut ext = Vec::with_capacity(env.len() + 1);
                    ext.push(*b);
                    ext.extend_from_slice(env);
                    base + eval_cost(&ext, v)
                }
                _ => base,
            }
        }
        KTm::Map {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let arg_v = eval_ktm(env, arg);
            1 + eval_cost(env, arg)
                + map_work(
                    &|i, a| match branches.get(i) {
                        Some(b) => {
                            let mut ext = Vec::with_capacity(env.len() + 1);
                            ext.push(a.clone());
                            ext.extend_from_slice(env);
                            eval_cost(&ext, b)
                        }
                        None => 0,
                    },
                    &arg_v,
                    func_ty,
                )
        }
        KTm::Norm(r) => 1 + eval_cost(env, r) + val_size(&eval_ktm(env, r)),
        KTm::Add(m, n) => {
            1 + eval_cost(env, m)
                + eval_cost(env, n)
                + val_size(&eval_ktm(env, m))
                + val_size(&eval_ktm(env, n))
        }
        KTm::Mul(m, n) => {
            1 + eval_cost(env, m)
                + eval_cost(env, n)
                + val_size(&eval_ktm(env, m)) * val_size(&eval_ktm(env, n))
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let b_limit = val_size(&eval_ktm(env, bound));
            let d0 = default_val(target_ty);
            let u = eval_ktm(env, scrut);
            1 + eval_cost(env, scrut)
                + eval_cost(env, bound)
                + iter_work(
                    f_body,
                    b_limit,
                    &d0,
                    &|z| {
                        let mut ext = Vec::with_capacity(env.len() + 1);
                        ext.push(z.clone());
                        ext.extend_from_slice(env);
                        eval_ktm(&ext, step)
                    },
                    &|z| {
                        let mut ext = Vec::with_capacity(env.len() + 1);
                        ext.push(z.clone());
                        ext.extend_from_slice(env);
                        eval_cost(&ext, step)
                    },
                    &u,
                )
        }
    }
}

/// Evaluate a `Delta^sub_0` formula in the standard model under well-typed `env`.
pub fn eval_delta0_fm(ctx: &[Ty], env: &[Val], fm: &KFm) -> Result<bool, String> {
    if ctx.len() != env.len() {
        return Err("environment length does not match context".to_string());
    }
    for (i, (ty, val)) in ctx.iter().zip(env.iter()).enumerate() {
        if !is_closed(ty) || !wf_ty(0, ty) {
            return Err(format!("context type at index {} is not closed", i));
        }
        if !wf_val(ty, val) {
            return Err(format!("value at index {} does not inhabit sort {}", i, ty));
        }
    }
    if !is_delta0(fm) {
        return Err("eval_delta0_fm: formula is not Delta^sub_0".to_string());
    }
    eval_delta0_inner(ctx, env, fm)
}

fn eval_delta0_inner(ctx: &[Ty], env: &[Val], fm: &KFm) -> Result<bool, String> {
    match fm {
        KFm::Bot => Ok(false),
        KFm::Top => Ok(true),
        KFm::Eq(sig, s, t) => {
            let ts = infer_ktype(ctx, s).ok_or_else(|| "ill-typed lhs in Eq".to_string())?;
            let tt = infer_ktype(ctx, t).ok_or_else(|| "ill-typed rhs in Eq".to_string())?;
            if &ts != sig || &tt != sig {
                return Err("sort mismatch in Eq".to_string());
            }
            Ok(eval_ktm(env, s) == eval_ktm(env, t))
        }
        KFm::Sub(sig, tau, s, t) => {
            let ts = infer_ktype(ctx, s).ok_or_else(|| "ill-typed lhs in Sub".to_string())?;
            let tt = infer_ktype(ctx, t).ok_or_else(|| "ill-typed rhs in Sub".to_string())?;
            if &ts != sig || &tt != tau {
                return Err("sort mismatch in Sub".to_string());
            }
            Ok(sem_sub(&eval_ktm(env, s), sig, &eval_ktm(env, t), tau))
        }
        KFm::And(a, b) => Ok(eval_delta0_inner(ctx, env, a)? && eval_delta0_inner(ctx, env, b)?),
        KFm::Or(a, b) => Ok(eval_delta0_inner(ctx, env, a)? || eval_delta0_inner(ctx, env, b)?),
        KFm::Imp(a, b) => Ok(!eval_delta0_inner(ctx, env, a)? || eval_delta0_inner(ctx, env, b)?),
        KFm::Forall(sig, body) => match body.as_ref() {
            KFm::Imp(guard, psi) => eval_bounded_quant(ctx, env, sig, guard, psi, true),
            _ => Err("unbounded universal quantifier in Delta^sub_0".to_string()),
        },
        KFm::Exists(sig, body) => match body.as_ref() {
            KFm::And(guard, psi) => eval_bounded_quant(ctx, env, sig, guard, psi, false),
            _ => Err("unbounded existential quantifier in Delta^sub_0".to_string()),
        },
    }
}

fn eval_bounded_quant(
    ctx: &[Ty],
    env: &[Val],
    sig: &Ty,
    guard: &KFm,
    psi: &KFm,
    is_forall: bool,
) -> Result<bool, String> {
    let mut dummy_env = Vec::with_capacity(env.len() + 1);
    dummy_env.push(Val::Unit);
    dummy_env.extend_from_slice(env);

    let mut ext_ctx = Vec::with_capacity(ctx.len() + 1);
    ext_ctx.push(sig.clone());
    ext_ctx.extend_from_slice(ctx);

    let (tau, u_tm, strict) = match guard {
        KFm::Sub(sig1, tau, lhs, u) if matches!(lhs, KTm::Var(0)) && sig1 == sig => {
            if uses_var(0, u) {
                return Err("bound uses quantified variable".to_string());
            }
            (tau, u, false)
        }
        KFm::And(sub_g, neq_g) => match (sub_g.as_ref(), neq_g.as_ref()) {
            (KFm::Sub(sig1, tau, lhs1, u1), KFm::Imp(eq_f, bot_f))
                if matches!(lhs1, KTm::Var(0)) && matches!(bot_f.as_ref(), KFm::Bot) =>
            {
                if let KFm::Eq(sig3, lhs2, u2) = eq_f.as_ref() {
                    if matches!(lhs2, KTm::Var(0))
                        && sig1 == sig
                        && tau == sig
                        && sig3 == sig
                        && ktm_eq_erased(u1, u2)
                        && !uses_var(0, u1)
                    {
                        (tau, u1, true)
                    } else {
                        return Err("malformed strict-substructure guard".to_string());
                    }
                } else {
                    return Err("malformed strict-substructure guard".to_string());
                }
            }
            _ => return Err("malformed bounded quantifier guard".to_string()),
        },
        _ => return Err("malformed bounded quantifier guard".to_string()),
    };

    let tu = infer_ktype(&ext_ctx, u_tm).ok_or_else(|| "ill-typed quantifier bound".to_string())?;
    if &tu != tau {
        return Err("quantifier bound sort mismatch".to_string());
    }
    let sup_val = eval_ktm(&dummy_env, u_tm);
    let cands = enum_subs(&sup_val, sig, tau);
    for c in cands {
        if strict && &c == &sup_val {
            continue;
        }
        let mut ext_env = Vec::with_capacity(env.len() + 1);
        ext_env.push(c);
        ext_env.extend_from_slice(env);
        let res = eval_delta0_inner(&ext_ctx, &ext_env, psi)?;
        if is_forall && !res {
            return Ok(false);
        }
        if !is_forall && res {
            return Ok(true);
        }
    }
    Ok(is_forall)
}

impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(n) = tally_to_nat(self) {
            return write!(f, "{} (tally)", n);
        }
        if let Some(b) = val_to_bool(self) {
            return write!(f, "{}", if b { "tt" } else { "ff" });
        }
        match self {
            Val::Unit => write!(f, "()"),
            Val::Inl(u) => write!(f, "inl({})", u),
            Val::Inr(u) => write!(f, "inr({})", u),
            Val::Pair(a, b) => write!(f, "({}, {})", a, b),
            Val::Fold(u) => write!(f, "in({})", u),
        }
    }
}

/// Convenience helper checking sort of `val` corresponds to `ty_two()`.
pub fn val_is_bool(v: &Val) -> bool {
    wf_val(&ty_two(), v)
}

/// Convenience helper checking sort of `val` corresponds to `ty_n1()`.
pub fn val_is_tally(v: &Val) -> bool {
    wf_val(&ty_n1(), v)
}
