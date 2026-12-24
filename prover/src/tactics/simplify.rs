//! Term/formula abstraction, congruence, rewriting, and computational normalization
//! (`D2`-`D5`, `N1`, `N2`) emitting pure Layer 1 `KProof` terms.

use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kaxiom, ind_hyp_ante, infer_kbranches, infer_ktype, is_closed, kfm_subst0,
    ktm_eq_erased, ktm_nat, ktm_ren, ktm_shift, ktm_subst0, ty_inst, ty_n1, ty_shift, ty_subst,
    ty_subst0, unfold_mu, wf_ty, KAxiom, KFm, KProof, KTm, Mode, Ty,
};
use crate::tactics::induct::kproof_ren;
use crate::tactics::sub_refl::prove_sub_refl;

/// Abstract occurrences of `pat` in `tm` at binder `depth` into `KTm::Var(depth)`,
/// shifting outer variables `>= depth` up by `+1`.
pub fn abstract_term_in_tm(tm: &KTm, pat: &KTm, depth: usize) -> (KTm, usize) {
    let pat_shifted = ktm_ren(pat, &|i| i + depth);
    if ktm_eq_erased(tm, &pat_shifted) {
        return (KTm::Var(depth), 1);
    }
    match tm {
        KTm::Var(x) => {
            if *x < depth {
                (KTm::Var(*x), 0)
            } else {
                (KTm::Var(*x + 1), 0)
            }
        }
        KTm::Absurd(s, r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Absurd(s.clone(), Box::new(r2)), c)
        }
        KTm::Unit => (KTm::Unit, 0),
        KTm::Pair(a, b) => {
            let (a2, ca) = abstract_term_in_tm(a, pat, depth);
            let (b2, cb) = abstract_term_in_tm(b, pat, depth);
            (KTm::Pair(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KTm::Fst(r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Fst(Box::new(r2)), c)
        }
        KTm::Snd(r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Snd(Box::new(r2)), c)
        }
        KTm::Inl(s, t, r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Inl(s.clone(), t.clone(), Box::new(r2)), c)
        }
        KTm::Inr(s, t, r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Inr(s.clone(), t.clone(), Box::new(r2)), c)
        }
        KTm::Case(r, u, v) => {
            let (r2, cr) = abstract_term_in_tm(r, pat, depth);
            let (u2, cu) = abstract_term_in_tm(u, pat, depth + 1);
            let (v2, cv) = abstract_term_in_tm(v, pat, depth + 1);
            (
                KTm::Case(Box::new(r2), Box::new(u2), Box::new(v2)),
                cr + cu + cv,
            )
        }
        KTm::In(f, r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::In(f.clone(), Box::new(r2)), c)
        }
        KTm::Out(r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Out(Box::new(r2)), c)
        }
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let (arg2, ca) = abstract_term_in_tm(arg, pat, depth);
            let mut total = ca;
            let mut bs2 = Vec::with_capacity(branches.len());
            for b in branches {
                let (b2, cb) = abstract_term_in_tm(b, pat, depth + 1);
                total += cb;
                bs2.push(b2);
            }
            (
                KTm::Map {
                    func_ty: func_ty.clone(),
                    alphas: alphas.clone(),
                    arg: Box::new(arg2),
                    branches: bs2,
                },
                total,
            )
        }
        KTm::Norm(r) => {
            let (r2, c) = abstract_term_in_tm(r, pat, depth);
            (KTm::Norm(Box::new(r2)), c)
        }
        KTm::Add(a, b) => {
            let (a2, ca) = abstract_term_in_tm(a, pat, depth);
            let (b2, cb) = abstract_term_in_tm(b, pat, depth);
            (KTm::Add(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KTm::Mul(a, b) => {
            let (a2, ca) = abstract_term_in_tm(a, pat, depth);
            let (b2, cb) = abstract_term_in_tm(b, pat, depth);
            (KTm::Mul(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let (sc2, csc) = abstract_term_in_tm(scrut, pat, depth);
            let (st2, cst) = abstract_term_in_tm(step, pat, depth + 1);
            let (bn2, cbn) = abstract_term_in_tm(bound, pat, depth);
            (
                KTm::Iter {
                    f_body: f_body.clone(),
                    target_ty: target_ty.clone(),
                    scrut: Box::new(sc2),
                    step: Box::new(st2),
                    bound: Box::new(bn2),
                },
                csc + cst + cbn,
            )
        }
    }
}

/// Abstract occurrences of `pat` in `fm` at binder `depth` into `KTm::Var(depth)`,
/// shifting outer variables `>= depth` up by `+1`.
pub fn abstract_term_in_fm(fm: &KFm, pat: &KTm, depth: usize) -> (KFm, usize) {
    match fm {
        KFm::Bot => (KFm::Bot, 0),
        KFm::Top => (KFm::Top, 0),
        KFm::Eq(s, a, b) => {
            let (a2, ca) = abstract_term_in_tm(a, pat, depth);
            let (b2, cb) = abstract_term_in_tm(b, pat, depth);
            (KFm::Eq(s.clone(), a2, b2), ca + cb)
        }
        KFm::Sub(s, t, a, b) => {
            let (a2, ca) = abstract_term_in_tm(a, pat, depth);
            let (b2, cb) = abstract_term_in_tm(b, pat, depth);
            (KFm::Sub(s.clone(), t.clone(), a2, b2), ca + cb)
        }
        KFm::And(a, b) => {
            let (a2, ca) = abstract_term_in_fm(a, pat, depth);
            let (b2, cb) = abstract_term_in_fm(b, pat, depth);
            (KFm::And(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KFm::Or(a, b) => {
            let (a2, ca) = abstract_term_in_fm(a, pat, depth);
            let (b2, cb) = abstract_term_in_fm(b, pat, depth);
            (KFm::Or(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KFm::Imp(a, b) => {
            let (a2, ca) = abstract_term_in_fm(a, pat, depth);
            let (b2, cb) = abstract_term_in_fm(b, pat, depth);
            (KFm::Imp(Box::new(a2), Box::new(b2)), ca + cb)
        }
        KFm::Forall(s, a) => {
            let (a2, ca) = abstract_term_in_fm(a, pat, depth + 1);
            (KFm::Forall(s.clone(), Box::new(a2)), ca)
        }
        KFm::Exists(s, a) => {
            let (a2, ca) = abstract_term_in_fm(a, pat, depth + 1);
            (KFm::Exists(s.clone(), Box::new(a2)), ca)
        }
    }
}

/// Rewrite helper: given target `goal`, prove `goal` from a proof of `rewritten_goal` using `p_eq : s = t`
/// (with `forward = true` meaning `goal` mentions `s` and `p_after` proves `goal[s := t]`;
/// `forward = false` meaning `goal` mentions `t` and `p_after` proves `goal[t := s]`).
pub fn build_rw_step(
    goal: &KFm,
    sig: &Ty,
    s: &KTm,
    t: &KTm,
    forward: bool,
    p_eq: KProof,
    p_after: KProof,
) -> Result<KProof, String> {
    if forward {
        // goal mentions s; p_after proves goal[s := t]. Using EqSym(p_eq) : t = s,
        // EqE rewrites t -> s in p_after to yield goal.
        let (motive, count) = abstract_term_in_fm(goal, s, 0);
        if count == 0 {
            return Err("rw: left-hand side of equation does not occur in goal".to_string());
        }
        let expected_after = kfm_subst0(t, &motive);
        let sym = KProof::EqSym(Box::new(p_eq));
        let _ = expected_after;
        Ok(KProof::EqE(motive, Box::new(sym), Box::new(p_after)))
    } else {
        // goal mentions t; p_after proves goal[t := s]. Directly apply EqE along p_eq : s = t!
        let (motive, count) = abstract_term_in_fm(goal, t, 0);
        if count == 0 {
            return Err("rw <-: right-hand side of equation does not occur in goal".to_string());
        }
        let _ = sig;
        Ok(KProof::EqE(motive, Box::new(p_eq), Box::new(p_after)))
    }
}

/// Congruence proof: given `template` typed in `(sig :: ctx)` with result sort `rho`,
/// `s, t : sig`, and `p_eq : Eq(sig, s, t)`, prove `Eq(rho, template[s], template[t])`.
pub fn prove_cong(
    ctx: &[Ty],
    template: &KTm,
    s: &KTm,
    t: &KTm,
    p_eq: KProof,
) -> Result<KProof, String> {
    let sig = infer_ktype(ctx, s)
        .ok_or_else(|| "prove_cong: ill-typed lhs term".to_string())?;
    let mut ext = Vec::with_capacity(ctx.len() + 1);
    ext.push(sig);
    ext.extend_from_slice(ctx);
    let rho = infer_ktype(&ext, template)
        .ok_or_else(|| "prove_cong: ill-typed congruence template".to_string())?;
    let lhs = ktm_subst0(s, template);
    if ktm_eq_erased(s, t) {
        return Ok(KProof::EqI(lhs));
    }
    let eq_motive = KFm::Eq(rho, ktm_shift(&lhs), template.clone());
    Ok(KProof::EqE(
        eq_motive,
        Box::new(p_eq),
        Box::new(KProof::EqI(lhs)),
    ))
}

/// Try extracting `n` from tally zero / succ constructors (`In(1+X, Inl(1, N1, Unit))` or `In(1+X, Inr(1, N1, m))`).
fn match_tally_step(tm: &KTm) -> Option<Option<&KTm>> {
    if let KTm::In(f, inner) = tm {
        let f_n1 = crate::kernel::f_n1();
        if *f == f_n1 {
            match inner.as_ref() {
                KTm::Inl(one, n1, u)
                    if *one == Ty::One && *n1 == ty_n1() && matches!(u.as_ref(), KTm::Unit) =>
                {
                    return Some(None);
                }
                KTm::Inr(one, n1, prev) if *one == Ty::One && *n1 == ty_n1() => {
                    return Some(Some(prev));
                }
                _ => {}
            }
        }
    }
    None
}

fn chain_eq(tm1: &KTm, tm2: &KTm, p1: KProof, tm3: &KTm, p2: KProof) -> KProof {
    if ktm_eq_erased(tm1, tm2) {
        return p2;
    }
    if ktm_eq_erased(tm2, tm3) {
        return p1;
    }
    let _ = tm1;
    KProof::EqTrans(Box::new(p1), Box::new(p2))
}

fn lift_under_one(tm: &KTm) -> KTm {
    ktm_ren(tm, &|i| up_ren(&|j| j + 1, i))
}

fn up_ty_list(alphas: &[Ty], i: usize) -> Ty {
    if i == 0 {
        Ty::Var(0)
    } else {
        crate::kernel::ty_shift(&crate::kernel::types::list_ty_subst(alphas, i - 1))
    }
}

fn direct_head_ax(tm: &KTm) -> Option<KAxiom> {
    match tm {
        KTm::Fst(r) => match r.as_ref() {
            KTm::Pair(s, t) => Some(KAxiom::D2Fst((**s).clone(), (**t).clone())),
            _ => None,
        },
        KTm::Snd(r) => match r.as_ref() {
            KTm::Pair(s, t) => Some(KAxiom::D2Snd((**s).clone(), (**t).clone())),
            _ => None,
        },
        KTm::Case(r, u, v) => match r.as_ref() {
            KTm::Inl(_, tau, s) => Some(KAxiom::D3BetaL(
                tau.clone(),
                (**s).clone(),
                (**u).clone(),
                (**v).clone(),
            )),
            KTm::Inr(sig, _, t) => Some(KAxiom::D3BetaR(
                sig.clone(),
                (**t).clone(),
                (**u).clone(),
                (**v).clone(),
            )),
            _ => None,
        },
        KTm::Out(r) => match r.as_ref() {
            KTm::In(f, v) => Some(KAxiom::D4Beta(f.clone(), (**v).clone())),
            _ => None,
        },
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => match func_ty {
            Ty::Var(i) => Some(KAxiom::D5Var(
                alphas.clone(),
                branches.clone(),
                *i,
                (**arg).clone(),
            )),
            Ty::One if matches!(arg.as_ref(), KTm::Unit) => {
                Some(KAxiom::D5One(alphas.clone(), branches.clone()))
            }
            Ty::Prod(g1, g2) => match arg.as_ref() {
                KTm::Pair(v1, v2) => Some(KAxiom::D5Prod(
                    (**g1).clone(),
                    (**g2).clone(),
                    alphas.clone(),
                    branches.clone(),
                    (**v1).clone(),
                    (**v2).clone(),
                )),
                _ => None,
            },
            Ty::Sum(g1, g2) => match arg.as_ref() {
                KTm::Inl(a1, _, v1) if *a1 == ty_inst(alphas, g1) => Some(KAxiom::D5SumL(
                    (**g1).clone(),
                    (**g2).clone(),
                    alphas.clone(),
                    branches.clone(),
                    (**v1).clone(),
                )),
                KTm::Inr(_, a2, v2) if *a2 == ty_inst(alphas, g2) => Some(KAxiom::D5SumR(
                    (**g1).clone(),
                    (**g2).clone(),
                    alphas.clone(),
                    branches.clone(),
                    (**v2).clone(),
                )),
                _ => None,
            },
            Ty::Mu(h) => match arg.as_ref() {
                KTm::In(h_inst, v) => {
                    let expected_h = ty_subst(h, &|i| up_ty_list(alphas, i));
                    if *h_inst == expected_h {
                        Some(KAxiom::D5Mu(
                            (**h).clone(),
                            alphas.clone(),
                            branches.clone(),
                            (**v).clone(),
                        ))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        },
        KTm::Add(m, n) => match match_tally_step(m) {
            Some(None) => Some(KAxiom::N1AddZero((**n).clone())),
            Some(Some(k)) => Some(KAxiom::N1AddSucc(k.clone(), (**n).clone())),
            None => None,
        },
        KTm::Mul(m, n) => match match_tally_step(m) {
            Some(None) => Some(KAxiom::N1MulZero((**n).clone())),
            Some(Some(k)) => Some(KAxiom::N1MulSucc(k.clone(), (**n).clone())),
            None => None,
        },
        KTm::Norm(r) => match r.as_ref() {
            KTm::Unit => Some(KAxiom::N2Unit),
            KTm::Pair(x, y) => Some(KAxiom::N2Pair((**x).clone(), (**y).clone())),
            KTm::Inl(_, s2, x) => Some(KAxiom::N2Inl(s2.clone(), (**x).clone())),
            KTm::Inr(s1, _, x) => Some(KAxiom::N2Inr(s1.clone(), (**x).clone())),
            KTm::In(f, z) => Some(KAxiom::N2In(f.clone(), (**z).clone())),
            _ => None,
        },
        _ => None,
    }
}

fn is_syntactic_head_redex(tm: &KTm) -> bool {
    match tm {
        KTm::Map { func_ty, .. } if is_closed(func_ty) => true,
        _ => direct_head_ax(tm).is_some(),
    }
}

fn one_step_head_redex(ctx: &[Ty], tm: &KTm) -> Result<Option<(KTm, KProof)>, String> {
    if let KTm::Map {
        func_ty,
        alphas,
        arg,
        branches,
    } = tm
    {
        if is_closed(func_ty) {
            let p_id = prove_closed_func_map_id(ctx, func_ty, alphas, arg, branches)?;
            return Ok(Some(((**arg).clone(), p_id)));
        }
    }
    if let Some(ax) = direct_head_ax(tm) {
        if let Ok((KFm::Eq(_, lhs_ax, rhs_ax), _)) = check_kaxiom(ctx, &ax) {
            if ktm_eq_erased(tm, &lhs_ax) {
                return Ok(Some((rhs_ax, KProof::Ax(ax))));
            }
        }
    }
    Ok(None)
}

fn try_step_outer_redex(
    ctx: &[Ty],
    tm: &KTm,
    depth: usize,
) -> Result<Option<(KTm, KTm, KProof)>, String> {
    if depth > 0
        && is_syntactic_head_redex(tm)
        && (0..depth).all(|v| !crate::kernel::uses_var(v, tm))
    {
        let s_outer = ktm_ren(tm, &|i| i.saturating_sub(depth));
        if let Some((t_outer, p_outer)) = one_step_head_redex(ctx, &s_outer)? {
            if !ktm_eq_erased(&s_outer, &t_outer) {
                return Ok(Some((s_outer, t_outer, p_outer)));
            }
        }
    }
    match tm {
        KTm::Var(_) | KTm::Unit => Ok(None),
        KTm::Absurd(_, a)
        | KTm::Fst(a)
        | KTm::Snd(a)
        | KTm::Inl(_, _, a)
        | KTm::Inr(_, _, a)
        | KTm::In(_, a)
        | KTm::Out(a)
        | KTm::Norm(a) => try_step_outer_redex(ctx, a, depth),
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            if let Some(res) = try_step_outer_redex(ctx, a, depth)? {
                return Ok(Some(res));
            }
            try_step_outer_redex(ctx, b, depth)
        }
        KTm::Case(r, u, v) => {
            if let Some(res) = try_step_outer_redex(ctx, r, depth)? {
                return Ok(Some(res));
            }
            if let Some(res) = try_step_outer_redex(ctx, u, depth + 1)? {
                return Ok(Some(res));
            }
            try_step_outer_redex(ctx, v, depth + 1)
        }
        KTm::Map { arg, branches, .. } => {
            if let Some(res) = try_step_outer_redex(ctx, arg, depth)? {
                return Ok(Some(res));
            }
            for br in branches {
                if let Some(res) = try_step_outer_redex(ctx, br, depth + 1)? {
                    return Ok(Some(res));
                }
            }
            Ok(None)
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            if let Some(res) = try_step_outer_redex(ctx, scrut, depth)? {
                return Ok(Some(res));
            }
            if let Some(res) = try_step_outer_redex(ctx, bound, depth)? {
                return Ok(Some(res));
            }
            try_step_outer_redex(ctx, step, depth + 1)
        }
    }
}

fn hoist_outer_redexes(
    ctx: &[Ty],
    orig_tm: &KTm,
    mut cur_tm: KTm,
    mut acc_prf: KProof,
    max_steps: usize,
) -> Result<(KTm, KProof), String> {
    for _ in 0..max_steps {
        let Some((s_outer, t_outer, p_outer)) = try_step_outer_redex(ctx, &cur_tm, 0)? else {
            break;
        };
        let (tmpl, count) = abstract_term_in_tm(&cur_tm, &s_outer, 0);
        if count == 0 {
            break;
        }
        let next_tm = ktm_subst0(&t_outer, &tmpl);
        if ktm_eq_erased(&cur_tm, &next_tm) {
            break;
        }
        let p_rw = prove_cong(ctx, &tmpl, &s_outer, &t_outer, p_outer)?;
        acc_prf = chain_eq(orig_tm, &cur_tm, acc_prf, &next_tm, p_rw);
        cur_tm = next_tm;
    }
    Ok((cur_tm, acc_prf))
}

/// Normalize `tm` computationally using `muIPV` equational axioms (`D2`-`D5`, `N1`, `N2`),
/// returning `(nf, prf)` where `prf` proves `Eq(sigma, tm, nf)`.
pub fn reduce_term_eq(ctx: &[Ty], tm: &KTm, fuel: usize) -> Result<(KTm, KProof), String> {
    let _ = infer_ktype(ctx, tm)
        .ok_or_else(|| "reduce_term_eq: ill-typed term".to_string())?;
    reduce_term_eq_inner(ctx, tm, fuel)
}

/// Normalize `tm` using `muIPV` equational axioms (`D2`-`D5`, `N1`, `N2`) plus `(D1)` unit
/// uniqueness (`t : One => ()`) for surface `simp` / `simp_eq`.
pub fn reduce_term_eq_d1(ctx: &[Ty], tm: &KTm, fuel: usize) -> Result<(KTm, KProof), String> {
    let (nf1, p1) = reduce_term_eq(ctx, tm, fuel)?;
    let (nf2, p2) = normalize_one_subterms(ctx, &nf1)?;
    if ktm_eq_erased(&nf1, &nf2) {
        return Ok((nf1, p1));
    }
    let (nf3, p3) = reduce_term_eq(ctx, &nf2, fuel)?;
    let p12 = chain_eq(tm, &nf1, p1, &nf2, p2);
    Ok((nf3.clone(), chain_eq(tm, &nf2, p12, &nf3, p3)))
}

fn normalize_one_subterms(ctx: &[Ty], tm: &KTm) -> Result<(KTm, KProof), String> {
    let ty = infer_ktype(ctx, tm).ok_or_else(|| "normalize_one_subterms: ill-typed term".to_string())?;
    if ty == Ty::One {
        return if matches!(tm, KTm::Unit) {
            Ok((KTm::Unit, KProof::EqI(KTm::Unit)))
        } else {
            Ok((KTm::Unit, KProof::Ax(KAxiom::D1One(tm.clone()))))
        };
    }
    match tm {
        KTm::Pair(a, b) => {
            let (a1, pa) = normalize_one_subterms(ctx, a)?;
            let (b1, pb) = normalize_one_subterms(ctx, b)?;
            let a_chg = !ktm_eq_erased(a, &a1);
            let b_chg = !ktm_eq_erased(b, &b1);
            if !a_chg && !b_chg {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let mid = KTm::Pair(Box::new(a1.clone()), Box::new(b.as_ref().clone()));
            let out = KTm::Pair(Box::new(a1.clone()), Box::new(b1.clone()));
            let mut prf = if a_chg {
                let m = KTm::Pair(Box::new(KTm::Var(0)), Box::new(ktm_shift(b)));
                prove_cong(ctx, &m, a, &a1, pa)?
            } else {
                KProof::EqI(tm.clone())
            };
            if b_chg {
                let m = KTm::Pair(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0)));
                let pb_c = prove_cong(ctx, &m, b, &b1, pb)?;
                prf = if a_chg {
                    chain_eq(tm, &mid, prf, &out, pb_c)
                } else {
                    pb_c
                };
            }
            Ok((out, prf))
        }
        KTm::Inl(s, t, r) => {
            let (r1, pr) = normalize_one_subterms(ctx, r)?;
            if ktm_eq_erased(r, &r1) {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = KTm::Inl(s.clone(), t.clone(), Box::new(r1.clone()));
            let m = KTm::Inl(s.clone(), t.clone(), Box::new(KTm::Var(0)));
            let p = prove_cong(ctx, &m, r, &r1, pr)?;
            Ok((out, p))
        }
        KTm::Inr(s, t, r) => {
            let (r1, pr) = normalize_one_subterms(ctx, r)?;
            if ktm_eq_erased(r, &r1) {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = KTm::Inr(s.clone(), t.clone(), Box::new(r1.clone()));
            let m = KTm::Inr(s.clone(), t.clone(), Box::new(KTm::Var(0)));
            let p = prove_cong(ctx, &m, r, &r1, pr)?;
            Ok((out, p))
        }
        KTm::In(f, r) => {
            let (r1, pr) = normalize_one_subterms(ctx, r)?;
            if ktm_eq_erased(r, &r1) {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = KTm::In(f.clone(), Box::new(r1.clone()));
            let m = KTm::In(f.clone(), Box::new(KTm::Var(0)));
            let p = prove_cong(ctx, &m, r, &r1, pr)?;
            Ok((out, p))
        }
        KTm::Case(r, u, v) => {
            let (r1, pr) = normalize_one_subterms(ctx, r)?;
            if ktm_eq_erased(r, &r1) {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
            let out = KTm::Case(Box::new(r1.clone()), u.clone(), v.clone());
            let m = KTm::Case(
                Box::new(KTm::Var(0)),
                Box::new(ktm_ren(u, &|i| if i == 0 { 0 } else { i + 1 })),
                Box::new(ktm_ren(v, &|i| if i == 0 { 0 } else { i + 1 })),
            );
            let p = prove_cong(ctx, &m, r, &r1, pr)?;
            Ok((out, p))
        }
        _ => Ok((tm.clone(), KProof::EqI(tm.clone()))),
    }
}

fn reduce_term_eq_inner(ctx: &[Ty], tm: &KTm, fuel: usize) -> Result<(KTm, KProof), String> {
    if fuel == 0 {
        return Ok((tm.clone(), KProof::EqI(tm.clone())));
    }

    // Fast path: fire direct head beta rules before eagerly normalizing discarded siblings/branches.
    match tm {
        KTm::Fst(r) => {
            if let KTm::Pair(s, t) = r.as_ref() {
                let p_step = KProof::Ax(KAxiom::D2Fst((**s).clone(), (**t).clone()));
                let (nf, p_rest) = reduce_term_eq_inner(ctx, s, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, s, p_step, &nf, p_rest)));
            }
        }
        KTm::Snd(r) => {
            if let KTm::Pair(s, t) = r.as_ref() {
                let p_step = KProof::Ax(KAxiom::D2Snd((**s).clone(), (**t).clone()));
                let (nf, p_rest) = reduce_term_eq_inner(ctx, t, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, t, p_step, &nf, p_rest)));
            }
        }
        KTm::Out(r) => {
            if let KTm::In(f, v) = r.as_ref() {
                let p_step = KProof::Ax(KAxiom::D4Beta(f.clone(), (**v).clone()));
                let (nf, p_rest) = reduce_term_eq_inner(ctx, v, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, v, p_step, &nf, p_rest)));
            }
        }
        KTm::Case(r, u, v) => {
            let ax_opt = match r.as_ref() {
                KTm::Inl(_, tau, s) => Some(KAxiom::D3BetaL(
                    tau.clone(),
                    (**s).clone(),
                    (**u).clone(),
                    (**v).clone(),
                )),
                KTm::Inr(sig, _, t) => Some(KAxiom::D3BetaR(
                    sig.clone(),
                    (**t).clone(),
                    (**u).clone(),
                    (**v).clone(),
                )),
                _ => None,
            };
            if let Some(ax) = ax_opt {
                if let Ok((KFm::Eq(_, lhs_ax, rhs_ax), _)) = check_kaxiom(ctx, &ax) {
                    if ktm_eq_erased(tm, &lhs_ax) {
                        let p_step = KProof::Ax(ax);
                        let (nf, p_rest) = reduce_term_eq_inner(ctx, &rhs_ax, fuel - 1)?;
                        return Ok((nf.clone(), chain_eq(tm, &rhs_ax, p_step, &nf, p_rest)));
                    }
                }
            }
        }
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } if is_closed(func_ty) => {
            let p_id = prove_closed_func_map_id(ctx, func_ty, alphas, arg, branches)?;
            let (nf, p_rest) = reduce_term_eq_inner(ctx, arg, fuel - 1)?;
            return Ok((nf.clone(), chain_eq(tm, arg, p_id, &nf, p_rest)));
        }
        _ => {}
    }

    // Step 1: Normalize non-binder subterms (plus stuck Case / Iter outer redex hoisting) and rebuild with congruence.
    let (cur_tm, cur_prf) = match tm {
        KTm::Var(_) | KTm::Absurd(_, _) | KTm::Unit => {
            (tm.clone(), KProof::EqI(tm.clone()))
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let (sc1, p_sc) = reduce_term_eq_inner(ctx, scrut, fuel - 1)?;
            let sc_eq = ktm_eq_erased(scrut, &sc1);
            let mid = KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(sc1.clone()),
                step: step.clone(),
                bound: bound.clone(),
            };
            let p1 = if sc_eq {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(
                    ctx,
                    &KTm::Iter {
                        f_body: f_body.clone(),
                        target_ty: target_ty.clone(),
                        scrut: Box::new(KTm::Var(0)),
                        step: Box::new(lift_under_one(step)),
                        bound: Box::new(ktm_shift(bound)),
                    },
                    scrut,
                    &sc1,
                    p_sc,
                )?
            };
            let (bn1, p_bn) = reduce_term_eq_inner(ctx, bound, fuel - 1)?;
            let bn_eq = ktm_eq_erased(bound, &bn1);
            let cur_iter = KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(sc1.clone()),
                step: step.clone(),
                bound: Box::new(bn1.clone()),
            };
            let p2 = if bn_eq {
                KProof::EqI(mid.clone())
            } else {
                prove_cong(
                    ctx,
                    &KTm::Iter {
                        f_body: f_body.clone(),
                        target_ty: target_ty.clone(),
                        scrut: Box::new(ktm_shift(&sc1)),
                        step: Box::new(lift_under_one(step)),
                        bound: Box::new(KTm::Var(0)),
                    },
                    bound,
                    &bn1,
                    p_bn,
                )?
            };
            let acc_prf = chain_eq(tm, &mid, p1, &cur_iter, p2);
            return hoist_outer_redexes(ctx, tm, cur_iter, acc_prf, 32);
        }
        KTm::Pair(a, b) => {
            let (a1, pa) = reduce_term_eq_inner(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq_inner(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            if a_eq && b_eq {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let mid = KTm::Pair(Box::new(a1.clone()), Box::new((**b).clone()));
                let out = KTm::Pair(Box::new(a1.clone()), Box::new(b1.clone()));
                let p1 = if a_eq {
                    KProof::EqI(tm.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Pair(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                        a,
                        &a1,
                        pa,
                    )?
                };
                let p2 = if b_eq {
                    KProof::EqI(mid.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Pair(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                        b,
                        &b1,
                        pb,
                    )?
                };
                let ch = chain_eq(tm, &mid, p1, &out, p2);
                (out, ch)
            }
        }
        KTm::Fst(r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            let p = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Fst(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Fst(Box::new(r1.clone()));
            if let KTm::Pair(s1, t1) = &r1 {
                let p_fst = KProof::Ax(KAxiom::D2Fst((**s1).clone(), (**t1).clone()));
                return Ok(((**s1).clone(), chain_eq(tm, &cur, p, s1, p_fst)));
            }
            (cur, p)
        }
        KTm::Snd(r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            let p = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Snd(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Snd(Box::new(r1.clone()));
            if let KTm::Pair(s1, t1) = &r1 {
                let p_snd = KProof::Ax(KAxiom::D2Snd((**s1).clone(), (**t1).clone()));
                return Ok(((**t1).clone(), chain_eq(tm, &cur, p, t1, p_snd)));
            }
            (cur, p)
        }
        KTm::Inl(s, t, r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let p = prove_cong(
                    ctx,
                    &KTm::Inl(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                    r,
                    &r1,
                    pr,
                )?;
                (KTm::Inl(s.clone(), t.clone(), Box::new(r1)), p)
            }
        }
        KTm::Inr(s, t, r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let p = prove_cong(
                    ctx,
                    &KTm::Inr(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                    r,
                    &r1,
                    pr,
                )?;
                (KTm::Inr(s.clone(), t.clone(), Box::new(r1)), p)
            }
        }
        KTm::In(f, r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let p = prove_cong(ctx, &KTm::In(f.clone(), Box::new(KTm::Var(0))), r, &r1, pr)?;
                (KTm::In(f.clone(), Box::new(r1)), p)
            }
        }
        KTm::Out(r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            let p = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Out(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Out(Box::new(r1.clone()));
            if let KTm::In(f, v1) = &r1 {
                let p_beta = KProof::Ax(KAxiom::D4Beta(f.clone(), (**v1).clone()));
                return Ok(((**v1).clone(), chain_eq(tm, &cur, p, v1, p_beta)));
            }
            (cur, p)
        }
        KTm::Norm(r) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let p = prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), r, &r1, pr)?;
                (KTm::Norm(Box::new(r1)), p)
            }
        }
        KTm::Add(a, b) => {
            let (a1, pa) = reduce_term_eq_inner(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq_inner(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            if a_eq && b_eq {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let mid = KTm::Add(Box::new(a1.clone()), Box::new((**b).clone()));
                let out = KTm::Add(Box::new(a1.clone()), Box::new(b1.clone()));
                let p1 = if a_eq {
                    KProof::EqI(tm.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Add(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                        a,
                        &a1,
                        pa,
                    )?
                };
                let p2 = if b_eq {
                    KProof::EqI(mid.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Add(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                        b,
                        &b1,
                        pb,
                    )?
                };
                let ch = chain_eq(tm, &mid, p1, &out, p2);
                (out, ch)
            }
        }
        KTm::Mul(a, b) => {
            let (a1, pa) = reduce_term_eq_inner(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq_inner(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            if a_eq && b_eq {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let mid = KTm::Mul(Box::new(a1.clone()), Box::new((**b).clone()));
                let out = KTm::Mul(Box::new(a1.clone()), Box::new(b1.clone()));
                let p1 = if a_eq {
                    KProof::EqI(tm.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Mul(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                        a,
                        &a1,
                        pa,
                    )?
                };
                let p2 = if b_eq {
                    KProof::EqI(mid.clone())
                } else {
                    prove_cong(
                        ctx,
                        &KTm::Mul(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                        b,
                        &b1,
                        pb,
                    )?
                };
                let ch = chain_eq(tm, &mid, p1, &out, p2);
                (out, ch)
            }
        }
        KTm::Case(r, u, v) => {
            let (r1, pr) = reduce_term_eq_inner(ctx, r, fuel - 1)?;
            let out_r = KTm::Case(Box::new(r1.clone()), u.clone(), v.clone());
            let pr_cong = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(
                    ctx,
                    &KTm::Case(
                        Box::new(KTm::Var(0)),
                        Box::new(lift_under_one(u)),
                        Box::new(lift_under_one(v)),
                    ),
                    r,
                    &r1,
                    pr,
                )?
            };
            if matches!(r1, KTm::Inl(_, _, _) | KTm::Inr(_, _, _)) {
                (out_r, pr_cong)
            } else {
                return hoist_outer_redexes(ctx, tm, out_r, pr_cong, 64);
            }
        }
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let (arg1, parg) = reduce_term_eq_inner(ctx, arg, fuel - 1)?;
            if ktm_eq_erased(arg, &arg1) {
                (tm.clone(), KProof::EqI(tm.clone()))
            } else {
                let lifted_bs: Vec<KTm> = branches.iter().map(lift_under_one).collect();
                let template = KTm::Map {
                    func_ty: func_ty.clone(),
                    alphas: alphas.clone(),
                    arg: Box::new(KTm::Var(0)),
                    branches: lifted_bs,
                };
                let p = prove_cong(ctx, &template, arg, &arg1, parg)?;
                (
                    KTm::Map {
                        func_ty: func_ty.clone(),
                        alphas: alphas.clone(),
                        arg: Box::new(arg1),
                        branches: branches.clone(),
                    },
                    p,
                )
            }
        }
    };

    // Step 2: Check head redex on `cur_tm` (using balanced flat loops for N1 Add/Mul).
    if let KTm::Map {
        func_ty,
        alphas,
        arg,
        branches,
    } = &cur_tm
    {
        if is_closed(func_ty) {
            let p_id = prove_closed_func_map_id(ctx, func_ty, alphas, arg, branches)?;
            let prf = chain_eq(tm, &cur_tm, cur_prf, arg, p_id);
            return Ok(((**arg).clone(), prf));
        }
    }
    if let KTm::Add(a1, b1) = &cur_tm {
        if let Some((nf, p_head)) = reduce_add_flat(ctx, a1, b1)? {
            let prf = chain_eq(tm, &cur_tm, cur_prf, &nf, p_head);
            return Ok((nf, prf));
        }
    }
    if let KTm::Mul(a1, b1) = &cur_tm {
        if let Some((mid_nf, p_head)) = reduce_mul_flat(ctx, a1, b1, fuel - 1)? {
            let p_to_mid = chain_eq(tm, &cur_tm, cur_prf, &mid_nf, p_head);
            if matches!(mid_nf, KTm::Add(_, _)) && fuel > 1 {
                let (nf, p_rest) = reduce_term_eq_inner(ctx, &mid_nf, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, &mid_nf, p_to_mid, &nf, p_rest)));
            }
            return Ok((mid_nf, p_to_mid));
        }
    }

    if let Some(ax) = direct_head_ax(&cur_tm) {
        if let Ok((KFm::Eq(_, lhs_ax, rhs_ax), _)) = check_kaxiom(ctx, &ax) {
            if ktm_eq_erased(&cur_tm, &lhs_ax) {
                let p_step = KProof::Ax(ax);
                let p_to_rhs = chain_eq(tm, &cur_tm, cur_prf, &rhs_ax, p_step);
                let (nf, p_rest) = reduce_term_eq_inner(ctx, &rhs_ax, fuel - 1)?;
                let p_final = chain_eq(tm, &rhs_ax, p_to_rhs, &nf, p_rest);
                return Ok((nf, p_final));
            }
        }
    }

    Ok((cur_tm, cur_prf))
}

fn fold_eq_balanced(start_tm: &KTm, steps: &[KProof]) -> KProof {
    if steps.is_empty() {
        return KProof::EqI(start_tm.clone());
    }
    if steps.len() == 1 {
        return steps[0].clone();
    }
    let mid = steps.len() / 2;
    KProof::EqTrans(
        Box::new(fold_eq_balanced(start_tm, &steps[..mid])),
        Box::new(fold_eq_balanced(start_tm, &steps[mid..])),
    )
}

fn ktm_succ_n(n: usize, mut base: KTm) -> KTm {
    for _ in 0..n {
        base = crate::kernel::ktm_succ(base);
    }
    base
}

fn add_left_n(n: usize, lhs_shifted: &KTm, mut base: KTm) -> KTm {
    for _ in 0..n {
        base = KTm::Add(Box::new(lhs_shifted.clone()), Box::new(base));
    }
    base
}

fn peel_n1_succs(tm: &KTm) -> (Vec<KTm>, KTm, bool) {
    let mut ks = Vec::new();
    let mut cur = tm;
    let mut has_zero = false;
    while let Some(step) = match_tally_step(cur) {
        match step {
            None => {
                has_zero = true;
                break;
            }
            Some(prev) => {
                ks.push(prev.clone());
                cur = prev;
            }
        }
    }
    (ks, cur.clone(), has_zero)
}

fn reduce_add_steps_raw(
    ctx: &[Ty],
    a: &KTm,
    b: &KTm,
) -> Result<Option<(KTm, Vec<(KTm, KTm, KProof)>)>, String> {
    let (ks, cur, has_zero) = peel_n1_succs(a);
    if ks.is_empty() && !has_zero {
        return Ok(None);
    }
    let mut steps = Vec::new();
    for (j, k_j) in ks.iter().enumerate() {
        let lhs_inner = KTm::Add(Box::new(crate::kernel::ktm_succ(k_j.clone())), Box::new(b.clone()));
        let rhs_inner = crate::kernel::ktm_succ(KTm::Add(Box::new(k_j.clone()), Box::new(b.clone())));
        let raw_step = KProof::Ax(KAxiom::N1AddSucc(k_j.clone(), b.clone()));
        if j == 0 {
            steps.push((lhs_inner, rhs_inner, raw_step));
        } else {
            let tmpl = ktm_succ_n(j, KTm::Var(0));
            let lhs_w = ktm_succ_n(j, lhs_inner.clone());
            let rhs_w = ktm_succ_n(j, rhs_inner.clone());
            let cong_p = prove_cong(ctx, &tmpl, &lhs_inner, &rhs_inner, raw_step)?;
            steps.push((lhs_w, rhs_w, cong_p));
        }
    }
    let nf = if has_zero {
        let lhs_inner = KTm::Add(Box::new(crate::kernel::ktm_zero_n1()), Box::new(b.clone()));
        let raw_step = KProof::Ax(KAxiom::N1AddZero(b.clone()));
        if ks.is_empty() {
            steps.push((lhs_inner, b.clone(), raw_step));
        } else {
            let tmpl = ktm_succ_n(ks.len(), KTm::Var(0));
            let lhs_w = ktm_succ_n(ks.len(), lhs_inner.clone());
            let rhs_w = ktm_succ_n(ks.len(), b.clone());
            let cong_p = prove_cong(ctx, &tmpl, &lhs_inner, b, raw_step)?;
            steps.push((lhs_w, rhs_w, cong_p));
        }
        ktm_succ_n(ks.len(), b.clone())
    } else {
        ktm_succ_n(
            ks.len(),
            KTm::Add(Box::new(cur), Box::new(b.clone())),
        )
    };
    Ok(Some((nf, steps)))
}

fn reduce_add_flat(ctx: &[Ty], a: &KTm, b: &KTm) -> Result<Option<(KTm, KProof)>, String> {
    let Some((nf, steps)) = reduce_add_steps_raw(ctx, a, b)? else {
        return Ok(None);
    };
    let start = KTm::Add(Box::new(a.clone()), Box::new(b.clone()));
    let prfs: Vec<KProof> = steps.into_iter().map(|(_, _, p)| p).collect();
    Ok(Some((nf, fold_eq_balanced(&start, &prfs))))
}

fn reduce_mul_flat(
    ctx: &[Ty],
    a: &KTm,
    b: &KTm,
    fuel: usize,
) -> Result<Option<(KTm, KProof)>, String> {
    let (ks, cur, has_zero) = peel_n1_succs(a);
    if ks.is_empty() && !has_zero {
        return Ok(None);
    }
    let b_shifted = ktm_shift(b);
    let mut flat_steps: Vec<KProof> = Vec::new();
    for (j, k_j) in ks.iter().enumerate() {
        let lhs_inner = KTm::Mul(Box::new(crate::kernel::ktm_succ(k_j.clone())), Box::new(b.clone()));
        let rhs_inner = KTm::Add(
            Box::new(b.clone()),
            Box::new(KTm::Mul(Box::new(k_j.clone()), Box::new(b.clone()))),
        );
        let raw_step = KProof::Ax(KAxiom::N1MulSucc(k_j.clone(), b.clone()));
        if j == 0 {
            flat_steps.push(raw_step);
        } else {
            let tmpl = add_left_n(j, &b_shifted, KTm::Var(0));
            flat_steps.push(prove_cong(ctx, &tmpl, &lhs_inner, &rhs_inner, raw_step)?);
        }
    }
    if has_zero {
        let lhs_inner = KTm::Mul(Box::new(crate::kernel::ktm_zero_n1()), Box::new(b.clone()));
        let rhs_inner = crate::kernel::ktm_zero_n1();
        let raw_step = KProof::Ax(KAxiom::N1MulZero(b.clone()));
        if ks.is_empty() {
            flat_steps.push(raw_step);
        } else {
            let tmpl = add_left_n(ks.len(), &b_shifted, KTm::Var(0));
            flat_steps.push(prove_cong(ctx, &tmpl, &lhs_inner, &rhs_inner, raw_step)?);
        }
        let mut acc = crate::kernel::ktm_zero_n1();
        for outer in (0..ks.len()).rev() {
            if let Some((next_acc, add_raw)) = reduce_add_steps_raw(ctx, b, &acc)? {
                if outer == 0 {
                    for (_, _, p) in add_raw {
                        flat_steps.push(p);
                    }
                } else {
                    let tmpl = add_left_n(outer, &b_shifted, KTm::Var(0));
                    for (l_s, r_s, p_s) in add_raw {
                        flat_steps.push(prove_cong(ctx, &tmpl, &l_s, &r_s, p_s)?);
                    }
                }
                acc = next_acc;
            } else {
                // `b` is symbolic: leave remaining nested `Add(b, ...)` and let outer simplifier finish.
                let mut cur_rem = acc;
                for _ in 0..=outer {
                    cur_rem = KTm::Add(Box::new(b.clone()), Box::new(cur_rem));
                }
                let start = KTm::Mul(Box::new(a.clone()), Box::new(b.clone()));
                return Ok(Some((cur_rem, fold_eq_balanced(&start, &flat_steps))));
            }
        }
        let start = KTm::Mul(Box::new(a.clone()), Box::new(b.clone()));
        return Ok(Some((acc, fold_eq_balanced(&start, &flat_steps))));
    }

    // `a = succ^m(cur)` with symbolic `cur`: if `b` reduces `Add(b, ...)` (e.g. `b = 0`), normalize!
    let mut mid_tm = KTm::Mul(Box::new(cur), Box::new(b.clone()));
    if match_tally_step(b) == Some(None) && fuel > 0 {
        for outer in (0..ks.len()).rev() {
            let lhs_inner = KTm::Add(Box::new(crate::kernel::ktm_zero_n1()), Box::new(mid_tm.clone()));
            let raw_step = KProof::Ax(KAxiom::N1AddZero(mid_tm.clone()));
            if outer == 0 {
                flat_steps.push(raw_step);
            } else {
                let tmpl = add_left_n(outer, &b_shifted, KTm::Var(0));
                flat_steps.push(prove_cong(ctx, &tmpl, &lhs_inner, &mid_tm, raw_step)?);
            }
        }
        let start = KTm::Mul(Box::new(a.clone()), Box::new(b.clone()));
        return Ok(Some((mid_tm, fold_eq_balanced(&start, &flat_steps))));
    }

    for _ in 0..ks.len() {
        mid_tm = KTm::Add(Box::new(b.clone()), Box::new(mid_tm));
    }
    let start = KTm::Mul(Box::new(a.clone()), Box::new(b.clone()));
    Ok(Some((mid_tm, fold_eq_balanced(&start, &flat_steps))))
}

fn restrict_map_ih(
    ih_prf: &KProof,
    m_sort: &Ty,
    new_sort: &Ty,
    old_bnd: &KTm,
    new_bnd: &KTm,
    new_le_old: &KProof,
) -> KProof {
    // Target: forall y : m_sort, (y <= new_bnd) -> P(y)
    // Inside `[y : m_sort] ++ ctx`, `[Hyp(0) : y <= shift(new_bnd)] ++ shift(Delta)`:
    let y_le_new = KFm::Sub(
        m_sort.clone(),
        new_sort.clone(),
        KTm::Var(0),
        ktm_shift(new_bnd),
    );
    let ih_sh = kproof_ren(ih_prf, &|i| i + 1, &|h| h + 1);
    let new_le_old_sh = kproof_ren(new_le_old, &|i| i + 1, &|h| h + 1);
    let y_le_old = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(
            KTm::Var(0),
            ktm_shift(new_bnd),
            ktm_shift(old_bnd),
        ))),
        Box::new(KProof::AndI(
            Box::new(KProof::Hyp(0)),
            Box::new(new_le_old_sh),
        )),
    );
    let body = KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(ih_sh), KTm::Var(0))),
        Box::new(y_le_old),
    );
    KProof::ForallI(m_sort.clone(), Box::new(KProof::ImpI(y_le_new, Box::new(body))))
}

fn sigma_sides(sum_ty: &Ty) -> (Ty, Ty) {
    match sum_ty {
        Ty::Sum(a, b) => ((**a).clone(), (**b).clone()),
        _ => unreachable!(),
    }
}

fn prove_map_id_open(
    ctx: &[Ty],
    d: usize,
    g: &Ty,
    full_alphas: &[Ty],
    arg: &KTm,
    full_bs: &[KTm],
    ihs: &[KProof],
) -> Result<KProof, String> {
    if !wf_ty(d, g) {
        return Err("prove_closed_func_map_id: functor variable out of closed scope".to_string());
    }
    let a_g = ty_inst(full_alphas, g);
    match g {
        Ty::Var(j) => {
            if *j >= d || *j >= ihs.len() {
                return Err("prove_closed_func_map_id: missing IH for recursive variable".to_string());
            }
            let p_d5 = KProof::Ax(KAxiom::D5Var(
                full_alphas.to_vec(),
                full_bs.to_vec(),
                *j,
                arg.clone(),
            ));
            let p_refl = prove_sub_refl(ctx, arg)?;
            let p_ih = KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(ihs[*j].clone()), arg.clone())),
                Box::new(p_refl),
            );
            Ok(KProof::EqTrans(Box::new(p_d5), Box::new(p_ih)))
        }
        Ty::Zero => {
            let lhs = KTm::Map {
                func_ty: Ty::Zero,
                alphas: full_alphas.to_vec(),
                arg: Box::new(arg.clone()),
                branches: full_bs.to_vec(),
            };
            Ok(KProof::BotE(
                KFm::Eq(Ty::Zero, lhs, arg.clone()),
                Box::new(KProof::Ax(KAxiom::D1Zero(arg.clone()))),
            ))
        }
        Ty::One => {
            let p_arg_unit = KProof::Ax(KAxiom::D1One(arg.clone()));
            let lhs_tmpl = KTm::Map {
                func_ty: Ty::One,
                alphas: full_alphas.to_vec(),
                arg: Box::new(KTm::Var(0)),
                branches: full_bs.iter().map(lift_under_one).collect(),
            };
            let p_cong = prove_cong(ctx, &lhs_tmpl, arg, &KTm::Unit, p_arg_unit.clone())?;
            let p_d5 = KProof::Ax(KAxiom::D5One(full_alphas.to_vec(), full_bs.to_vec()));
            let p_unit_arg = KProof::EqSym(Box::new(p_arg_unit));
            Ok(KProof::EqTrans(
                Box::new(KProof::EqTrans(Box::new(p_cong), Box::new(p_d5))),
                Box::new(p_unit_arg),
            ))
        }
        Ty::Prod(g1, g2) => {
            let a1 = ty_inst(full_alphas, g1);
            let a2 = ty_inst(full_alphas, g2);
            let fst_tm = KTm::Fst(Box::new(arg.clone()));
            let snd_tm = KTm::Snd(Box::new(arg.clone()));
            let pair_tm = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
            let p_eta = KProof::Ax(KAxiom::D2Eta(arg.clone()));

            let map_tmpl = KTm::Map {
                func_ty: g.clone(),
                alphas: full_alphas.to_vec(),
                arg: Box::new(KTm::Var(0)),
                branches: full_bs.iter().map(lift_under_one).collect(),
            };
            let p_step1 = prove_cong(ctx, &map_tmpl, arg, &pair_tm, p_eta.clone())?;
            let p_d5 = KProof::Ax(KAxiom::D5Prod(
                (**g1).clone(),
                (**g2).clone(),
                full_alphas.to_vec(),
                full_bs.to_vec(),
                fst_tm.clone(),
                snd_tm.clone(),
            ));

            // Prove `fst(arg) <= arg` and `snd(arg) <= arg` via S2 + D2Eta.
            let p_fst_refl = prove_sub_refl(ctx, &fst_tm)?;
            let p_fst_sub_pair = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                    fst_tm.clone(),
                    fst_tm.clone(),
                    snd_tm.clone(),
                ))))),
                Box::new(KProof::OrI1(
                    Box::new(KProof::OrI2(
                        KFm::Eq(a1.clone(), fst_tm.clone(), pair_tm.clone()),
                        Box::new(p_fst_refl),
                    )),
                    KFm::Sub(a1.clone(), a2.clone(), fst_tm.clone(), snd_tm.clone()),
                )),
            );
            // Fix S2 Eq guard (`Bot` if `a1 != a1 * a2`): always safe via `kfm_guard_eq`.
            let fst_guard_eq = crate::kernel::kfm_guard_eq(
                &a1,
                &a_g,
                KFm::Eq(a1.clone(), fst_tm.clone(), pair_tm.clone()),
            );
            let p_fst_sub_pair = if a1 == a_g {
                p_fst_sub_pair
            } else {
                let p_fr = prove_sub_refl(ctx, &fst_tm)?;
                KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                        fst_tm.clone(),
                        fst_tm.clone(),
                        snd_tm.clone(),
                    ))))),
                    Box::new(KProof::OrI1(
                        Box::new(KProof::OrI2(fst_guard_eq, Box::new(p_fr))),
                        KFm::Sub(a1.clone(), a2.clone(), fst_tm.clone(), snd_tm.clone()),
                    )),
                )
            };
            let p_fst_le_arg = KProof::EqE(
                KFm::Sub(a1.clone(), a_g.clone(), ktm_shift(&fst_tm), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(p_eta.clone()))),
                Box::new(p_fst_sub_pair),
            );

            let p_snd_refl = prove_sub_refl(ctx, &snd_tm)?;
            let snd_guard_eq = crate::kernel::kfm_guard_eq(
                &a2,
                &a_g,
                KFm::Eq(a2.clone(), snd_tm.clone(), pair_tm.clone()),
            );
            let p_snd_sub_pair = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                    snd_tm.clone(),
                    fst_tm.clone(),
                    snd_tm.clone(),
                ))))),
                Box::new(KProof::OrI2(
                    KFm::Or(
                        Box::new(snd_guard_eq),
                        Box::new(KFm::Sub(a2.clone(), a1.clone(), snd_tm.clone(), fst_tm.clone())),
                    ),
                    Box::new(p_snd_refl),
                )),
            );
            let p_snd_le_arg = KProof::EqE(
                KFm::Sub(a2.clone(), a_g.clone(), ktm_shift(&snd_tm), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(p_eta.clone()))),
                Box::new(p_snd_sub_pair),
            );

            let mut ihs_l = Vec::with_capacity(ihs.len());
            let mut ihs_r = Vec::with_capacity(ihs.len());
            for (j, ih) in ihs.iter().enumerate() {
                ihs_l.push(restrict_map_ih(
                    ih,
                    &full_alphas[j],
                    &a1,
                    arg,
                    &fst_tm,
                    &p_fst_le_arg,
                ));
                ihs_r.push(restrict_map_ih(
                    ih,
                    &full_alphas[j],
                    &a2,
                    arg,
                    &snd_tm,
                    &p_snd_le_arg,
                ));
            }
            let p_l = prove_map_id_open(ctx, d, g1, full_alphas, &fst_tm, full_bs, &ihs_l)?;
            let p_r = prove_map_id_open(ctx, d, g2, full_alphas, &snd_tm, full_bs, &ihs_r)?;

            let map_fst = KTm::Map {
                func_ty: (**g1).clone(),
                alphas: full_alphas.to_vec(),
                arg: Box::new(fst_tm.clone()),
                branches: full_bs.to_vec(),
            };
            let map_snd = KTm::Map {
                func_ty: (**g2).clone(),
                alphas: full_alphas.to_vec(),
                arg: Box::new(snd_tm.clone()),
                branches: full_bs.to_vec(),
            };
            let p_pair1 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(KTm::Var(0)), Box::new(ktm_shift(&map_snd))),
                &map_fst,
                &fst_tm,
                p_l,
            )?;
            let p_pair2 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(ktm_shift(&fst_tm)), Box::new(KTm::Var(0))),
                &map_snd,
                &snd_tm,
                p_r,
            )?;
            let p_eta_sym = KProof::EqSym(Box::new(p_eta));
            Ok(KProof::EqTrans(
                Box::new(KProof::EqTrans(Box::new(p_step1), Box::new(p_d5))),
                Box::new(KProof::EqTrans(
                    Box::new(p_pair1),
                    Box::new(KProof::EqTrans(Box::new(p_pair2), Box::new(p_eta_sym))),
                )),
            ))
        }
        Ty::Sum(g1, g2) => {
            let (a1, a2) = sigma_sides(&a_g);
            let lifted_bs: Vec<KTm> = full_bs.iter().map(lift_under_one).collect();
            let base_eq_motive = KFm::Eq(
                a_g.clone(),
                KTm::Map {
                    func_ty: g.clone(),
                    alphas: full_alphas.to_vec(),
                    arg: Box::new(KTm::Var(0)),
                    branches: lifted_bs.clone(),
                },
                KTm::Var(0),
            );

            let (motive, use_guard) = if d == 0 {
                (base_eq_motive, false)
            } else {
                let guard = KFm::Eq(a_g.clone(), ktm_shift(arg), KTm::Var(0));
                (KFm::Imp(Box::new(guard), Box::new(base_eq_motive)), true)
            };

            let build_arm = |is_left: bool| -> Result<KProof, String> {
                let branch_ty = if is_left { a1.clone() } else { a2.clone() };
                let g_sub = if is_left { g1 } else { g2 };
                let mut ctx_arm = Vec::with_capacity(ctx.len() + 1);
                ctx_arm.push(branch_ty.clone());
                ctx_arm.extend_from_slice(ctx);

                let inj_tm = if is_left {
                    KTm::Inl(a1.clone(), a2.clone(), Box::new(KTm::Var(0)))
                } else {
                    KTm::Inr(a1.clone(), a2.clone(), Box::new(KTm::Var(0)))
                };
                let d5_ax = if is_left {
                    KAxiom::D5SumL(
                        (**g1).clone(),
                        (**g2).clone(),
                        full_alphas.to_vec(),
                        lifted_bs.clone(),
                        KTm::Var(0),
                    )
                } else {
                    KAxiom::D5SumR(
                        (**g1).clone(),
                        (**g2).clone(),
                        full_alphas.to_vec(),
                        lifted_bs.clone(),
                        KTm::Var(0),
                    )
                };
                let p_d5 = KProof::Ax(d5_ax);

                let arm_ihs: Vec<KProof> = if use_guard {
                    // Inside `[v : branch_ty] ++ ctx`, `[Hyp(0) : shift(arg) = inj_tm] ++ shift(Delta)`.
                    let p_v_refl = prove_sub_refl(&ctx_arm, &KTm::Var(0))?;
                    let guard_sum = crate::kernel::kfm_guard_eq(
                        &branch_ty,
                        &a_g,
                        KFm::Eq(branch_ty.clone(), KTm::Var(0), inj_tm.clone()),
                    );
                    let s_ax = if is_left {
                        KProof::Ax(KAxiom::S3L(a2.clone(), KTm::Var(0), KTm::Var(0)))
                    } else {
                        KProof::Ax(KAxiom::S3R(a1.clone(), KTm::Var(0), KTm::Var(0)))
                    };
                    let p_v_le_inj = KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(s_ax))),
                        Box::new(KProof::OrI2(guard_sum, Box::new(p_v_refl))),
                    );
                    let p_v_le_arg = KProof::EqE(
                        KFm::Sub(branch_ty.clone(), a_g.clone(), KTm::Var(1), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
                        Box::new(p_v_le_inj),
                    );
                    ihs.iter()
                        .enumerate()
                        .map(|(j, ih)| {
                            let ih_in_arm = kproof_ren(ih, &|i| i + 1, &|h| h + 1);
                            restrict_map_ih(
                                &ih_in_arm,
                                &full_alphas[j],
                                &branch_ty,
                                &ktm_shift(arg),
                                &KTm::Var(0),
                                &p_v_le_arg,
                            )
                        })
                        .collect()
                } else {
                    Vec::new()
                };

                let p_sub = prove_map_id_open(
                    &ctx_arm,
                    d,
                    g_sub,
                    full_alphas,
                    &KTm::Var(0),
                    &lifted_bs,
                    &arm_ihs,
                )?;
                let map_sub = KTm::Map {
                    func_ty: (**g_sub).clone(),
                    alphas: full_alphas.to_vec(),
                    arg: Box::new(KTm::Var(0)),
                    branches: lifted_bs.clone(),
                };
                let inj_tmpl = if is_left {
                    KTm::Inl(a1.clone(), a2.clone(), Box::new(KTm::Var(0)))
                } else {
                    KTm::Inr(a1.clone(), a2.clone(), Box::new(KTm::Var(0)))
                };
                let p_cong = prove_cong(&ctx_arm, &inj_tmpl, &map_sub, &KTm::Var(0), p_sub)?;
                let p_eq = KProof::EqTrans(Box::new(p_d5), Box::new(p_cong));
                if use_guard {
                    let eq_hyp = KFm::Eq(a_g.clone(), ktm_shift(arg), inj_tm);
                    Ok(KProof::ImpI(eq_hyp, Box::new(p_eq)))
                } else {
                    Ok(p_eq)
                }
            };

            let left_branch = build_arm(true)?;
            let right_branch = build_arm(false)?;
            let cases_prf = KProof::SumCases {
                scrut: arg.clone(),
                motive,
                left_branch: Box::new(left_branch),
                right_branch: Box::new(right_branch),
            };
            if use_guard {
                Ok(KProof::ImpE(
                    Box::new(cases_prf),
                    Box::new(KProof::EqI(arg.clone())),
                ))
            } else {
                Ok(cases_prf)
            }
        }
        Ty::Mu(h) => {
            let mu_h = Ty::mu((**h).clone());
            let m_new = a_g.clone();
            let lifted_bs: Vec<KTm> = full_bs.iter().map(lift_under_one).collect();
            let phi = KFm::Eq(
                m_new.clone(),
                KTm::Map {
                    func_ty: mu_h.clone(),
                    alphas: full_alphas.to_vec(),
                    arg: Box::new(KTm::Var(0)),
                    branches: lifted_bs.clone(),
                },
                KTm::Var(0),
            );
            let sub_ax =
                KAxiom::SubInd(Mode::Intuitionistic, m_new.clone(), arg.clone(), phi.clone());

            // Body proof inside `ctx_x = [x : m_new] ++ ctx`,
            // `Delta_x = [Hyp(0) = ind_hyp_ante, Hyp(1) = x <= shift(arg)] ++ shift(Delta)`:
            let mut ctx_x = Vec::with_capacity(ctx.len() + 1);
            ctx_x.push(m_new.clone());
            ctx_x.extend_from_slice(ctx);

            let x_tm = KTm::Var(0);
            let out_x = KTm::Out(Box::new(x_tm.clone()));
            let h_alpha = ty_subst(h, &|i| up_ty_list(full_alphas, i));
            let unf_m = unfold_mu(&h_alpha);

            // Prove `out(x) <= x` and `out(x) <= shift(arg)`.
            let out_sub_refl = prove_sub_refl(&ctx_x, &out_x)?;
            let s4_out = KProof::Ax(KAxiom::S4(h_alpha.clone(), out_x.clone(), out_x.clone()));
            let out_guard = crate::kernel::kfm_guard_eq(
                &unf_m,
                &m_new,
                KFm::Eq(
                    unf_m.clone(),
                    out_x.clone(),
                    KTm::In(h_alpha.clone(), Box::new(out_x.clone())),
                ),
            );
            let out_le_inout = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s4_out))),
                Box::new(KProof::OrI2(out_guard, Box::new(out_sub_refl))),
            );
            let out_le_x = KProof::EqE(
                KFm::Sub(unf_m.clone(), m_new.clone(), ktm_shift(&out_x), KTm::Var(0)),
                Box::new(KProof::Ax(KAxiom::D4Eta(x_tm.clone()))),
                Box::new(out_le_inout),
            );
            let out_le_arg = KProof::ImpE(
                Box::new(KProof::Ax(KAxiom::S5Trans(
                    out_x.clone(),
                    x_tm.clone(),
                    ktm_shift(arg),
                ))),
                Box::new(KProof::AndI(Box::new(out_le_x), Box::new(KProof::Hyp(1)))),
            );

            // Build `outer_alphas = [m_new] ++ full_alphas`, `outer_bs = [rec_map] ++ lifted_bs`,
            // and `inner_ihs = [Hyp(0)] ++ restricted(ihs)`.
            let rec_bs: Vec<KTm> = lifted_bs.iter().map(lift_under_one).collect();
            let rec_map = KTm::Map {
                func_ty: mu_h.clone(),
                alphas: full_alphas.to_vec(),
                arg: Box::new(KTm::Var(0)),
                branches: rec_bs,
            };
            let mut outer_alphas = Vec::with_capacity(full_alphas.len() + 1);
            outer_alphas.push(m_new.clone());
            outer_alphas.extend_from_slice(full_alphas);

            let mut outer_bs = Vec::with_capacity(lifted_bs.len() + 1);
            outer_bs.push(rec_map);
            outer_bs.extend_from_slice(&lifted_bs);

            let mut inner_ihs = Vec::with_capacity(ihs.len() + 1);
            inner_ihs.push(KProof::Hyp(0));
            for (j, ih) in ihs.iter().enumerate() {
                let ih_in_x = kproof_ren(ih, &|i| i + 1, &|hk| hk + 2);
                inner_ihs.push(restrict_map_ih(
                    &ih_in_x,
                    &full_alphas[j],
                    &unf_m,
                    &ktm_shift(arg),
                    &out_x,
                    &out_le_arg,
                ));
            }

            let p_body = prove_map_id_open(
                &ctx_x,
                d + 1,
                h,
                &outer_alphas,
                &out_x,
                &outer_bs,
                &inner_ihs,
            )?;

            // Chain: map[mu(h)](x) = map[mu(h)](in(out(x))) = in(map[h](out(x))) = in(out(x)) = x
            let d4_eta_x = KProof::Ax(KAxiom::D4Eta(x_tm.clone()));
            let in_out_x = KTm::In(h_alpha.clone(), Box::new(out_x.clone()));
            let map_mu_tmpl = KTm::Map {
                func_ty: mu_h,
                alphas: full_alphas.to_vec(),
                arg: Box::new(KTm::Var(0)),
                branches: lifted_bs.iter().map(lift_under_one).collect(),
            };
            let p_step1 = prove_cong(
                &ctx_x,
                &map_mu_tmpl,
                &x_tm,
                &in_out_x,
                KProof::EqSym(Box::new(d4_eta_x.clone())),
            )?;
            let p_d5_mu = KProof::Ax(KAxiom::D5Mu(
                (**h).clone(),
                full_alphas.to_vec(),
                lifted_bs,
                out_x.clone(),
            ));
            let map_h_out = KTm::Map {
                func_ty: (**h).clone(),
                alphas: outer_alphas,
                arg: Box::new(out_x.clone()),
                branches: outer_bs,
            };
            let p_step3 = prove_cong(
                &ctx_x,
                &KTm::In(h_alpha, Box::new(KTm::Var(0))),
                &map_h_out,
                &out_x,
                p_body,
            )?;
            let step_body = KProof::EqTrans(
                Box::new(KProof::EqTrans(Box::new(p_step1), Box::new(p_d5_mu))),
                Box::new(KProof::EqTrans(Box::new(p_step3), Box::new(d4_eta_x))),
            );

            let ih_fm = ind_hyp_ante(Mode::Intuitionistic, &m_new, &phi);
            let bnd_fm = KFm::Sub(m_new.clone(), m_new.clone(), KTm::Var(0), ktm_shift(arg));
            let step_closed = KProof::ForallI(
                m_new,
                Box::new(KProof::ImpI(
                    bnd_fm,
                    Box::new(KProof::ImpI(ih_fm, Box::new(step_body))),
                )),
            );
            let forall_prf = KProof::ImpE(Box::new(KProof::Ax(sub_ax)), Box::new(step_closed));
            let arg_refl = prove_sub_refl(ctx, arg)?;
            Ok(KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(forall_prf), arg.clone())),
                Box::new(arg_refl),
            ))
        }
    }
}

/// Construct a `[muIPV]` proof of `Map { func_ty, alphas, arg, branches } = arg` for any closed `func_ty`.
pub fn prove_closed_func_map_id(
    ctx: &[Ty],
    func_ty: &Ty,
    alphas: &[Ty],
    arg: &KTm,
    branches: &[KTm],
) -> Result<KProof, String> {
    if !is_closed(func_ty) {
        return Err("prove_closed_func_map_id: func_ty must be closed".to_string());
    }
    if !alphas.iter().all(is_closed) {
        return Err("prove_closed_func_map_id: alphas must be closed".to_string());
    }
    if infer_ktype(ctx, arg).as_ref() != Some(func_ty) {
        return Err("prove_closed_func_map_id: arg type mismatch".to_string());
    }
    if infer_kbranches(ctx, alphas, branches).is_none() {
        return Err("prove_closed_func_map_id: branch typing failed".to_string());
    }
    prove_map_id_open(ctx, 0, func_ty, alphas, arg, branches, &[])
}

/// Returns `true` iff `ty` contains no inductive `Ty::Mu` binders and no open `Ty::Var`s.
pub fn is_mu_free(ty: &Ty) -> bool {
    match ty {
        Ty::Zero | Ty::One => true,
        Ty::Var(_) | Ty::Mu(_) => false,
        Ty::Sum(a, b) | Ty::Prod(a, b) => is_mu_free(a) && is_mu_free(b),
    }
}

/// If every inhabitant of `ty` has the same constant constructor norm `c`, return `Some(c)`.
pub fn fixed_mu_free_norm(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::One => Some(1),
        Ty::Prod(a, b) => Some(1usize + fixed_mu_free_norm(a)? + fixed_mu_free_norm(b)?),
        Ty::Sum(a, b) => {
            let ka = fixed_mu_free_norm(a)?;
            let kb = fixed_mu_free_norm(b)?;
            if ka == kb {
                Some(1usize + ka)
            } else {
                None
            }
        }
        Ty::Zero | Ty::Var(_) | Ty::Mu(_) => None,
    }
}

/// Construct a `[muIPV]` proof of `|tm| = ktm_nat(c)` when `fixed_mu_free_norm(ty) == Some(c)`.
pub fn prove_fixed_mu_free_norm_eq(
    ctx: &[Ty],
    tm: &KTm,
    ty: &Ty,
) -> Result<Option<(usize, KProof)>, String> {
    let Some(c) = fixed_mu_free_norm(ty) else {
        return Ok(None);
    };
    if infer_ktype(ctx, tm).as_ref() != Some(ty) {
        return Err("prove_fixed_mu_free_norm_eq: term sort mismatch".to_string());
    }
    let prf = match ty {
        Ty::One => {
            let p_unit = KProof::Ax(KAxiom::D1One(tm.clone()));
            let p_cong = prove_cong(
                ctx,
                &KTm::Norm(Box::new(KTm::Var(0))),
                tm,
                &KTm::Unit,
                p_unit,
            )?;
            KProof::EqTrans(Box::new(p_cong), Box::new(KProof::Ax(KAxiom::N2Unit)))
        }
        Ty::Prod(a, b) => {
            let fst_tm = KTm::Fst(Box::new(tm.clone()));
            let snd_tm = KTm::Snd(Box::new(tm.clone()));
            let pair_tm = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
            let p_eta = KProof::Ax(KAxiom::D2Eta(tm.clone()));
            let p_n_pair = prove_cong(
                ctx,
                &KTm::Norm(Box::new(KTm::Var(0))),
                tm,
                &pair_tm,
                p_eta,
            )?;
            let p_n2 = KProof::Ax(KAxiom::N2Pair(fst_tm.clone(), snd_tm.clone()));
            let (ca, pa) = prove_fixed_mu_free_norm_eq(ctx, &fst_tm, a)?.unwrap();
            let (cb, pb) = prove_fixed_mu_free_norm_eq(ctx, &snd_tm, b)?.unwrap();
            let p_l = prove_cong(
                ctx,
                &crate::kernel::ktm_succ(KTm::Add(
                    Box::new(KTm::Var(0)),
                    Box::new(ktm_shift(&KTm::Norm(Box::new(snd_tm.clone())))),
                )),
                &KTm::Norm(Box::new(fst_tm)),
                &ktm_nat(ca),
                pa,
            )?;
            let p_r = prove_cong(
                ctx,
                &crate::kernel::ktm_succ(KTm::Add(
                    Box::new(ktm_shift(&ktm_nat(ca))),
                    Box::new(KTm::Var(0)),
                )),
                &KTm::Norm(Box::new(snd_tm)),
                &ktm_nat(cb),
                pb,
            )?;
            let arith_lhs = crate::kernel::ktm_succ(KTm::Add(
                Box::new(ktm_nat(ca)),
                Box::new(ktm_nat(cb)),
            ));
            let (nf, p_arith) = reduce_term_eq(ctx, &arith_lhs, 256)?;
            if !ktm_eq_erased(&nf, &ktm_nat(c)) {
                return Err("prove_fixed_mu_free_norm_eq: unexpected tally normal form".to_string());
            }
            KProof::EqTrans(
                Box::new(KProof::EqTrans(Box::new(p_n_pair), Box::new(p_n2))),
                Box::new(KProof::EqTrans(
                    Box::new(p_l),
                    Box::new(KProof::EqTrans(Box::new(p_r), Box::new(p_arith))),
                )),
            )
        }
        Ty::Sum(a, b) => {
            let n1 = ty_n1();
            let motive = KFm::Eq(
                n1.clone(),
                KTm::Norm(Box::new(KTm::Var(0))),
                ktm_nat(c),
            );
            let build_arm = |branch_ty: &Ty, is_left: bool| -> Result<KProof, String> {
                let mut ctx_arm = Vec::with_capacity(ctx.len() + 1);
                ctx_arm.push(branch_ty.clone());
                ctx_arm.extend_from_slice(ctx);
                let (k_sub, p_sub) = prove_fixed_mu_free_norm_eq(&ctx_arm, &KTm::Var(0), branch_ty)?
                    .ok_or_else(|| "missing fixed norm on sum branch".to_string())?;
                let _ = k_sub;
                let p_n2 = if is_left {
                    KProof::Ax(KAxiom::N2Inl((**b).clone(), KTm::Var(0)))
                } else {
                    KProof::Ax(KAxiom::N2Inr((**a).clone(), KTm::Var(0)))
                };
                let p_succ = prove_cong(
                    &ctx_arm,
                    &crate::kernel::ktm_succ(KTm::Var(0)),
                    &KTm::Norm(Box::new(KTm::Var(0))),
                    &ktm_nat(k_sub),
                    p_sub,
                )?;
                Ok(KProof::EqTrans(Box::new(p_n2), Box::new(p_succ)))
            };
            let left_branch = build_arm(a, true)?;
            let right_branch = build_arm(b, false)?;
            KProof::SumCases {
                scrut: tm.clone(),
                motive,
                left_branch: Box::new(left_branch),
                right_branch: Box::new(right_branch),
            }
        }
        _ => unreachable!(),
    };
    Ok(Some((c, prf)))
}

/// Maximum initial-algebra norm across inhabitants of an inhabited `mu`-free sort (`None` if empty).
pub fn mu_free_max_norm(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::Zero | Ty::Var(_) | Ty::Mu(_) => None,
        Ty::One => Some(1),
        Ty::Prod(a, b) => Some(1usize + mu_free_max_norm(a)? + mu_free_max_norm(b)?),
        Ty::Sum(a, b) => match (mu_free_max_norm(a), mu_free_max_norm(b)) {
            (Some(ka), Some(kb)) => Some(1usize + ka.max(kb)),
            (Some(ka), None) => Some(1usize + ka),
            (None, Some(kb)) => Some(1usize + kb),
            (None, None) => None,
        },
    }
}

/// Remark 4.6 canonical `N1` bound term `b_sigma` satisfying `|v| <= |b_sigma|` for all `v : sigma`.
pub fn mu_free_bound_term(ty: &Ty) -> KTm {
    match mu_free_max_norm(ty) {
        Some(k) => ktm_nat(k / 2),
        None => KTm::Unit,
    }
}

pub(crate) fn _ty_shift_unused_marker(_: &Ty) -> Ty {
    ty_shift(&ty_subst0(&Ty::One, &ty_n1()))
}

