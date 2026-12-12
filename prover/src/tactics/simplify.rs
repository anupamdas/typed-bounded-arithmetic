//! Term/formula abstraction, congruence, rewriting, and computational normalization
//! (`D2`-`D5`, `N1`, `N2`) emitting pure Layer 1 `KProof` terms.

use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kaxiom, infer_ktype, kfm_subst0, ktm_eq_erased, ktm_ren, ktm_shift, ktm_subst0, ty_inst,
    ty_n1, ty_subst, KAxiom, KFm, KProof, KTm, Ty,
};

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

/// Normalize `tm` computationally using `muIPV` equational axioms (`D2`-`D5`, `N1`, `N2`),
/// returning `(nf, prf)` where `prf` proves `Eq(sigma, tm, nf)`.
pub fn reduce_term_eq(ctx: &[Ty], tm: &KTm, fuel: usize) -> Result<(KTm, KProof), String> {
    let _ = infer_ktype(ctx, tm)
        .ok_or_else(|| "reduce_term_eq: ill-typed term".to_string())?;
    if fuel == 0 {
        return Ok((tm.clone(), KProof::EqI(tm.clone())));
    }

    // Step 1: Normalize non-binder subterms and rebuild with congruence.
    let (cur_tm, cur_prf) = match tm {
        KTm::Var(_) | KTm::Absurd(_, _) | KTm::Unit | KTm::Iter { .. } => {
            (tm.clone(), KProof::EqI(tm.clone()))
        }
        KTm::Pair(a, b) => {
            let (a1, pa) = reduce_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq(ctx, b, fuel - 1)?;
            let mid = KTm::Pair(Box::new(a1.clone()), Box::new((**b).clone()));
            let out = KTm::Pair(Box::new(a1.clone()), Box::new(b1.clone()));
            let p1 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                a,
                &a1,
                pa,
            )?;
            let p2 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                b,
                &b1,
                pb,
            )?;
            let ch = chain_eq(tm, &mid, p1, &out, p2);
            (out, ch)
        }
        KTm::Fst(r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(ctx, &KTm::Fst(Box::new(KTm::Var(0))), r, &r1, pr)?;
            (KTm::Fst(Box::new(r1)), p)
        }
        KTm::Snd(r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(ctx, &KTm::Snd(Box::new(KTm::Var(0))), r, &r1, pr)?;
            (KTm::Snd(Box::new(r1)), p)
        }
        KTm::Inl(s, t, r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(
                ctx,
                &KTm::Inl(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                r,
                &r1,
                pr,
            )?;
            (KTm::Inl(s.clone(), t.clone(), Box::new(r1)), p)
        }
        KTm::Inr(s, t, r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(
                ctx,
                &KTm::Inr(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                r,
                &r1,
                pr,
            )?;
            (KTm::Inr(s.clone(), t.clone(), Box::new(r1)), p)
        }
        KTm::In(f, r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(ctx, &KTm::In(f.clone(), Box::new(KTm::Var(0))), r, &r1, pr)?;
            (KTm::In(f.clone(), Box::new(r1)), p)
        }
        KTm::Out(r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(ctx, &KTm::Out(Box::new(KTm::Var(0))), r, &r1, pr)?;
            (KTm::Out(Box::new(r1)), p)
        }
        KTm::Norm(r) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let p = prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), r, &r1, pr)?;
            (KTm::Norm(Box::new(r1)), p)
        }
        KTm::Add(a, b) => {
            let (a1, pa) = reduce_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq(ctx, b, fuel - 1)?;
            let mid = KTm::Add(Box::new(a1.clone()), Box::new((**b).clone()));
            let out = KTm::Add(Box::new(a1.clone()), Box::new(b1.clone()));
            let p1 = prove_cong(
                ctx,
                &KTm::Add(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                a,
                &a1,
                pa,
            )?;
            let p2 = prove_cong(
                ctx,
                &KTm::Add(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                b,
                &b1,
                pb,
            )?;
            let ch = chain_eq(tm, &mid, p1, &out, p2);
            (out, ch)
        }
        KTm::Mul(a, b) => {
            let (a1, pa) = reduce_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_term_eq(ctx, b, fuel - 1)?;
            let mid = KTm::Mul(Box::new(a1.clone()), Box::new((**b).clone()));
            let out = KTm::Mul(Box::new(a1.clone()), Box::new(b1.clone()));
            let p1 = prove_cong(
                ctx,
                &KTm::Mul(Box::new(KTm::Var(0)), Box::new(ktm_shift(b))),
                a,
                &a1,
                pa,
            )?;
            let p2 = prove_cong(
                ctx,
                &KTm::Mul(Box::new(ktm_shift(&a1)), Box::new(KTm::Var(0))),
                b,
                &b1,
                pb,
            )?;
            let ch = chain_eq(tm, &mid, p1, &out, p2);
            (out, ch)
        }
        KTm::Case(r, u, v) => {
            let (r1, pr) = reduce_term_eq(ctx, r, fuel - 1)?;
            let out = KTm::Case(Box::new(r1), u.clone(), v.clone());
            let p = prove_cong(
                ctx,
                &KTm::Case(
                    Box::new(KTm::Var(0)),
                    Box::new(lift_under_one(u)),
                    Box::new(lift_under_one(v)),
                ),
                r,
                match &out {
                    KTm::Case(rr, _, _) => rr,
                    _ => unreachable!(),
                },
                pr,
            )?;
            (out, p)
        }
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let (arg1, parg) = reduce_term_eq(ctx, arg, fuel - 1)?;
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
    };

    // Step 2: Check head redex on `cur_tm` (using balanced flat loops for N1 Add/Mul).
    if let KTm::Add(a1, b1) = &cur_tm {
        if let Some((nf, p_head)) = reduce_add_flat(ctx, a1, b1)? {
            let prf = chain_eq(tm, &cur_tm, cur_prf, &nf, p_head);
            return Ok((nf, prf));
        }
    }
    if let KTm::Mul(a1, b1) = &cur_tm {
        if let Some((nf, p_head)) = reduce_mul_flat(ctx, a1, b1, fuel - 1)? {
            let prf = chain_eq(tm, &cur_tm, cur_prf, &nf, p_head);
            return Ok((nf, prf));
        }
    }

    let head_ax: Option<KAxiom> = match &cur_tm {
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
    };

    if let Some(ax) = head_ax {
        if let Ok((KFm::Eq(_, lhs_ax, rhs_ax), _)) = check_kaxiom(ctx, &ax) {
            if ktm_eq_erased(&cur_tm, &lhs_ax) {
                let p_step = KProof::Ax(ax);
                let p_to_rhs = chain_eq(tm, &cur_tm, cur_prf, &rhs_ax, p_step);
                let (nf, p_rest) = reduce_term_eq(ctx, &rhs_ax, fuel - 1)?;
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
