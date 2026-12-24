//! Constructive `[muIPV]` ground `Delta^sub_0` decision procedure (`decide`).
//! Handles closed ground equalities, substructures, Boolean connectives,
//! bounded `Iter` unfolding via Cobham's `(I1)` guard, and bounded `Delta^sub_0` quantifiers.

use crate::kernel::types::up_ren;
use crate::kernel::{
    f_n1, is_delta0, iter_step_cand, kfm_guard_eq, kfm_not, kfm_shift, kfm_strict_sub, kfm_subst0,
    ktm_eq_erased, ktm_nat, ktm_ren, ktm_shift, ktm_subst0, ktm_succ, ty_n1, unfold_mu, uses_var,
    KAxiom, KFm, KProof, KTm, Ty,
};
use crate::tactics::induct::kproof_ren;
use crate::tactics::simplify::{prove_cong, reduce_term_eq};
use crate::tactics::sub_auto::{prove_sub_auto_raw, refute_ctor_eq, refute_ctor_sub};
use crate::tactics::sub_refl::prove_sub_refl;

const MAX_DECIDE_BOUND_NODES: usize = 256;

fn eq_trans(a: KProof, b: KProof) -> KProof {
    KProof::EqTrans(Box::new(a), Box::new(b))
}

fn chain_eq(tm1: &KTm, tm2: &KTm, p1: KProof, tm3: &KTm, p2: KProof) -> KProof {
    if ktm_eq_erased(tm1, tm2) {
        return p2;
    }
    if ktm_eq_erased(tm2, tm3) {
        return p1;
    }
    let _ = tm1;
    eq_trans(p1, p2)
}

fn lift_under_one(tm: &KTm) -> KTm {
    ktm_ren(tm, &|i| up_ren(&|j| j + 1, i))
}

fn ktm_has_free_vars(tm: &KTm, depth: usize) -> bool {
    match tm {
        KTm::Var(x) => *x >= depth,
        KTm::Unit => false,
        KTm::Absurd(_, r)
        | KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r)
        | KTm::Norm(r) => ktm_has_free_vars(r, depth),
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            ktm_has_free_vars(a, depth) || ktm_has_free_vars(b, depth)
        }
        KTm::Case(s, l, r) => {
            ktm_has_free_vars(s, depth)
                || ktm_has_free_vars(l, depth + 1)
                || ktm_has_free_vars(r, depth + 1)
        }
        KTm::Map { arg, branches, .. } => {
            ktm_has_free_vars(arg, depth)
                || branches.iter().any(|b| ktm_has_free_vars(b, depth + 1))
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            ktm_has_free_vars(scrut, depth)
                || ktm_has_free_vars(step, depth + 1)
                || ktm_has_free_vars(bound, depth)
        }
    }
}

fn kfm_has_free_vars(fm: &KFm, depth: usize) -> bool {
    match fm {
        KFm::Bot | KFm::Top => false,
        KFm::Eq(_, a, b) | KFm::Sub(_, _, a, b) => {
            ktm_has_free_vars(a, depth) || ktm_has_free_vars(b, depth)
        }
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => {
            kfm_has_free_vars(a, depth) || kfm_has_free_vars(b, depth)
        }
        KFm::Forall(_, body) | KFm::Exists(_, body) => kfm_has_free_vars(body, depth + 1),
    }
}

fn match_n1_const_val(tm: &KTm) -> Option<usize> {
    let f_tally = f_n1();
    let mut cur = tm;
    let mut n = 0usize;
    loop {
        if let KTm::In(f, inner) = cur {
            if *f == f_tally {
                match inner.as_ref() {
                    KTm::Inl(o, t, u)
                        if *o == Ty::One && *t == ty_n1() && matches!(u.as_ref(), KTm::Unit) =>
                    {
                        return Some(n);
                    }
                    KTm::Inr(o, t, prev) if *o == Ty::One && *t == ty_n1() => {
                        n = n.checked_add(1)?;
                        cur = prev;
                        continue;
                    }
                    _ => return None,
                }
            }
        }
        return None;
    }
}

fn prove_n1_le_succ_step(ctx: &[Ty], tm: &KTm) -> Result<KProof, String> {
    let f_tally = f_n1();
    let n1 = ty_n1();
    let sum_ty = Ty::sum(Ty::One, n1.clone());
    let inr_tm = KTm::Inr(Ty::One, n1.clone(), Box::new(tm.clone()));
    let s4 = KProof::Ax(KAxiom::S4(f_tally, tm.clone(), inr_tm.clone()));
    let s3r = KProof::Ax(KAxiom::S3R(Ty::One, tm.clone(), tm.clone()));
    let p_refl = prove_sub_refl(ctx, tm)?;
    let p_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r))),
        Box::new(KProof::OrI2(
            kfm_guard_eq(&n1, &sum_ty, KFm::Eq(n1.clone(), tm.clone(), inr_tm.clone())),
            Box::new(p_refl),
        )),
    );
    Ok(KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4))),
        Box::new(KProof::OrI2(
            KFm::Eq(n1, tm.clone(), ktm_succ(tm.clone())),
            Box::new(p_sub_inr),
        )),
    ))
}

fn prove_n1_const_le(ctx: &[Ty], a: usize, b: usize) -> Result<KProof, String> {
    if a > b {
        return Err(format!("const_le: {} > {}", a, b));
    }
    let mut prf = prove_sub_refl(ctx, &ktm_nat(a))?;
    for k in a..b {
        let step = prove_n1_le_succ_step(ctx, &ktm_nat(k))?;
        prf = KProof::ImpE(
            Box::new(KProof::Ax(KAxiom::S5Trans(
                ktm_nat(a),
                ktm_nat(k),
                ktm_nat(k + 1),
            ))),
            Box::new(KProof::AndI(Box::new(prf), Box::new(step))),
        );
    }
    Ok(prf)
}

fn reduce_ground_term_eq(ctx: &[Ty], tm: &KTm, fuel: usize) -> Result<(KTm, KProof), String> {
    if fuel == 0 {
        return reduce_term_eq(ctx, tm, 64);
    }
    match tm {
        KTm::Var(_) | KTm::Unit => Ok((tm.clone(), KProof::EqI(tm.clone()))),
        KTm::Absurd(s, r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                Ok((tm.clone(), KProof::EqI(tm.clone())))
            } else {
                let p = prove_cong(ctx, &KTm::Absurd(s.clone(), Box::new(KTm::Var(0))), r, &r1, pr)?;
                Ok((KTm::Absurd(s.clone(), Box::new(r1)), p))
            }
        }
        KTm::Pair(a, b) => {
            let (a1, pa) = reduce_ground_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_ground_term_eq(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            if a_eq && b_eq {
                return Ok((tm.clone(), KProof::EqI(tm.clone())));
            }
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
            Ok((out.clone(), chain_eq(tm, &mid, p1, &out, p2)))
        }
        KTm::Fst(r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            let p_cong = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Fst(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Fst(Box::new(r1.clone()));
            if let KTm::Pair(a, b) = &r1 {
                let p_beta = KProof::Ax(KAxiom::D2Fst((**a).clone(), (**b).clone()));
                let p_to_a = chain_eq(tm, &cur, p_cong, a, p_beta);
                let (nf, p_nf) = reduce_ground_term_eq(ctx, a, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, a, p_to_a, &nf, p_nf)));
            }
            Ok((cur, p_cong))
        }
        KTm::Snd(r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            let p_cong = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Snd(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Snd(Box::new(r1.clone()));
            if let KTm::Pair(a, b) = &r1 {
                let p_beta = KProof::Ax(KAxiom::D2Snd((**a).clone(), (**b).clone()));
                let p_to_b = chain_eq(tm, &cur, p_cong, b, p_beta);
                let (nf, p_nf) = reduce_ground_term_eq(ctx, b, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, b, p_to_b, &nf, p_nf)));
            }
            Ok((cur, p_cong))
        }
        KTm::Inl(s, t, r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                Ok((tm.clone(), KProof::EqI(tm.clone())))
            } else {
                let p = prove_cong(
                    ctx,
                    &KTm::Inl(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                    r,
                    &r1,
                    pr,
                )?;
                Ok((KTm::Inl(s.clone(), t.clone(), Box::new(r1)), p))
            }
        }
        KTm::Inr(s, t, r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                Ok((tm.clone(), KProof::EqI(tm.clone())))
            } else {
                let p = prove_cong(
                    ctx,
                    &KTm::Inr(s.clone(), t.clone(), Box::new(KTm::Var(0))),
                    r,
                    &r1,
                    pr,
                )?;
                Ok((KTm::Inr(s.clone(), t.clone(), Box::new(r1)), p))
            }
        }
        KTm::Case(r, u, v) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            let cur = KTm::Case(Box::new(r1.clone()), u.clone(), v.clone());
            let p_cong = if ktm_eq_erased(r, &r1) {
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
            match &r1 {
                KTm::Inl(_, tau, s0) => {
                    let p_beta = KProof::Ax(KAxiom::D3BetaL(
                        tau.clone(),
                        (**s0).clone(),
                        (**u).clone(),
                        (**v).clone(),
                    ));
                    let next = ktm_subst0(s0, u);
                    let p_to_next = chain_eq(tm, &cur, p_cong, &next, p_beta);
                    let (nf, p_nf) = reduce_ground_term_eq(ctx, &next, fuel - 1)?;
                    Ok((nf.clone(), chain_eq(tm, &next, p_to_next, &nf, p_nf)))
                }
                KTm::Inr(sig, _, t0) => {
                    let p_beta = KProof::Ax(KAxiom::D3BetaR(
                        sig.clone(),
                        (**t0).clone(),
                        (**u).clone(),
                        (**v).clone(),
                    ));
                    let next = ktm_subst0(t0, v);
                    let p_to_next = chain_eq(tm, &cur, p_cong, &next, p_beta);
                    let (nf, p_nf) = reduce_ground_term_eq(ctx, &next, fuel - 1)?;
                    Ok((nf.clone(), chain_eq(tm, &next, p_to_next, &nf, p_nf)))
                }
                _ => Ok((cur, p_cong)),
            }
        }
        KTm::In(f, r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            if ktm_eq_erased(r, &r1) {
                Ok((tm.clone(), KProof::EqI(tm.clone())))
            } else {
                let p = prove_cong(ctx, &KTm::In(f.clone(), Box::new(KTm::Var(0))), r, &r1, pr)?;
                Ok((KTm::In(f.clone(), Box::new(r1)), p))
            }
        }
        KTm::Out(r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            let p_cong = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Out(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Out(Box::new(r1.clone()));
            if let KTm::In(f, v1) = &r1 {
                let p_beta = KProof::Ax(KAxiom::D4Beta(f.clone(), (**v1).clone()));
                let p_to_v = chain_eq(tm, &cur, p_cong, v1, p_beta);
                let (nf, p_nf) = reduce_ground_term_eq(ctx, v1, fuel - 1)?;
                return Ok((nf.clone(), chain_eq(tm, v1, p_to_v, &nf, p_nf)));
            }
            Ok((cur, p_cong))
        }
        KTm::Norm(r) => {
            let (r1, pr) = reduce_ground_term_eq(ctx, r, fuel - 1)?;
            let p_cong = if ktm_eq_erased(r, &r1) {
                KProof::EqI(tm.clone())
            } else {
                prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), r, &r1, pr)?
            };
            let cur = KTm::Norm(Box::new(r1));
            let (nf, p_nf) = reduce_term_eq(ctx, &cur, 64)?;
            Ok((nf.clone(), chain_eq(tm, &cur, p_cong, &nf, p_nf)))
        }
        KTm::Add(a, b) => {
            let (a1, pa) = reduce_ground_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_ground_term_eq(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            let mid = KTm::Add(Box::new(a1.clone()), Box::new((**b).clone()));
            let cur = KTm::Add(Box::new(a1.clone()), Box::new(b1.clone()));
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
            let p_cong = chain_eq(tm, &mid, p1, &cur, p2);
            let (nf, p_nf) = reduce_term_eq(ctx, &cur, 64)?;
            Ok((nf.clone(), chain_eq(tm, &cur, p_cong, &nf, p_nf)))
        }
        KTm::Mul(a, b) => {
            let (a1, pa) = reduce_ground_term_eq(ctx, a, fuel - 1)?;
            let (b1, pb) = reduce_ground_term_eq(ctx, b, fuel - 1)?;
            let a_eq = ktm_eq_erased(a, &a1);
            let b_eq = ktm_eq_erased(b, &b1);
            let mid = KTm::Mul(Box::new(a1.clone()), Box::new((**b).clone()));
            let cur = KTm::Mul(Box::new(a1.clone()), Box::new(b1.clone()));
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
            let p_cong = chain_eq(tm, &mid, p1, &cur, p2);
            let (nf, p_nf) = reduce_term_eq(ctx, &cur, 64)?;
            Ok((nf.clone(), chain_eq(tm, &cur, p_cong, &nf, p_nf)))
        }
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let (arg1, p_arg) = reduce_ground_term_eq(ctx, arg, fuel - 1)?;
            let cur = KTm::Map {
                func_ty: func_ty.clone(),
                alphas: alphas.clone(),
                arg: Box::new(arg1.clone()),
                branches: branches.clone(),
            };
            let p_cong = if ktm_eq_erased(arg, &arg1) {
                KProof::EqI(tm.clone())
            } else {
                let lifted_bs: Vec<KTm> = branches.iter().map(lift_under_one).collect();
                let tmpl = KTm::Map {
                    func_ty: func_ty.clone(),
                    alphas: alphas.clone(),
                    arg: Box::new(KTm::Var(0)),
                    branches: lifted_bs,
                };
                prove_cong(ctx, &tmpl, arg, &arg1, p_arg)?
            };
            let (mid_nf, p_step) = reduce_term_eq(ctx, &cur, 64)?;
            let p_to_mid = chain_eq(tm, &cur, p_cong, &mid_nf, p_step);
            if ktm_eq_erased(&cur, &mid_nf) {
                Ok((mid_nf, p_to_mid))
            } else {
                let (nf, p_nf) = reduce_ground_term_eq(ctx, &mid_nf, fuel - 1)?;
                Ok((nf.clone(), chain_eq(tm, &mid_nf, p_to_mid, &nf, p_nf)))
            }
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let (sc1, p_sc) = reduce_ground_term_eq(ctx, scrut, fuel - 1)?;
            let mid = KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(sc1.clone()),
                step: step.clone(),
                bound: bound.clone(),
            };
            let p1 = if ktm_eq_erased(scrut, &sc1) {
                KProof::EqI(tm.clone())
            } else {
                let tmpl = KTm::Iter {
                    f_body: f_body.clone(),
                    target_ty: target_ty.clone(),
                    scrut: Box::new(KTm::Var(0)),
                    step: Box::new(lift_under_one(step)),
                    bound: Box::new(ktm_shift(bound)),
                };
                prove_cong(ctx, &tmpl, scrut, &sc1, p_sc)?
            };
            let (bn1, p_bn) = reduce_ground_term_eq(ctx, bound, fuel - 1)?;
            let cur = KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(sc1.clone()),
                step: step.clone(),
                bound: Box::new(bn1.clone()),
            };
            let p2 = if ktm_eq_erased(bound, &bn1) {
                KProof::EqI(mid.clone())
            } else {
                let tmpl = KTm::Iter {
                    f_body: f_body.clone(),
                    target_ty: target_ty.clone(),
                    scrut: Box::new(ktm_shift(&sc1)),
                    step: Box::new(lift_under_one(step)),
                    bound: Box::new(KTm::Var(0)),
                };
                prove_cong(ctx, &tmpl, bound, &bn1, p_bn)?
            };
            let p_to_cur = chain_eq(tm, &mid, p1, &cur, p2);
            if let KTm::In(_, v) = &sc1 {
                let cand = iter_step_cand(f_body, target_ty, v, step, &bn1);
                let (cand_nf, p_cand) = reduce_ground_term_eq(ctx, &cand, fuel - 1)?;
                let (c_norm_val, p_c_norm) =
                    reduce_term_eq(ctx, &KTm::Norm(Box::new(cand_nf.clone())), 64)?;
                let (b_norm_val, p_b_norm) =
                    reduce_term_eq(ctx, &KTm::Norm(Box::new(bn1.clone())), 64)?;
                let c_n = match_n1_const_val(&c_norm_val).ok_or_else(|| {
                    "decide: non-ground candidate norm during bounded iteration unfolding".to_string()
                })?;
                let b_n = match_n1_const_val(&b_norm_val).ok_or_else(|| {
                    "decide: non-ground bound norm during bounded iteration unfolding".to_string()
                })?;
                if c_n > b_n {
                    return Err(format!(
                        "decide: bounded iteration step exceeded Cobham norm bound ({} > {})",
                        c_n, b_n
                    ));
                }
                let p_norm_cand = eq_trans(
                    prove_cong(ctx, &KTm::Norm(Box::new(KTm::Var(0))), &cand, &cand_nf, p_cand.clone())?,
                    p_c_norm,
                );
                let p_const = prove_n1_const_le(ctx, c_n, b_n)?;
                let n1 = ty_n1();
                let mut p_guard = p_const;
                if !ktm_eq_erased(&c_norm_val, &KTm::Norm(Box::new(cand.clone()))) {
                    p_guard = KProof::EqE(
                        KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Var(0),
                            ktm_shift(&b_norm_val),
                        ),
                        Box::new(KProof::EqSym(Box::new(p_norm_cand))),
                        Box::new(p_guard),
                    );
                }
                if !ktm_eq_erased(&b_norm_val, &KTm::Norm(Box::new(bn1.clone()))) {
                    p_guard = KProof::EqE(
                        KFm::Sub(
                            n1.clone(),
                            n1,
                            ktm_shift(&KTm::Norm(Box::new(cand.clone()))),
                            KTm::Var(0),
                        ),
                        Box::new(KProof::EqSym(Box::new(p_b_norm))),
                        Box::new(p_guard),
                    );
                }
                let ax = KAxiom::I1(
                    f_body.clone(),
                    target_ty.clone(),
                    (**v).clone(),
                    (**step).clone(),
                    bn1,
                );
                let p_i1 = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(p_guard));
                let p_to_cand = chain_eq(tm, &cur, p_to_cur, &cand, p_i1);
                Ok((cand_nf.clone(), chain_eq(tm, &cand, p_to_cand, &cand_nf, p_cand)))
            } else {
                Ok((cur, p_to_cur))
            }
        }
    }
}

fn ground_subterm_count(tm: &KTm) -> usize {
    match tm {
        KTm::Unit | KTm::Var(_) => 1,
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            1usize.saturating_add(ground_subterm_count(a)).saturating_add(ground_subterm_count(b))
        }
        KTm::Inl(_, _, x) | KTm::Inr(_, _, x) | KTm::In(_, x) | KTm::Fst(x) | KTm::Snd(x) | KTm::Out(x) | KTm::Norm(x) | KTm::Absurd(_, x) => {
            1usize.saturating_add(ground_subterm_count(x))
        }
        _ => 1,
    }
}

fn enumerate_subterms(
    ctx: &[Ty],
    u: &KTm,
    u_ty: &Ty,
) -> Result<Vec<(KTm, Ty, bool, KProof)>, String> {
    // Bottom-up structural enumeration with direct S2/S3_L/S3_R/S4 transitivity lifting:
    fn rec(
        ctx: &[Ty],
        cur: &KTm,
        cur_ty: &Ty,
        is_root: bool,
        out: &mut Vec<(KTm, Ty, bool, KProof)>,
    ) -> Result<(), String> {
        if out.len() > MAX_DECIDE_BOUND_NODES {
            return Err(format!(
                "decide: bounded quantifier bound exceeds {} subterms",
                MAX_DECIDE_BOUND_NODES
            ));
        }
        let mut children: Vec<(KTm, Ty, bool, KProof)> = Vec::new();
        match cur {
            KTm::Pair(y1, y2) => {
                if let Ty::Prod(t1, t2) = cur_ty {
                    rec(ctx, y1, t1, false, &mut children)?;
                    for (w, wt, _, pw_sub_y1) in children.drain(..) {
                        let guard = kfm_guard_eq(&wt, cur_ty, KFm::Eq(wt.clone(), w.clone(), cur.clone()));
                        let p_in = KProof::OrI1(
                            Box::new(KProof::OrI2(guard, Box::new(pw_sub_y1))),
                            KFm::Sub(wt.clone(), (**t2).clone(), w.clone(), (**y2).clone()),
                        );
                        let pw = KProof::ImpE(
                            Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                                w.clone(),
                                (**y1).clone(),
                                (**y2).clone(),
                            ))))),
                            Box::new(p_in),
                        );
                        out.push((w, wt, false, pw));
                        if out.len() > MAX_DECIDE_BOUND_NODES {
                            return Err(format!(
                                "decide: bounded quantifier bound exceeds {} subterms",
                                MAX_DECIDE_BOUND_NODES
                            ));
                        }
                    }
                    rec(ctx, y2, t2, false, &mut children)?;
                    for (w, wt, _, pw_sub_y2) in children.drain(..) {
                        let guard = kfm_guard_eq(&wt, cur_ty, KFm::Eq(wt.clone(), w.clone(), cur.clone()));
                        let p_in = KProof::OrI2(
                            KFm::Or(
                                Box::new(guard),
                                Box::new(KFm::Sub(wt.clone(), (**t1).clone(), w.clone(), (**y1).clone())),
                            ),
                            Box::new(pw_sub_y2),
                        );
                        let pw = KProof::ImpE(
                            Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                                w.clone(),
                                (**y1).clone(),
                                (**y2).clone(),
                            ))))),
                            Box::new(p_in),
                        );
                        out.push((w, wt, false, pw));
                        if out.len() > MAX_DECIDE_BOUND_NODES {
                            return Err(format!(
                                "decide: bounded quantifier bound exceeds {} subterms",
                                MAX_DECIDE_BOUND_NODES
                            ));
                        }
                    }
                }
            }
            KTm::Inl(t1, t2, y1) => {
                rec(ctx, y1, t1, false, &mut children)?;
                for (w, wt, _, pw_sub_y1) in children.drain(..) {
                    let guard = kfm_guard_eq(&wt, cur_ty, KFm::Eq(wt.clone(), w.clone(), cur.clone()));
                    let pw = KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S3L(
                            t2.clone(),
                            w.clone(),
                            (**y1).clone(),
                        ))))),
                        Box::new(KProof::OrI2(guard, Box::new(pw_sub_y1))),
                    );
                    out.push((w, wt, false, pw));
                    if out.len() > MAX_DECIDE_BOUND_NODES {
                        return Err(format!(
                            "decide: bounded quantifier bound exceeds {} subterms",
                            MAX_DECIDE_BOUND_NODES
                        ));
                    }
                }
            }
            KTm::Inr(t1, t2, y2) => {
                rec(ctx, y2, t2, false, &mut children)?;
                for (w, wt, _, pw_sub_y2) in children.drain(..) {
                    let guard = kfm_guard_eq(&wt, cur_ty, KFm::Eq(wt.clone(), w.clone(), cur.clone()));
                    let pw = KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S3R(
                            t1.clone(),
                            w.clone(),
                            (**y2).clone(),
                        ))))),
                        Box::new(KProof::OrI2(guard, Box::new(pw_sub_y2))),
                    );
                    out.push((w, wt, false, pw));
                    if out.len() > MAX_DECIDE_BOUND_NODES {
                        return Err(format!(
                            "decide: bounded quantifier bound exceeds {} subterms",
                            MAX_DECIDE_BOUND_NODES
                        ));
                    }
                }
            }
            KTm::In(f_body, z) => {
                let unf = unfold_mu(f_body);
                rec(ctx, z, &unf, false, &mut children)?;
                for (w, wt, _, pw_sub_z) in children.drain(..) {
                    let guard = kfm_guard_eq(&wt, cur_ty, KFm::Eq(wt.clone(), w.clone(), cur.clone()));
                    let pw = KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S4(
                            f_body.clone(),
                            w.clone(),
                            (**z).clone(),
                        ))))),
                        Box::new(KProof::OrI2(guard, Box::new(pw_sub_z))),
                    );
                    out.push((w, wt, false, pw));
                    if out.len() > MAX_DECIDE_BOUND_NODES {
                        return Err(format!(
                            "decide: bounded quantifier bound exceeds {} subterms",
                            MAX_DECIDE_BOUND_NODES
                        ));
                    }
                }
            }
            _ => {}
        }
        let p_self = prove_sub_refl(ctx, cur)?;
        out.push((cur.clone(), cur_ty.clone(), is_root, p_self));
        Ok(())
    }

    let mut out = Vec::new();
    rec(ctx, u, u_ty, true, &mut out)?;
    // Reverse so root/larger terms appear after or order nicely; keeping structural order is fine.
    Ok(out)
}

struct BoundSpec {
    var_ty: Ty,
    bound_tm: KTm,
    bound_ty: Ty,
    strict: bool,
    body: KFm,
}

fn match_bforall_delta0(fm: &KFm) -> Option<BoundSpec> {
    let KFm::Forall(sig, inner) = fm else {
        return None;
    };
    let KFm::Imp(guard, psi) = inner.as_ref() else {
        return None;
    };
    match guard.as_ref() {
        KFm::Sub(sig1, tau, lhs, u_sh) if *sig1 == *sig && matches!(lhs, KTm::Var(0)) && !uses_var(0, u_sh) => {
            let u = ktm_ren(u_sh, &|i| i - 1);
            Some(BoundSpec {
                var_ty: sig.clone(),
                bound_tm: u,
                bound_ty: tau.clone(),
                strict: false,
                body: (**psi).clone(),
            })
        }
        KFm::And(sub_g, neq_g) => {
            let KFm::Sub(sig1, tau, lhs1, u_sh1) = sub_g.as_ref() else {
                return None;
            };
            let KFm::Imp(eq_f, bot_f) = neq_g.as_ref() else {
                return None;
            };
            if !matches!(bot_f.as_ref(), KFm::Bot) {
                return None;
            }
            let KFm::Eq(sig2, lhs2, u_sh2) = eq_f.as_ref() else {
                return None;
            };
            if *sig1 == *sig
                && *tau == *sig
                && *sig2 == *sig
                && matches!(lhs1, KTm::Var(0))
                && matches!(lhs2, KTm::Var(0))
                && !uses_var(0, u_sh1)
                && ktm_eq_erased(u_sh1, u_sh2)
            {
                let u = ktm_ren(u_sh1, &|i| i - 1);
                Some(BoundSpec {
                    var_ty: sig.clone(),
                    bound_tm: u,
                    bound_ty: sig.clone(),
                    strict: true,
                    body: (**psi).clone(),
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_bexists_delta0(fm: &KFm) -> Option<BoundSpec> {
    let KFm::Exists(sig, inner) = fm else {
        return None;
    };
    let KFm::And(guard, psi) = inner.as_ref() else {
        return None;
    };
    match guard.as_ref() {
        KFm::Sub(sig1, tau, lhs, u_sh) if *sig1 == *sig && matches!(lhs, KTm::Var(0)) && !uses_var(0, u_sh) => {
            let u = ktm_ren(u_sh, &|i| i - 1);
            Some(BoundSpec {
                var_ty: sig.clone(),
                bound_tm: u,
                bound_ty: tau.clone(),
                strict: false,
                body: (**psi).clone(),
            })
        }
        KFm::And(sub_g, neq_g) => {
            let KFm::Sub(sig1, tau, lhs1, u_sh1) = sub_g.as_ref() else {
                return None;
            };
            let KFm::Imp(eq_f, bot_f) = neq_g.as_ref() else {
                return None;
            };
            if !matches!(bot_f.as_ref(), KFm::Bot) {
                return None;
            }
            let KFm::Eq(sig2, lhs2, u_sh2) = eq_f.as_ref() else {
                return None;
            };
            if *sig1 == *sig
                && *tau == *sig
                && *sig2 == *sig
                && matches!(lhs1, KTm::Var(0))
                && matches!(lhs2, KTm::Var(0))
                && !uses_var(0, u_sh1)
                && ktm_eq_erased(u_sh1, u_sh2)
            {
                let u = ktm_ren(u_sh1, &|i| i - 1);
                Some(BoundSpec {
                    var_ty: sig.clone(),
                    bound_tm: u,
                    bound_ty: sig.clone(),
                    strict: true,
                    body: (**psi).clone(),
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

fn prove_bforall_by_rhs(
    ctx: &[Ty],
    var_ty: &Ty,
    rhs_ty: &Ty,
    rhs_outer: &KTm,
    p_var0_sub_rhs: KProof,
    strict_root_neq: Option<&KProof>,
    target_fm_in_ctx1: &KFm,
    prove_leaf_in_outer: &dyn Fn(&KTm) -> Result<KProof, String>,
) -> Result<KProof, String> {
    let rhs_sh = ktm_shift(rhs_outer);
    let make_guard_branch = |or_depth: usize| -> Result<KProof, String> {
        if var_ty != rhs_ty {
            return Ok(KProof::BotE(
                target_fm_in_ctx1.clone(),
                Box::new(KProof::Hyp(0)),
            ));
        }
        if let Some(p_neq0) = strict_root_neq {
            let p_neq_here = kproof_ren(p_neq0, &|i| i, &|h| h + or_depth);
            return Ok(KProof::BotE(
                target_fm_in_ctx1.clone(),
                Box::new(KProof::ImpE(Box::new(p_neq_here), Box::new(KProof::Hyp(0)))),
            ));
        }
        let p_outer = prove_leaf_in_outer(rhs_outer)?;
        let p_lifted = kproof_ren(&p_outer, &|i| i + 1, &|h| h);
        Ok(KProof::EqE(
            target_fm_in_ctx1.clone(),
            Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
            Box::new(p_lifted),
        ))
    };

    match rhs_outer {
        KTm::Unit => {
            let p_eq_hyp = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S1(KTm::Var(0)))))),
                Box::new(p_var0_sub_rhs),
            );
            if var_ty != rhs_ty {
                return Ok(KProof::BotE(
                    target_fm_in_ctx1.clone(),
                    Box::new(p_eq_hyp),
                ));
            }
            if let Some(p_neq0) = strict_root_neq {
                return Ok(KProof::BotE(
                    target_fm_in_ctx1.clone(),
                    Box::new(KProof::ImpE(
                        Box::new(p_neq0.clone()),
                        Box::new(p_eq_hyp),
                    )),
                ));
            }
            let p_outer = prove_leaf_in_outer(rhs_outer)?;
            let p_lifted = kproof_ren(&p_outer, &|i| i + 1, &|h| h);
            Ok(KProof::EqE(
                target_fm_in_ctx1.clone(),
                Box::new(KProof::EqSym(Box::new(p_eq_hyp))),
                Box::new(p_lifted),
            ))
        }
        KTm::Inl(t1, t2, y1) => {
            let y1_sh = ktm_shift(y1);
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S3L(
                    t2.clone(),
                    KTm::Var(0),
                    y1_sh,
                ))))),
                Box::new(p_var0_sub_rhs),
            );
            let b_l = make_guard_branch(1)?;
            let b_r = prove_bforall_by_rhs(
                ctx,
                var_ty,
                t1,
                y1,
                KProof::Hyp(0),
                None,
                target_fm_in_ctx1,
                prove_leaf_in_outer,
            )?;
            Ok(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        KTm::Inr(t1, t2, y2) => {
            let y2_sh = ktm_shift(y2);
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S3R(
                    t1.clone(),
                    KTm::Var(0),
                    y2_sh,
                ))))),
                Box::new(p_var0_sub_rhs),
            );
            let b_l = make_guard_branch(1)?;
            let b_r = prove_bforall_by_rhs(
                ctx,
                var_ty,
                t2,
                y2,
                KProof::Hyp(0),
                None,
                target_fm_in_ctx1,
                prove_leaf_in_outer,
            )?;
            Ok(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        KTm::Pair(y1, y2) => {
            let Ty::Prod(t1, t2) = rhs_ty else {
                return Err("decide: expected Prod type for Pair bound".to_string());
            };
            let y1_sh = ktm_shift(y1);
            let y2_sh = ktm_shift(y2);
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S2(
                    KTm::Var(0),
                    y1_sh,
                    y2_sh,
                ))))),
                Box::new(p_var0_sub_rhs),
            );
            let b_eq = make_guard_branch(2)?;
            let b_y1 = prove_bforall_by_rhs(
                ctx,
                var_ty,
                t1,
                y1,
                KProof::Hyp(0),
                None,
                target_fm_in_ctx1,
                prove_leaf_in_outer,
            )?;
            let b_left = KProof::OrE(
                Box::new(KProof::Hyp(0)),
                Box::new(b_eq),
                Box::new(b_y1),
            );
            let b_y2 = prove_bforall_by_rhs(
                ctx,
                var_ty,
                t2,
                y2,
                KProof::Hyp(0),
                None,
                target_fm_in_ctx1,
                prove_leaf_in_outer,
            )?;
            Ok(KProof::OrE(
                Box::new(p_disj),
                Box::new(b_left),
                Box::new(b_y2),
            ))
        }
        KTm::In(f_body, z) => {
            let z_sh = ktm_shift(z);
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S4(
                    f_body.clone(),
                    KTm::Var(0),
                    z_sh,
                ))))),
                Box::new(p_var0_sub_rhs),
            );
            let b_l = make_guard_branch(1)?;
            let b_r = prove_bforall_by_rhs(
                ctx,
                var_ty,
                &unfold_mu(f_body),
                z,
                KProof::Hyp(0),
                None,
                target_fm_in_ctx1,
                prove_leaf_in_outer,
            )?;
            Ok(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        _ => {
            let _ = rhs_sh;
            Err(format!(
                "decide: non-constructor ground bound `{}`",
                crate::surface::pretty::pretty_ktm(&[], rhs_outer)
            ))
        }
    }
}

fn decide_fm(ctx: &[Ty], fm: &KFm) -> Result<KProof, String> {
    match fm {
        KFm::Top => Ok(KProof::TopI),
        KFm::Bot => Err("decide: `bot` is false".to_string()),
        KFm::Eq(_, a, b) => {
            let (a_nf, pa) = reduce_ground_term_eq(ctx, a, 256)?;
            let (b_nf, pb) = reduce_ground_term_eq(ctx, b, 256)?;
            if ktm_eq_erased(&a_nf, &b_nf) {
                Ok(chain_eq(a, &a_nf, pa, b, KProof::EqSym(Box::new(pb))))
            } else {
                Err(format!(
                    "decide: ground equality `{}` = `{}` is false",
                    crate::surface::pretty::pretty_ktm(&[], &a_nf),
                    crate::surface::pretty::pretty_ktm(&[], &b_nf)
                ))
            }
        }
        KFm::Sub(sig, tau, a, b) => {
            let (a_nf, pa) = reduce_ground_term_eq(ctx, a, 256)?;
            let (b_nf, pb) = reduce_ground_term_eq(ctx, b, 256)?;
            let sub_nf = KFm::Sub(sig.clone(), tau.clone(), a_nf.clone(), b_nf.clone());
            if let Ok(mut prf) = prove_sub_auto_raw(ctx, &[], &sub_nf) {
                if !ktm_eq_erased(&b_nf, b) {
                    prf = KProof::EqE(
                        KFm::Sub(sig.clone(), tau.clone(), ktm_shift(&a_nf), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(pb))),
                        Box::new(prf),
                    );
                }
                if !ktm_eq_erased(&a_nf, a) {
                    prf = KProof::EqE(
                        KFm::Sub(sig.clone(), tau.clone(), KTm::Var(0), ktm_shift(b)),
                        Box::new(KProof::EqSym(Box::new(pa))),
                        Box::new(prf),
                    );
                }
                Ok(prf)
            } else {
                Err(format!(
                    "decide: ground substructure `{}` is false",
                    crate::surface::pretty::pretty_kfm(&[], &sub_nf)
                ))
            }
        }
        KFm::And(a, b) => Ok(KProof::AndI(
            Box::new(decide_fm(ctx, a)?),
            Box::new(decide_fm(ctx, b)?),
        )),
        KFm::Or(a, b) => {
            if let Ok(pa) = decide_fm(ctx, a) {
                Ok(KProof::OrI1(Box::new(pa), (**b).clone()))
            } else if let Ok(pb) = decide_fm(ctx, b) {
                Ok(KProof::OrI2((**a).clone(), Box::new(pb)))
            } else {
                Err(format!(
                    "decide: ground disjunction `{}` is false",
                    crate::surface::pretty::pretty_kfm(&[], fm)
                ))
            }
        }
        KFm::Imp(a, b) => {
            if let Ok(pb) = decide_fm(ctx, b) {
                Ok(KProof::ImpI((**a).clone(), Box::new(pb)))
            } else if let Ok(pa_neg) = refute_fm(ctx, a) {
                Ok(KProof::ImpI(
                    (**a).clone(),
                    Box::new(KProof::BotE(
                        (**b).clone(),
                        Box::new(KProof::ImpE(Box::new(pa_neg), Box::new(KProof::Hyp(0)))),
                    )),
                ))
            } else {
                Err(format!(
                    "decide: ground implication `{}` is false",
                    crate::surface::pretty::pretty_kfm(&[], fm)
                ))
            }
        }
        KFm::Forall(sig, inner) => {
            let Some(spec) = match_bforall_delta0(fm) else {
                return Err("decide: universal quantifier must be Delta^sub_0 bounded".to_string());
            };
            let KFm::Imp(guard_orig, _) = inner.as_ref() else {
                unreachable!()
            };
            let (u_nf, p_u_nf) = reduce_ground_term_eq(ctx, &spec.bound_tm, 256)?;
            if ground_subterm_count(&u_nf) > MAX_DECIDE_BOUND_NODES {
                return Err(format!(
                    "decide: bounded quantifier bound exceeds {} nodes",
                    MAX_DECIDE_BOUND_NODES
                ));
            }
            let p_u_sh = kproof_ren(&p_u_nf, &|i| i + 1, &|h| h);
            let (p_sub0, strict_neq0) = if spec.strict {
                let p_sub_raw = KProof::AndE1(Box::new(KProof::Hyp(0)));
                let p_sub = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    p_sub_raw
                } else {
                    KProof::EqE(
                        KFm::Sub(sig.clone(), sig.clone(), KTm::Var(0), KTm::Var(1)),
                        // Wait: motive puts binder Var(0) as bound! Inner Var(0) is Var(1)!
                        Box::new(p_u_sh.clone()),
                        Box::new(p_sub_raw),
                    )
                };
                // Correct EqE motive in ctx1 = [sig] ++ ctx:
                let _ = p_sub;
                let p_sub_fixed = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    KProof::AndE1(Box::new(KProof::Hyp(0)))
                } else {
                    KProof::EqE(
                        KFm::Sub(sig.clone(), sig.clone(), KTm::Var(1), KTm::Var(0)),
                        Box::new(p_u_sh.clone()),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )
                };
                let p_neq_raw = KProof::AndE2(Box::new(KProof::Hyp(0)));
                let p_neq = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    p_neq_raw
                } else {
                    KProof::EqE(
                        kfm_not(KFm::Eq(sig.clone(), KTm::Var(1), KTm::Var(0))),
                        Box::new(p_u_sh),
                        Box::new(p_neq_raw),
                    )
                };
                (p_sub_fixed, Some(p_neq))
            } else {
                let p_sub = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    KProof::Hyp(0)
                } else {
                    KProof::EqE(
                        KFm::Sub(sig.clone(), spec.bound_ty.clone(), KTm::Var(1), KTm::Var(0)),
                        Box::new(p_u_sh),
                        Box::new(KProof::Hyp(0)),
                    )
                };
                (p_sub, None)
            };

            let body = &spec.body;
            let p_body = prove_bforall_by_rhs(
                ctx,
                &spec.var_ty,
                &spec.bound_ty,
                &u_nf,
                p_sub0,
                strict_neq0.as_ref(),
                body,
                &|w| decide_fm(ctx, &kfm_subst0(w, body)),
            )?;
            Ok(KProof::ForallI(
                sig.clone(),
                Box::new(KProof::ImpI((**guard_orig).clone(), Box::new(p_body))),
            ))
        }
        KFm::Exists(sig, inner) => {
            let Some(spec) = match_bexists_delta0(fm) else {
                return Err("decide: existential quantifier must be Delta^sub_0 bounded".to_string());
            };
            let (u_nf, p_u_nf) = reduce_ground_term_eq(ctx, &spec.bound_tm, 256)?;
            let subs = enumerate_subterms(ctx, &u_nf, &spec.bound_ty)?;
            for (w, w_ty, is_root, p_w_sub_u_nf) in subs {
                if w_ty != *sig || (spec.strict && is_root) {
                    continue;
                }
                let inst_psi = kfm_subst0(&w, &spec.body);
                if let Ok(p_psi) = decide_fm(ctx, &inst_psi) {
                    let p_w_sub_u = if ktm_eq_erased(&u_nf, &spec.bound_tm) {
                        p_w_sub_u_nf
                    } else {
                        KProof::EqE(
                            KFm::Sub(
                                sig.clone(),
                                spec.bound_ty.clone(),
                                ktm_shift(&w),
                                KTm::Var(0),
                            ),
                            Box::new(KProof::EqSym(Box::new(p_u_nf.clone()))),
                            Box::new(p_w_sub_u_nf),
                        )
                    };
                    let p_guard = if spec.strict {
                        let p_neq = refute_ctor_eq(ctx, sig, &w, &u_nf, KProof::Hyp(0), 32)
                            .ok_or_else(|| "decide: strict witness matched bound".to_string())?;
                        let p_neq_orig = if ktm_eq_erased(&u_nf, &spec.bound_tm) {
                            KProof::ImpI(
                                KFm::Eq(sig.clone(), w.clone(), spec.bound_tm.clone()),
                                Box::new(p_neq),
                            )
                        } else {
                            let p_eq_nf = eq_trans(KProof::Hyp(0), p_u_nf.clone());
                            let p_bot = refute_ctor_eq(ctx, sig, &w, &u_nf, p_eq_nf, 32)
                                .ok_or_else(|| "decide: strict witness matched bound".to_string())?;
                            KProof::ImpI(
                                KFm::Eq(sig.clone(), w.clone(), spec.bound_tm.clone()),
                                Box::new(p_bot),
                            )
                        };
                        KProof::AndI(Box::new(p_w_sub_u), Box::new(p_neq_orig))
                    } else {
                        p_w_sub_u
                    };
                    return Ok(KProof::ExistsI(
                        sig.clone(),
                        (**inner).clone(),
                        w,
                        Box::new(KProof::AndI(Box::new(p_guard), Box::new(p_psi))),
                    ));
                }
            }
            Err(format!(
                "decide: ground existential `{}` is false",
                crate::surface::pretty::pretty_kfm(&[], fm)
            ))
        }
    }
}

fn refute_fm(ctx: &[Ty], fm: &KFm) -> Result<KProof, String> {
    match fm {
        KFm::Top => Err("decide: `top` cannot be refuted".to_string()),
        KFm::Bot => Ok(KProof::ImpI(KFm::Bot, Box::new(KProof::Hyp(0)))),
        KFm::Eq(ty, a, b) => {
            let (a_nf, pa) = reduce_ground_term_eq(ctx, a, 256)?;
            let (b_nf, pb) = reduce_ground_term_eq(ctx, b, 256)?;
            if ktm_eq_erased(&a_nf, &b_nf) {
                return Err("decide: true equality cannot be refuted".to_string());
            }
            let p_eq_nf = eq_trans(KProof::EqSym(Box::new(pa)), eq_trans(KProof::Hyp(0), pb));
            let p_bot = refute_ctor_eq(ctx, ty, &a_nf, &b_nf, p_eq_nf, 32)
                .ok_or_else(|| "decide: could not refute ground equality".to_string())?;
            Ok(KProof::ImpI(fm.clone(), Box::new(p_bot)))
        }
        KFm::Sub(sig, tau, a, b) => {
            let (a_nf, pa) = reduce_ground_term_eq(ctx, a, 256)?;
            let (b_nf, pb) = reduce_ground_term_eq(ctx, b, 256)?;
            let mut p_sub_nf = KProof::Hyp(0);
            if !ktm_eq_erased(a, &a_nf) {
                p_sub_nf = KProof::EqE(
                    KFm::Sub(sig.clone(), tau.clone(), KTm::Var(0), ktm_shift(b)),
                    Box::new(pa),
                    Box::new(p_sub_nf),
                );
            }
            if !ktm_eq_erased(b, &b_nf) {
                p_sub_nf = KProof::EqE(
                    KFm::Sub(sig.clone(), tau.clone(), ktm_shift(&a_nf), KTm::Var(0)),
                    Box::new(pb),
                    Box::new(p_sub_nf),
                );
            }
            let p_bot = refute_ctor_sub(ctx, sig, tau, &a_nf, &b_nf, p_sub_nf, 32)
                .ok_or_else(|| "decide: ground substructure is true or unsupported".to_string())?;
            Ok(KProof::ImpI(fm.clone(), Box::new(p_bot)))
        }
        KFm::And(a, b) => {
            if let Ok(pa_neg) = refute_fm(ctx, a) {
                Ok(KProof::ImpI(
                    fm.clone(),
                    Box::new(KProof::ImpE(
                        Box::new(pa_neg),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )),
                ))
            } else {
                let pb_neg = refute_fm(ctx, b)?;
                Ok(KProof::ImpI(
                    fm.clone(),
                    Box::new(KProof::ImpE(
                        Box::new(pb_neg),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                    )),
                ))
            }
        }
        KFm::Or(a, b) => {
            let pa_neg = refute_fm(ctx, a)?;
            let pb_neg = refute_fm(ctx, b)?;
            Ok(KProof::ImpI(
                fm.clone(),
                Box::new(KProof::OrE(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::ImpE(Box::new(pa_neg), Box::new(KProof::Hyp(0)))),
                    Box::new(KProof::ImpE(Box::new(pb_neg), Box::new(KProof::Hyp(0)))),
                )),
            ))
        }
        KFm::Imp(a, b) => {
            let pa = decide_fm(ctx, a)?;
            let pb_neg = refute_fm(ctx, b)?;
            Ok(KProof::ImpI(
                fm.clone(),
                Box::new(KProof::ImpE(
                    Box::new(pb_neg),
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(0)), Box::new(pa))),
                )),
            ))
        }
        KFm::Forall(sig, _) => {
            let Some(spec) = match_bforall_delta0(fm) else {
                return Err("decide: universal quantifier must be Delta^sub_0 bounded".to_string());
            };
            let (u_nf, p_u_nf) = reduce_ground_term_eq(ctx, &spec.bound_tm, 256)?;
            let subs = enumerate_subterms(ctx, &u_nf, &spec.bound_ty)?;
            for (w, w_ty, is_root, p_w_sub_u_nf) in subs {
                if w_ty != *sig || (spec.strict && is_root) {
                    continue;
                }
                let inst_psi = kfm_subst0(&w, &spec.body);
                if let Ok(p_psi_neg) = refute_fm(ctx, &inst_psi) {
                    let p_w_sub_u = if ktm_eq_erased(&u_nf, &spec.bound_tm) {
                        p_w_sub_u_nf
                    } else {
                        KProof::EqE(
                            KFm::Sub(
                                sig.clone(),
                                spec.bound_ty.clone(),
                                ktm_shift(&w),
                                KTm::Var(0),
                            ),
                            Box::new(KProof::EqSym(Box::new(p_u_nf.clone()))),
                            Box::new(p_w_sub_u_nf),
                        )
                    };
                    let p_guard = if spec.strict {
                        let p_eq_nf = if ktm_eq_erased(&u_nf, &spec.bound_tm) {
                            KProof::Hyp(0)
                        } else {
                            eq_trans(KProof::Hyp(0), p_u_nf.clone())
                        };
                        let p_bot = refute_ctor_eq(ctx, sig, &w, &u_nf, p_eq_nf, 32)
                            .ok_or_else(|| "decide: strict counterexample matched bound".to_string())?;
                        KProof::AndI(
                            Box::new(p_w_sub_u),
                            Box::new(KProof::ImpI(
                                KFm::Eq(sig.clone(), w.clone(), spec.bound_tm.clone()),
                                Box::new(p_bot),
                            )),
                        )
                    } else {
                        p_w_sub_u
                    };
                    let p_inst_psi = KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), w)),
                        Box::new(p_guard),
                    );
                    return Ok(KProof::ImpI(
                        fm.clone(),
                        Box::new(KProof::ImpE(Box::new(p_psi_neg), Box::new(p_inst_psi))),
                    ));
                }
            }
            Err("decide: ground bounded universal holds (no counterexample)".to_string())
        }
        KFm::Exists(sig, _) => {
            let Some(spec) = match_bexists_delta0(fm) else {
                return Err("decide: existential quantifier must be Delta^sub_0 bounded".to_string());
            };
            let (u_nf, p_u_nf) = reduce_ground_term_eq(ctx, &spec.bound_tm, 256)?;
            if ground_subterm_count(&u_nf) > MAX_DECIDE_BOUND_NODES {
                return Err(format!(
                    "decide: bounded quantifier bound exceeds {} nodes",
                    MAX_DECIDE_BOUND_NODES
                ));
            }
            let p_u_sh = kproof_ren(&p_u_nf, &|i| i + 1, &|h| h);
            let (p_sub0, strict_neq0) = if spec.strict {
                let p_sub_raw = KProof::AndE1(Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))));
                let p_sub = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    p_sub_raw
                } else {
                    KProof::EqE(
                        KFm::Sub(sig.clone(), sig.clone(), KTm::Var(1), KTm::Var(0)),
                        Box::new(p_u_sh.clone()),
                        Box::new(p_sub_raw),
                    )
                };
                let p_neq_raw = KProof::AndE2(Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))));
                let p_neq = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    p_neq_raw
                } else {
                    KProof::EqE(
                        kfm_not(KFm::Eq(sig.clone(), KTm::Var(1), KTm::Var(0))),
                        Box::new(p_u_sh),
                        Box::new(p_neq_raw),
                    )
                };
                (p_sub, Some(p_neq))
            } else {
                let p_sub_raw = KProof::AndE1(Box::new(KProof::Hyp(0)));
                let p_sub = if ktm_eq_erased(&spec.bound_tm, &u_nf) {
                    p_sub_raw
                } else {
                    KProof::EqE(
                        KFm::Sub(sig.clone(), spec.bound_ty.clone(), KTm::Var(1), KTm::Var(0)),
                        Box::new(p_u_sh),
                        Box::new(p_sub_raw),
                    )
                };
                (p_sub, None)
            };
            let not_body = kfm_not(spec.body.clone());
            let body = &spec.body;
            let p_not_body = prove_bforall_by_rhs(
                ctx,
                &spec.var_ty,
                &spec.bound_ty,
                &u_nf,
                p_sub0,
                strict_neq0.as_ref(),
                &not_body,
                &|w| refute_fm(ctx, &kfm_subst0(w, body)),
            )?;
            let p_bot = KProof::ExistsE(
                KFm::Bot,
                Box::new(KProof::Hyp(0)),
                Box::new(KProof::ImpE(
                    Box::new(p_not_body),
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                )),
            );
            Ok(KProof::ImpI(fm.clone(), Box::new(p_bot)))
        }
    }
}

/// Constructively decide any true ground `Delta^sub_0` formula in `[muIPV]`.
pub fn prove_ground_decide(ctx: &[Ty], goal: &KFm) -> Result<KProof, String> {
    if !is_delta0(goal) {
        let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
        return Err(format!(
            "decide: formula `{}` is not Delta^sub_0",
            crate::surface::pretty::pretty_kfm(&names, goal)
        ));
    }
    if kfm_has_free_vars(goal, 0) {
        let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
        return Err(format!(
            "decide: goal `{}` must be ground (no free term variables)",
            crate::surface::pretty::pretty_kfm(&names, goal)
        ));
    }
    let _ = (kfm_shift, kfm_strict_sub);
    decide_fm(ctx, goal)
}
