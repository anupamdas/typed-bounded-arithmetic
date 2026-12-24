//! Constructive `[muIPV]` substructure prover (`sub_auto`) and refutation tactics
//! (`contradiction` / `discriminate`) for empty sorts, disjoint sum constructors,
//! recursive constructor clashes, impossible substructures, and inconsistent `N1` bounds.

use crate::kernel::{
    kfm_guard_eq, kfm_eq_erased, ktm_eq_erased, ktm_ren, ktm_shift, ty_n1, unfold_mu, KAxiom, KFm,
    KProof, KTm, Ty,
};
use crate::tactics::n1_arith::prove_n1_linarith_raw;
use crate::tactics::simplify::{prove_cong, reduce_term_eq};
use crate::tactics::sub_refl::prove_sub_refl;

fn eq_trans(a: KProof, b: KProof) -> KProof {
    KProof::EqTrans(Box::new(a), Box::new(b))
}

fn flatten_hyps(hyps: &[KFm]) -> Vec<(KFm, KProof)> {
    let mut out = Vec::new();
    let mut queue: Vec<(KFm, KProof)> = hyps
        .iter()
        .enumerate()
        .map(|(i, h)| (h.clone(), KProof::Hyp(i)))
        .collect();
    let mut idx = 0usize;
    while idx < queue.len() {
        let (fm, prf) = queue[idx].clone();
        idx += 1;
        out.push((fm.clone(), prf.clone()));
        if let KFm::And(a, b) = fm {
            queue.push((*a, KProof::AndE1(Box::new(prf.clone()))));
            queue.push((*b, KProof::AndE2(Box::new(prf))));
        }
    }
    out
}

fn eq_to_sub_fwd(ctx: &[Ty], sig: &Ty, a: &KTm, _b: &KTm, p_eq: KProof) -> Result<KProof, String> {
    let p_refl = prove_sub_refl(ctx, a)?;
    let motive = KFm::Sub(sig.clone(), sig.clone(), ktm_shift(a), KTm::Var(0));
    Ok(KProof::EqE(motive, Box::new(p_eq), Box::new(p_refl)))
}

fn eq_to_sub_bwd(ctx: &[Ty], sig: &Ty, _a: &KTm, b: &KTm, p_eq: KProof) -> Result<KProof, String> {
    let p_refl = prove_sub_refl(ctx, b)?;
    let motive = KFm::Sub(sig.clone(), sig.clone(), ktm_shift(b), KTm::Var(0));
    Ok(KProof::EqE(
        motive,
        Box::new(KProof::EqSym(Box::new(p_eq))),
        Box::new(p_refl),
    ))
}

fn transport_sub(
    sig: &Ty,
    tau: &Ty,
    from_l: &KTm,
    from_r: &KTm,
    to_l: &KTm,
    to_r: &KTm,
    p_l: KProof,
    p_r: KProof,
    p_sub: KProof,
) -> KProof {
    let mut prf = p_sub;
    if !ktm_eq_erased(from_l, to_l) {
        let m_l = KFm::Sub(sig.clone(), tau.clone(), KTm::Var(0), ktm_shift(from_r));
        prf = KProof::EqE(m_l, Box::new(p_l), Box::new(prf));
    }
    if !ktm_eq_erased(from_r, to_r) {
        let m_r = KFm::Sub(sig.clone(), tau.clone(), ktm_shift(to_l), KTm::Var(0));
        prf = KProof::EqE(m_r, Box::new(p_r), Box::new(prf));
    }
    prf
}

fn transport_eq(from_l: &KTm, from_r: &KTm, to_l: &KTm, to_r: &KTm, p_l: KProof, p_r: KProof, p_eq: KProof) -> KProof {
    let mut prf = p_eq;
    if !ktm_eq_erased(to_l, from_l) {
        prf = eq_trans(KProof::EqSym(Box::new(p_l)), prf);
    }
    if !ktm_eq_erased(from_r, to_r) {
        prf = eq_trans(prf, p_r);
    }
    prf
}

fn prove_sub_dfs(
    ctx: &[Ty],
    flat_hyps: &[(KFm, KProof)],
    orig_hyps: &[KFm],
    sig: &Ty,
    tau: &Ty,
    lhs: &KTm,
    rhs: &KTm,
    depth: usize,
    visited: &mut Vec<(Ty, Ty, KTm, KTm)>,
) -> Option<KProof> {
    if sig == tau && ktm_eq_erased(lhs, rhs) {
        return prove_sub_refl(ctx, lhs).ok();
    }

    if visited
        .iter()
        .any(|(s, t, l, r)| s == sig && t == tau && ktm_eq_erased(l, lhs) && ktm_eq_erased(r, rhs))
    {
        return None;
    }
    visited.push((sig.clone(), tau.clone(), lhs.clone(), rhs.clone()));

    let res = prove_sub_dfs_inner(
        ctx,
        flat_hyps,
        orig_hyps,
        sig,
        tau,
        lhs,
        rhs,
        depth,
        visited,
    );
    visited.pop();
    res
}

fn prove_sub_dfs_inner(
    ctx: &[Ty],
    flat_hyps: &[(KFm, KProof)],
    orig_hyps: &[KFm],
    sig: &Ty,
    tau: &Ty,
    lhs: &KTm,
    rhs: &KTm,
    depth: usize,
    visited: &mut Vec<(Ty, Ty, KTm, KTm)>,
) -> Option<KProof> {
    if *sig == Ty::Zero {
        let goal = KFm::Sub(sig.clone(), tau.clone(), lhs.clone(), rhs.clone());
        return Some(KProof::BotE(
            goal,
            Box::new(KProof::Ax(KAxiom::D1Zero(lhs.clone()))),
        ));
    }

    // Direct match against hypotheses (syntactic and normal-form).
    for (hfm, hprf) in flat_hyps {
        match hfm {
            KFm::Sub(hs, ht, ha, hb) if hs == sig && ht == tau => {
                if ktm_eq_erased(ha, lhs) && ktm_eq_erased(hb, rhs) {
                    return Some(hprf.clone());
                }
                if let (Ok((ha_nf, pa)), Ok((hb_nf, pb))) =
                    (reduce_term_eq(ctx, ha, 32), reduce_term_eq(ctx, hb, 32))
                {
                    if ktm_eq_erased(&ha_nf, lhs) && ktm_eq_erased(&hb_nf, rhs) {
                        return Some(transport_sub(
                            sig,
                            tau,
                            ha,
                            hb,
                            lhs,
                            rhs,
                            pa,
                            pb,
                            hprf.clone(),
                        ));
                    }
                }
            }
            KFm::Eq(hs, ha, hb) if hs == sig && sig == tau => {
                if ktm_eq_erased(ha, lhs) && ktm_eq_erased(hb, rhs) {
                    return eq_to_sub_fwd(ctx, sig, lhs, rhs, hprf.clone()).ok();
                }
                if ktm_eq_erased(hb, lhs) && ktm_eq_erased(ha, rhs) {
                    return eq_to_sub_bwd(ctx, sig, rhs, lhs, hprf.clone()).ok();
                }
                if let (Ok((ha_nf, pa)), Ok((hb_nf, pb))) =
                    (reduce_term_eq(ctx, ha, 32), reduce_term_eq(ctx, hb, 32))
                {
                    if ktm_eq_erased(&ha_nf, lhs) && ktm_eq_erased(&hb_nf, rhs) {
                        let p_nf = transport_eq(ha, hb, lhs, rhs, pa, pb, hprf.clone());
                        return eq_to_sub_fwd(ctx, sig, lhs, rhs, p_nf).ok();
                    }
                    if ktm_eq_erased(&hb_nf, lhs) && ktm_eq_erased(&ha_nf, rhs) {
                        let p_nf = transport_eq(ha, hb, rhs, lhs, pb, pa, hprf.clone());
                        return eq_to_sub_bwd(ctx, sig, rhs, lhs, p_nf).ok();
                    }
                }
            }
            _ => {}
        }
    }

    if *sig == ty_n1() && *tau == ty_n1() {
        let sub_goal = KFm::Sub(sig.clone(), tau.clone(), lhs.clone(), rhs.clone());
        if let Ok(p_lin) = prove_n1_linarith_raw(ctx, orig_hyps, &sub_goal) {
            return Some(p_lin);
        }
    }

    if depth == 0 {
        return None;
    }

    // Structural RHS introduction (`S2`, `S3_L`, `S3_R`, `S4`) and `D2_Eta` / `D4_Eta`.
    let guard = kfm_guard_eq(
        sig,
        tau,
        KFm::Eq(sig.clone(), lhs.clone(), rhs.clone()),
    );
    match rhs {
        KTm::Pair(y1, y2) => {
            if let Ty::Prod(t1, t2) = tau {
                let (y1_nf, py1) = reduce_term_eq(ctx, y1, 32).ok()?;
                let (y2_nf, py2) = reduce_term_eq(ctx, y2, 32).ok()?;
                if let Some(p1_nf) =
                    prove_sub_dfs(ctx, flat_hyps, orig_hyps, sig, t1, lhs, &y1_nf, depth - 1, visited)
                {
                    let p1 = transport_sub(
                        sig,
                        t1,
                        lhs,
                        &y1_nf,
                        lhs,
                        y1,
                        KProof::EqI(lhs.clone()),
                        KProof::EqSym(Box::new(py1)),
                        p1_nf,
                    );
                    let inner_or = KProof::OrI2(guard, Box::new(p1));
                    let outer_or = KProof::OrI1(
                        Box::new(inner_or),
                        KFm::Sub(sig.clone(), (**t2).clone(), lhs.clone(), (**y2).clone()),
                    );
                    return Some(KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                            lhs.clone(),
                            (**y1).clone(),
                            (**y2).clone(),
                        ))))),
                        Box::new(outer_or),
                    ));
                }
                if let Some(p2_nf) =
                    prove_sub_dfs(ctx, flat_hyps, orig_hyps, sig, t2, lhs, &y2_nf, depth - 1, visited)
                {
                    let p2 = transport_sub(
                        sig,
                        t2,
                        lhs,
                        &y2_nf,
                        lhs,
                        y2,
                        KProof::EqI(lhs.clone()),
                        KProof::EqSym(Box::new(py2)),
                        p2_nf,
                    );
                    let outer_or = KProof::OrI2(
                        KFm::Or(
                            Box::new(guard),
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t1).clone(),
                                lhs.clone(),
                                (**y1).clone(),
                            )),
                        ),
                        Box::new(p2),
                    );
                    return Some(KProof::ImpE(
                        Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S2(
                            lhs.clone(),
                            (**y1).clone(),
                            (**y2).clone(),
                        ))))),
                        Box::new(outer_or),
                    ));
                }
            }
        }
        KTm::Inl(t1, t2, y1) => {
            let (y1_nf, py1) = reduce_term_eq(ctx, y1, 32).ok()?;
            if let Some(p1_nf) =
                prove_sub_dfs(ctx, flat_hyps, orig_hyps, sig, t1, lhs, &y1_nf, depth - 1, visited)
            {
                let p1 = transport_sub(
                    sig,
                    t1,
                    lhs,
                    &y1_nf,
                    lhs,
                    y1,
                    KProof::EqI(lhs.clone()),
                    KProof::EqSym(Box::new(py1)),
                    p1_nf,
                );
                return Some(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S3L(
                        t2.clone(),
                        lhs.clone(),
                        (**y1).clone(),
                    ))))),
                    Box::new(KProof::OrI2(guard, Box::new(p1))),
                ));
            }
        }
        KTm::Inr(t1, t2, y2) => {
            let (y2_nf, py2) = reduce_term_eq(ctx, y2, 32).ok()?;
            if let Some(p2_nf) =
                prove_sub_dfs(ctx, flat_hyps, orig_hyps, sig, t2, lhs, &y2_nf, depth - 1, visited)
            {
                let p2 = transport_sub(
                    sig,
                    t2,
                    lhs,
                    &y2_nf,
                    lhs,
                    y2,
                    KProof::EqI(lhs.clone()),
                    KProof::EqSym(Box::new(py2)),
                    p2_nf,
                );
                return Some(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S3R(
                        t1.clone(),
                        lhs.clone(),
                        (**y2).clone(),
                    ))))),
                    Box::new(KProof::OrI2(guard, Box::new(p2))),
                ));
            }
        }
        KTm::In(f_body, z) => {
            let unf = unfold_mu(f_body);
            let (z_nf, pz_eq) = reduce_term_eq(ctx, z, 32).ok()?;
            if let Some(pz_nf) =
                prove_sub_dfs(ctx, flat_hyps, orig_hyps, sig, &unf, lhs, &z_nf, depth - 1, visited)
            {
                let pz = transport_sub(
                    sig,
                    &unf,
                    lhs,
                    &z_nf,
                    lhs,
                    z,
                    KProof::EqI(lhs.clone()),
                    KProof::EqSym(Box::new(pz_eq)),
                    pz_nf,
                );
                return Some(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S4(
                        f_body.clone(),
                        lhs.clone(),
                        (**z).clone(),
                    ))))),
                    Box::new(KProof::OrI2(guard, Box::new(pz))),
                ));
            }
        }
        _ => {
            if let Ty::Prod(_, _) = tau {
                let pair_r = KTm::Pair(
                    Box::new(KTm::Fst(Box::new(rhs.clone()))),
                    Box::new(KTm::Snd(Box::new(rhs.clone()))),
                );
                if let Some(p_pair) = prove_sub_dfs(
                    ctx,
                    flat_hyps,
                    orig_hyps,
                    sig,
                    tau,
                    lhs,
                    &pair_r,
                    depth - 1,
                    visited,
                ) {
                    let motive = KFm::Sub(sig.clone(), tau.clone(), ktm_shift(lhs), KTm::Var(0));
                    return Some(KProof::EqE(
                        motive,
                        Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(
                            rhs.clone(),
                        ))))),
                        Box::new(p_pair),
                    ));
                }
            } else if let Ty::Mu(f_body) = tau {
                let unf = unfold_mu(f_body);
                let out_r = KTm::Out(Box::new(rhs.clone()));
                if let Ok((out_nf, p_out_eq)) = reduce_term_eq(ctx, &out_r, 32) {
                    if let Some(p_out_nf) = prove_sub_dfs(
                        ctx,
                        flat_hyps,
                        orig_hyps,
                        sig,
                        &unf,
                        lhs,
                        &out_nf,
                        depth - 1,
                        visited,
                    ) {
                        let p_out = transport_sub(
                            sig,
                            &unf,
                            lhs,
                            &out_nf,
                            lhs,
                            &out_r,
                            KProof::EqI(lhs.clone()),
                            KProof::EqSym(Box::new(p_out_eq)),
                            p_out_nf,
                        );
                        let in_out = KTm::In((**f_body).clone(), Box::new(out_r.clone()));
                        let guard_in = kfm_guard_eq(
                            sig,
                            tau,
                            KFm::Eq(sig.clone(), lhs.clone(), in_out),
                        );
                        let p_in = KProof::ImpE(
                            Box::new(KProof::AndE2(Box::new(KProof::Ax(KAxiom::S4(
                                (**f_body).clone(),
                                lhs.clone(),
                                out_r,
                            ))))),
                            Box::new(KProof::OrI2(guard_in, Box::new(p_out))),
                        );
                        let motive = KFm::Sub(sig.clone(), tau.clone(), ktm_shift(lhs), KTm::Var(0));
                        return Some(KProof::EqE(
                            motive,
                            Box::new(KProof::Ax(KAxiom::D4Eta(rhs.clone()))),
                            Box::new(p_in),
                        ));
                    }
                }
            }
        }
    }

    // Transitivity (`S5_Trans`) through hypotheses `lhs <= mid` (and `lhs = mid`).
    for (hfm, hprf) in flat_hyps {
        match hfm {
            KFm::Sub(hs, ht, ha, hb) if hs == sig => {
                if let (Ok((ha_nf, pa)), Ok((hb_nf, pb))) =
                    (reduce_term_eq(ctx, ha, 32), reduce_term_eq(ctx, hb, 32))
                {
                    if ktm_eq_erased(&ha_nf, lhs) {
                        if let Some(p_tail) = prove_sub_dfs(
                            ctx,
                            flat_hyps,
                            orig_hyps,
                            ht,
                            tau,
                            &hb_nf,
                            rhs,
                            depth - 1,
                            visited,
                        ) {
                            let p_step =
                                transport_sub(hs, ht, ha, hb, lhs, &hb_nf, pa, pb, hprf.clone());
                            return Some(KProof::ImpE(
                                Box::new(KProof::Ax(KAxiom::S5Trans(
                                    lhs.clone(),
                                    hb_nf,
                                    rhs.clone(),
                                ))),
                                Box::new(KProof::AndI(Box::new(p_step), Box::new(p_tail))),
                            ));
                        }
                    }
                }
            }
            KFm::Eq(hs, ha, hb) if hs == sig => {
                if let (Ok((ha_nf, pa)), Ok((hb_nf, pb))) =
                    (reduce_term_eq(ctx, ha, 32), reduce_term_eq(ctx, hb, 32))
                {
                    if ktm_eq_erased(&ha_nf, lhs) && !ktm_eq_erased(&hb_nf, lhs) {
                        if let Some(p_tail) = prove_sub_dfs(
                            ctx,
                            flat_hyps,
                            orig_hyps,
                            sig,
                            tau,
                            &hb_nf,
                            rhs,
                            depth - 1,
                            visited,
                        ) {
                            let p_eq_nf =
                                transport_eq(ha, hb, lhs, &hb_nf, pa, pb, hprf.clone());
                            if let Ok(p_step) = eq_to_sub_fwd(ctx, sig, lhs, &hb_nf, p_eq_nf) {
                                return Some(KProof::ImpE(
                                    Box::new(KProof::Ax(KAxiom::S5Trans(
                                        lhs.clone(),
                                        hb_nf,
                                        rhs.clone(),
                                    ))),
                                    Box::new(KProof::AndI(Box::new(p_step), Box::new(p_tail))),
                                ));
                            }
                        }
                    } else if ktm_eq_erased(&hb_nf, lhs) && !ktm_eq_erased(&ha_nf, lhs) {
                        if let Some(p_tail) = prove_sub_dfs(
                            ctx,
                            flat_hyps,
                            orig_hyps,
                            sig,
                            tau,
                            &ha_nf,
                            rhs,
                            depth - 1,
                            visited,
                        ) {
                            let p_eq_nf =
                                transport_eq(ha, hb, &ha_nf, lhs, pa, pb, hprf.clone());
                            if let Ok(p_step) = eq_to_sub_bwd(ctx, sig, &ha_nf, lhs, p_eq_nf) {
                                return Some(KProof::ImpE(
                                    Box::new(KProof::Ax(KAxiom::S5Trans(
                                        lhs.clone(),
                                        ha_nf,
                                        rhs.clone(),
                                    ))),
                                    Box::new(KProof::AndI(Box::new(p_step), Box::new(p_tail))),
                                ));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    None
}

/// Constructively prove `Sub(sig, tau, lhs, rhs)` in `[muIPV]` using constructor
pub(crate) fn prove_sub_auto_raw(
    ctx: &[Ty],
    hyps: &[KFm],
    goal: &KFm,
) -> Result<KProof, String> {
    let KFm::Sub(sig, tau, lhs, rhs) = goal else {
        return Err("sub_auto: expects a substructure goal `lhs <= rhs`".to_string());
    };
    let (lhs_nf, p_l) = reduce_term_eq(ctx, lhs, 32)?;
    let (rhs_nf, p_r) = reduce_term_eq(ctx, rhs, 32)?;
    let flat = flatten_hyps(hyps);
    let mut visited = Vec::new();
    let p_nf = prove_sub_dfs(
        ctx,
        &flat,
        hyps,
        sig,
        tau,
        &lhs_nf,
        &rhs_nf,
        10,
        &mut visited,
    )
    .ok_or_else(|| {
        let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
        format!(
            "sub_auto: could not derive `{}`",
            crate::surface::pretty::pretty_kfm(&names, goal)
        )
    })?;
    Ok(transport_sub(
        sig,
        tau,
        &lhs_nf,
        &rhs_nf,
        lhs,
        rhs,
        KProof::EqSym(Box::new(p_l)),
        KProof::EqSym(Box::new(p_r)),
        p_nf,
    ))
}

/// Constructively prove `Sub(sig, tau, lhs, rhs)` in `[muIPV]` using constructor
/// rules (`S2`/`S3`/`S4`), `D2_Eta`/`D4_Eta`, hypothesis chaining (`S5_Trans`),
/// and `n1_linarith` fallback for `N1 <= N1`.
pub fn prove_sub_auto(ctx: &[Ty], hyps: &[KFm], goal: &KFm) -> Result<KProof, String> {
    Ok(crate::tactics::n1_arith::finalize_bootstrap_proof(
        prove_sub_auto_raw(ctx, hyps, goal)?,
    ))
}

/// Constructively derive `Bot` in `[muIPV]` from a constructor-clash equality proof `p_eq : lhs = rhs`.
pub(crate) fn refute_ctor_eq(
    ctx: &[Ty],
    ty: &Ty,
    lhs: &KTm,
    rhs: &KTm,
    p_eq: KProof,
    fuel: usize,
) -> Option<KProof> {
    if *ty == Ty::Zero {
        return Some(KProof::Ax(KAxiom::D1Zero(lhs.clone())));
    }
    let (lhs_nf, p_l) = reduce_term_eq(ctx, lhs, 32).ok()?;
    let (rhs_nf, p_r) = reduce_term_eq(ctx, rhs, 32).ok()?;
    let p_nf = transport_eq(lhs, rhs, &lhs_nf, &rhs_nf, p_l, p_r, p_eq);

    match (&lhs_nf, &rhs_nf) {
        (KTm::Inl(_, _, x), KTm::Inr(_, _, y)) => Some(KProof::ImpE(
            Box::new(KProof::Ax(KAxiom::D3Disj((**x).clone(), (**y).clone()))),
            Box::new(p_nf),
        )),
        (KTm::Inr(_, _, y), KTm::Inl(_, _, x)) => Some(KProof::ImpE(
            Box::new(KProof::Ax(KAxiom::D3Disj((**x).clone(), (**y).clone()))),
            Box::new(KProof::EqSym(Box::new(p_nf))),
        )),
        (KTm::Inl(s1, s2, x1), KTm::Inl(_, _, x2)) if fuel > 0 => {
            let tmpl = KTm::Case(
                Box::new(KTm::Var(0)),
                Box::new(KTm::Var(0)),
                Box::new(ktm_ren(x1, &|i| i + 2)),
            );
            let p_case = prove_cong(ctx, &tmpl, &lhs_nf, &rhs_nf, p_nf).ok()?;
            let x1_shift = ktm_shift(x1);
            let p_b1 = KProof::Ax(KAxiom::D3BetaL(
                s2.clone(),
                (**x1).clone(),
                KTm::Var(0),
                x1_shift.clone(),
            ));
            let p_b2 = KProof::Ax(KAxiom::D3BetaL(
                s2.clone(),
                (**x2).clone(),
                KTm::Var(0),
                x1_shift,
            ));
            let p_inner = eq_trans(KProof::EqSym(Box::new(p_b1)), eq_trans(p_case, p_b2));
            refute_ctor_eq(ctx, s1, x1, x2, p_inner, fuel - 1)
        }
        (KTm::Inr(s1, s2, y1), KTm::Inr(_, _, y2)) if fuel > 0 => {
            let tmpl = KTm::Case(
                Box::new(KTm::Var(0)),
                Box::new(ktm_ren(y1, &|i| i + 2)),
                Box::new(KTm::Var(0)),
            );
            let p_case = prove_cong(ctx, &tmpl, &lhs_nf, &rhs_nf, p_nf).ok()?;
            let y1_shift = ktm_shift(y1);
            let p_b1 = KProof::Ax(KAxiom::D3BetaR(
                s1.clone(),
                (**y1).clone(),
                y1_shift.clone(),
                KTm::Var(0),
            ));
            let p_b2 = KProof::Ax(KAxiom::D3BetaR(
                s1.clone(),
                (**y2).clone(),
                y1_shift,
                KTm::Var(0),
            ));
            let p_inner = eq_trans(KProof::EqSym(Box::new(p_b1)), eq_trans(p_case, p_b2));
            refute_ctor_eq(ctx, s2, y1, y2, p_inner, fuel - 1)
        }
        (KTm::Pair(a1, b1), KTm::Pair(a2, b2)) if fuel > 0 => {
            if let Ty::Prod(t1, t2) = ty {
                let p_fst_eq = prove_cong(
                    ctx,
                    &KTm::Fst(Box::new(KTm::Var(0))),
                    &lhs_nf,
                    &rhs_nf,
                    p_nf.clone(),
                )
                .ok()?;
                let p_a = eq_trans(
                    KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Fst(
                        (**a1).clone(),
                        (**b1).clone(),
                    )))),
                    eq_trans(
                        p_fst_eq,
                        KProof::Ax(KAxiom::D2Fst((**a2).clone(), (**b2).clone())),
                    ),
                );
                if let Some(res) = refute_ctor_eq(ctx, t1, a1, a2, p_a, fuel - 1) {
                    return Some(res);
                }
                let p_snd_eq = prove_cong(
                    ctx,
                    &KTm::Snd(Box::new(KTm::Var(0))),
                    &lhs_nf,
                    &rhs_nf,
                    p_nf,
                )
                .ok()?;
                let p_b = eq_trans(
                    KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Snd(
                        (**a1).clone(),
                        (**b1).clone(),
                    )))),
                    eq_trans(
                        p_snd_eq,
                        KProof::Ax(KAxiom::D2Snd((**a2).clone(), (**b2).clone())),
                    ),
                );
                refute_ctor_eq(ctx, t2, b1, b2, p_b, fuel - 1)
            } else {
                None
            }
        }
        (KTm::In(f_body, v1), KTm::In(_, v2)) if fuel > 0 => {
            let p_out_eq = prove_cong(
                ctx,
                &KTm::Out(Box::new(KTm::Var(0))),
                &lhs_nf,
                &rhs_nf,
                p_nf,
            )
            .ok()?;
            let p_v = eq_trans(
                KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Beta(
                    f_body.clone(),
                    (**v1).clone(),
                )))),
                eq_trans(
                    p_out_eq,
                    KProof::Ax(KAxiom::D4Beta(f_body.clone(), (**v2).clone())),
                ),
            );
            refute_ctor_eq(ctx, &unfold_mu(f_body), v1, v2, p_v, fuel - 1)
        }
        _ => None,
    }
}

/// Constructively derive `Bot` in `[muIPV]` from an impossible substructure proof `p_sub : lhs <= rhs`.
pub(crate) fn refute_ctor_sub(
    ctx: &[Ty],
    sig: &Ty,
    tau: &Ty,
    lhs: &KTm,
    rhs: &KTm,
    p_sub: KProof,
    fuel: usize,
) -> Option<KProof> {
    if *sig == Ty::Zero {
        return Some(KProof::Ax(KAxiom::D1Zero(lhs.clone())));
    }
    let (lhs_nf, p_l) = reduce_term_eq(ctx, lhs, 32).ok()?;
    let (rhs_nf, p_r) = reduce_term_eq(ctx, rhs, 32).ok()?;
    let p_nf = transport_sub(
        sig,
        tau,
        lhs,
        rhs,
        &lhs_nf,
        &rhs_nf,
        p_l,
        p_r,
        p_sub,
    );

    let refute_guard = |p_guard: KProof| -> Option<KProof> {
        if sig != tau {
            Some(p_guard)
        } else {
            refute_ctor_eq(ctx, sig, &lhs_nf, &rhs_nf, p_guard, fuel)
        }
    };

    match &rhs_nf {
        KTm::Unit => {
            let p_guard = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S1(lhs_nf.clone()))))),
                Box::new(p_nf),
            );
            refute_guard(p_guard)
        }
        KTm::Inl(t1, t2, y1) if fuel > 0 => {
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S3L(
                    t2.clone(),
                    lhs_nf.clone(),
                    (**y1).clone(),
                ))))),
                Box::new(p_nf),
            );
            let b_l = refute_guard(KProof::Hyp(0))?;
            let b_r = refute_ctor_sub(ctx, sig, t1, &lhs_nf, y1, KProof::Hyp(0), fuel - 1)?;
            Some(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        KTm::Inr(t1, t2, y2) if fuel > 0 => {
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S3R(
                    t1.clone(),
                    lhs_nf.clone(),
                    (**y2).clone(),
                ))))),
                Box::new(p_nf),
            );
            let b_l = refute_guard(KProof::Hyp(0))?;
            let b_r = refute_ctor_sub(ctx, sig, t2, &lhs_nf, y2, KProof::Hyp(0), fuel - 1)?;
            Some(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        KTm::Pair(y1, y2) if fuel > 0 => {
            if let Ty::Prod(t1, t2) = tau {
                let p_disj = KProof::ImpE(
                    Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S2(
                        lhs_nf.clone(),
                        (**y1).clone(),
                        (**y2).clone(),
                    ))))),
                    Box::new(p_nf),
                );
                let b_eq = refute_guard(KProof::Hyp(0))?;
                let b_y1 =
                    refute_ctor_sub(ctx, sig, t1, &lhs_nf, y1, KProof::Hyp(0), fuel - 1)?;
                let b_inner = KProof::OrE(
                    Box::new(KProof::Hyp(0)),
                    Box::new(b_eq),
                    Box::new(b_y1),
                );
                let b_y2 =
                    refute_ctor_sub(ctx, sig, t2, &lhs_nf, y2, KProof::Hyp(0), fuel - 1)?;
                Some(KProof::OrE(
                    Box::new(p_disj),
                    Box::new(b_inner),
                    Box::new(b_y2),
                ))
            } else {
                None
            }
        }
        KTm::In(f_body, z) if fuel > 0 => {
            let p_disj = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S4(
                    f_body.clone(),
                    lhs_nf.clone(),
                    (**z).clone(),
                ))))),
                Box::new(p_nf),
            );
            let b_l = refute_guard(KProof::Hyp(0))?;
            let b_r = refute_ctor_sub(
                ctx,
                sig,
                &unfold_mu(f_body),
                &lhs_nf,
                z,
                KProof::Hyp(0),
                fuel - 1,
            )?;
            Some(KProof::OrE(Box::new(p_disj), Box::new(b_l), Box::new(b_r)))
        }
        _ => {
            if *sig == ty_n1() && *tau == ty_n1() {
                let sub_fm = KFm::Sub(sig.clone(), tau.clone(), lhs_nf, rhs_nf);
                if let Ok(p_bot) = prove_n1_linarith_raw(ctx, std::slice::from_ref(&sub_fm), &KFm::Bot) {
                    return Some(KProof::ImpE(
                        Box::new(KProof::ImpI(sub_fm, Box::new(p_bot))),
                        Box::new(p_nf),
                    ));
                }
            }
            None
        }
    }
}

fn prove_bot_from_hyps(ctx: &[Ty], hyps: &[KFm]) -> Option<KProof> {
    for (i, ty) in ctx.iter().enumerate() {
        if *ty == Ty::Zero {
            return Some(KProof::Ax(KAxiom::D1Zero(KTm::Var(i))));
        }
    }
    let flat = flatten_hyps(hyps);
    for (fm, prf) in &flat {
        if matches!(fm, KFm::Bot) {
            return Some(prf.clone());
        }
    }
    for (fm_neg, p_neg) in &flat {
        if let KFm::Imp(prem, concl) = fm_neg {
            if matches!(concl.as_ref(), KFm::Bot) {
                for (fm_pos, p_pos) in &flat {
                    if kfm_eq_erased(prem, fm_pos) {
                        return Some(KProof::ImpE(
                            Box::new(p_neg.clone()),
                            Box::new(p_pos.clone()),
                        ));
                    }
                }
                if let KFm::Eq(_, a, b) = prem.as_ref() {
                    if let (Ok((a_nf, pa)), Ok((b_nf, pb))) =
                        (reduce_term_eq(ctx, a, 32), reduce_term_eq(ctx, b, 32))
                    {
                        if ktm_eq_erased(&a_nf, &b_nf) {
                            let p_eq = eq_trans(pa, KProof::EqSym(Box::new(pb)));
                            return Some(KProof::ImpE(
                                Box::new(p_neg.clone()),
                                Box::new(p_eq),
                            ));
                        }
                    }
                }
            }
        }
    }
    for (fm, prf) in &flat {
        match fm {
            KFm::Eq(ty, a, b) => {
                if let Some(p_bot) = refute_ctor_eq(ctx, ty, a, b, prf.clone(), 16) {
                    return Some(p_bot);
                }
            }
            KFm::Sub(sig, tau, a, b) => {
                if let Some(p_bot) = refute_ctor_sub(ctx, sig, tau, a, b, prf.clone(), 16) {
                    return Some(p_bot);
                }
            }
            _ => {}
        }
    }
    prove_n1_linarith_raw(ctx, hyps, &KFm::Bot).ok()
}

pub(crate) fn prove_contradiction_raw(
    ctx: &[Ty],
    hyps: &[KFm],
    goal: &KFm,
) -> Result<KProof, String> {
    if let Some(p_bot) = prove_bot_from_hyps(ctx, hyps) {
        return if *goal == KFm::Bot {
            Ok(p_bot)
        } else {
            Ok(KProof::BotE(goal.clone(), Box::new(p_bot)))
        };
    }
    if let KFm::Imp(prem, concl) = goal {
        if matches!(concl.as_ref(), KFm::Bot) {
            let mut ext = Vec::with_capacity(hyps.len() + 1);
            ext.push((**prem).clone());
            ext.extend_from_slice(hyps);
            if let Some(p_bot) = prove_bot_from_hyps(ctx, &ext) {
                return Ok(KProof::ImpI((**prem).clone(), Box::new(p_bot)));
            }
        }
    }
    Err("contradiction: hypotheses do not expose a constructive contradiction or constructor clash".to_string())
}

/// Constructively prove `goal` (via `BotE`) from inconsistent hypotheses or a
/// constructor clash (`contradiction` / `discriminate`), or discharge a negation
/// goal `~P` when assuming `P` derives `Bot`.
pub fn prove_contradiction(ctx: &[Ty], hyps: &[KFm], goal: &KFm) -> Result<KProof, String> {
    Ok(crate::tactics::n1_arith::finalize_bootstrap_proof(
        prove_contradiction_raw(ctx, hyps, goal)?,
    ))
}
