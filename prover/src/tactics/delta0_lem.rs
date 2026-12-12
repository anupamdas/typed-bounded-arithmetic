//! Constructive `[muIPV]` proof-producing open `\Delta^sub_0` Excluded Middle (`delta0_lem` /
//! `by_cases`), implementing Theorem 5.2 of the manuscript without `KProof::Lem`.

use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kfm, ind_hyp_ante, is_delta0, kfm_bexists_sub, kfm_bforall_sub, kfm_guard_eq, kfm_not,
    kfm_ren, kfm_shift, kfm_subst0, ktm_eq_erased, ktm_ren, ktm_shift, unfold_mu, uses_var, KAxiom,
    KFm, KProof, KTm, Mode, Ty,
};
use crate::tactics::induct::kproof_ren;
use crate::tactics::rec_def::ktm_drop_unused_var;
use crate::tactics::simplify::prove_cong;
use crate::tactics::sub_refl::prove_sub_refl;

#[derive(Debug, Clone, Copy)]
struct Depth {
    vars: usize,
    hyps: usize,
}

fn lift_tm(tm: &KTm, from_vars: usize, to_vars: usize) -> KTm {
    let dv = to_vars - from_vars;
    if dv == 0 {
        tm.clone()
    } else {
        ktm_ren(tm, &|i| i + dv)
    }
}

fn lift_fm(fm: &KFm, from_vars: usize, to_vars: usize) -> KFm {
    let dv = to_vars - from_vars;
    if dv == 0 {
        fm.clone()
    } else {
        kfm_ren(fm, &|i| i + dv)
    }
}

fn lift_prf(prf: &KProof, from: Depth, to: Depth) -> KProof {
    let dv = to.vars - from.vars;
    let dh = to.hyps - from.hyps;
    if dv == 0 && dh == 0 {
        prf.clone()
    } else {
        kproof_ren(prf, &|i| i + dv, &|h| h + dh)
    }
}

fn shift_hyps(dh: usize, p: &KProof) -> KProof {
    if dh == 0 {
        p.clone()
    } else {
        kproof_ren(p, &|i| i, &|h| h + dh)
    }
}

fn lift_quant_body_prf(prf: &KProof, extra_vars: usize) -> KProof {
    if extra_vars == 0 {
        prf.clone()
    } else {
        kproof_ren(prf, &|i| if i == 0 { 0 } else { i + extra_vars }, &|h| h)
    }
}

fn lift_quant_body_fm(fm: &KFm, extra_vars: usize) -> KFm {
    if extra_vars == 0 {
        fm.clone()
    } else {
        kfm_ren(fm, &|i| if i == 0 { 0 } else { i + extra_vars })
    }
}

fn chain_eq(a: &KTm, b: &KTm, p1: KProof, c: &KTm, p2: KProof) -> KProof {
    if ktm_eq_erased(a, b) {
        p2
    } else if ktm_eq_erased(b, c) {
        p1
    } else {
        KProof::EqTrans(Box::new(p1), Box::new(p2))
    }
}

fn lem_fm(phi: &KFm) -> KFm {
    KFm::Or(Box::new(phi.clone()), Box::new(kfm_not(phi.clone())))
}

// =========================================================================
// Propositional constructive LEM combinators (`[muIPV]`)
// =========================================================================

fn lem_top() -> KProof {
    KProof::OrI1(Box::new(KProof::TopI), kfm_not(KFm::Top))
}

fn lem_bot() -> KProof {
    KProof::OrI2(
        KFm::Bot,
        Box::new(KProof::ImpI(KFm::Bot, Box::new(KProof::Hyp(0)))),
    )
}

fn lem_and(a: &KFm, b: &KFm, pa: KProof, pb: KProof) -> KProof {
    let ab = KFm::And(Box::new(a.clone()), Box::new(b.clone()));
    let pb_l = shift_hyps(1, &pb);

    let on_a_b = KProof::OrI1(
        Box::new(KProof::AndI(
            Box::new(KProof::Hyp(1)),
            Box::new(KProof::Hyp(0)),
        )),
        kfm_not(ab.clone()),
    );
    let on_a_nb = KProof::OrI2(
        ab.clone(),
        Box::new(KProof::ImpI(
            ab.clone(),
            Box::new(KProof::ImpE(
                Box::new(KProof::Hyp(1)),
                Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
            )),
        )),
    );
    let branch_a = KProof::OrE(Box::new(pb_l), Box::new(on_a_b), Box::new(on_a_nb));

    let on_na = KProof::OrI2(
        ab.clone(),
        Box::new(KProof::ImpI(
            ab,
            Box::new(KProof::ImpE(
                Box::new(KProof::Hyp(1)),
                Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
            )),
        )),
    );
    KProof::OrE(Box::new(pa), Box::new(branch_a), Box::new(on_na))
}

fn lem_or(a: &KFm, b: &KFm, pa: KProof, pb: KProof) -> KProof {
    let ab = KFm::Or(Box::new(a.clone()), Box::new(b.clone()));
    let pb_r = shift_hyps(1, &pb);

    let on_a = KProof::OrI1(
        Box::new(KProof::OrI1(Box::new(KProof::Hyp(0)), b.clone())),
        kfm_not(ab.clone()),
    );

    let on_na_b = KProof::OrI1(
        Box::new(KProof::OrI2(a.clone(), Box::new(KProof::Hyp(0)))),
        kfm_not(ab.clone()),
    );
    let on_na_nb = KProof::OrI2(
        ab.clone(),
        Box::new(KProof::ImpI(
            ab,
            Box::new(KProof::OrE(
                Box::new(KProof::Hyp(0)),
                Box::new(KProof::ImpE(
                    Box::new(KProof::Hyp(3)),
                    Box::new(KProof::Hyp(0)),
                )),
                Box::new(KProof::ImpE(
                    Box::new(KProof::Hyp(2)),
                    Box::new(KProof::Hyp(0)),
                )),
            )),
        )),
    );
    let branch_na = KProof::OrE(Box::new(pb_r), Box::new(on_na_b), Box::new(on_na_nb));
    KProof::OrE(Box::new(pa), Box::new(on_a), Box::new(branch_na))
}

fn lem_imp(a: &KFm, b: &KFm, pa: KProof, pb: KProof) -> KProof {
    let ab = KFm::Imp(Box::new(a.clone()), Box::new(b.clone()));
    let pb_l = shift_hyps(1, &pb);

    let on_a_b = KProof::OrI1(
        Box::new(KProof::ImpI(a.clone(), Box::new(KProof::Hyp(1)))),
        kfm_not(ab.clone()),
    );
    let on_a_nb = KProof::OrI2(
        ab.clone(),
        Box::new(KProof::ImpI(
            ab.clone(),
            Box::new(KProof::ImpE(
                Box::new(KProof::Hyp(1)),
                Box::new(KProof::ImpE(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::Hyp(2)),
                )),
            )),
        )),
    );
    let branch_a = KProof::OrE(Box::new(pb_l), Box::new(on_a_b), Box::new(on_a_nb));

    let on_na = KProof::OrI1(
        Box::new(KProof::ImpI(
            a.clone(),
            Box::new(KProof::BotE(
                b.clone(),
                Box::new(KProof::ImpE(
                    Box::new(KProof::Hyp(1)),
                    Box::new(KProof::Hyp(0)),
                )),
            )),
        )),
        kfm_not(ab),
    );
    KProof::OrE(Box::new(pa), Box::new(branch_a), Box::new(on_na))
}

fn lem_iff_transfer(phi: &KFm, p_iff: KProof, p_psi_lem: KProof) -> KProof {
    let p_fwd = KProof::AndE1(Box::new(p_iff.clone())); // phi -> psi
    let p_bwd = KProof::AndE2(Box::new(p_iff)); // psi -> phi

    let p_bwd_sh = shift_hyps(1, &p_bwd);
    let on_pos = KProof::OrI1(
        Box::new(KProof::ImpE(Box::new(p_bwd_sh), Box::new(KProof::Hyp(0)))),
        kfm_not(phi.clone()),
    );

    let p_fwd_sh = shift_hyps(1, &p_fwd);
    let on_neg = KProof::OrI2(
        phi.clone(),
        Box::new(KProof::ImpI(
            phi.clone(),
            Box::new(KProof::ImpE(
                Box::new(KProof::Hyp(1)),
                Box::new(KProof::ImpE(
                    Box::new(shift_hyps(1, &p_fwd_sh)),
                    Box::new(KProof::Hyp(0)),
                )),
            )),
        )),
    );

    KProof::OrE(Box::new(p_psi_lem), Box::new(on_pos), Box::new(on_neg))
}

// =========================================================================
// Equation-guarded SumCases & downward substructure propagation (`[muIPV]`)
// =========================================================================

fn sum_cases_with_eq(
    ctx: &[Ty],
    t1: &Ty,
    t2: &Ty,
    scrut: &KTm,
    goal: &KFm,
    depth: Depth,
    on_left: impl FnOnce(&[Ty], Depth) -> Result<KProof, String>,
    on_right: impl FnOnce(&[Ty], Depth) -> Result<KProof, String>,
) -> Result<KProof, String> {
    let sum_ty = Ty::sum(t1.clone(), t2.clone());
    let scrut_sh = ktm_shift(scrut);
    let goal_sh = kfm_shift(goal);
    let motive = KFm::Imp(
        Box::new(KFm::Eq(sum_ty.clone(), KTm::Var(0), scrut_sh.clone())),
        Box::new(goal_sh),
    );

    let next_depth = Depth {
        vars: depth.vars + 1,
        hyps: depth.hyps + 1,
    };

    let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
    ctx_l.push(t1.clone());
    ctx_l.extend_from_slice(ctx);
    let eq_guard_l = KFm::Eq(
        sum_ty.clone(),
        KTm::Inl(t1.clone(), t2.clone(), Box::new(KTm::Var(0))),
        scrut_sh.clone(),
    );
    let left_body = on_left(&ctx_l, next_depth)?;
    let left_branch = KProof::ImpI(eq_guard_l, Box::new(left_body));

    let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
    ctx_r.push(t2.clone());
    ctx_r.extend_from_slice(ctx);
    let eq_guard_r = KFm::Eq(
        sum_ty,
        KTm::Inr(t1.clone(), t2.clone(), Box::new(KTm::Var(0))),
        scrut_sh,
    );
    let right_body = on_right(&ctx_r, next_depth)?;
    let right_branch = KProof::ImpI(eq_guard_r, Box::new(right_body));

    let sc = KProof::SumCases {
        scrut: scrut.clone(),
        motive,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    Ok(KProof::ImpE(
        Box::new(sc),
        Box::new(KProof::EqI(scrut.clone())),
    ))
}

#[derive(Clone)]
struct BoundedRef {
    bound: KTm,
    bound_ty: Ty,
    proof: KProof,
    depth: Depth,
}

fn compose_bref(
    lhs: &KTm,
    mid: &KTm,
    p_lhs_mid: KProof,
    bref: &BoundedRef,
    cur_depth: Depth,
) -> BoundedRef {
    let root_cur = lift_tm(&bref.bound, bref.depth.vars, cur_depth.vars);
    let p_root = lift_prf(&bref.proof, bref.depth, cur_depth);
    let s5 = KProof::Ax(KAxiom::S5Trans(lhs.clone(), mid.clone(), root_cur.clone()));
    let combined = KProof::ImpE(
        Box::new(s5),
        Box::new(KProof::AndI(Box::new(p_lhs_mid), Box::new(p_root))),
    );
    BoundedRef {
        bound: root_cur,
        bound_ty: bref.bound_ty.clone(),
        proof: combined,
        depth: cur_depth,
    }
}

fn prove_fst_sub_pair(ctx: &[Ty], t1: &Ty, t2: &Ty, pair_tm: &KTm) -> Result<KProof, String> {
    let fst_tm = KTm::Fst(Box::new(pair_tm.clone()));
    let snd_tm = KTm::Snd(Box::new(pair_tm.clone()));
    let prod_ty = Ty::prod(t1.clone(), t2.clone());
    let p_refl = prove_sub_refl(ctx, &fst_tm)?;
    let s2 = KProof::Ax(KAxiom::S2(fst_tm.clone(), fst_tm.clone(), snd_tm.clone()));
    let d2_re = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
    let dis1 = KProof::OrI2(
        kfm_guard_eq(t1, &prod_ty, KFm::Eq(t1.clone(), fst_tm.clone(), d2_re)),
        Box::new(p_refl),
    );
    let dis_all = KProof::OrI1(
        Box::new(dis1),
        KFm::Sub(t1.clone(), t2.clone(), fst_tm.clone(), snd_tm),
    );
    let sub_pair_term = KProof::ImpE(Box::new(KProof::AndE2(Box::new(s2))), Box::new(dis_all));
    Ok(KProof::EqE(
        KFm::Sub(t1.clone(), prod_ty, ktm_shift(&fst_tm), KTm::Var(0)),
        Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(
            pair_tm.clone(),
        ))))),
        Box::new(sub_pair_term),
    ))
}

fn prove_snd_sub_pair(ctx: &[Ty], t1: &Ty, t2: &Ty, pair_tm: &KTm) -> Result<KProof, String> {
    let fst_tm = KTm::Fst(Box::new(pair_tm.clone()));
    let snd_tm = KTm::Snd(Box::new(pair_tm.clone()));
    let prod_ty = Ty::prod(t1.clone(), t2.clone());
    let p_refl = prove_sub_refl(ctx, &snd_tm)?;
    let s2 = KProof::Ax(KAxiom::S2(snd_tm.clone(), fst_tm.clone(), snd_tm.clone()));
    let d2_re = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
    let left_dead = KFm::Or(
        Box::new(kfm_guard_eq(
            t2,
            &prod_ty,
            KFm::Eq(t2.clone(), snd_tm.clone(), d2_re),
        )),
        Box::new(KFm::Sub(t2.clone(), t1.clone(), snd_tm.clone(), fst_tm)),
    );
    let dis_all = KProof::OrI2(left_dead, Box::new(p_refl));
    let sub_pair_term = KProof::ImpE(Box::new(KProof::AndE2(Box::new(s2))), Box::new(dis_all));
    Ok(KProof::EqE(
        KFm::Sub(t2.clone(), prod_ty, ktm_shift(&snd_tm), KTm::Var(0)),
        Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(
            pair_tm.clone(),
        ))))),
        Box::new(sub_pair_term),
    ))
}

fn prove_inl_sub_sum(
    ctx: &[Ty],
    t1: &Ty,
    t2: &Ty,
    elem_tm: &KTm,
    p_eq_inl_sum: &KProof,
) -> Result<KProof, String> {
    let sum_ty = Ty::sum(t1.clone(), t2.clone());
    let inl_tm = KTm::Inl(t1.clone(), t2.clone(), Box::new(elem_tm.clone()));
    let p_refl = prove_sub_refl(ctx, elem_tm)?;
    let s3l = KProof::Ax(KAxiom::S3L(t2.clone(), elem_tm.clone(), elem_tm.clone()));
    let dis = KProof::OrI2(
        kfm_guard_eq(t1, &sum_ty, KFm::Eq(t1.clone(), elem_tm.clone(), inl_tm)),
        Box::new(p_refl),
    );
    let p_elem_inl = KProof::ImpE(Box::new(KProof::AndE2(Box::new(s3l))), Box::new(dis));
    Ok(KProof::EqE(
        KFm::Sub(t1.clone(), sum_ty, ktm_shift(elem_tm), KTm::Var(0)),
        Box::new(p_eq_inl_sum.clone()),
        Box::new(p_elem_inl),
    ))
}

fn prove_inr_sub_sum(
    ctx: &[Ty],
    t1: &Ty,
    t2: &Ty,
    elem_tm: &KTm,
    p_eq_inr_sum: &KProof,
) -> Result<KProof, String> {
    let sum_ty = Ty::sum(t1.clone(), t2.clone());
    let inr_tm = KTm::Inr(t1.clone(), t2.clone(), Box::new(elem_tm.clone()));
    let p_refl = prove_sub_refl(ctx, elem_tm)?;
    let s3r = KProof::Ax(KAxiom::S3R(t1.clone(), elem_tm.clone(), elem_tm.clone()));
    let dis = KProof::OrI2(
        kfm_guard_eq(t2, &sum_ty, KFm::Eq(t2.clone(), elem_tm.clone(), inr_tm)),
        Box::new(p_refl),
    );
    let p_elem_inr = KProof::ImpE(Box::new(KProof::AndE2(Box::new(s3r))), Box::new(dis));
    Ok(KProof::EqE(
        KFm::Sub(t2.clone(), sum_ty, ktm_shift(elem_tm), KTm::Var(0)),
        Box::new(p_eq_inr_sum.clone()),
        Box::new(p_elem_inr),
    ))
}

fn prove_out_sub_self(ctx: &[Ty], f_body: &Ty, u: &KTm) -> Result<KProof, String> {
    let mu_ty = Ty::mu(f_body.clone());
    let unf = unfold_mu(f_body);
    let out_u = KTm::Out(Box::new(u.clone()));
    let in_out_u = KTm::In(f_body.clone(), Box::new(out_u.clone()));
    let p_refl = prove_sub_refl(ctx, &out_u)?;
    let s4 = KProof::Ax(KAxiom::S4(f_body.clone(), out_u.clone(), out_u.clone()));
    let dis = KProof::OrI2(
        kfm_guard_eq(&unf, &mu_ty, KFm::Eq(unf.clone(), out_u.clone(), in_out_u)),
        Box::new(p_refl),
    );
    let p_sub_in = KProof::ImpE(Box::new(KProof::AndE2(Box::new(s4))), Box::new(dis));
    Ok(KProof::EqE(
        KFm::Sub(unf, mu_ty, ktm_shift(&out_u), KTm::Var(0)),
        Box::new(KProof::Ax(KAxiom::D4Eta(u.clone()))),
        Box::new(p_sub_in),
    ))
}

fn step_brefs(
    cur_depth: Depth,
    brefs: &[BoundedRef],
    lhs: &KTm,
    mid: &KTm,
    p_lhs_mid: &KProof,
) -> Vec<BoundedRef> {
    brefs
        .iter()
        .map(|br| compose_bref(lhs, mid, p_lhs_mid.clone(), br, cur_depth))
        .collect()
}

// =========================================================================
// 1. Constructive equality decidability (`a =_sigma b \/ ~(a =_sigma b)`)
// =========================================================================

#[derive(Clone)]
struct EqOracle {
    mu_ty: Ty,
    ih_prf: KProof,
    depth: Depth,
}

fn prove_eq_dec_rec(
    ctx: &[Ty],
    cur_ty: &Ty,
    a: &KTm,
    b: &KTm,
    depth: Depth,
    oracles: &[EqOracle],
    a_brefs: &[BoundedRef],
    b_brefs: &[BoundedRef],
) -> Result<KProof, String> {
    let eq_fm = KFm::Eq(cur_ty.clone(), a.clone(), b.clone());
    let goal = lem_fm(&eq_fm);

    if let Some((idx, o)) = oracles
        .iter()
        .enumerate()
        .rev()
        .find(|(_, o)| o.mu_ty == *cur_ty)
    {
        let ih_cur = lift_prf(&o.ih_prf, o.depth, depth);
        let p_a = lift_prf(&a_brefs[idx].proof, a_brefs[idx].depth, depth);
        let p_b = lift_prf(&b_brefs[idx].proof, b_brefs[idx].depth, depth);
        let step1 = KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(ih_cur), a.clone())),
            Box::new(p_a),
        );
        return Ok(KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(step1), b.clone())),
            Box::new(p_b),
        ));
    }

    match cur_ty {
        Ty::Zero => Ok(KProof::BotE(
            goal,
            Box::new(KProof::Ax(KAxiom::D1Zero(a.clone()))),
        )),
        Ty::One => {
            let p_eq = chain_eq(
                a,
                &KTm::Unit,
                KProof::Ax(KAxiom::D1One(a.clone())),
                b,
                KProof::EqSym(Box::new(KProof::Ax(KAxiom::D1One(b.clone())))),
            );
            Ok(KProof::OrI1(Box::new(p_eq), kfm_not(eq_fm)))
        }
        Ty::Var(_) => Err(format!(
            "prove_eq_dec: unexpected non-closed type variable `{}`",
            cur_ty
        )),
        Ty::Prod(t1, t2) => {
            let a1 = KTm::Fst(Box::new(a.clone()));
            let b1 = KTm::Fst(Box::new(b.clone()));
            let a2 = KTm::Snd(Box::new(a.clone()));
            let b2 = KTm::Snd(Box::new(b.clone()));

            let p_a1_a = prove_fst_sub_pair(ctx, t1, t2, a)?;
            let p_b1_b = prove_fst_sub_pair(ctx, t1, t2, b)?;
            let p_a2_a = prove_snd_sub_pair(ctx, t1, t2, a)?;
            let p_b2_b = prove_snd_sub_pair(ctx, t1, t2, b)?;

            let a1_brefs = step_brefs(depth, a_brefs, &a1, a, &p_a1_a);
            let b1_brefs = step_brefs(depth, b_brefs, &b1, b, &p_b1_b);
            let a2_brefs = step_brefs(depth, a_brefs, &a2, a, &p_a2_a);
            let b2_brefs = step_brefs(depth, b_brefs, &b2, b, &p_b2_b);

            let dec1 = prove_eq_dec_rec(ctx, t1, &a1, &b1, depth, oracles, &a1_brefs, &b1_brefs)?;
            let dec2 = prove_eq_dec_rec(ctx, t2, &a2, &b2, depth, oracles, &a2_brefs, &b2_brefs)?;

            let eq1 = KFm::Eq((**t1).clone(), a1.clone(), b1.clone());
            let eq2 = KFm::Eq((**t2).clone(), a2.clone(), b2.clone());
            let eq_pair = KFm::And(Box::new(eq1.clone()), Box::new(eq2.clone()));

            let p_fst_hyp =
                prove_cong(ctx, &KTm::Fst(Box::new(KTm::Var(0))), a, b, KProof::Hyp(0))?;
            let p_snd_hyp =
                prove_cong(ctx, &KTm::Snd(Box::new(KTm::Var(0))), a, b, KProof::Hyp(0))?;
            let fwd = KProof::ImpI(
                eq_fm.clone(),
                Box::new(KProof::AndI(Box::new(p_fst_hyp), Box::new(p_snd_hyp))),
            );

            let h_fst = KProof::AndE1(Box::new(KProof::Hyp(0)));
            let h_snd = KProof::AndE2(Box::new(KProof::Hyp(0)));
            let p_pair1 = KTm::Pair(Box::new(a1.clone()), Box::new(a2.clone()));
            let p_pair2 = KTm::Pair(Box::new(b1.clone()), Box::new(a2.clone()));
            let p_pair3 = KTm::Pair(Box::new(b1.clone()), Box::new(b2.clone()));
            let cong1 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(KTm::Var(0)), Box::new(ktm_shift(&a2))),
                &a1,
                &b1,
                h_fst,
            )?;
            let cong2 = prove_cong(
                ctx,
                &KTm::Pair(Box::new(ktm_shift(&b1)), Box::new(KTm::Var(0))),
                &a2,
                &b2,
                h_snd,
            )?;
            let mid12 = chain_eq(
                a,
                &p_pair1,
                KProof::Ax(KAxiom::D2Eta(a.clone())),
                &p_pair2,
                cong1,
            );
            let mid123 = chain_eq(&p_pair1, &p_pair2, mid12, &p_pair3, cong2);
            let full_eq = chain_eq(
                a,
                &p_pair3,
                mid123,
                b,
                KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(b.clone())))),
            );
            let bwd = KProof::ImpI(eq_pair, Box::new(full_eq));

            let p_iff = KProof::AndI(Box::new(fwd), Box::new(bwd));
            let dec_and = lem_and(&eq1, &eq2, dec1, dec2);
            Ok(lem_iff_transfer(&eq_fm, p_iff, dec_and))
        }
        Ty::Sum(t1, t2) => sum_cases_with_eq(
            ctx,
            t1,
            t2,
            a,
            &goal,
            depth,
            |ctx_l, depth_l| {
                let b_l = ktm_shift(b);
                let goal_l = kfm_shift(&goal);
                let a_l = ktm_shift(a);
                let x1 = KTm::Var(0);
                let eq_a_ref = (KProof::Hyp(0), depth_l);
                let p_x1_a = prove_inl_sub_sum(ctx_l, t1, t2, &x1, &KProof::Hyp(0))?;
                let a1_brefs = step_brefs(depth_l, a_brefs, &x1, &a_l, &p_x1_a);
                sum_cases_with_eq(
                    ctx_l,
                    t1,
                    t2,
                    &b_l,
                    &goal_l,
                    depth_l,
                    |ctx_ll, depth_ll| {
                        let x1_ll = KTm::Var(1);
                        let y1_ll = KTm::Var(0);
                        let eq_a_ll = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_ll);
                        let eq_b_ref = (KProof::Hyp(0), depth_ll);
                        let eq_b_ll = KProof::Hyp(0);
                        let inl_x1_ll =
                            KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(x1_ll.clone()));
                        let inl_y1_ll =
                            KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(y1_ll.clone()));
                        let a_ll = lift_tm(a, depth.vars, depth_ll.vars);
                        let b_ll = lift_tm(b, depth.vars, depth_ll.vars);
                        let p_y1_b = prove_inl_sub_sum(ctx_ll, t1, t2, &y1_ll, &eq_b_ll)?;
                        let b1_brefs = step_brefs(depth_ll, b_brefs, &y1_ll, &b_ll, &p_y1_b);

                        let dec_inner = prove_eq_dec_rec(
                            ctx_ll,
                            t1,
                            &x1_ll,
                            &y1_ll,
                            depth_ll,
                            oracles,
                            &a1_brefs,
                            &b1_brefs,
                        )?;

                        let depth_pos = Depth {
                            vars: depth_ll.vars,
                            hyps: depth_ll.hyps + 1,
                        };
                        let eq_a_pos = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_pos);
                        let eq_b_pos = lift_prf(&eq_b_ref.0, eq_b_ref.1, depth_pos);
                        let p_inl_eq = prove_cong(
                            ctx_ll,
                            &KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(KTm::Var(0))),
                            &x1_ll,
                            &y1_ll,
                            KProof::Hyp(0),
                        )?;
                        let p_eq_ab = chain_eq(
                            &a_ll,
                            &inl_x1_ll,
                            KProof::EqSym(Box::new(eq_a_pos)),
                            &b_ll,
                            chain_eq(&inl_x1_ll, &inl_y1_ll, p_inl_eq, &b_ll, eq_b_pos),
                        );
                        let eq_ab_ll = lift_fm(&eq_fm, depth.vars, depth_ll.vars);
                        let on_pos = KProof::OrI1(Box::new(p_eq_ab), kfm_not(eq_ab_ll.clone()));

                        let depth_neg = Depth {
                            vars: depth_ll.vars,
                            hyps: depth_ll.hyps + 2,
                        };
                        let eq_a_neg = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_neg);
                        let eq_b_neg = lift_prf(&eq_b_ref.0, eq_b_ref.1, depth_neg);
                        let p_ab_inls = chain_eq(
                            &inl_x1_ll,
                            &a_ll,
                            eq_a_neg,
                            &inl_y1_ll,
                            chain_eq(
                                &a_ll,
                                &b_ll,
                                KProof::Hyp(0),
                                &inl_y1_ll,
                                KProof::EqSym(Box::new(eq_b_neg)),
                            ),
                        );
                        let proj_tmpl = KTm::Case(
                            Box::new(KTm::Var(0)),
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&ktm_shift(&x1_ll))),
                        );
                        let p_case_eq =
                            prove_cong(ctx_ll, &proj_tmpl, &inl_x1_ll, &inl_y1_ll, p_ab_inls)?;
                        let b_l_x1 = KProof::Ax(KAxiom::D3BetaL(
                            (**t2).clone(),
                            x1_ll.clone(),
                            KTm::Var(0),
                            ktm_shift(&x1_ll),
                        ));
                        let b_l_y1 = KProof::Ax(KAxiom::D3BetaL(
                            (**t2).clone(),
                            y1_ll.clone(),
                            KTm::Var(0),
                            ktm_shift(&x1_ll),
                        ));
                        let c_lhs = KTm::Case(
                            Box::new(inl_x1_ll),
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&x1_ll)),
                        );
                        let c_rhs = KTm::Case(
                            Box::new(inl_y1_ll),
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&x1_ll)),
                        );
                        let p_x_eq_y = chain_eq(
                            &x1_ll,
                            &c_lhs,
                            KProof::EqSym(Box::new(b_l_x1)),
                            &y1_ll,
                            chain_eq(&c_lhs, &c_rhs, p_case_eq, &y1_ll, b_l_y1),
                        );
                        let on_neg = KProof::OrI2(
                            eq_ab_ll.clone(),
                            Box::new(KProof::ImpI(
                                eq_ab_ll,
                                Box::new(KProof::ImpE(
                                    Box::new(KProof::Hyp(1)),
                                    Box::new(p_x_eq_y),
                                )),
                            )),
                        );
                        let _ = eq_a_ll;
                        Ok(KProof::OrE(
                            Box::new(dec_inner),
                            Box::new(on_pos),
                            Box::new(on_neg),
                        ))
                    },
                    |_ctx_lr, depth_lr| {
                        let x1_lr = KTm::Var(1);
                        let y2_lr = KTm::Var(0);
                        let inl_x1_lr =
                            KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(x1_lr.clone()));
                        let inr_y2_lr =
                            KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(y2_lr.clone()));
                        let a_lr = lift_tm(a, depth.vars, depth_lr.vars);
                        let b_lr = lift_tm(b, depth.vars, depth_lr.vars);
                        let eq_ab_lr = lift_fm(&eq_fm, depth.vars, depth_lr.vars);
                        let depth_neg = Depth {
                            vars: depth_lr.vars,
                            hyps: depth_lr.hyps + 1,
                        };
                        let eq_a_neg = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_neg);
                        let eq_b_neg = lift_prf(&KProof::Hyp(0), depth_lr, depth_neg);
                        let p_inls = chain_eq(
                            &inl_x1_lr,
                            &a_lr,
                            eq_a_neg,
                            &inr_y2_lr,
                            chain_eq(
                                &a_lr,
                                &b_lr,
                                KProof::Hyp(0),
                                &inr_y2_lr,
                                KProof::EqSym(Box::new(eq_b_neg)),
                            ),
                        );
                        let p_bot = KProof::ImpE(
                            Box::new(KProof::Ax(KAxiom::D3Disj(x1_lr, y2_lr))),
                            Box::new(p_inls),
                        );
                        Ok(KProof::OrI2(
                            eq_ab_lr.clone(),
                            Box::new(KProof::ImpI(eq_ab_lr, Box::new(p_bot))),
                        ))
                    },
                )
            },
            |ctx_r, depth_r| {
                let b_r = ktm_shift(b);
                let goal_r = kfm_shift(&goal);
                let a_r = ktm_shift(a);
                let x2 = KTm::Var(0);
                let eq_a_ref = (KProof::Hyp(0), depth_r);
                let p_x2_a = prove_inr_sub_sum(ctx_r, t1, t2, &x2, &KProof::Hyp(0))?;
                let a2_brefs = step_brefs(depth_r, a_brefs, &x2, &a_r, &p_x2_a);
                sum_cases_with_eq(
                    ctx_r,
                    t1,
                    t2,
                    &b_r,
                    &goal_r,
                    depth_r,
                    |_ctx_rl, depth_rl| {
                        let x2_rl = KTm::Var(1);
                        let y1_rl = KTm::Var(0);
                        let inr_x2_rl =
                            KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(x2_rl.clone()));
                        let inl_y1_rl =
                            KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(y1_rl.clone()));
                        let a_rl = lift_tm(a, depth.vars, depth_rl.vars);
                        let b_rl = lift_tm(b, depth.vars, depth_rl.vars);
                        let eq_ab_rl = lift_fm(&eq_fm, depth.vars, depth_rl.vars);
                        let depth_neg = Depth {
                            vars: depth_rl.vars,
                            hyps: depth_rl.hyps + 1,
                        };
                        let eq_a_neg = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_neg);
                        let eq_b_neg = lift_prf(&KProof::Hyp(0), depth_rl, depth_neg);
                        let p_ab = chain_eq(
                            &inr_x2_rl,
                            &a_rl,
                            eq_a_neg,
                            &inl_y1_rl,
                            chain_eq(
                                &a_rl,
                                &b_rl,
                                KProof::Hyp(0),
                                &inl_y1_rl,
                                KProof::EqSym(Box::new(eq_b_neg)),
                            ),
                        );
                        let p_inls = KProof::EqSym(Box::new(p_ab));
                        let p_bot = KProof::ImpE(
                            Box::new(KProof::Ax(KAxiom::D3Disj(y1_rl, x2_rl))),
                            Box::new(p_inls),
                        );
                        Ok(KProof::OrI2(
                            eq_ab_rl.clone(),
                            Box::new(KProof::ImpI(eq_ab_rl, Box::new(p_bot))),
                        ))
                    },
                    |ctx_rr, depth_rr| {
                        let x2_rr = KTm::Var(1);
                        let y2_rr = KTm::Var(0);
                        let eq_b_ref = (KProof::Hyp(0), depth_rr);
                        let eq_b_rr = KProof::Hyp(0);
                        let inr_x2_rr =
                            KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(x2_rr.clone()));
                        let inr_y2_rr =
                            KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(y2_rr.clone()));
                        let a_rr = lift_tm(a, depth.vars, depth_rr.vars);
                        let b_rr = lift_tm(b, depth.vars, depth_rr.vars);
                        let p_y2_b = prove_inr_sub_sum(ctx_rr, t1, t2, &y2_rr, &eq_b_rr)?;
                        let b2_brefs = step_brefs(depth_rr, b_brefs, &y2_rr, &b_rr, &p_y2_b);

                        let dec_inner = prove_eq_dec_rec(
                            ctx_rr,
                            t2,
                            &x2_rr,
                            &y2_rr,
                            depth_rr,
                            oracles,
                            &a2_brefs,
                            &b2_brefs,
                        )?;

                        let depth_pos = Depth {
                            vars: depth_rr.vars,
                            hyps: depth_rr.hyps + 1,
                        };
                        let eq_a_pos = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_pos);
                        let eq_b_pos = lift_prf(&eq_b_ref.0, eq_b_ref.1, depth_pos);
                        let p_inr_eq = prove_cong(
                            ctx_rr,
                            &KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(KTm::Var(0))),
                            &x2_rr,
                            &y2_rr,
                            KProof::Hyp(0),
                        )?;
                        let p_eq_ab = chain_eq(
                            &a_rr,
                            &inr_x2_rr,
                            KProof::EqSym(Box::new(eq_a_pos)),
                            &b_rr,
                            chain_eq(&inr_x2_rr, &inr_y2_rr, p_inr_eq, &b_rr, eq_b_pos),
                        );
                        let eq_ab_rr = lift_fm(&eq_fm, depth.vars, depth_rr.vars);
                        let on_pos = KProof::OrI1(Box::new(p_eq_ab), kfm_not(eq_ab_rr.clone()));

                        let depth_neg = Depth {
                            vars: depth_rr.vars,
                            hyps: depth_rr.hyps + 2,
                        };
                        let eq_a_neg = lift_prf(&eq_a_ref.0, eq_a_ref.1, depth_neg);
                        let eq_b_neg = lift_prf(&eq_b_ref.0, eq_b_ref.1, depth_neg);
                        let p_ab_inrs = chain_eq(
                            &inr_x2_rr,
                            &a_rr,
                            eq_a_neg,
                            &inr_y2_rr,
                            chain_eq(
                                &a_rr,
                                &b_rr,
                                KProof::Hyp(0),
                                &inr_y2_rr,
                                KProof::EqSym(Box::new(eq_b_neg)),
                            ),
                        );
                        let proj_tmpl = KTm::Case(
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&ktm_shift(&x2_rr))),
                            Box::new(KTm::Var(0)),
                        );
                        let p_case_eq =
                            prove_cong(ctx_rr, &proj_tmpl, &inr_x2_rr, &inr_y2_rr, p_ab_inrs)?;
                        let b_r_x2 = KProof::Ax(KAxiom::D3BetaR(
                            (**t1).clone(),
                            x2_rr.clone(),
                            ktm_shift(&x2_rr),
                            KTm::Var(0),
                        ));
                        let b_r_y2 = KProof::Ax(KAxiom::D3BetaR(
                            (**t1).clone(),
                            y2_rr.clone(),
                            ktm_shift(&x2_rr),
                            KTm::Var(0),
                        ));
                        let c_lhs = KTm::Case(
                            Box::new(inr_x2_rr),
                            Box::new(ktm_shift(&x2_rr)),
                            Box::new(KTm::Var(0)),
                        );
                        let c_rhs = KTm::Case(
                            Box::new(inr_y2_rr),
                            Box::new(ktm_shift(&x2_rr)),
                            Box::new(KTm::Var(0)),
                        );
                        let p_x_eq_y = chain_eq(
                            &x2_rr,
                            &c_lhs,
                            KProof::EqSym(Box::new(b_r_x2)),
                            &y2_rr,
                            chain_eq(&c_lhs, &c_rhs, p_case_eq, &y2_rr, b_r_y2),
                        );
                        let on_neg = KProof::OrI2(
                            eq_ab_rr.clone(),
                            Box::new(KProof::ImpI(
                                eq_ab_rr,
                                Box::new(KProof::ImpE(
                                    Box::new(KProof::Hyp(1)),
                                    Box::new(p_x_eq_y),
                                )),
                            )),
                        );
                        Ok(KProof::OrE(
                            Box::new(dec_inner),
                            Box::new(on_pos),
                            Box::new(on_neg),
                        ))
                    },
                )
            },
        ),
        Ty::Mu(f_body) => {
            let mu_ty = cur_ty.clone();
            let unf = unfold_mu(f_body);
            let b_x = ktm_shift(b);
            let eq_xy = KFm::Eq(mu_ty.clone(), KTm::Var(1), KTm::Var(0));
            let phi_x = kfm_bforall_sub(&mu_ty, &mu_ty, &b_x, lem_fm(&eq_xy));

            let depth_x = Depth {
                vars: depth.vars + 1,
                hyps: depth.hyps + 2,
            };
            let ih_ref = (KProof::Hyp(0), depth_x);
            let x_sub_a_ref = (KProof::Hyp(1), depth_x);

            let mut ctx_x = Vec::with_capacity(ctx.len() + 1);
            ctx_x.push(mu_ty.clone());
            ctx_x.extend_from_slice(ctx);

            let depth_y = Depth {
                vars: depth.vars + 2,
                hyps: depth.hyps + 3,
            };
            let mut ctx_y = Vec::with_capacity(ctx.len() + 2);
            ctx_y.push(mu_ty.clone());
            ctx_y.extend_from_slice(&ctx_x);

            let y_y = KTm::Var(0);
            let x_y = KTm::Var(1);
            let out_x = KTm::Out(Box::new(x_y.clone()));
            let out_y = KTm::Out(Box::new(y_y.clone()));
            let a_y = lift_tm(a, depth.vars, depth_y.vars);
            let b_y = lift_tm(b, depth.vars, depth_y.vars);

            let p_x_sub_a = lift_prf(&x_sub_a_ref.0, x_sub_a_ref.1, depth_y);
            let p_y_sub_b = KProof::Hyp(0);
            let p_out_x_x = prove_out_sub_self(&ctx_y, f_body, &x_y)?;
            let p_out_y_y = prove_out_sub_self(&ctx_y, f_body, &y_y)?;

            let out_x_sub_a = {
                let s5 = KProof::Ax(KAxiom::S5Trans(out_x.clone(), x_y.clone(), a_y.clone()));
                KProof::ImpE(
                    Box::new(s5),
                    Box::new(KProof::AndI(Box::new(p_out_x_x.clone()), Box::new(p_x_sub_a))),
                )
            };
            let out_y_sub_b = {
                let s5 = KProof::Ax(KAxiom::S5Trans(out_y.clone(), y_y.clone(), b_y.clone()));
                KProof::ImpE(
                    Box::new(s5),
                    Box::new(KProof::AndI(Box::new(p_out_y_y), Box::new(p_y_sub_b))),
                )
            };

            let mut next_a_brefs = step_brefs(depth_y, a_brefs, &out_x, &a_y, &out_x_sub_a);
            let mut next_b_brefs = step_brefs(depth_y, b_brefs, &out_y, &b_y, &out_y_sub_b);
            let p_refl_out_x = prove_sub_refl(&ctx_y, &out_x)?;
            next_a_brefs.push(BoundedRef {
                bound: out_x.clone(),
                bound_ty: unf.clone(),
                proof: p_refl_out_x,
                depth: depth_y,
            });
            next_b_brefs.push(BoundedRef {
                bound: b_y.clone(),
                bound_ty: mu_ty.clone(),
                proof: out_y_sub_b,
                depth: depth_y,
            });

            let mut next_oracles = oracles.to_vec();
            next_oracles.push(EqOracle {
                mu_ty: mu_ty.clone(),
                ih_prf: ih_ref.0,
                depth: ih_ref.1,
            });

            let dec_out = prove_eq_dec_rec(
                &ctx_y,
                &unf,
                &out_x,
                &out_y,
                depth_y,
                &next_oracles,
                &next_a_brefs,
                &next_b_brefs,
            )?;

            let eq_xy_y = KFm::Eq(mu_ty.clone(), x_y.clone(), y_y.clone());
            let fwd = prove_cong(
                &ctx_y,
                &KTm::Out(Box::new(KTm::Var(0))),
                &x_y,
                &y_y,
                KProof::Hyp(0),
            )?;
            let fwd_imp = KProof::ImpI(eq_xy_y.clone(), Box::new(fwd));

            let p_ins = prove_cong(
                &ctx_y,
                &KTm::In((**f_body).clone(), Box::new(KTm::Var(0))),
                &out_x,
                &out_y,
                KProof::Hyp(0),
            )?;
            let in_ox = KTm::In((**f_body).clone(), Box::new(out_x.clone()));
            let in_oy = KTm::In((**f_body).clone(), Box::new(out_y.clone()));
            let p_eq_xy = chain_eq(
                &x_y,
                &in_ox,
                KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(x_y.clone())))),
                &y_y,
                chain_eq(
                    &in_ox,
                    &in_oy,
                    p_ins,
                    &y_y,
                    KProof::Ax(KAxiom::D4Eta(y_y.clone())),
                ),
            );
            let eq_out = KFm::Eq(unf, out_x, out_y);
            let bwd_imp = KProof::ImpI(eq_out, Box::new(p_eq_xy));
            let p_iff = KProof::AndI(Box::new(fwd_imp), Box::new(bwd_imp));
            let body_y = lem_iff_transfer(&eq_xy_y, p_iff, dec_out);

            let bnd_y = KFm::Sub(mu_ty.clone(), mu_ty.clone(), KTm::Var(0), b_y);
            let step_x = KProof::ForallI(mu_ty.clone(), Box::new(KProof::ImpI(bnd_y, Box::new(body_y))));

            let ih_fm = ind_hyp_ante(Mode::Intuitionistic, &mu_ty, &phi_x);
            let bnd_x = KFm::Sub(mu_ty.clone(), mu_ty.clone(), KTm::Var(0), ktm_shift(a));
            let ind_step = KProof::ForallI(
                mu_ty.clone(),
                Box::new(KProof::ImpI(
                    bnd_x,
                    Box::new(KProof::ImpI(ih_fm, Box::new(step_x))),
                )),
            );
            let ax = KAxiom::SubInd(Mode::Intuitionistic, mu_ty, a.clone(), phi_x);
            let all_a = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(ind_step));
            let p_refl_a = prove_sub_refl(ctx, a)?;
            let p_phi_a = KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(all_a), a.clone())),
                Box::new(p_refl_a),
            );
            let p_refl_b = prove_sub_refl(ctx, b)?;
            Ok(KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(p_phi_a), b.clone())),
                Box::new(p_refl_b),
            ))
        }
    }
}

fn prove_eq_dec(ctx: &[Ty], sig: &Ty, a: &KTm, b: &KTm) -> Result<KProof, String> {
    if matches!(a, KTm::Var(_)) && matches!(b, KTm::Var(_)) {
        return prove_eq_dec_rec(
            ctx,
            sig,
            a,
            b,
            Depth { vars: 0, hyps: 0 },
            &[],
            &[],
            &[],
        );
    }
    let mut gen_ctx = Vec::with_capacity(ctx.len() + 2);
    gen_ctx.push(sig.clone());
    gen_ctx.push(sig.clone());
    gen_ctx.extend_from_slice(ctx);
    let p_gen = prove_eq_dec_rec(
        &gen_ctx,
        sig,
        &KTm::Var(1),
        &KTm::Var(0),
        Depth { vars: 0, hyps: 0 },
        &[],
        &[],
        &[],
    )?;
    let p_all = KProof::ForallI(
        sig.clone(),
        Box::new(KProof::ForallI(sig.clone(), Box::new(p_gen))),
    );
    Ok(KProof::ForallE(
        Box::new(KProof::ForallE(Box::new(p_all), a.clone())),
        b.clone(),
    ))
}

fn decide_guard_eq(
    ctx: &[Ty],
    sig: &Ty,
    tau: &Ty,
    s: &KTm,
    t: &KTm,
) -> Result<KProof, String> {
    if sig == tau {
        prove_eq_dec(ctx, sig, s, t)
    } else {
        Ok(lem_bot())
    }
}

// =========================================================================
// 2. Constructive substructure decidability (`s <=_{sig,tau} t \/ ~(s <= t)`)
// =========================================================================

#[derive(Clone)]
struct SubOracle {
    mu_ty: Ty,
    ih_prf: KProof,
    depth: Depth,
}

fn prove_sub_dec_rec(
    ctx: &[Ty],
    sig: &Ty,
    tau_cur: &Ty,
    s: &KTm,
    t_cur: &KTm,
    depth: Depth,
    oracles: &[SubOracle],
    t_brefs: &[BoundedRef],
) -> Result<KProof, String> {
    let sub_fm = KFm::Sub(sig.clone(), tau_cur.clone(), s.clone(), t_cur.clone());
    let goal = lem_fm(&sub_fm);

    if let Some((idx, o)) = oracles
        .iter()
        .enumerate()
        .rev()
        .find(|(_, o)| o.mu_ty == *tau_cur)
    {
        let ih_cur = lift_prf(&o.ih_prf, o.depth, depth);
        let p_t = lift_prf(&t_brefs[idx].proof, t_brefs[idx].depth, depth);
        return Ok(KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(ih_cur), t_cur.clone())),
            Box::new(p_t),
        ));
    }

    match tau_cur {
        Ty::Zero => Ok(KProof::BotE(
            goal,
            Box::new(KProof::Ax(KAxiom::D1Zero(t_cur.clone()))),
        )),
        Ty::One => {
            let sub_unit = KFm::Sub(sig.clone(), Ty::One, s.clone(), KTm::Unit);
            let p_d1 = KProof::Ax(KAxiom::D1One(t_cur.clone()));
            let fwd1 = KProof::ImpI(
                sub_fm.clone(),
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), Ty::One, ktm_shift(s), KTm::Var(0)),
                    Box::new(p_d1.clone()),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let bwd1 = KProof::ImpI(
                sub_unit,
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), Ty::One, ktm_shift(s), KTm::Var(0)),
                    Box::new(KProof::EqSym(Box::new(p_d1))),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let iff_u = KProof::AndI(Box::new(fwd1), Box::new(bwd1));
            let s1_iff = KProof::Ax(KAxiom::S1(s.clone()));
            let dec_eq = decide_guard_eq(ctx, sig, &Ty::One, s, &KTm::Unit)?;
            let dec_u = lem_iff_transfer(&KFm::Sub(sig.clone(), Ty::One, s.clone(), KTm::Unit), s1_iff, dec_eq);
            Ok(lem_iff_transfer(&sub_fm, iff_u, dec_u))
        }
        Ty::Var(_) => Err(format!(
            "prove_sub_dec: unexpected non-closed type variable `{}`",
            tau_cur
        )),
        Ty::Prod(t1, t2) => {
            let u1 = KTm::Fst(Box::new(t_cur.clone()));
            let u2 = KTm::Snd(Box::new(t_cur.clone()));
            let p_u1_t = prove_fst_sub_pair(ctx, t1, t2, t_cur)?;
            let p_u2_t = prove_snd_sub_pair(ctx, t1, t2, t_cur)?;
            let u1_brefs = step_brefs(depth, t_brefs, &u1, t_cur, &p_u1_t);
            let u2_brefs = step_brefs(depth, t_brefs, &u2, t_cur, &p_u2_t);

            let dec1 = prove_sub_dec_rec(ctx, sig, t1, s, &u1, depth, oracles, &u1_brefs)?;
            let dec2 = prove_sub_dec_rec(ctx, sig, t2, s, &u2, depth, oracles, &u2_brefs)?;

            let pair_u = KTm::Pair(Box::new(u1.clone()), Box::new(u2.clone()));
            let sub_pair_fm = KFm::Sub(sig.clone(), tau_cur.clone(), s.clone(), pair_u.clone());
            let d2_eta = KProof::Ax(KAxiom::D2Eta(t_cur.clone()));
            let fwd_eta = KProof::ImpI(
                sub_fm.clone(),
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(s), KTm::Var(0)),
                    Box::new(d2_eta.clone()),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let bwd_eta = KProof::ImpI(
                sub_pair_fm.clone(),
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(s), KTm::Var(0)),
                    Box::new(KProof::EqSym(Box::new(d2_eta))),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let iff_eta = KProof::AndI(Box::new(fwd_eta), Box::new(bwd_eta));

            let s2_ax = KProof::Ax(KAxiom::S2(s.clone(), u1.clone(), u2.clone()));
            let eq_g_fm = kfm_guard_eq(sig, tau_cur, KFm::Eq(sig.clone(), s.clone(), pair_u));
            let dec_eq_g = if sig == tau_cur {
                let d_pair = decide_guard_eq(ctx, sig, tau_cur, s, t_cur)?;
                let p_eq_eta = KProof::EqE(
                    KFm::Eq(sig.clone(), ktm_shift(s), KTm::Var(0)),
                    Box::new(KProof::Ax(KAxiom::D2Eta(t_cur.clone()))),
                    Box::new(KProof::Hyp(0)),
                );
                let p_eq_sym_eta = KProof::EqE(
                    KFm::Eq(sig.clone(), ktm_shift(s), KTm::Var(0)),
                    Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(t_cur.clone()))))),
                    Box::new(KProof::Hyp(0)),
                );
                let iff_g = KProof::AndI(
                    Box::new(KProof::ImpI(eq_g_fm.clone(), Box::new(p_eq_sym_eta))),
                    Box::new(KProof::ImpI(
                        KFm::Eq(sig.clone(), s.clone(), t_cur.clone()),
                        Box::new(p_eq_eta),
                    )),
                );
                lem_iff_transfer(&eq_g_fm, iff_g, d_pair)
            } else {
                lem_bot()
            };

            let sub1_fm = KFm::Sub(sig.clone(), (**t1).clone(), s.clone(), u1);
            let sub2_fm = KFm::Sub(sig.clone(), (**t2).clone(), s.clone(), u2);
            let eq_or_sub1 = KFm::Or(Box::new(eq_g_fm.clone()), Box::new(sub1_fm.clone()));
            let dec_left = lem_or(&eq_g_fm, &sub1_fm, dec_eq_g, dec1);
            let dec_all = lem_or(&eq_or_sub1, &sub2_fm, dec_left, dec2);
            let dec_pair = lem_iff_transfer(&sub_pair_fm, s2_ax, dec_all);
            Ok(lem_iff_transfer(&sub_fm, iff_eta, dec_pair))
        }
        Ty::Sum(t1, t2) => sum_cases_with_eq(
            ctx,
            t1,
            t2,
            t_cur,
            &goal,
            depth,
            |ctx_l, depth_l| {
                let s_l = ktm_shift(s);
                let t_l = ktm_shift(t_cur);
                let y1 = KTm::Var(0);
                let inl_y1 = KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(y1.clone()));
                let p_y1_t = prove_inl_sub_sum(ctx_l, t1, t2, &y1, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_l, t_brefs, &y1, &t_l, &p_y1_t);
                let dec1 = prove_sub_dec_rec(ctx_l, sig, t1, &s_l, &y1, depth_l, oracles, &next_brefs)?;
                let dec_eq = decide_guard_eq(ctx_l, sig, tau_cur, &s_l, &inl_y1)?;

                let sub_inl_fm = KFm::Sub(sig.clone(), tau_cur.clone(), s_l.clone(), inl_y1.clone());
                let eq_g_fm = kfm_guard_eq(sig, tau_cur, KFm::Eq(sig.clone(), s_l.clone(), inl_y1.clone()));
                let sub1_fm = KFm::Sub(sig.clone(), (**t1).clone(), s_l.clone(), y1.clone());
                let dec_or = lem_or(&eq_g_fm, &sub1_fm, dec_eq, dec1);
                let s3l = KProof::Ax(KAxiom::S3L((**t2).clone(), s_l.clone(), y1));
                let dec_inl = lem_iff_transfer(&sub_inl_fm, s3l, dec_or);

                let sub_l = lift_fm(&sub_fm, depth.vars, depth_l.vars);
                let fwd = KProof::ImpI(
                    sub_l.clone(),
                    Box::new(KProof::EqE(
                        KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(&s_l), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd = KProof::ImpI(
                    sub_inl_fm,
                    Box::new(KProof::EqE(
                        KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(&s_l), KTm::Var(0)),
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let iff_rw = KProof::AndI(Box::new(fwd), Box::new(bwd));
                Ok(lem_iff_transfer(&sub_l, iff_rw, dec_inl))
            },
            |ctx_r, depth_r| {
                let s_r = ktm_shift(s);
                let t_r = ktm_shift(t_cur);
                let y2 = KTm::Var(0);
                let inr_y2 = KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(y2.clone()));
                let p_y2_t = prove_inr_sub_sum(ctx_r, t1, t2, &y2, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_r, t_brefs, &y2, &t_r, &p_y2_t);
                let dec2 = prove_sub_dec_rec(ctx_r, sig, t2, &s_r, &y2, depth_r, oracles, &next_brefs)?;
                let dec_eq = decide_guard_eq(ctx_r, sig, tau_cur, &s_r, &inr_y2)?;

                let sub_inr_fm = KFm::Sub(sig.clone(), tau_cur.clone(), s_r.clone(), inr_y2.clone());
                let eq_g_fm = kfm_guard_eq(sig, tau_cur, KFm::Eq(sig.clone(), s_r.clone(), inr_y2.clone()));
                let sub2_fm = KFm::Sub(sig.clone(), (**t2).clone(), s_r.clone(), y2.clone());
                let dec_or = lem_or(&eq_g_fm, &sub2_fm, dec_eq, dec2);
                let s3r = KProof::Ax(KAxiom::S3R((**t1).clone(), s_r.clone(), y2));
                let dec_inr = lem_iff_transfer(&sub_inr_fm, s3r, dec_or);

                let sub_r = lift_fm(&sub_fm, depth.vars, depth_r.vars);
                let fwd = KProof::ImpI(
                    sub_r.clone(),
                    Box::new(KProof::EqE(
                        KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(&s_r), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd = KProof::ImpI(
                    sub_inr_fm,
                    Box::new(KProof::EqE(
                        KFm::Sub(sig.clone(), tau_cur.clone(), ktm_shift(&s_r), KTm::Var(0)),
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let iff_rw = KProof::AndI(Box::new(fwd), Box::new(bwd));
                Ok(lem_iff_transfer(&sub_r, iff_rw, dec_inr))
            },
        ),
        Ty::Mu(f_body) => {
            let mu_ty = tau_cur.clone();
            let unf = unfold_mu(f_body);
            let s_w = ktm_shift(s);
            let w_sub_fm = KFm::Sub(sig.clone(), mu_ty.clone(), s_w.clone(), KTm::Var(0));
            let phi_w = lem_fm(&w_sub_fm);

            let depth_w = Depth {
                vars: depth.vars + 1,
                hyps: depth.hyps + 2,
            };
            let mut ctx_w = Vec::with_capacity(ctx.len() + 1);
            ctx_w.push(mu_ty.clone());
            ctx_w.extend_from_slice(ctx);

            let w = KTm::Var(0);
            let out_w = KTm::Out(Box::new(w.clone()));
            let t_w = ktm_shift(t_cur);
            let p_out_w_self = prove_out_sub_self(&ctx_w, f_body, &w)?;
            let out_w_sub_t = {
                let s5 = KProof::Ax(KAxiom::S5Trans(out_w.clone(), w.clone(), t_w.clone()));
                KProof::ImpE(
                    Box::new(s5),
                    Box::new(KProof::AndI(Box::new(p_out_w_self), Box::new(KProof::Hyp(1)))),
                )
            };
            let mut next_brefs = step_brefs(depth_w, t_brefs, &out_w, &t_w, &out_w_sub_t);
            let p_refl_out_w = prove_sub_refl(&ctx_w, &out_w)?;
            next_brefs.push(BoundedRef {
                bound: out_w.clone(),
                bound_ty: unf.clone(),
                proof: p_refl_out_w,
                depth: depth_w,
            });
            let mut next_oracles = oracles.to_vec();
            next_oracles.push(SubOracle {
                mu_ty: mu_ty.clone(),
                ih_prf: KProof::Hyp(0),
                depth: depth_w,
            });

            let dec_out = prove_sub_dec_rec(
                &ctx_w,
                sig,
                &unf,
                &s_w,
                &out_w,
                depth_w,
                &next_oracles,
                &next_brefs,
            )?;

            let in_out_w = KTm::In((**f_body).clone(), Box::new(out_w.clone()));
            let eq_g_fm = kfm_guard_eq(sig, &mu_ty, KFm::Eq(sig.clone(), s_w.clone(), in_out_w.clone()));
            let dec_eq = if sig == &mu_ty {
                let d_w = decide_guard_eq(&ctx_w, sig, &mu_ty, &s_w, &w)?;
                let d4 = KProof::Ax(KAxiom::D4Eta(w.clone()));
                let fwd_eq = KProof::ImpI(
                    eq_g_fm.clone(),
                    Box::new(KProof::EqE(
                        KFm::Eq(sig.clone(), ktm_shift(&s_w), KTm::Var(0)),
                        Box::new(d4.clone()),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd_eq = KProof::ImpI(
                    KFm::Eq(sig.clone(), s_w.clone(), w.clone()),
                    Box::new(KProof::EqE(
                        KFm::Eq(sig.clone(), ktm_shift(&s_w), KTm::Var(0)),
                        Box::new(KProof::EqSym(Box::new(d4))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                lem_iff_transfer(&eq_g_fm, KProof::AndI(Box::new(fwd_eq), Box::new(bwd_eq)), d_w)
            } else {
                lem_bot()
            };

            let sub_out_fm = KFm::Sub(sig.clone(), unf, s_w.clone(), out_w.clone());
            let dec_or = lem_or(&eq_g_fm, &sub_out_fm, dec_eq, dec_out);
            let s4 = KProof::Ax(KAxiom::S4((**f_body).clone(), s_w.clone(), out_w));
            let dec_in = lem_iff_transfer(
                &KFm::Sub(sig.clone(), mu_ty.clone(), s_w.clone(), in_out_w),
                s4,
                dec_or,
            );
            let d4 = KProof::Ax(KAxiom::D4Eta(w));
            let fwd_eta = KProof::ImpI(
                w_sub_fm.clone(),
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), mu_ty.clone(), ktm_shift(&s_w), KTm::Var(0)),
                    Box::new(KProof::EqSym(Box::new(d4.clone()))),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let bwd_eta = KProof::ImpI(
                KFm::Sub(
                    sig.clone(),
                    mu_ty.clone(),
                    s_w.clone(),
                    KTm::In((**f_body).clone(), Box::new(KTm::Out(Box::new(KTm::Var(0))))),
                ),
                Box::new(KProof::EqE(
                    KFm::Sub(sig.clone(), mu_ty.clone(), ktm_shift(&s_w), KTm::Var(0)),
                    Box::new(d4),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let step_body = lem_iff_transfer(&w_sub_fm, KProof::AndI(Box::new(fwd_eta), Box::new(bwd_eta)), dec_in);

            let ih_fm = ind_hyp_ante(Mode::Intuitionistic, &mu_ty, &phi_w);
            let bnd_fm = KFm::Sub(mu_ty.clone(), mu_ty.clone(), KTm::Var(0), t_w);
            let ind_step = KProof::ForallI(
                mu_ty.clone(),
                Box::new(KProof::ImpI(
                    bnd_fm,
                    Box::new(KProof::ImpI(ih_fm, Box::new(step_body))),
                )),
            );
            let ax = KAxiom::SubInd(Mode::Intuitionistic, mu_ty, t_cur.clone(), phi_w);
            let all_t = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(ind_step));
            let p_refl_t = prove_sub_refl(ctx, t_cur)?;
            Ok(KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(all_t), t_cur.clone())),
                Box::new(p_refl_t),
            ))
        }
    }
}

fn prove_sub_dec(ctx: &[Ty], sig: &Ty, tau: &Ty, s: &KTm, t: &KTm) -> Result<KProof, String> {
    if matches!(s, KTm::Var(_)) && matches!(t, KTm::Var(_)) {
        return prove_sub_dec_rec(ctx, sig, tau, s, t, Depth { vars: 0, hyps: 0 }, &[], &[]);
    }
    let mut gen_ctx = Vec::with_capacity(ctx.len() + 2);
    gen_ctx.push(tau.clone());
    gen_ctx.push(sig.clone());
    gen_ctx.extend_from_slice(ctx);
    let p_gen = prove_sub_dec_rec(
        &gen_ctx,
        sig,
        tau,
        &KTm::Var(1),
        &KTm::Var(0),
        Depth { vars: 0, hyps: 0 },
        &[],
        &[],
    )?;
    let p_all = KProof::ForallI(
        sig.clone(),
        Box::new(KProof::ForallI(tau.clone(), Box::new(p_gen))),
    );
    Ok(KProof::ForallE(
        Box::new(KProof::ForallE(Box::new(p_all), s.clone())),
        t.clone(),
    ))
}

// =========================================================================
// 3. Constructive bounded quantifier decidability (`Delta^sub_0` Forall / Exists)
// =========================================================================

#[derive(Clone)]
struct QuantOracle {
    mu_ty: Ty,
    ih_prf: KProof,
    depth: Depth,
}

fn inst_theta_dec(
    sig: &Ty,
    p_theta_lem: &KProof,
    cur_depth: Depth,
    u_inst: &KTm,
) -> KProof {
    let p_lifted = lift_quant_body_prf(p_theta_lem, cur_depth.vars);
    KProof::ForallE(
        Box::new(KProof::ForallI(sig.clone(), Box::new(p_lifted))),
        u_inst.clone(),
    )
}

#[allow(clippy::too_many_arguments)]
fn prove_bforall_sub_dec_rec(
    ctx: &[Ty],
    sig: &Ty,
    rho_cur: &Ty,
    u_cur: &KTm,
    theta_orig: &KFm,
    p_theta_lem: &KProof,
    depth: Depth,
    oracles: &[QuantOracle],
    u_brefs: &[BoundedRef],
) -> Result<KProof, String> {
    let theta_cur = lift_quant_body_fm(theta_orig, depth.vars);
    let bf_fm = kfm_bforall_sub(sig, rho_cur, u_cur, theta_cur.clone());
    let goal = lem_fm(&bf_fm);

    if let Some((idx, o)) = oracles
        .iter()
        .enumerate()
        .rev()
        .find(|(_, o)| o.mu_ty == *rho_cur)
    {
        let ih_cur = lift_prf(&o.ih_prf, o.depth, depth);
        let p_u = lift_prf(&u_brefs[idx].proof, u_brefs[idx].depth, depth);
        return Ok(KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(ih_cur), u_cur.clone())),
            Box::new(p_u),
        ));
    }

    match rho_cur {
        Ty::Zero => {
            let sub_x = KFm::Sub(sig.clone(), Ty::Zero, KTm::Var(0), ktm_shift(u_cur));
            let vac = KProof::ForallI(
                sig.clone(),
                Box::new(KProof::ImpI(
                    sub_x,
                    Box::new(KProof::BotE(
                        theta_cur,
                        Box::new(KProof::Ax(KAxiom::D1Zero(ktm_shift(u_cur)))),
                    )),
                )),
            );
            Ok(KProof::OrI1(Box::new(vac), kfm_not(bf_fm)))
        }
        Ty::One => {
            let sub_x_u = KFm::Sub(sig.clone(), Ty::One, KTm::Var(0), ktm_shift(u_cur));
            if sig == &Ty::One {
                let d_unit = inst_theta_dec(sig, p_theta_lem, depth, &KTm::Unit);
                // On theta[Unit]: prove forall x <= u_cur, theta(x)
                let theta_var0 = kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 });
                let on_pos = KProof::OrI1(
                    Box::new(KProof::ForallI(
                        sig.clone(),
                        Box::new(KProof::ImpI(
                            sub_x_u,
                            Box::new(KProof::EqE(
                                theta_var0,
                                Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D1One(
                                    KTm::Var(0),
                                ))))),
                                Box::new(KProof::Hyp(1)),
                            )),
                        )),
                    )),
                    kfm_not(bf_fm.clone()),
                );
                // On ~theta[Unit]: prove ~bf_fm
                let p_refl_u = prove_sub_refl(ctx, u_cur)?;
                let p_theta_u = KProof::ImpE(
                    Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), u_cur.clone())),
                    Box::new(shift_hyps(1, &p_refl_u)),
                );
                let p_theta_unit = KProof::EqE(
                    theta_cur,
                    Box::new(KProof::Ax(KAxiom::D1One(u_cur.clone()))),
                    Box::new(p_theta_u),
                );
                let on_neg = KProof::OrI2(
                    bf_fm.clone(),
                    Box::new(KProof::ImpI(
                        bf_fm,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::Hyp(1)),
                            Box::new(p_theta_unit),
                        )),
                    )),
                );
                Ok(KProof::OrE(Box::new(d_unit), Box::new(on_pos), Box::new(on_neg)))
            } else {
                let d1_u_sh = KProof::Ax(KAxiom::D1One(ktm_shift(u_cur)));
                let p_sub_unit = KProof::EqE(
                    KFm::Sub(sig.clone(), Ty::One, KTm::Var(1), KTm::Var(0)),
                    Box::new(d1_u_sh),
                    Box::new(KProof::Hyp(0)),
                );
                let s1 = KProof::Ax(KAxiom::S1(KTm::Var(0)));
                let p_bot = KProof::ImpE(Box::new(KProof::AndE1(Box::new(s1))), Box::new(p_sub_unit));
                let vac = KProof::ForallI(
                    sig.clone(),
                    Box::new(KProof::ImpI(
                        sub_x_u,
                        Box::new(KProof::BotE(theta_cur, Box::new(p_bot))),
                    )),
                );
                Ok(KProof::OrI1(Box::new(vac), kfm_not(bf_fm)))
            }
        }
        Ty::Var(_) => Err(format!(
            "prove_bforall_sub_dec: unexpected non-closed type `{}`",
            rho_cur
        )),
        Ty::Prod(t1, t2) => {
            let u1 = KTm::Fst(Box::new(u_cur.clone()));
            let u2 = KTm::Snd(Box::new(u_cur.clone()));
            let p_u1_u = prove_fst_sub_pair(ctx, t1, t2, u_cur)?;
            let p_u2_u = prove_snd_sub_pair(ctx, t1, t2, u_cur)?;
            let u1_brefs = step_brefs(depth, u_brefs, &u1, u_cur, &p_u1_u);
            let u2_brefs = step_brefs(depth, u_brefs, &u2, u_cur, &p_u2_u);

            let dec1 = prove_bforall_sub_dec_rec(
                ctx,
                sig,
                t1,
                &u1,
                theta_orig,
                p_theta_lem,
                depth,
                oracles,
                &u1_brefs,
            )?;
            let dec2 = prove_bforall_sub_dec_rec(
                ctx,
                sig,
                t2,
                &u2,
                theta_orig,
                p_theta_lem,
                depth,
                oracles,
                &u2_brefs,
            )?;
            let (d_eq_fm, dec_eq) = if sig == rho_cur {
                (
                    kfm_subst0(u_cur, &theta_cur),
                    inst_theta_dec(sig, p_theta_lem, depth, u_cur),
                )
            } else {
                (KFm::Top, lem_top())
            };

            let bf1 = kfm_bforall_sub(sig, t1, &u1, theta_cur.clone());
            let bf2 = kfm_bforall_sub(sig, t2, &u2, theta_cur.clone());
            let rhs_and = KFm::And(Box::new(bf1.clone()), Box::new(bf2.clone()));
            let comb_fm = KFm::And(Box::new(d_eq_fm.clone()), Box::new(rhs_and.clone()));

            let sub_x_u1 = KFm::Sub(sig.clone(), (**t1).clone(), KTm::Var(0), ktm_shift(&u1));
            let sub_x_u2 = KFm::Sub(sig.clone(), (**t2).clone(), KTm::Var(0), ktm_shift(&u2));
            let d2_sh = KProof::Ax(KAxiom::D2Eta(ktm_shift(u_cur)));

            let mk_proj_branch = |sub_guard_fm: KFm, p_sub_pair_sh: KProof| -> KProof {
                let p_sub_u_sh = KProof::EqE(
                    KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(1), KTm::Var(0)),
                    Box::new(KProof::EqSym(Box::new(d2_sh.clone()))),
                    Box::new(p_sub_pair_sh),
                );
                KProof::ForallI(
                    sig.clone(),
                    Box::new(KProof::ImpI(
                        sub_guard_fm,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), KTm::Var(0))),
                            Box::new(p_sub_u_sh),
                        )),
                    )),
                )
            };
            let s2_sh = KProof::Ax(KAxiom::S2(KTm::Var(0), ktm_shift(&u1), ktm_shift(&u2)));
            let p_sub1_pair = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s2_sh.clone()))),
                Box::new(KProof::OrI1(
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(
                                sig.clone(),
                                KTm::Var(0),
                                KTm::Pair(Box::new(ktm_shift(&u1)), Box::new(ktm_shift(&u2))),
                            ),
                        ),
                        Box::new(KProof::Hyp(0)),
                    )),
                    KFm::Sub(sig.clone(), (**t2).clone(), KTm::Var(0), ktm_shift(&u2)),
                )),
            );
            let p_sub2_pair = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s2_sh))),
                Box::new(KProof::OrI2(
                    KFm::Or(
                        Box::new(kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(
                                sig.clone(),
                                KTm::Var(0),
                                KTm::Pair(Box::new(ktm_shift(&u1)), Box::new(ktm_shift(&u2))),
                            ),
                        )),
                        Box::new(KFm::Sub(
                            sig.clone(),
                            (**t1).clone(),
                            KTm::Var(0),
                            ktm_shift(&u1),
                        )),
                    ),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let p_bf1_from_bf = mk_proj_branch(sub_x_u1, p_sub1_pair);
            let p_bf2_from_bf = mk_proj_branch(sub_x_u2, p_sub2_pair);
            let p_deq_from_bf = if sig == rho_cur {
                let p_refl_u = prove_sub_refl(ctx, u_cur)?;
                KProof::ImpE(
                    Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), u_cur.clone())),
                    Box::new(shift_hyps(1, &p_refl_u)),
                )
            } else {
                KProof::TopI
            };
            let fwd = KProof::ImpI(
                bf_fm.clone(),
                Box::new(KProof::AndI(
                    Box::new(p_deq_from_bf),
                    Box::new(KProof::AndI(Box::new(p_bf1_from_bf), Box::new(p_bf2_from_bf))),
                )),
            );

            // Backward: comb_fm -> bf_fm
            let sub_x_u = KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(0), ktm_shift(u_cur));
            let p_sub_pair = KProof::EqE(
                KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(u_cur)))),
                Box::new(KProof::Hyp(0)),
            );
            let s2_dir = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S2(
                    KTm::Var(0),
                    ktm_shift(&u1),
                    ktm_shift(&u2),
                ))))),
                Box::new(p_sub_pair),
            );
            let on_eq_pair = if sig == rho_cur {
                let p_x_eq_u = KProof::EqTrans(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(
                        u_cur,
                    )))))),
                );
                let theta_v0 = kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 });
                KProof::EqE(
                    theta_v0,
                    Box::new(KProof::EqSym(Box::new(p_x_eq_u))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(3)))),
                )
            } else {
                KProof::BotE(theta_cur.clone(), Box::new(KProof::Hyp(0)))
            };
            let on_sub1 = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::AndE1(Box::new(KProof::AndE2(Box::new(KProof::Hyp(
                        3,
                    )))))),
                    KTm::Var(0),
                )),
                Box::new(KProof::Hyp(0)),
            );
            let on_left = KProof::OrE(
                Box::new(KProof::Hyp(0)),
                Box::new(on_eq_pair),
                Box::new(on_sub1),
            );
            let on_sub2 = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::AndE2(Box::new(KProof::AndE2(Box::new(KProof::Hyp(
                        2,
                    )))))),
                    KTm::Var(0),
                )),
                Box::new(KProof::Hyp(0)),
            );
            let step_bwd = KProof::ForallI(
                sig.clone(),
                Box::new(KProof::ImpI(
                    sub_x_u,
                    Box::new(KProof::OrE(
                        Box::new(s2_dir),
                        Box::new(on_left),
                        Box::new(on_sub2),
                    )),
                )),
            );
            let bwd = KProof::ImpI(comb_fm.clone(), Box::new(step_bwd));

            let dec_rhs = lem_and(&bf1, &bf2, dec1, dec2);
            let dec_comb = lem_and(&d_eq_fm, &rhs_and, dec_eq, dec_rhs);
            Ok(lem_iff_transfer(
                &bf_fm,
                KProof::AndI(Box::new(fwd), Box::new(bwd)),
                dec_comb,
            ))
        }
        Ty::Sum(t1, t2) => sum_cases_with_eq(
            ctx,
            t1,
            t2,
            u_cur,
            &goal,
            depth,
            |ctx_l, depth_l| {
                let u_l = ktm_shift(u_cur);
                let y1 = KTm::Var(0);
                let inl_y1 = KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(y1.clone()));
                let p_y1_u = prove_inl_sub_sum(ctx_l, t1, t2, &y1, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_l, u_brefs, &y1, &u_l, &p_y1_u);
                let dec1 = prove_bforall_sub_dec_rec(
                    ctx_l,
                    sig,
                    t1,
                    &y1,
                    theta_orig,
                    p_theta_lem,
                    depth_l,
                    oracles,
                    &next_brefs,
                )?;

                let theta_l = lift_quant_body_fm(theta_orig, depth_l.vars);
                let (d_eq_fm, dec_eq) = if sig == rho_cur {
                    (
                        kfm_subst0(&inl_y1, &theta_l),
                        inst_theta_dec(sig, p_theta_lem, depth_l, &inl_y1),
                    )
                } else {
                    (KFm::Top, lem_top())
                };
                let bf1 = kfm_bforall_sub(sig, t1, &y1, theta_l.clone());
                let comb_fm = KFm::And(Box::new(d_eq_fm.clone()), Box::new(bf1.clone()));
                let bf_inl = kfm_bforall_sub(sig, rho_cur, &inl_y1, theta_l.clone());

                // bf_inl <-> (d_eq /\ bf1)
                let sub_x_y1 = KFm::Sub(sig.clone(), (**t1).clone(), KTm::Var(0), ktm_shift(&y1));
                let s3l_sh = KProof::Ax(KAxiom::S3L(
                    (**t2).clone(),
                    KTm::Var(0),
                    ktm_shift(&y1),
                ));
                let p_sub_inl = KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s3l_sh.clone()))),
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(sig.clone(), KTm::Var(0), ktm_shift(&inl_y1)),
                        ),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let p_bf1_from_inl = KProof::ForallI(
                    sig.clone(),
                    Box::new(KProof::ImpI(
                        sub_x_y1,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), KTm::Var(0))),
                            Box::new(p_sub_inl),
                        )),
                    )),
                );
                let p_deq_from_inl = if sig == rho_cur {
                    let p_refl_inl = prove_sub_refl(ctx_l, &inl_y1)?;
                    KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), inl_y1.clone())),
                        Box::new(shift_hyps(1, &p_refl_inl)),
                    )
                } else {
                    KProof::TopI
                };
                let fwd1 = KProof::ImpI(
                    bf_inl.clone(),
                    Box::new(KProof::AndI(Box::new(p_deq_from_inl), Box::new(p_bf1_from_inl))),
                );

                let sub_x_inl =
                    KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(0), ktm_shift(&inl_y1));
                let s3l_dir = KProof::ImpE(Box::new(KProof::AndE1(Box::new(s3l_sh))), Box::new(KProof::Hyp(0)));
                let on_eq_inl = if sig == rho_cur {
                    let theta_v0 = kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 });
                    KProof::EqE(
                        theta_v0,
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(2)))),
                    )
                } else {
                    KProof::BotE(theta_l.clone(), Box::new(KProof::Hyp(0)))
                };
                let on_sub_y1 = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(2)))),
                        KTm::Var(0),
                    )),
                    Box::new(KProof::Hyp(0)),
                );
                let bwd1 = KProof::ImpI(
                    comb_fm.clone(),
                    Box::new(KProof::ForallI(
                        sig.clone(),
                        Box::new(KProof::ImpI(
                            sub_x_inl,
                            Box::new(KProof::OrE(
                                Box::new(s3l_dir),
                                Box::new(on_eq_inl),
                                Box::new(on_sub_y1),
                            )),
                        )),
                    )),
                );

                let dec_comb = lem_and(&d_eq_fm, &bf1, dec_eq, dec1);
                let dec_inl = lem_iff_transfer(
                    &bf_inl,
                    KProof::AndI(Box::new(fwd1), Box::new(bwd1)),
                    dec_comb,
                );

                // Transfer bf_inl <-> bf_u along Hyp(0) : inl(y1) = u_l
                let bf_u_l = lift_fm(&bf_fm, depth.vars, depth_l.vars);
                let motive_rw = KFm::Forall(
                    sig.clone(),
                    Box::new(KFm::Imp(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            rho_cur.clone(),
                            KTm::Var(0),
                            KTm::Var(1),
                        )),
                        Box::new(kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 })),
                    )),
                );
                let fwd_rw = KProof::ImpI(
                    bf_u_l.clone(),
                    Box::new(KProof::EqE(
                        motive_rw.clone(),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd_rw = KProof::ImpI(
                    bf_inl,
                    Box::new(KProof::EqE(
                        motive_rw,
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                Ok(lem_iff_transfer(
                    &bf_u_l,
                    KProof::AndI(Box::new(fwd_rw), Box::new(bwd_rw)),
                    dec_inl,
                ))
            },
            |ctx_r, depth_r| {
                let u_r = ktm_shift(u_cur);
                let y2 = KTm::Var(0);
                let inr_y2 = KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(y2.clone()));
                let p_y2_u = prove_inr_sub_sum(ctx_r, t1, t2, &y2, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_r, u_brefs, &y2, &u_r, &p_y2_u);
                let dec2 = prove_bforall_sub_dec_rec(
                    ctx_r,
                    sig,
                    t2,
                    &y2,
                    theta_orig,
                    p_theta_lem,
                    depth_r,
                    oracles,
                    &next_brefs,
                )?;

                let theta_r = lift_quant_body_fm(theta_orig, depth_r.vars);
                let (d_eq_fm, dec_eq) = if sig == rho_cur {
                    (
                        kfm_subst0(&inr_y2, &theta_r),
                        inst_theta_dec(sig, p_theta_lem, depth_r, &inr_y2),
                    )
                } else {
                    (KFm::Top, lem_top())
                };
                let bf2 = kfm_bforall_sub(sig, t2, &y2, theta_r.clone());
                let comb_fm = KFm::And(Box::new(d_eq_fm.clone()), Box::new(bf2.clone()));
                let bf_inr = kfm_bforall_sub(sig, rho_cur, &inr_y2, theta_r.clone());

                let sub_x_y2 = KFm::Sub(sig.clone(), (**t2).clone(), KTm::Var(0), ktm_shift(&y2));
                let s3r_sh = KProof::Ax(KAxiom::S3R(
                    (**t1).clone(),
                    KTm::Var(0),
                    ktm_shift(&y2),
                ));
                let p_sub_inr = KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s3r_sh.clone()))),
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(sig.clone(), KTm::Var(0), ktm_shift(&inr_y2)),
                        ),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let p_bf2_from_inr = KProof::ForallI(
                    sig.clone(),
                    Box::new(KProof::ImpI(
                        sub_x_y2,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), KTm::Var(0))),
                            Box::new(p_sub_inr),
                        )),
                    )),
                );
                let p_deq_from_inr = if sig == rho_cur {
                    let p_refl_inr = prove_sub_refl(ctx_r, &inr_y2)?;
                    KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), inr_y2.clone())),
                        Box::new(shift_hyps(1, &p_refl_inr)),
                    )
                } else {
                    KProof::TopI
                };
                let fwd1 = KProof::ImpI(
                    bf_inr.clone(),
                    Box::new(KProof::AndI(Box::new(p_deq_from_inr), Box::new(p_bf2_from_inr))),
                );

                let sub_x_inr =
                    KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(0), ktm_shift(&inr_y2));
                let s3r_dir = KProof::ImpE(Box::new(KProof::AndE1(Box::new(s3r_sh))), Box::new(KProof::Hyp(0)));
                let on_eq_inr = if sig == rho_cur {
                    let theta_v0 = kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 });
                    KProof::EqE(
                        theta_v0,
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(2)))),
                    )
                } else {
                    KProof::BotE(theta_r.clone(), Box::new(KProof::Hyp(0)))
                };
                let on_sub_y2 = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(2)))),
                        KTm::Var(0),
                    )),
                    Box::new(KProof::Hyp(0)),
                );
                let bwd1 = KProof::ImpI(
                    comb_fm.clone(),
                    Box::new(KProof::ForallI(
                        sig.clone(),
                        Box::new(KProof::ImpI(
                            sub_x_inr,
                            Box::new(KProof::OrE(
                                Box::new(s3r_dir),
                                Box::new(on_eq_inr),
                                Box::new(on_sub_y2),
                            )),
                        )),
                    )),
                );

                let dec_comb = lem_and(&d_eq_fm, &bf2, dec_eq, dec2);
                let dec_inr = lem_iff_transfer(
                    &bf_inr,
                    KProof::AndI(Box::new(fwd1), Box::new(bwd1)),
                    dec_comb,
                );

                let bf_u_r = lift_fm(&bf_fm, depth.vars, depth_r.vars);
                let motive_rw = KFm::Forall(
                    sig.clone(),
                    Box::new(KFm::Imp(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            rho_cur.clone(),
                            KTm::Var(0),
                            KTm::Var(1),
                        )),
                        Box::new(kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 })),
                    )),
                );
                let fwd_rw = KProof::ImpI(
                    bf_u_r.clone(),
                    Box::new(KProof::EqE(
                        motive_rw.clone(),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd_rw = KProof::ImpI(
                    bf_inr,
                    Box::new(KProof::EqE(
                        motive_rw,
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                Ok(lem_iff_transfer(
                    &bf_u_r,
                    KProof::AndI(Box::new(fwd_rw), Box::new(bwd_rw)),
                    dec_inr,
                ))
            },
        ),
        Ty::Mu(f_body) => {
            let mu_ty = rho_cur.clone();
            let unf = unfold_mu(f_body);
            let theta_w = lift_quant_body_fm(theta_orig, depth.vars + 1);
            let bf_w = kfm_bforall_sub(sig, &mu_ty, &KTm::Var(0), theta_w.clone());
            let phi_w = lem_fm(&bf_w);

            let depth_w = Depth {
                vars: depth.vars + 1,
                hyps: depth.hyps + 2,
            };
            let mut ctx_w = Vec::with_capacity(ctx.len() + 1);
            ctx_w.push(mu_ty.clone());
            ctx_w.extend_from_slice(ctx);

            let w = KTm::Var(0);
            let out_w = KTm::Out(Box::new(w.clone()));
            let u_w = ktm_shift(u_cur);
            let p_out_w_self = prove_out_sub_self(&ctx_w, f_body, &w)?;
            let out_w_sub_u = {
                let s5 = KProof::Ax(KAxiom::S5Trans(out_w.clone(), w.clone(), u_w.clone()));
                KProof::ImpE(
                    Box::new(s5),
                    Box::new(KProof::AndI(Box::new(p_out_w_self), Box::new(KProof::Hyp(1)))),
                )
            };
            let mut next_brefs = step_brefs(depth_w, u_brefs, &out_w, &u_w, &out_w_sub_u);
            let p_refl_out_w = prove_sub_refl(&ctx_w, &out_w)?;
            next_brefs.push(BoundedRef {
                bound: out_w.clone(),
                bound_ty: unf.clone(),
                proof: p_refl_out_w,
                depth: depth_w,
            });
            let mut next_oracles = oracles.to_vec();
            next_oracles.push(QuantOracle {
                mu_ty: mu_ty.clone(),
                ih_prf: KProof::Hyp(0),
                depth: depth_w,
            });

            let dec_out = prove_bforall_sub_dec_rec(
                &ctx_w,
                sig,
                &unf,
                &out_w,
                theta_orig,
                p_theta_lem,
                depth_w,
                &next_oracles,
                &next_brefs,
            )?;

            let (d_eq_fm, dec_eq) = if sig == &mu_ty {
                (
                    kfm_subst0(&w, &theta_w),
                    inst_theta_dec(sig, p_theta_lem, depth_w, &w),
                )
            } else {
                (KFm::Top, lem_top())
            };
            let bf_out = kfm_bforall_sub(sig, &unf, &out_w, theta_w.clone());
            let comb_fm = KFm::And(Box::new(d_eq_fm.clone()), Box::new(bf_out.clone()));

            // bf_w -> d_eq /\ bf_out
            let sub_x_out = KFm::Sub(sig.clone(), unf, KTm::Var(0), ktm_shift(&out_w));
            let s4_sh = KProof::Ax(KAxiom::S4(
                (**f_body).clone(),
                KTm::Var(0),
                ktm_shift(&out_w),
            ));
            let in_out_sh = KTm::In((**f_body).clone(), Box::new(ktm_shift(&out_w)));
            let p_sub_in_out = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s4_sh.clone()))),
                Box::new(KProof::OrI2(
                    kfm_guard_eq(sig, &mu_ty, KFm::Eq(sig.clone(), KTm::Var(0), in_out_sh)),
                    Box::new(KProof::Hyp(0)),
                )),
            );
            let p_sub_w_from_out = KProof::EqE(
                KFm::Sub(sig.clone(), mu_ty.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))),
                Box::new(p_sub_in_out),
            );
            let p_bf_out_from_w = KProof::ForallI(
                sig.clone(),
                Box::new(KProof::ImpI(
                    sub_x_out,
                    Box::new(KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), KTm::Var(0))),
                        Box::new(p_sub_w_from_out),
                    )),
                )),
            );
            let p_deq_from_w = if sig == &mu_ty {
                let p_refl_w = prove_sub_refl(&ctx_w, &w)?;
                KProof::ImpE(
                    Box::new(KProof::ForallE(Box::new(KProof::Hyp(0)), w.clone())),
                    Box::new(shift_hyps(1, &p_refl_w)),
                )
            } else {
                KProof::TopI
            };
            let fwd = KProof::ImpI(
                bf_w.clone(),
                Box::new(KProof::AndI(Box::new(p_deq_from_w), Box::new(p_bf_out_from_w))),
            );

            // (d_eq /\ bf_out) -> bf_w
            let sub_x_w = KFm::Sub(sig.clone(), mu_ty.clone(), KTm::Var(0), ktm_shift(&w));
            let p_sub_in_out2 = KProof::EqE(
                KFm::Sub(sig.clone(), mu_ty.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))))),
                Box::new(KProof::Hyp(0)),
            );
            let s4_dir = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(s4_sh))),
                Box::new(p_sub_in_out2),
            );
            let on_eq_w = if sig == &mu_ty {
                let p_x_eq_w = KProof::EqTrans(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))),
                );
                let theta_v0 = kfm_ren(&theta_w, &|i| if i == 0 { 0 } else { i + 1 });
                KProof::EqE(
                    theta_v0,
                    Box::new(KProof::EqSym(Box::new(p_x_eq_w))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(2)))),
                )
            } else {
                KProof::BotE(theta_w.clone(), Box::new(KProof::Hyp(0)))
            };
            let on_sub_out = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(2)))),
                    KTm::Var(0),
                )),
                Box::new(KProof::Hyp(0)),
            );
            let bwd = KProof::ImpI(
                comb_fm.clone(),
                Box::new(KProof::ForallI(
                    sig.clone(),
                    Box::new(KProof::ImpI(
                        sub_x_w,
                        Box::new(KProof::OrE(
                            Box::new(s4_dir),
                            Box::new(on_eq_w),
                            Box::new(on_sub_out),
                        )),
                    )),
                )),
            );

            let dec_comb = lem_and(&d_eq_fm, &bf_out, dec_eq, dec_out);
            let step_body = lem_iff_transfer(&bf_w, KProof::AndI(Box::new(fwd), Box::new(bwd)), dec_comb);

            let ih_fm = ind_hyp_ante(Mode::Intuitionistic, &mu_ty, &phi_w);
            let bnd_fm = KFm::Sub(mu_ty.clone(), mu_ty.clone(), KTm::Var(0), u_w);
            let ind_step = KProof::ForallI(
                mu_ty.clone(),
                Box::new(KProof::ImpI(
                    bnd_fm,
                    Box::new(KProof::ImpI(ih_fm, Box::new(step_body))),
                )),
            );
            let ax = KAxiom::SubInd(Mode::Intuitionistic, mu_ty, u_cur.clone(), phi_w);
            let all_u = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(ind_step));
            let p_refl_u = prove_sub_refl(ctx, u_cur)?;
            Ok(KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(all_u), u_cur.clone())),
                Box::new(p_refl_u),
            ))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_bexists_sub_dec_rec(
    ctx: &[Ty],
    sig: &Ty,
    rho_cur: &Ty,
    u_cur: &KTm,
    theta_orig: &KFm,
    p_theta_lem: &KProof,
    depth: Depth,
    oracles: &[QuantOracle],
    u_brefs: &[BoundedRef],
) -> Result<KProof, String> {
    let theta_cur = lift_quant_body_fm(theta_orig, depth.vars);
    let be_fm = kfm_bexists_sub(sig, rho_cur, u_cur, theta_cur.clone());
    let goal = lem_fm(&be_fm);

    if let Some((idx, o)) = oracles
        .iter()
        .enumerate()
        .rev()
        .find(|(_, o)| o.mu_ty == *rho_cur)
    {
        let ih_cur = lift_prf(&o.ih_prf, o.depth, depth);
        let p_u = lift_prf(&u_brefs[idx].proof, u_brefs[idx].depth, depth);
        return Ok(KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(ih_cur), u_cur.clone())),
            Box::new(p_u),
        ));
    }

    match rho_cur {
        Ty::Zero => {
            let neg = KProof::ImpI(
                be_fm.clone(),
                Box::new(KProof::Ax(KAxiom::D1Zero(u_cur.clone()))),
            );
            Ok(KProof::OrI2(be_fm, Box::new(neg)))
        }
        Ty::One => {
            if sig == &Ty::One {
                let d_unit = inst_theta_dec(sig, p_theta_lem, depth, &KTm::Unit);
                let theta_v0 = kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 });
                let p_refl_u = prove_sub_refl(ctx, u_cur)?;
                let ex_body_at_u = KProof::AndI(
                    Box::new(shift_hyps(1, &p_refl_u)),
                    Box::new(KProof::EqE(
                        theta_cur.clone(),
                        Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D1One(
                            u_cur.clone(),
                        ))))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let ex_body_tmpl = KFm::And(
                    Box::new(KFm::Sub(
                        sig.clone(),
                        Ty::One,
                        KTm::Var(0),
                        ktm_shift(u_cur),
                    )),
                    Box::new(theta_cur.clone()),
                );
                let on_pos = KProof::OrI1(
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        ex_body_tmpl,
                        u_cur.clone(),
                        Box::new(ex_body_at_u),
                    )),
                    kfm_not(be_fm.clone()),
                );

                // ~(exists x <= u_cur, theta(x)) from ~theta[Unit]
                let p_x_sub_unit = KProof::EqE(
                    KFm::Sub(sig.clone(), Ty::One, KTm::Var(1), KTm::Var(0)),
                    Box::new(KProof::Ax(KAxiom::D1One(ktm_shift(u_cur)))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                );
                let p_x_eq_unit = KProof::ImpE(
                    Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S1(KTm::Var(0)))))),
                    Box::new(p_x_sub_unit),
                );
                let p_theta_unit = KProof::EqE(
                    theta_v0,
                    Box::new(p_x_eq_unit),
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                );
                let p_ex_bot = KProof::ExistsE(
                    KFm::Bot,
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(2)), Box::new(p_theta_unit))),
                );
                let on_neg = KProof::OrI2(
                    be_fm.clone(),
                    Box::new(KProof::ImpI(be_fm, Box::new(p_ex_bot))),
                );
                Ok(KProof::OrE(Box::new(d_unit), Box::new(on_pos), Box::new(on_neg)))
            } else {
                let p_x_sub_unit = KProof::EqE(
                    KFm::Sub(sig.clone(), Ty::One, KTm::Var(1), KTm::Var(0)),
                    Box::new(KProof::Ax(KAxiom::D1One(ktm_shift(u_cur)))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                );
                let p_bot = KProof::ImpE(
                    Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S1(KTm::Var(0)))))),
                    Box::new(p_x_sub_unit),
                );
                let p_ex_bot = KProof::ExistsE(
                    KFm::Bot,
                    Box::new(KProof::Hyp(0)),
                    Box::new(p_bot),
                );
                Ok(KProof::OrI2(
                    be_fm.clone(),
                    Box::new(KProof::ImpI(be_fm, Box::new(p_ex_bot))),
                ))
            }
        }
        Ty::Var(_) => Err(format!(
            "prove_bexists_sub_dec: unexpected non-closed type `{}`",
            rho_cur
        )),
        Ty::Prod(t1, t2) => {
            let u1 = KTm::Fst(Box::new(u_cur.clone()));
            let u2 = KTm::Snd(Box::new(u_cur.clone()));
            let p_u1_u = prove_fst_sub_pair(ctx, t1, t2, u_cur)?;
            let p_u2_u = prove_snd_sub_pair(ctx, t1, t2, u_cur)?;
            let u1_brefs = step_brefs(depth, u_brefs, &u1, u_cur, &p_u1_u);
            let u2_brefs = step_brefs(depth, u_brefs, &u2, u_cur, &p_u2_u);

            let dec1 = prove_bexists_sub_dec_rec(
                ctx,
                sig,
                t1,
                &u1,
                theta_orig,
                p_theta_lem,
                depth,
                oracles,
                &u1_brefs,
            )?;
            let dec2 = prove_bexists_sub_dec_rec(
                ctx,
                sig,
                t2,
                &u2,
                theta_orig,
                p_theta_lem,
                depth,
                oracles,
                &u2_brefs,
            )?;
            let (d_eq_fm, dec_eq) = if sig == rho_cur {
                (
                    kfm_subst0(u_cur, &theta_cur),
                    inst_theta_dec(sig, p_theta_lem, depth, u_cur),
                )
            } else {
                (KFm::Bot, lem_bot())
            };

            let be1 = kfm_bexists_sub(sig, t1, &u1, theta_cur.clone());
            let be2 = kfm_bexists_sub(sig, t2, &u2, theta_cur.clone());
            let rhs_or = KFm::Or(Box::new(be1.clone()), Box::new(be2.clone()));
            let comb_fm = KFm::Or(Box::new(d_eq_fm.clone()), Box::new(rhs_or.clone()));

            // Forward: be_fm -> comb_fm
            let p_sub_pair = KProof::EqE(
                KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(u_cur)))),
                Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
            );
            let s2_dir = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(KProof::Ax(KAxiom::S2(
                    KTm::Var(0),
                    ktm_shift(&u1),
                    ktm_shift(&u2),
                ))))),
                Box::new(p_sub_pair),
            );
            let comb_sh = kfm_shift(&comb_fm);
            let on_eq_pair = if sig == rho_cur {
                let p_x_eq_u = KProof::EqTrans(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(
                        u_cur,
                    )))))),
                );
                let theta_v0 = kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 });
                let p_theta_u = KProof::EqE(
                    theta_v0,
                    Box::new(p_x_eq_u),
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(2)))),
                );
                KProof::OrI1(Box::new(p_theta_u), kfm_shift(&rhs_or))
            } else {
                KProof::BotE(comb_sh.clone(), Box::new(KProof::Hyp(0)))
            };
            let on_sub1 = KProof::OrI2(
                kfm_shift(&d_eq_fm),
                Box::new(KProof::OrI1(
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t1).clone(),
                                KTm::Var(0),
                                ktm_shift(&ktm_shift(&u1)),
                            )),
                            Box::new(kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 })),
                        ),
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(2)))),
                        )),
                    )),
                    kfm_shift(&be2),
                )),
            );
            let on_left = KProof::OrE(
                Box::new(KProof::Hyp(0)),
                Box::new(on_eq_pair),
                Box::new(on_sub1),
            );
            let on_sub2 = KProof::OrI2(
                kfm_shift(&d_eq_fm),
                Box::new(KProof::OrI2(
                    kfm_shift(&be1),
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t2).clone(),
                                KTm::Var(0),
                                ktm_shift(&ktm_shift(&u2)),
                            )),
                            Box::new(kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 })),
                        ),
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                        )),
                    )),
                )),
            );
            let fwd = KProof::ImpI(
                be_fm.clone(),
                Box::new(KProof::ExistsE(
                    comb_fm.clone(),
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::OrE(
                        Box::new(s2_dir),
                        Box::new(on_left),
                        Box::new(on_sub2),
                    )),
                )),
            );

            // Backward: comb_fm -> be_fm
            let ex_body_tmpl = KFm::And(
                Box::new(KFm::Sub(
                    sig.clone(),
                    rho_cur.clone(),
                    KTm::Var(0),
                    ktm_shift(u_cur),
                )),
                Box::new(theta_cur.clone()),
            );
            let ex_body_lift = KFm::And(
                Box::new(KFm::Sub(
                    sig.clone(),
                    rho_cur.clone(),
                    KTm::Var(0),
                    ktm_shift(&ktm_shift(u_cur)),
                )),
                Box::new(kfm_ren(&theta_cur, &|i| if i == 0 { 0 } else { i + 1 })),
            );
            let on_deq_bwd = if sig == rho_cur {
                let p_refl_u = prove_sub_refl(ctx, u_cur)?;
                KProof::ExistsI(
                    sig.clone(),
                    ex_body_tmpl,
                    u_cur.clone(),
                    Box::new(KProof::AndI(
                        Box::new(shift_hyps(1, &p_refl_u)),
                        Box::new(KProof::Hyp(0)),
                    )),
                )
            } else {
                KProof::BotE(be_fm.clone(), Box::new(KProof::Hyp(0)))
            };
            let s2_sh = KProof::Ax(KAxiom::S2(KTm::Var(0), ktm_shift(&u1), ktm_shift(&u2)));
            let p_sub1_u = KProof::EqE(
                KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(
                    u_cur,
                )))))),
                Box::new(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s2_sh.clone()))),
                    Box::new(KProof::OrI1(
                        Box::new(KProof::OrI2(
                            kfm_guard_eq(
                                sig,
                                rho_cur,
                                KFm::Eq(
                                    sig.clone(),
                                    KTm::Var(0),
                                    KTm::Pair(
                                        Box::new(ktm_shift(&u1)),
                                        Box::new(ktm_shift(&u2)),
                                    ),
                                ),
                            ),
                            Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                        )),
                        KFm::Sub(sig.clone(), (**t2).clone(), KTm::Var(0), ktm_shift(&u2)),
                    )),
                )),
            );
            let on_be1_bwd = KProof::ExistsE(
                be_fm.clone(),
                Box::new(KProof::Hyp(0)),
                Box::new(KProof::ExistsI(
                    sig.clone(),
                    ex_body_lift.clone(),
                    KTm::Var(0),
                    Box::new(KProof::AndI(
                        Box::new(p_sub1_u),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                    )),
                )),
            );
            let p_sub2_u = KProof::EqE(
                KFm::Sub(sig.clone(), rho_cur.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(ktm_shift(
                    u_cur,
                )))))),
                Box::new(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s2_sh))),
                    Box::new(KProof::OrI2(
                        KFm::Or(
                            Box::new(kfm_guard_eq(
                                sig,
                                rho_cur,
                                KFm::Eq(
                                    sig.clone(),
                                    KTm::Var(0),
                                    KTm::Pair(
                                        Box::new(ktm_shift(&u1)),
                                        Box::new(ktm_shift(&u2)),
                                    ),
                                ),
                            )),
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t1).clone(),
                                KTm::Var(0),
                                ktm_shift(&u1),
                            )),
                        ),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )),
                )),
            );
            let on_be2_bwd = KProof::ExistsE(
                be_fm.clone(),
                Box::new(KProof::Hyp(0)),
                Box::new(KProof::ExistsI(
                    sig.clone(),
                    ex_body_lift,
                    KTm::Var(0),
                    Box::new(KProof::AndI(
                        Box::new(p_sub2_u),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                    )),
                )),
            );
            let bwd = KProof::ImpI(
                comb_fm.clone(),
                Box::new(KProof::OrE(
                    Box::new(KProof::Hyp(0)),
                    Box::new(on_deq_bwd),
                    Box::new(KProof::OrE(
                        Box::new(KProof::Hyp(0)),
                        Box::new(on_be1_bwd),
                        Box::new(on_be2_bwd),
                    )),
                )),
            );

            let dec_rhs = lem_or(&be1, &be2, dec1, dec2);
            let dec_comb = lem_or(&d_eq_fm, &rhs_or, dec_eq, dec_rhs);
            Ok(lem_iff_transfer(
                &be_fm,
                KProof::AndI(Box::new(fwd), Box::new(bwd)),
                dec_comb,
            ))
        }
        Ty::Sum(t1, t2) => sum_cases_with_eq(
            ctx,
            t1,
            t2,
            u_cur,
            &goal,
            depth,
            |ctx_l, depth_l| {
                let u_l = ktm_shift(u_cur);
                let y1 = KTm::Var(0);
                let inl_y1 = KTm::Inl((**t1).clone(), (**t2).clone(), Box::new(y1.clone()));
                let p_y1_u = prove_inl_sub_sum(ctx_l, t1, t2, &y1, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_l, u_brefs, &y1, &u_l, &p_y1_u);
                let dec1 = prove_bexists_sub_dec_rec(
                    ctx_l,
                    sig,
                    t1,
                    &y1,
                    theta_orig,
                    p_theta_lem,
                    depth_l,
                    oracles,
                    &next_brefs,
                )?;

                let theta_l = lift_quant_body_fm(theta_orig, depth_l.vars);
                let (d_eq_fm, dec_eq) = if sig == rho_cur {
                    (
                        kfm_subst0(&inl_y1, &theta_l),
                        inst_theta_dec(sig, p_theta_lem, depth_l, &inl_y1),
                    )
                } else {
                    (KFm::Bot, lem_bot())
                };
                let be1 = kfm_bexists_sub(sig, t1, &y1, theta_l.clone());
                let comb_fm = KFm::Or(Box::new(d_eq_fm.clone()), Box::new(be1.clone()));
                let be_inl = kfm_bexists_sub(sig, rho_cur, &inl_y1, theta_l.clone());

                let s3l_sh = KProof::Ax(KAxiom::S3L(
                    (**t2).clone(),
                    KTm::Var(0),
                    ktm_shift(&y1),
                ));
                let s3l_dir = KProof::ImpE(
                    Box::new(KProof::AndE1(Box::new(s3l_sh.clone()))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                );
                let comb_sh = kfm_shift(&comb_fm);
                let on_eq_inl = if sig == rho_cur {
                    let theta_v0 = kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 });
                    let p_theta_inl = KProof::EqE(
                        theta_v0,
                        Box::new(KProof::Hyp(0)),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                    );
                    KProof::OrI1(Box::new(p_theta_inl), kfm_shift(&be1))
                } else {
                    KProof::BotE(comb_sh, Box::new(KProof::Hyp(0)))
                };
                let on_sub_y1 = KProof::OrI2(
                    kfm_shift(&d_eq_fm),
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t1).clone(),
                                KTm::Var(0),
                                ktm_shift(&ktm_shift(&y1)),
                            )),
                            Box::new(kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 })),
                        ),
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                        )),
                    )),
                );
                let fwd1 = KProof::ImpI(
                    be_inl.clone(),
                    Box::new(KProof::ExistsE(
                        comb_fm.clone(),
                        Box::new(KProof::Hyp(0)),
                        Box::new(KProof::OrE(
                            Box::new(s3l_dir),
                            Box::new(on_eq_inl),
                            Box::new(on_sub_y1),
                        )),
                    )),
                );

                let on_deq_bwd = if sig == rho_cur {
                    let p_refl_inl = prove_sub_refl(ctx_l, &inl_y1)?;
                    KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                rho_cur.clone(),
                                KTm::Var(0),
                                ktm_shift(&inl_y1),
                            )),
                            Box::new(theta_l.clone()),
                        ),
                        inl_y1.clone(),
                        Box::new(KProof::AndI(
                            Box::new(shift_hyps(1, &p_refl_inl)),
                            Box::new(KProof::Hyp(0)),
                        )),
                    )
                } else {
                    KProof::BotE(be_inl.clone(), Box::new(KProof::Hyp(0)))
                };
                let p_sub_inl = KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s3l_sh))),
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(sig.clone(), KTm::Var(0), ktm_shift(&inl_y1)),
                        ),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )),
                );
                let ex_body_inl_lift = KFm::And(
                    Box::new(KFm::Sub(
                        sig.clone(),
                        rho_cur.clone(),
                        KTm::Var(0),
                        ktm_shift(&ktm_shift(&inl_y1)),
                    )),
                    Box::new(kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 })),
                );
                let on_be1_bwd = KProof::ExistsE(
                    be_inl.clone(),
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        ex_body_inl_lift,
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(p_sub_inl),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                        )),
                    )),
                );
                let bwd1 = KProof::ImpI(
                    comb_fm.clone(),
                    Box::new(KProof::OrE(
                        Box::new(KProof::Hyp(0)),
                        Box::new(on_deq_bwd),
                        Box::new(on_be1_bwd),
                    )),
                );

                let dec_comb = lem_or(&d_eq_fm, &be1, dec_eq, dec1);
                let dec_inl = lem_iff_transfer(
                    &be_inl,
                    KProof::AndI(Box::new(fwd1), Box::new(bwd1)),
                    dec_comb,
                );

                let be_u_l = lift_fm(&be_fm, depth.vars, depth_l.vars);
                let motive_rw = KFm::Exists(
                    sig.clone(),
                    Box::new(KFm::And(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            rho_cur.clone(),
                            KTm::Var(0),
                            KTm::Var(1),
                        )),
                        Box::new(kfm_ren(&theta_l, &|i| if i == 0 { 0 } else { i + 1 })),
                    )),
                );
                let fwd_rw = KProof::ImpI(
                    be_u_l.clone(),
                    Box::new(KProof::EqE(
                        motive_rw.clone(),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd_rw = KProof::ImpI(
                    be_inl,
                    Box::new(KProof::EqE(
                        motive_rw,
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                Ok(lem_iff_transfer(
                    &be_u_l,
                    KProof::AndI(Box::new(fwd_rw), Box::new(bwd_rw)),
                    dec_inl,
                ))
            },
            |ctx_r, depth_r| {
                let u_r = ktm_shift(u_cur);
                let y2 = KTm::Var(0);
                let inr_y2 = KTm::Inr((**t1).clone(), (**t2).clone(), Box::new(y2.clone()));
                let p_y2_u = prove_inr_sub_sum(ctx_r, t1, t2, &y2, &KProof::Hyp(0))?;
                let next_brefs = step_brefs(depth_r, u_brefs, &y2, &u_r, &p_y2_u);
                let dec2 = prove_bexists_sub_dec_rec(
                    ctx_r,
                    sig,
                    t2,
                    &y2,
                    theta_orig,
                    p_theta_lem,
                    depth_r,
                    oracles,
                    &next_brefs,
                )?;

                let theta_r = lift_quant_body_fm(theta_orig, depth_r.vars);
                let (d_eq_fm, dec_eq) = if sig == rho_cur {
                    (
                        kfm_subst0(&inr_y2, &theta_r),
                        inst_theta_dec(sig, p_theta_lem, depth_r, &inr_y2),
                    )
                } else {
                    (KFm::Bot, lem_bot())
                };
                let be2 = kfm_bexists_sub(sig, t2, &y2, theta_r.clone());
                let comb_fm = KFm::Or(Box::new(d_eq_fm.clone()), Box::new(be2.clone()));
                let be_inr = kfm_bexists_sub(sig, rho_cur, &inr_y2, theta_r.clone());

                let s3r_sh = KProof::Ax(KAxiom::S3R(
                    (**t1).clone(),
                    KTm::Var(0),
                    ktm_shift(&y2),
                ));
                let s3r_dir = KProof::ImpE(
                    Box::new(KProof::AndE1(Box::new(s3r_sh.clone()))),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                );
                let comb_sh = kfm_shift(&comb_fm);
                let on_eq_inr = if sig == rho_cur {
                    let theta_v0 = kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 });
                    let p_theta_inr = KProof::EqE(
                        theta_v0,
                        Box::new(KProof::Hyp(0)),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                    );
                    KProof::OrI1(Box::new(p_theta_inr), kfm_shift(&be2))
                } else {
                    KProof::BotE(comb_sh, Box::new(KProof::Hyp(0)))
                };
                let on_sub_y2 = KProof::OrI2(
                    kfm_shift(&d_eq_fm),
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                (**t2).clone(),
                                KTm::Var(0),
                                ktm_shift(&ktm_shift(&y2)),
                            )),
                            Box::new(kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 })),
                        ),
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                        )),
                    )),
                );
                let fwd1 = KProof::ImpI(
                    be_inr.clone(),
                    Box::new(KProof::ExistsE(
                        comb_fm.clone(),
                        Box::new(KProof::Hyp(0)),
                        Box::new(KProof::OrE(
                            Box::new(s3r_dir),
                            Box::new(on_eq_inr),
                            Box::new(on_sub_y2),
                        )),
                    )),
                );

                let on_deq_bwd = if sig == rho_cur {
                    let p_refl_inr = prove_sub_refl(ctx_r, &inr_y2)?;
                    KProof::ExistsI(
                        sig.clone(),
                        KFm::And(
                            Box::new(KFm::Sub(
                                sig.clone(),
                                rho_cur.clone(),
                                KTm::Var(0),
                                ktm_shift(&inr_y2),
                            )),
                            Box::new(theta_r.clone()),
                        ),
                        inr_y2.clone(),
                        Box::new(KProof::AndI(
                            Box::new(shift_hyps(1, &p_refl_inr)),
                            Box::new(KProof::Hyp(0)),
                        )),
                    )
                } else {
                    KProof::BotE(be_inr.clone(), Box::new(KProof::Hyp(0)))
                };
                let p_sub_inr = KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s3r_sh))),
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(
                            sig,
                            rho_cur,
                            KFm::Eq(sig.clone(), KTm::Var(0), ktm_shift(&inr_y2)),
                        ),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )),
                );
                let ex_body_inr_lift = KFm::And(
                    Box::new(KFm::Sub(
                        sig.clone(),
                        rho_cur.clone(),
                        KTm::Var(0),
                        ktm_shift(&ktm_shift(&inr_y2)),
                    )),
                    Box::new(kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 })),
                );
                let on_be2_bwd = KProof::ExistsE(
                    be_inr.clone(),
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::ExistsI(
                        sig.clone(),
                        ex_body_inr_lift,
                        KTm::Var(0),
                        Box::new(KProof::AndI(
                            Box::new(p_sub_inr),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                        )),
                    )),
                );
                let bwd1 = KProof::ImpI(
                    comb_fm.clone(),
                    Box::new(KProof::OrE(
                        Box::new(KProof::Hyp(0)),
                        Box::new(on_deq_bwd),
                        Box::new(on_be2_bwd),
                    )),
                );

                let dec_comb = lem_or(&d_eq_fm, &be2, dec_eq, dec2);
                let dec_inr = lem_iff_transfer(
                    &be_inr,
                    KProof::AndI(Box::new(fwd1), Box::new(bwd1)),
                    dec_comb,
                );

                let be_u_r = lift_fm(&be_fm, depth.vars, depth_r.vars);
                let motive_rw = KFm::Exists(
                    sig.clone(),
                    Box::new(KFm::And(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            rho_cur.clone(),
                            KTm::Var(0),
                            KTm::Var(1),
                        )),
                        Box::new(kfm_ren(&theta_r, &|i| if i == 0 { 0 } else { i + 1 })),
                    )),
                );
                let fwd_rw = KProof::ImpI(
                    be_u_r.clone(),
                    Box::new(KProof::EqE(
                        motive_rw.clone(),
                        Box::new(KProof::EqSym(Box::new(KProof::Hyp(1)))),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                let bwd_rw = KProof::ImpI(
                    be_inr,
                    Box::new(KProof::EqE(
                        motive_rw,
                        Box::new(KProof::Hyp(1)),
                        Box::new(KProof::Hyp(0)),
                    )),
                );
                Ok(lem_iff_transfer(
                    &be_u_r,
                    KProof::AndI(Box::new(fwd_rw), Box::new(bwd_rw)),
                    dec_inr,
                ))
            },
        ),
        Ty::Mu(f_body) => {
            let mu_ty = rho_cur.clone();
            let unf = unfold_mu(f_body);
            let theta_w = lift_quant_body_fm(theta_orig, depth.vars + 1);
            let be_w = kfm_bexists_sub(sig, &mu_ty, &KTm::Var(0), theta_w.clone());
            let phi_w = lem_fm(&be_w);

            let depth_w = Depth {
                vars: depth.vars + 1,
                hyps: depth.hyps + 2,
            };
            let mut ctx_w = Vec::with_capacity(ctx.len() + 1);
            ctx_w.push(mu_ty.clone());
            ctx_w.extend_from_slice(ctx);

            let w = KTm::Var(0);
            let out_w = KTm::Out(Box::new(w.clone()));
            let u_w = ktm_shift(u_cur);
            let p_out_w_self = prove_out_sub_self(&ctx_w, f_body, &w)?;
            let out_w_sub_u = {
                let s5 = KProof::Ax(KAxiom::S5Trans(out_w.clone(), w.clone(), u_w.clone()));
                KProof::ImpE(
                    Box::new(s5),
                    Box::new(KProof::AndI(Box::new(p_out_w_self), Box::new(KProof::Hyp(1)))),
                )
            };
            let mut next_brefs = step_brefs(depth_w, u_brefs, &out_w, &u_w, &out_w_sub_u);
            let p_refl_out_w = prove_sub_refl(&ctx_w, &out_w)?;
            next_brefs.push(BoundedRef {
                bound: out_w.clone(),
                bound_ty: unf.clone(),
                proof: p_refl_out_w,
                depth: depth_w,
            });
            let mut next_oracles = oracles.to_vec();
            next_oracles.push(QuantOracle {
                mu_ty: mu_ty.clone(),
                ih_prf: KProof::Hyp(0),
                depth: depth_w,
            });

            let dec_out = prove_bexists_sub_dec_rec(
                &ctx_w,
                sig,
                &unf,
                &out_w,
                theta_orig,
                p_theta_lem,
                depth_w,
                &next_oracles,
                &next_brefs,
            )?;

            let (d_eq_fm, dec_eq) = if sig == &mu_ty {
                (
                    kfm_subst0(&w, &theta_w),
                    inst_theta_dec(sig, p_theta_lem, depth_w, &w),
                )
            } else {
                (KFm::Bot, lem_bot())
            };
            let be_out = kfm_bexists_sub(sig, &unf, &out_w, theta_w.clone());
            let comb_fm = KFm::Or(Box::new(d_eq_fm.clone()), Box::new(be_out.clone()));

            // be_w -> d_eq \/ be_out
            let s4_sh = KProof::Ax(KAxiom::S4(
                (**f_body).clone(),
                KTm::Var(0),
                ktm_shift(&out_w),
            ));
            let in_out_sh = KTm::In((**f_body).clone(), Box::new(ktm_shift(&out_w)));
            let p_sub_in_out = KProof::EqE(
                KFm::Sub(sig.clone(), mu_ty.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))))),
                Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
            );
            let s4_dir = KProof::ImpE(
                Box::new(KProof::AndE1(Box::new(s4_sh.clone()))),
                Box::new(p_sub_in_out),
            );
            let comb_sh = kfm_shift(&comb_fm);
            let on_eq_w = if sig == &mu_ty {
                let p_x_eq_w = KProof::EqTrans(
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))),
                );
                let theta_v0 = kfm_ren(&theta_w, &|i| if i == 0 { 0 } else { i + 1 });
                let p_theta_w = KProof::EqE(
                    theta_v0,
                    Box::new(p_x_eq_w),
                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                );
                KProof::OrI1(Box::new(p_theta_w), kfm_shift(&be_out))
            } else {
                KProof::BotE(comb_sh, Box::new(KProof::Hyp(0)))
            };
            let on_sub_out = KProof::OrI2(
                kfm_shift(&d_eq_fm),
                Box::new(KProof::ExistsI(
                    sig.clone(),
                    KFm::And(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            unf,
                            KTm::Var(0),
                            ktm_shift(&ktm_shift(&out_w)),
                        )),
                        Box::new(kfm_ren(&theta_w, &|i| if i == 0 { 0 } else { i + 1 })),
                    ),
                    KTm::Var(0),
                    Box::new(KProof::AndI(
                        Box::new(KProof::Hyp(0)),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                    )),
                )),
            );
            let fwd = KProof::ImpI(
                be_w.clone(),
                Box::new(KProof::ExistsE(
                    comb_fm.clone(),
                    Box::new(KProof::Hyp(0)),
                    Box::new(KProof::OrE(
                        Box::new(s4_dir),
                        Box::new(on_eq_w),
                        Box::new(on_sub_out),
                    )),
                )),
            );

            // comb_fm -> be_w
            let on_deq_bwd = if sig == &mu_ty {
                let p_refl_w = prove_sub_refl(&ctx_w, &w)?;
                KProof::ExistsI(
                    sig.clone(),
                    KFm::And(
                        Box::new(KFm::Sub(
                            sig.clone(),
                            mu_ty.clone(),
                            KTm::Var(0),
                            ktm_shift(&w),
                        )),
                        Box::new(theta_w.clone()),
                    ),
                    w.clone(),
                    Box::new(KProof::AndI(
                        Box::new(shift_hyps(1, &p_refl_w)),
                        Box::new(KProof::Hyp(0)),
                    )),
                )
            } else {
                KProof::BotE(be_w.clone(), Box::new(KProof::Hyp(0)))
            };
            let p_sub_w_from_out = KProof::EqE(
                KFm::Sub(sig.clone(), mu_ty.clone(), KTm::Var(1), KTm::Var(0)),
                Box::new(KProof::Ax(KAxiom::D4Eta(ktm_shift(&w)))),
                Box::new(KProof::ImpE(
                    Box::new(KProof::AndE2(Box::new(s4_sh))),
                    Box::new(KProof::OrI2(
                        kfm_guard_eq(sig, &mu_ty, KFm::Eq(sig.clone(), KTm::Var(0), in_out_sh)),
                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                    )),
                )),
            );
            let ex_body_w_lift = KFm::And(
                Box::new(KFm::Sub(
                    sig.clone(),
                    mu_ty.clone(),
                    KTm::Var(0),
                    ktm_shift(&ktm_shift(&w)),
                )),
                Box::new(kfm_ren(&theta_w, &|i| if i == 0 { 0 } else { i + 1 })),
            );
            let on_be_out_bwd = KProof::ExistsE(
                be_w.clone(),
                Box::new(KProof::Hyp(0)),
                Box::new(KProof::ExistsI(
                    sig.clone(),
                    ex_body_w_lift,
                    KTm::Var(0),
                    Box::new(KProof::AndI(
                        Box::new(p_sub_w_from_out),
                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                    )),
                )),
            );
            let bwd = KProof::ImpI(
                comb_fm.clone(),
                Box::new(KProof::OrE(
                    Box::new(KProof::Hyp(0)),
                    Box::new(on_deq_bwd),
                    Box::new(on_be_out_bwd),
                )),
            );

            let dec_comb = lem_or(&d_eq_fm, &be_out, dec_eq, dec_out);
            let step_body = lem_iff_transfer(&be_w, KProof::AndI(Box::new(fwd), Box::new(bwd)), dec_comb);

            let ih_fm = ind_hyp_ante(Mode::Intuitionistic, &mu_ty, &phi_w);
            let bnd_fm = KFm::Sub(mu_ty.clone(), mu_ty.clone(), KTm::Var(0), u_w);
            let ind_step = KProof::ForallI(
                mu_ty.clone(),
                Box::new(KProof::ImpI(
                    bnd_fm,
                    Box::new(KProof::ImpI(ih_fm, Box::new(step_body))),
                )),
            );
            let ax = KAxiom::SubInd(Mode::Intuitionistic, mu_ty, u_cur.clone(), phi_w);
            let all_u = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(ind_step));
            let p_refl_u = prove_sub_refl(ctx, u_cur)?;
            Ok(KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(all_u), u_cur.clone())),
                Box::new(p_refl_u),
            ))
        }
    }
}

// =========================================================================
// Public entrypoint: constructive open Delta^sub_0 Excluded Middle (`[muIPV]`)
// =========================================================================

/// Prove `phi \/ ~phi` constructively in `[muIPV]` (without `KProof::Lem` or classical induction)
/// for any well-formed open `\Delta^sub_0` formula `phi` in typing context `ctx`.
pub fn prove_delta0_lem(ctx: &[Ty], phi: &KFm) -> Result<KProof, String> {
    if !check_kfm(ctx, phi) {
        return Err("delta0_lem: formula is not well-formed in current context".to_string());
    }
    if !is_delta0(phi) {
        return Err(
            "delta0_lem: formula is not Delta^sub_0 (unbounded or norm-bounded quantifiers require classical `by_lem` under [muPV]/[muS2(i)])".to_string(),
        );
    }

    match phi {
        KFm::Top => Ok(lem_top()),
        KFm::Bot => Ok(lem_bot()),
        KFm::Eq(sig, a, b) => prove_eq_dec(ctx, sig, a, b),
        KFm::Sub(sig, tau, s, t) => prove_sub_dec(ctx, sig, tau, s, t),
        KFm::And(a, b) => {
            let pa = prove_delta0_lem(ctx, a)?;
            let pb = prove_delta0_lem(ctx, b)?;
            Ok(lem_and(a, b, pa, pb))
        }
        KFm::Or(a, b) => {
            let pa = prove_delta0_lem(ctx, a)?;
            let pb = prove_delta0_lem(ctx, b)?;
            Ok(lem_or(a, b, pa, pb))
        }
        KFm::Imp(a, b) => {
            let pa = prove_delta0_lem(ctx, a)?;
            let pb = prove_delta0_lem(ctx, b)?;
            Ok(lem_imp(a, b, pa, pb))
        }
        KFm::Forall(sig, body) => {
            let mut ext_ctx = Vec::with_capacity(ctx.len() + 1);
            ext_ctx.push(sig.clone());
            ext_ctx.extend_from_slice(ctx);
            let KFm::Imp(guard, psi) = body.as_ref() else {
                return Err("delta0_lem: expected bounded universal quantifier".to_string());
            };
            match guard.as_ref() {
                KFm::Sub(sig1, rho, lhs, u)
                    if sig == sig1 && matches!(lhs, KTm::Var(0)) && !uses_var(0, u) =>
                {
                    let u_outer = ktm_drop_unused_var(0, u);
                    let p_psi_lem = prove_delta0_lem(&ext_ctx, psi)?;
                    prove_bforall_sub_dec_rec(
                        ctx,
                        sig,
                        rho,
                        &u_outer,
                        psi,
                        &p_psi_lem,
                        Depth { vars: 0, hyps: 0 },
                        &[],
                        &[],
                    )
                }
                KFm::And(sub_g, neq_g) => {
                    let KFm::Sub(sig1, _, lhs, u1) = sub_g.as_ref() else {
                        return Err("delta0_lem: malformed strict bounded forall guard".to_string());
                    };
                    if sig != sig1 || !matches!(lhs, KTm::Var(0)) || uses_var(0, u1) {
                        return Err("delta0_lem: invalid strict bounded forall guard".to_string());
                    }
                    let u_outer = ktm_drop_unused_var(0, u1);
                    let theta = KFm::Imp(neq_g.clone(), Box::new(psi.as_ref().clone()));
                    let p_theta_lem = prove_delta0_lem(&ext_ctx, &theta)?;
                    let dec_bf = prove_bforall_sub_dec_rec(
                        ctx,
                        sig,
                        sig,
                        &u_outer,
                        &theta,
                        &p_theta_lem,
                        Depth { vars: 0, hyps: 0 },
                        &[],
                        &[],
                    )?;
                    let bf_form = kfm_bforall_sub(sig, sig, &u_outer, theta);
                    let fwd = KProof::ImpI(
                        phi.clone(),
                        Box::new(KProof::ForallI(
                            sig.clone(),
                            Box::new(KProof::ImpI(
                                sub_g.as_ref().clone(),
                                Box::new(KProof::ImpI(
                                    neq_g.as_ref().clone(),
                                    Box::new(KProof::ImpE(
                                        Box::new(KProof::ForallE(
                                            Box::new(KProof::Hyp(2)),
                                            KTm::Var(0),
                                        )),
                                        Box::new(KProof::AndI(
                                            Box::new(KProof::Hyp(1)),
                                            Box::new(KProof::Hyp(0)),
                                        )),
                                    )),
                                )),
                            )),
                        )),
                    );
                    let bwd = KProof::ImpI(
                        bf_form.clone(),
                        Box::new(KProof::ForallI(
                            sig.clone(),
                            Box::new(KProof::ImpI(
                                guard.as_ref().clone(),
                                Box::new(KProof::ImpE(
                                    Box::new(KProof::ImpE(
                                        Box::new(KProof::ForallE(
                                            Box::new(KProof::Hyp(1)),
                                            KTm::Var(0),
                                        )),
                                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                                    )),
                                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                                )),
                            )),
                        )),
                    );
                    Ok(lem_iff_transfer(
                        phi,
                        KProof::AndI(Box::new(fwd), Box::new(bwd)),
                        dec_bf,
                    ))
                }
                _ => Err("delta0_lem: unsupported bounded universal guard".to_string()),
            }
        }
        KFm::Exists(sig, body) => {
            let mut ext_ctx = Vec::with_capacity(ctx.len() + 1);
            ext_ctx.push(sig.clone());
            ext_ctx.extend_from_slice(ctx);
            let KFm::And(guard, psi) = body.as_ref() else {
                return Err("delta0_lem: expected bounded existential quantifier".to_string());
            };
            match guard.as_ref() {
                KFm::Sub(sig1, rho, lhs, u)
                    if sig == sig1 && matches!(lhs, KTm::Var(0)) && !uses_var(0, u) =>
                {
                    let u_outer = ktm_drop_unused_var(0, u);
                    let p_psi_lem = prove_delta0_lem(&ext_ctx, psi)?;
                    prove_bexists_sub_dec_rec(
                        ctx,
                        sig,
                        rho,
                        &u_outer,
                        psi,
                        &p_psi_lem,
                        Depth { vars: 0, hyps: 0 },
                        &[],
                        &[],
                    )
                }
                KFm::And(sub_g, neq_g) => {
                    let KFm::Sub(sig1, _, lhs, u1) = sub_g.as_ref() else {
                        return Err(
                            "delta0_lem: malformed strict bounded exists guard".to_string(),
                        );
                    };
                    if sig != sig1 || !matches!(lhs, KTm::Var(0)) || uses_var(0, u1) {
                        return Err(
                            "delta0_lem: invalid strict bounded exists guard".to_string(),
                        );
                    }
                    let u_outer = ktm_drop_unused_var(0, u1);
                    let theta = KFm::And(neq_g.clone(), Box::new(psi.as_ref().clone()));
                    let p_theta_lem = prove_delta0_lem(&ext_ctx, &theta)?;
                    let dec_be = prove_bexists_sub_dec_rec(
                        ctx,
                        sig,
                        sig,
                        &u_outer,
                        &theta,
                        &p_theta_lem,
                        Depth { vars: 0, hyps: 0 },
                        &[],
                        &[],
                    )?;
                    let be_form = kfm_bexists_sub(sig, sig, &u_outer, theta.clone());
                    let be_inner_lifted =
                        kfm_ren(&KFm::And(Box::new(sub_g.as_ref().clone()), Box::new(theta)), &|i| {
                            up_ren(&|j| j + 1, i)
                        });
                    let orig_inner_lifted = kfm_ren(body.as_ref(), &|i| up_ren(&|j| j + 1, i));
                    let fwd = KProof::ImpI(
                        phi.clone(),
                        Box::new(KProof::ExistsE(
                            be_form.clone(),
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::ExistsI(
                                sig.clone(),
                                be_inner_lifted,
                                KTm::Var(0),
                                Box::new(KProof::AndI(
                                    Box::new(KProof::AndE1(Box::new(KProof::AndE1(Box::new(
                                        KProof::Hyp(0),
                                    ))))),
                                    Box::new(KProof::AndI(
                                        Box::new(KProof::AndE2(Box::new(KProof::AndE1(Box::new(
                                            KProof::Hyp(0),
                                        ))))),
                                        Box::new(KProof::AndE2(Box::new(KProof::Hyp(0)))),
                                    )),
                                )),
                            )),
                        )),
                    );
                    let bwd = KProof::ImpI(
                        be_form,
                        Box::new(KProof::ExistsE(
                            phi.clone(),
                            Box::new(KProof::Hyp(0)),
                            Box::new(KProof::ExistsI(
                                sig.clone(),
                                orig_inner_lifted,
                                KTm::Var(0),
                                Box::new(KProof::AndI(
                                    Box::new(KProof::AndI(
                                        Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                                        Box::new(KProof::AndE1(Box::new(KProof::AndE2(Box::new(
                                            KProof::Hyp(0),
                                        ))))),
                                    )),
                                    Box::new(KProof::AndE2(Box::new(KProof::AndE2(Box::new(
                                        KProof::Hyp(0),
                                    ))))),
                                )),
                            )),
                        )),
                    );
                    Ok(lem_iff_transfer(
                        phi,
                        KProof::AndI(Box::new(fwd), Box::new(bwd)),
                        dec_be,
                    ))
                }
                _ => Err("delta0_lem: unsupported bounded existential guard".to_string()),
            }
        }
    }
}
