//! Derived induction tactics (`n1_ind`, `list_ind`, general `sub_ind`) generating
//! pure Layer 1 `KProof` terms (`BasicTheory.v` Section 3.3 / Example 4.1).

use crate::kernel::types::up_ren;
use crate::kernel::{
    f_list, f_n1, f_pure_tree, infer_ktype, is_closed, is_delta0, is_sigma_prec, is_sigma_prec_pos,
    kfm_ren, kfm_shift, ktm_nil, ktm_ren, ktm_shift, ktm_succ, ktm_zero_n1, ty_list, ty_n1,
    ty_pure_tree, unfold_mu, Footprint, IndTier, KAxiom, KFm, KProof, KTm, Mode, Ty,
};
use crate::tactics::simplify::prove_cong;
use crate::tactics::sub_refl::prove_sub_refl;

fn lift_fm_under_one(fm: &KFm) -> KFm {
    kfm_ren(fm, &|i| up_ren(&|j| j + 1, i))
}

fn lift_fm_n(fm: &KFm, k: usize) -> KFm {
    let mut cur = fm.clone();
    for _ in 0..k {
        cur = lift_fm_under_one(&cur);
    }
    cur
}

fn chain_eq(lhs: &KTm, mid: &KTm, p1: KProof, p2: KProof) -> KProof {
    let _ = lhs;
    let _ = mid;
    KProof::EqTrans(Box::new(p1), Box::new(p2))
}

fn kaxiom_ren(ax: &KAxiom, vf: &dyn Fn(usize) -> usize) -> KAxiom {
    let r = |t: &KTm| ktm_ren(t, vf);
    let ru = |t: &KTm| ktm_ren(t, &|i| up_ren(vf, i));
    let rfu = |f: &KFm| kfm_ren(f, &|i| up_ren(vf, i));
    match ax {
        KAxiom::D1Zero(t) => KAxiom::D1Zero(r(t)),
        KAxiom::D1One(t) => KAxiom::D1One(r(t)),
        KAxiom::D2Fst(s, t) => KAxiom::D2Fst(r(s), r(t)),
        KAxiom::D2Snd(s, t) => KAxiom::D2Snd(r(s), r(t)),
        KAxiom::D2Eta(p) => KAxiom::D2Eta(r(p)),
        KAxiom::D3BetaL(tau, s, u, v) => KAxiom::D3BetaL(tau.clone(), r(s), ru(u), ru(v)),
        KAxiom::D3BetaR(sig, t, u, v) => KAxiom::D3BetaR(sig.clone(), r(t), ru(u), ru(v)),
        KAxiom::D3Disj(s, t) => KAxiom::D3Disj(r(s), r(t)),
        KAxiom::D3Exhaust(s) => KAxiom::D3Exhaust(r(s)),
        KAxiom::D4Beta(f, v) => KAxiom::D4Beta(f.clone(), r(v)),
        KAxiom::D4Eta(t) => KAxiom::D4Eta(r(t)),
        KAxiom::D5Var(alphas, branches, i, arg) => KAxiom::D5Var(
            alphas.clone(),
            branches.iter().map(ru).collect(),
            *i,
            r(arg),
        ),
        KAxiom::D5One(alphas, branches) => {
            KAxiom::D5One(alphas.clone(), branches.iter().map(ru).collect())
        }
        KAxiom::D5Prod(g1, g2, alphas, branches, v1, v2) => KAxiom::D5Prod(
            g1.clone(),
            g2.clone(),
            alphas.clone(),
            branches.iter().map(ru).collect(),
            r(v1),
            r(v2),
        ),
        KAxiom::D5SumL(g1, g2, alphas, branches, v1) => KAxiom::D5SumL(
            g1.clone(),
            g2.clone(),
            alphas.clone(),
            branches.iter().map(ru).collect(),
            r(v1),
        ),
        KAxiom::D5SumR(g1, g2, alphas, branches, v2) => KAxiom::D5SumR(
            g1.clone(),
            g2.clone(),
            alphas.clone(),
            branches.iter().map(ru).collect(),
            r(v2),
        ),
        KAxiom::D5Mu(h, alphas, branches, v) => KAxiom::D5Mu(
            h.clone(),
            alphas.clone(),
            branches.iter().map(ru).collect(),
            r(v),
        ),
        KAxiom::S1(s) => KAxiom::S1(r(s)),
        KAxiom::S2(x, y1, y2) => KAxiom::S2(r(x), r(y1), r(y2)),
        KAxiom::S3L(tau2, x, y1) => KAxiom::S3L(tau2.clone(), r(x), r(y1)),
        KAxiom::S3R(tau1, x, y2) => KAxiom::S3R(tau1.clone(), r(x), r(y2)),
        KAxiom::S4(f, x, z) => KAxiom::S4(f.clone(), r(x), r(z)),
        KAxiom::S5Trans(x, y, z) => KAxiom::S5Trans(r(x), r(y), r(z)),
        KAxiom::S5NormMono(x, y) => KAxiom::S5NormMono(r(x), r(y)),
        KAxiom::N1AddZero(n) => KAxiom::N1AddZero(r(n)),
        KAxiom::N1AddSucc(m, n) => KAxiom::N1AddSucc(r(m), r(n)),
        KAxiom::N1MulZero(n) => KAxiom::N1MulZero(r(n)),
        KAxiom::N1MulSucc(m, n) => KAxiom::N1MulSucc(r(m), r(n)),
        KAxiom::N2Unit => KAxiom::N2Unit,
        KAxiom::N2Pair(x, y) => KAxiom::N2Pair(r(x), r(y)),
        KAxiom::N2Inl(s2, x) => KAxiom::N2Inl(s2.clone(), r(x)),
        KAxiom::N2Inr(s1, x) => KAxiom::N2Inr(s1.clone(), r(x)),
        KAxiom::N2In(f, z) => KAxiom::N2In(f.clone(), r(z)),
        KAxiom::I1(f, sig, v, step, b) => {
            KAxiom::I1(f.clone(), sig.clone(), r(v), ru(step), r(b))
        }
        KAxiom::SubInd(m, t, u, phi) => KAxiom::SubInd(*m, t.clone(), r(u), rfu(phi)),
        KAxiom::Si2Ind(i, t, u, phi) => KAxiom::Si2Ind(*i, t.clone(), r(u), rfu(phi)),
        KAxiom::ISi2Ind(i, t, u, phi) => KAxiom::ISi2Ind(*i, t.clone(), r(u), rfu(phi)),
    }
}

pub(crate) fn kproof_ren(p: &KProof, vf: &dyn Fn(usize) -> usize, hf: &dyn Fn(usize) -> usize) -> KProof {
    let rt = |t: &KTm| ktm_ren(t, vf);
    let rf = |f: &KFm| kfm_ren(f, vf);
    let rfu = |f: &KFm| kfm_ren(f, &|i| up_ren(vf, i));
    let up_vf = |i| up_ren(vf, i);
    let up_hf = |h| up_ren(hf, h);
    match p {
        KProof::Ax(ax) => KProof::Ax(kaxiom_ren(ax, vf)),
        KProof::Hyp(h) => KProof::Hyp(hf(*h)),
        KProof::Lemma(id, args) => KProof::Lemma(*id, args.iter().map(rt).collect()),
        KProof::TopI => KProof::TopI,
        KProof::BotE(f, sub) => KProof::BotE(rf(f), Box::new(kproof_ren(sub, vf, hf))),
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(kproof_ren(a, vf, hf)),
            Box::new(kproof_ren(b, vf, hf)),
        ),
        KProof::AndE1(a) => KProof::AndE1(Box::new(kproof_ren(a, vf, hf))),
        KProof::AndE2(a) => KProof::AndE2(Box::new(kproof_ren(a, vf, hf))),
        KProof::OrI1(a, f) => KProof::OrI1(Box::new(kproof_ren(a, vf, hf)), rf(f)),
        KProof::OrI2(f, b) => KProof::OrI2(rf(f), Box::new(kproof_ren(b, vf, hf))),
        KProof::OrE(d, l, r) => KProof::OrE(
            Box::new(kproof_ren(d, vf, hf)),
            Box::new(kproof_ren(l, vf, &up_hf)),
            Box::new(kproof_ren(r, vf, &up_hf)),
        ),
        KProof::ImpI(a, b) => KProof::ImpI(rf(a), Box::new(kproof_ren(b, vf, &up_hf))),
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(kproof_ren(a, vf, hf)),
            Box::new(kproof_ren(b, vf, hf)),
        ),
        KProof::ForallI(t, b) => KProof::ForallI(t.clone(), Box::new(kproof_ren(b, &up_vf, hf))),
        KProof::ForallE(a, t) => KProof::ForallE(Box::new(kproof_ren(a, vf, hf)), rt(t)),
        KProof::ExistsI(t, f, w, b) => {
            KProof::ExistsI(t.clone(), rfu(f), rt(w), Box::new(kproof_ren(b, vf, hf)))
        }
        KProof::ExistsE(c, ex, body) => KProof::ExistsE(
            rf(c),
            Box::new(kproof_ren(ex, vf, hf)),
            Box::new(kproof_ren(body, &up_vf, &up_hf)),
        ),
        KProof::EqI(t) => KProof::EqI(rt(t)),
        KProof::EqE(m, peq, pb) => KProof::EqE(
            rfu(m),
            Box::new(kproof_ren(peq, vf, hf)),
            Box::new(kproof_ren(pb, vf, hf)),
        ),
        KProof::Lem(f) => KProof::Lem(rf(f)),
        KProof::EqSym(a) => KProof::EqSym(Box::new(kproof_ren(a, vf, hf))),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(kproof_ren(a, vf, hf)),
            Box::new(kproof_ren(b, vf, hf)),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: rt(scrut),
            motive: rfu(motive),
            left_branch: Box::new(kproof_ren(left_branch, &up_vf, hf)),
            right_branch: Box::new(kproof_ren(right_branch, &up_vf, hf)),
        },
    }
}

fn fm_quant_count(fm: &KFm) -> usize {
    match fm {
        KFm::Bot | KFm::Top | KFm::Eq(..) | KFm::Sub(..) => 0,
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => fm_quant_count(a) + fm_quant_count(b),
        KFm::Forall(_, b) | KFm::Exists(_, b) => 1 + fm_quant_count(b),
    }
}

/// Choose constructive `SubInd` (Delta0) or `ISi2Ind` (positive Sigma^{prec,+}_i) axiom.
pub fn select_constructive_ind_axiom(
    tau: &Ty,
    u: &KTm,
    phi: &KFm,
    max_fp: Option<Footprint>,
) -> Result<KAxiom, String> {
    if is_delta0(phi) {
        return Ok(KAxiom::SubInd(
            Mode::Intuitionistic,
            tau.clone(),
            u.clone(),
            phi.clone(),
        ));
    }
    let max_tier = match max_fp.map(|fp| fp.tier) {
        Some(IndTier::Si2(i)) => i,
        Some(IndTier::Delta0) => {
            return Err(
                "induction formula is not Delta^sub_0, but theorem budget restricts induction to Delta^sub_0".to_string()
            )
        }
        None => fm_quant_count(phi).max(8),
    };
    for i in 1..=max_tier {
        if is_sigma_prec_pos(i, phi) {
            return Ok(KAxiom::ISi2Ind(i, tau.clone(), u.clone(), phi.clone()));
        }
    }
    Err(
        "constructive structural induction requires a Delta^sub_0 or positive Sigma^{prec,+}_i formula"
            .to_string(),
    )
}

/// Derived Peano induction on `N1`: proves `phi[u]` from `p_base : phi[0]` and
/// `p_step_body : (k : N1) |- phi[k] -> phi[succ(k)]`.
pub fn prove_n1_ind(
    ctx: &[Ty],
    u: &KTm,
    phi: &KFm,
    p_base: KProof,
    p_step_body: KProof,
    max_fp: Option<Footprint>,
) -> Result<KProof, String> {
    let n1 = ty_n1();
    if infer_ktype(ctx, u).as_ref() != Some(&n1) {
        return Err("n1_ind: induction target term must have sort N1".to_string());
    }

    let ind_ax = select_constructive_ind_axiom(&n1, u, phi, max_fp)?;

    // Inside `g1 = x:N1 :: ctx`, `D1 = [ih, x <= shift(u)] ++ Delta`:
    let mut g1 = Vec::with_capacity(ctx.len() + 1);
    g1.push(n1.clone());
    g1.extend_from_slice(ctx);

    let f_nat = f_n1();
    let unf_n1 = unfold_mu(&f_nat); // Sum(1, N1)
    let out_x = KTm::Out(Box::new(KTm::Var(0)));
    let eq_motive_sum = KFm::Imp(
        Box::new(KFm::Eq(unf_n1.clone(), ktm_shift(&out_x), KTm::Var(0))),
        Box::new(kfm_shift(phi)),
    );
    let phi_motive_g2 = lift_fm_n(phi, 2);

    // ---- Left branch (`0` case) in `g2_l = [u0:One, x:N1] ++ ctx` ----
    // Hypotheses: Hyp(0) = eq_guard_l, Hyp(1) = shift(ih), Hyp(2) = shift(bnd), Hyp(3+) = Delta
    let mut g2_l = Vec::with_capacity(g1.len() + 1);
    g2_l.push(Ty::One);
    g2_l.extend_from_slice(&g1);

    let eq_guard_l = KFm::Eq(
        unf_n1.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Var(0))),
    );
    let p_base_g2 = kproof_ren(&p_base, &|i| i + 2, &|h| h + 3);
    // Balanced binary chain `EqTrans(zero_eq_inl, EqTrans(inl_eq_out, out_eq_x))`:
    let zero_eq_inl = KProof::EqSym(Box::new(prove_cong(
        &g2_l,
        &KTm::In(
            f_nat.clone(),
            Box::new(KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::Var(0),
        &KTm::Unit,
        KProof::Ax(KAxiom::D1One(KTm::Var(0))),
    )?));
    let inl_eq_out = prove_cong(
        &g2_l,
        &KTm::In(f_nat.clone(), Box::new(KTm::Var(0))),
        &KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Var(0))),
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let inl_eq_x = chain_eq(
        &KTm::In(
            f_nat.clone(),
            Box::new(KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::In(f_nat.clone(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inl_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let zero_eq_x = chain_eq(
        &ktm_zero_n1(),
        &KTm::In(
            f_nat.clone(),
            Box::new(KTm::Inl(Ty::One, n1.clone(), Box::new(KTm::Var(0)))),
        ),
        zero_eq_inl,
        inl_eq_x,
    );
    let left_body = KProof::EqE(
        phi_motive_g2.clone(),
        Box::new(zero_eq_x),
        Box::new(p_base_g2),
    );
    let left_branch = KProof::ImpI(eq_guard_l, Box::new(left_body));

    // ---- Right branch (`succ y` case) in `g2_r = [y:N1, x:N1] ++ ctx` ----
    let mut g2_r = Vec::with_capacity(g1.len() + 1);
    g2_r.push(n1.clone());
    g2_r.extend_from_slice(&g1);

    let eq_guard_r = KFm::Eq(
        unf_n1.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        KTm::Inr(Ty::One, n1.clone(), Box::new(KTm::Var(0))),
    );
    let y_g2 = KTm::Var(0);
    let inr_y = KTm::Inr(Ty::One, n1.clone(), Box::new(y_g2.clone()));
    let s3r_ax = KProof::Ax(KAxiom::S3R(Ty::One, y_g2.clone(), y_g2.clone()));
    let y_sub_refl = prove_sub_refl(&g2_r, &y_g2)?;
    let y_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r_ax))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(y_sub_refl))),
    );
    let y_sub_out = KProof::EqE(
        KFm::Sub(n1.clone(), unf_n1, ktm_shift(&y_g2), KTm::Var(0)),
        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
        Box::new(y_sub_inr),
    );
    let ih_inst_y = KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), y_g2.clone())),
        Box::new(y_sub_out),
    );
    let phi_y_g2r = kfm_ren(phi, &|i| if i == 0 { 0 } else { i + 1 });
    let p_step_g2r = kproof_ren(
        &p_step_body,
        &|i| if i == 0 { 0 } else { i + 1 },
        &|h| if h == 0 { 0 } else { h + 3 },
    );
    let phi_succ_y = KProof::ImpE(
        Box::new(KProof::ImpI(phi_y_g2r, Box::new(p_step_g2r))),
        Box::new(ih_inst_y),
    );

    let inr_eq_out = prove_cong(
        &g2_r,
        &KTm::In(f_nat, Box::new(KTm::Var(0))),
        &inr_y,
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let succ_eq_x = chain_eq(
        &ktm_succ(y_g2),
        &KTm::In(f_n1(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inr_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let right_body = KProof::EqE(phi_motive_g2, Box::new(succ_eq_x), Box::new(phi_succ_y));
    let right_branch = KProof::ImpI(eq_guard_r, Box::new(right_body));

    let cases_prf = KProof::SumCases {
        scrut: out_x.clone(),
        motive: eq_motive_sum,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    let phi_in_g1 = KProof::ImpE(Box::new(cases_prf), Box::new(KProof::EqI(out_x)));

    let ih_fm = crate::kernel::ind_hyp_ante(Mode::Intuitionistic, &n1, phi);
    let bnd_fm = KFm::Sub(n1.clone(), n1.clone(), KTm::Var(0), ktm_shift(u));
    let step_prf = KProof::ForallI(
        n1,
        Box::new(KProof::ImpI(
            bnd_fm,
            Box::new(KProof::ImpI(ih_fm, Box::new(phi_in_g1))),
        )),
    );
    let forall_sub_phi = KProof::ImpE(Box::new(KProof::Ax(ind_ax)), Box::new(step_prf));
    let sub_refl_u = prove_sub_refl(ctx, u)?;
    Ok(KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(forall_sub_phi), u.clone())),
        Box::new(sub_refl_u),
    ))
}

/// Derived list induction on `List(elem_ty)`: proves `phi[u]` from
/// `p_nil : phi[nil(elem_ty)]` and
/// `p_cons_body : (t : List(elem_ty), h : elem_ty), hyp(0) : phi[t] |- phi[cons(h, t)]`.
pub fn prove_list_ind(
    ctx: &[Ty],
    elem_ty: &Ty,
    u: &KTm,
    phi: &KFm,
    p_nil: KProof,
    p_cons_body: KProof,
    max_fp: Option<Footprint>,
) -> Result<KProof, String> {
    if !is_closed(elem_ty) {
        return Err("list_ind: element sort must be closed".to_string());
    }
    let list_ty = ty_list(elem_ty);
    if infer_ktype(ctx, u).as_ref() != Some(&list_ty) {
        return Err("list_ind: target term does not have List(elem) sort".to_string());
    }

    let nil_tm = ktm_nil(elem_ty);
    let f_lst = f_list(elem_ty);
    let unf_list = unfold_mu(&f_lst); // Sum(1, Prod(elem, List(elem)))
    let prod_hl = Ty::prod(elem_ty.clone(), list_ty.clone());

    let ind_ax = select_constructive_ind_axiom(&list_ty, u, phi, max_fp)?;

    // Inside `g1 = x:List(elem) :: ctx`, `D1 = [ih, x <= shift(u)] ++ Delta`:
    let mut g1 = Vec::with_capacity(ctx.len() + 1);
    g1.push(list_ty.clone());
    g1.extend_from_slice(ctx);

    let out_x = KTm::Out(Box::new(KTm::Var(0)));
    let eq_motive_sum = KFm::Imp(
        Box::new(KFm::Eq(unf_list.clone(), ktm_shift(&out_x), KTm::Var(0))),
        Box::new(kfm_shift(phi)),
    );
    let phi_motive_g2 = lift_fm_n(phi, 2);

    // ---- Nil branch in `g2_l = [u0:1, x:List] ++ ctx` ----
    let mut g2_l = Vec::with_capacity(g1.len() + 1);
    g2_l.push(Ty::One);
    g2_l.extend_from_slice(&g1);

    let eq_guard_l = KFm::Eq(
        unf_list.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Var(0))),
    );
    let p_nil_g2 = kproof_ren(&p_nil, &|i| i + 2, &|h| h + 3);
    let nil_eq_inl = KProof::EqSym(Box::new(prove_cong(
        &g2_l,
        &KTm::In(
            f_lst.clone(),
            Box::new(KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::Var(0),
        &KTm::Unit,
        KProof::Ax(KAxiom::D1One(KTm::Var(0))),
    )?));
    let inl_eq_out = prove_cong(
        &g2_l,
        &KTm::In(f_lst.clone(), Box::new(KTm::Var(0))),
        &KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Var(0))),
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let inl_eq_x = chain_eq(
        &KTm::In(
            f_lst.clone(),
            Box::new(KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::In(f_lst.clone(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inl_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let nil_eq_x = chain_eq(
        &nil_tm,
        &KTm::In(
            f_lst.clone(),
            Box::new(KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Var(0)))),
        ),
        nil_eq_inl,
        inl_eq_x,
    );
    let left_body = KProof::EqE(phi_motive_g2.clone(), Box::new(nil_eq_x), Box::new(p_nil_g2));
    let left_branch = KProof::ImpI(eq_guard_l, Box::new(left_body));

    // ---- Cons branch in `g2_r = [p:(elem * List), x:List] ++ ctx` ----
    let mut g2_r = Vec::with_capacity(g1.len() + 1);
    g2_r.push(prod_hl.clone());
    g2_r.extend_from_slice(&g1);

    let p_g2 = KTm::Var(0);
    let h_g2 = KTm::Fst(Box::new(p_g2.clone()));
    let t_g2 = KTm::Snd(Box::new(p_g2.clone()));
    let pair_ht = KTm::Pair(Box::new(h_g2.clone()), Box::new(t_g2.clone()));
    let inr_p = KTm::Inr(Ty::One, prod_hl.clone(), Box::new(p_g2.clone()));

    let eq_guard_r = KFm::Eq(
        unf_list.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        inr_p.clone(),
    );

    // 1. Prove `t <= Out(Var(1))`:
    let s2_ax = KProof::Ax(KAxiom::S2(t_g2.clone(), h_g2.clone(), t_g2.clone()));
    let t_refl = prove_sub_refl(&g2_r, &t_g2)?;
    let t_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2_ax))),
        Box::new(KProof::OrI2(
            KFm::Or(
                Box::new(KFm::Bot),
                Box::new(KFm::Sub(list_ty.clone(), elem_ty.clone(), t_g2.clone(), h_g2.clone())),
            ),
            Box::new(t_refl),
        )),
    );
    let eta_p_sym = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(p_g2.clone()))));
    let t_sub_p = KProof::EqE(
        KFm::Sub(list_ty.clone(), prod_hl.clone(), ktm_shift(&t_g2), KTm::Var(0)),
        Box::new(eta_p_sym.clone()),
        Box::new(t_sub_pair),
    );
    let s3r_ax = KProof::Ax(KAxiom::S3R(Ty::One, p_g2.clone(), p_g2.clone()));
    let p_refl = prove_sub_refl(&g2_r, &p_g2)?;
    let p_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r_ax))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(p_refl))),
    );
    let p_sub_out = KProof::EqE(
        KFm::Sub(prod_hl.clone(), unf_list, ktm_shift(&p_g2), KTm::Var(0)),
        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
        Box::new(p_sub_inr),
    );
    let t_sub_out = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(
            t_g2.clone(),
            p_g2.clone(),
            KTm::Out(Box::new(KTm::Var(1))),
        ))),
        Box::new(KProof::AndI(Box::new(t_sub_p), Box::new(p_sub_out))),
    );

    // 2. Instantiate IH at `t`, and Cons-step at `(h, t)`:
    let ih_inst_t = KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), t_g2.clone())),
        Box::new(t_sub_out),
    );
    let phi_t = kfm_ren(phi, &|i| if i == 0 { 0 } else { i + 3 });
    // Under `(t:List, h:elem) ++ g2_r`: original `0 -> 0` (t), `1 -> 1` (h), `j >= 2 -> j + 2` (ctx):
    let p_cons_g2r = kproof_ren(
        &p_cons_body,
        &|i| if i < 2 { i } else { i + 2 },
        &|h| if h == 0 { 0 } else { h + 3 },
    );
    let step_closed_g2r = KProof::ForallI(
        elem_ty.clone(),
        Box::new(KProof::ForallI(
            list_ty.clone(),
            Box::new(KProof::ImpI(phi_t, Box::new(p_cons_g2r))),
        )),
    );
    let step_h = KProof::ForallE(Box::new(step_closed_g2r), h_g2.clone());
    let step_ht = KProof::ForallE(Box::new(step_h), t_g2.clone());
    let phi_cons_ht = KProof::ImpE(Box::new(step_ht), Box::new(ih_inst_t));

    // 3. Prove `cons(h, t) = Var(1)` in `g2_r`:
    let cons_ht_g2 = crate::kernel::ktm_cons(elem_ty, h_g2, t_g2);
    let cons_eq_inr_p = prove_cong(
        &g2_r,
        &KTm::In(
            f_lst.clone(),
            Box::new(KTm::Inr(Ty::One, prod_hl, Box::new(KTm::Var(0)))),
        ),
        &pair_ht,
        &p_g2,
        eta_p_sym,
    )?;
    let inr_p_eq_out = prove_cong(
        &g2_r,
        &KTm::In(f_lst.clone(), Box::new(KTm::Var(0))),
        &inr_p,
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let inr_p_eq_x = chain_eq(
        &KTm::In(f_lst.clone(), Box::new(inr_p.clone())),
        &KTm::In(f_lst.clone(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inr_p_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let cons_eq_x = chain_eq(
        &cons_ht_g2,
        &KTm::In(f_lst, Box::new(inr_p)),
        cons_eq_inr_p,
        inr_p_eq_x,
    );
    let right_body = KProof::EqE(phi_motive_g2, Box::new(cons_eq_x), Box::new(phi_cons_ht));
    let right_branch = KProof::ImpI(eq_guard_r, Box::new(right_body));

    let cases_prf = KProof::SumCases {
        scrut: out_x.clone(),
        motive: eq_motive_sum,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    let phi_in_g1 = KProof::ImpE(Box::new(cases_prf), Box::new(KProof::EqI(out_x)));

    let ih_fm = crate::kernel::ind_hyp_ante(Mode::Intuitionistic, &list_ty, phi);
    let bnd_fm = KFm::Sub(list_ty.clone(), list_ty.clone(), KTm::Var(0), ktm_shift(u));
    let step_prf = KProof::ForallI(
        list_ty,
        Box::new(KProof::ImpI(
            bnd_fm,
            Box::new(KProof::ImpI(ih_fm, Box::new(phi_in_g1))),
        )),
    );
    let all_sub_phi = KProof::ImpE(Box::new(KProof::Ax(ind_ax)), Box::new(step_prf));
    let sub_refl_u = prove_sub_refl(ctx, u)?;
    Ok(KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(all_sub_phi), u.clone())),
        Box::new(sub_refl_u),
    ))
}

/// Pure `[muIPV]` structural induction on `PureTree = mu X. 1 + X * X`:
/// - `p_leaf` proves `phi[leaf]` in `(ctx, Delta)`.
/// - `p_node_body` proves `phi[node(Var(1), Var(0))]` in `([PureTree, PureTree] ++ ctx, [phi[r], phi[l]] ++ shift^2(Delta))`.
pub fn prove_pure_tree_ind(
    ctx: &[Ty],
    u: &KTm,
    phi: &KFm,
    p_leaf: KProof,
    p_node_body: KProof,
    max_fp: Option<Footprint>,
) -> Result<KProof, String> {
    let pt = ty_pure_tree();
    if infer_ktype(ctx, u).as_ref() != Some(&pt) {
        return Err("pure_tree_ind: target term does not have `PureTree` sort".to_string());
    }
    let f_pt = f_pure_tree();
    let unf_pt = unfold_mu(&f_pt);
    let prod_pt = Ty::prod(pt.clone(), pt.clone());
    let leaf_tm = KTm::In(
        f_pt.clone(),
        Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit))),
    );

    let ind_ax = select_constructive_ind_axiom(&pt, u, phi, max_fp)?;

    let mut g1 = Vec::with_capacity(ctx.len() + 1);
    g1.push(pt.clone());
    g1.extend_from_slice(ctx);

    let out_x = KTm::Out(Box::new(KTm::Var(0)));
    let eq_motive_sum = KFm::Imp(
        Box::new(KFm::Eq(unf_pt.clone(), ktm_shift(&out_x), KTm::Var(0))),
        Box::new(kfm_shift(phi)),
    );
    let phi_motive_g2 = lift_fm_n(phi, 2);

    // ---- Leaf branch in `g2_l = [u0:1, x:PureTree] ++ ctx` ----
    let mut g2_l = Vec::with_capacity(g1.len() + 1);
    g2_l.push(Ty::One);
    g2_l.extend_from_slice(&g1);

    let eq_guard_l = KFm::Eq(
        unf_pt.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Var(0))),
    );
    let p_leaf_g2 = kproof_ren(&p_leaf, &|i| i + 2, &|h| h + 3);
    let leaf_eq_inl = KProof::EqSym(Box::new(prove_cong(
        &g2_l,
        &KTm::In(
            f_pt.clone(),
            Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::Var(0),
        &KTm::Unit,
        KProof::Ax(KAxiom::D1One(KTm::Var(0))),
    )?));
    let inl_eq_out = prove_cong(
        &g2_l,
        &KTm::In(f_pt.clone(), Box::new(KTm::Var(0))),
        &KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Var(0))),
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let inl_eq_x = chain_eq(
        &KTm::In(
            f_pt.clone(),
            Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Var(0)))),
        ),
        &KTm::In(f_pt.clone(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inl_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let leaf_eq_x = chain_eq(
        &leaf_tm,
        &KTm::In(
            f_pt.clone(),
            Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Var(0)))),
        ),
        leaf_eq_inl,
        inl_eq_x,
    );
    let left_body = KProof::EqE(phi_motive_g2.clone(), Box::new(leaf_eq_x), Box::new(p_leaf_g2));
    let left_branch = KProof::ImpI(eq_guard_l, Box::new(left_body));

    // ---- Node branch in `g2_r = [p:(PT * PT), x:PureTree] ++ ctx` ----
    let mut g2_r = Vec::with_capacity(g1.len() + 1);
    g2_r.push(prod_pt.clone());
    g2_r.extend_from_slice(&g1);

    let p_g2 = KTm::Var(0);
    let l_g2 = KTm::Fst(Box::new(p_g2.clone()));
    let r_g2 = KTm::Snd(Box::new(p_g2.clone()));
    let pair_lr = KTm::Pair(Box::new(l_g2.clone()), Box::new(r_g2.clone()));
    let inr_p = KTm::Inr(Ty::One, prod_pt.clone(), Box::new(p_g2.clone()));

    let eq_guard_r = KFm::Eq(
        unf_pt.clone(),
        KTm::Out(Box::new(KTm::Var(1))),
        inr_p.clone(),
    );

    let eta_p_sym = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D2Eta(p_g2.clone()))));
    let s3r_ax = KProof::Ax(KAxiom::S3R(Ty::One, p_g2.clone(), p_g2.clone()));
    let p_refl = prove_sub_refl(&g2_r, &p_g2)?;
    let p_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r_ax))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(p_refl))),
    );
    let p_sub_out = KProof::EqE(
        KFm::Sub(prod_pt.clone(), unf_pt, ktm_shift(&p_g2), KTm::Var(0)),
        Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
        Box::new(p_sub_inr),
    );

    // 1a. `l_g2 <= Out(Var(1))`
    let s2_l = KProof::Ax(KAxiom::S2(l_g2.clone(), l_g2.clone(), r_g2.clone()));
    let l_refl = prove_sub_refl(&g2_r, &l_g2)?;
    let l_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2_l))),
        Box::new(KProof::OrI1(
            Box::new(KProof::OrI2(KFm::Bot, Box::new(l_refl))),
            KFm::Sub(pt.clone(), pt.clone(), l_g2.clone(), r_g2.clone()),
        )),
    );
    let l_sub_p = KProof::EqE(
        KFm::Sub(pt.clone(), prod_pt.clone(), ktm_shift(&l_g2), KTm::Var(0)),
        Box::new(eta_p_sym.clone()),
        Box::new(l_sub_pair),
    );
    let l_sub_out = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(
            l_g2.clone(),
            p_g2.clone(),
            KTm::Out(Box::new(KTm::Var(1))),
        ))),
        Box::new(KProof::AndI(Box::new(l_sub_p), Box::new(p_sub_out.clone()))),
    );

    // 1b. `r_g2 <= Out(Var(1))`
    let s2_r = KProof::Ax(KAxiom::S2(r_g2.clone(), l_g2.clone(), r_g2.clone()));
    let r_refl = prove_sub_refl(&g2_r, &r_g2)?;
    let r_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2_r))),
        Box::new(KProof::OrI2(
            KFm::Or(
                Box::new(KFm::Bot),
                Box::new(KFm::Sub(pt.clone(), pt.clone(), r_g2.clone(), l_g2.clone())),
            ),
            Box::new(r_refl),
        )),
    );
    let r_sub_p = KProof::EqE(
        KFm::Sub(pt.clone(), prod_pt.clone(), ktm_shift(&r_g2), KTm::Var(0)),
        Box::new(eta_p_sym.clone()),
        Box::new(r_sub_pair),
    );
    let r_sub_out = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(
            r_g2.clone(),
            p_g2.clone(),
            KTm::Out(Box::new(KTm::Var(1))),
        ))),
        Box::new(KProof::AndI(Box::new(r_sub_p), Box::new(p_sub_out))),
    );

    // 2. Instantiate IH at `l` and `r`, apply `p_node_body`:
    let ih_inst_l = KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), l_g2.clone())),
        Box::new(l_sub_out),
    );
    let ih_inst_r = KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(KProof::Hyp(1)), r_g2.clone())),
        Box::new(r_sub_out),
    );
    let phi_l = kfm_ren(phi, &|i| if i == 0 { 1 } else { i + 3 });
    let phi_r = kfm_ren(phi, &|i| if i == 0 { 0 } else { i + 3 });
    let p_node_g2r = kproof_ren(
        &p_node_body,
        &|i| if i < 2 { i } else { i + 2 },
        &|h| if h < 2 { h } else { h + 3 },
    );
    let step_closed_g2r = KProof::ForallI(
        pt.clone(),
        Box::new(KProof::ForallI(
            pt.clone(),
            Box::new(KProof::ImpI(
                phi_l,
                Box::new(KProof::ImpI(phi_r, Box::new(p_node_g2r))),
            )),
        )),
    );
    let step_l = KProof::ForallE(Box::new(step_closed_g2r), l_g2.clone());
    let step_lr = KProof::ForallE(Box::new(step_l), r_g2.clone());
    let step_ih_l = KProof::ImpE(Box::new(step_lr), Box::new(ih_inst_l));
    let phi_node_lr = KProof::ImpE(Box::new(step_ih_l), Box::new(ih_inst_r));

    // 3. Prove `node(l, r) = Var(1)` in `g2_r`:
    let node_lr_g2 = KTm::In(
        f_pt.clone(),
        Box::new(KTm::Inr(Ty::One, prod_pt.clone(), Box::new(pair_lr.clone()))),
    );
    let node_eq_inr_p = prove_cong(
        &g2_r,
        &KTm::In(
            f_pt.clone(),
            Box::new(KTm::Inr(Ty::One, prod_pt, Box::new(KTm::Var(0)))),
        ),
        &pair_lr,
        &p_g2,
        eta_p_sym,
    )?;
    let inr_p_eq_out = prove_cong(
        &g2_r,
        &KTm::In(f_pt.clone(), Box::new(KTm::Var(0))),
        &inr_p,
        &KTm::Out(Box::new(KTm::Var(1))),
        KProof::EqSym(Box::new(KProof::Hyp(0))),
    )?;
    let inr_p_eq_x = chain_eq(
        &KTm::In(f_pt.clone(), Box::new(inr_p.clone())),
        &KTm::In(f_pt.clone(), Box::new(KTm::Out(Box::new(KTm::Var(1))))),
        inr_p_eq_out,
        KProof::Ax(KAxiom::D4Eta(KTm::Var(1))),
    );
    let node_eq_x = chain_eq(
        &node_lr_g2,
        &KTm::In(f_pt, Box::new(inr_p)),
        node_eq_inr_p,
        inr_p_eq_x,
    );
    let right_body = KProof::EqE(phi_motive_g2, Box::new(node_eq_x), Box::new(phi_node_lr));
    let right_branch = KProof::ImpI(eq_guard_r, Box::new(right_body));

    let cases_prf = KProof::SumCases {
        scrut: out_x.clone(),
        motive: eq_motive_sum,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    let phi_in_g1 = KProof::ImpE(Box::new(cases_prf), Box::new(KProof::EqI(out_x)));

    let ih_fm = crate::kernel::ind_hyp_ante(Mode::Intuitionistic, &pt, phi);
    let bnd_fm = KFm::Sub(pt.clone(), pt.clone(), KTm::Var(0), ktm_shift(u));
    let step_prf = KProof::ForallI(
        pt,
        Box::new(KProof::ImpI(
            bnd_fm,
            Box::new(KProof::ImpI(ih_fm, Box::new(phi_in_g1))),
        )),
    );
    let forall_sub_phi = KProof::ImpE(Box::new(KProof::Ax(ind_ax)), Box::new(step_prf));
    let sub_refl_u = prove_sub_refl(ctx, u)?;
    Ok(KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(forall_sub_phi), u.clone())),
        Box::new(sub_refl_u),
    ))
}

/// Select general substructure induction axiom (supporting exact finite tiers as well as `[IS2]`/`[S2]` unions).
pub fn select_general_ind_axiom_with_spec(
    tau: &Ty,
    u: &KTm,
    phi: &KFm,
    hint: Option<(Mode, Option<IndTier>)>,
    max_budget: Option<(Mode, Option<IndTier>)>,
) -> Result<(Mode, KAxiom), String> {
    let target_mode = hint
        .map(|(m, _)| m)
        .or_else(|| {
            if is_delta0(phi) {
                Some(Mode::Intuitionistic)
            } else {
                max_budget.map(|(m, _)| m)
            }
        })
        .unwrap_or(Mode::Intuitionistic);

    if is_delta0(phi) {
        return Ok((
            target_mode,
            KAxiom::SubInd(target_mode, tau.clone(), u.clone(), phi.clone()),
        ));
    }

    let max_search = fm_quant_count(phi).max(8);
    let tier = match hint.or(max_budget) {
        Some((_, Some(IndTier::Delta0 | IndTier::Si2(0)))) => {
            return Err(
                "sub_ind formula is not Delta^sub_0 under Delta0 induction budget".to_string(),
            )
        }
        Some((_, Some(IndTier::Si2(i)))) => i,
        Some((_, None)) | None => max_search,
    };
    if target_mode == Mode::Intuitionistic {
        for i in 1..=tier {
            if is_sigma_prec_pos(i, phi) {
                return Ok((
                    Mode::Intuitionistic,
                    KAxiom::ISi2Ind(i, tau.clone(), u.clone(), phi.clone()),
                ));
            }
        }
        Err("sub_ind (Intuitionistic) requires Delta^sub_0 or Sigma^{prec,+}_i formula".to_string())
    } else {
        for i in 1..=tier {
            if is_sigma_prec(i, phi) {
                return Ok((
                    Mode::Classical,
                    KAxiom::Si2Ind(i, tau.clone(), u.clone(), phi.clone()),
                ));
            }
        }
        Err("sub_ind (Classical) requires Delta^sub_0 or Sigma^prec_i formula".to_string())
    }
}

/// Select general substructure induction axiom (supporting optional explicit classical/ISi2 tier).
pub fn select_general_ind_axiom(
    tau: &Ty,
    u: &KTm,
    phi: &KFm,
    hint_fp: Option<Footprint>,
    max_fp: Option<Footprint>,
) -> Result<(Mode, KAxiom), String> {
    select_general_ind_axiom_with_spec(
        tau,
        u,
        phi,
        hint_fp.map(|f| (f.mode, Some(f.tier))),
        max_fp.map(|f| (f.mode, Some(f.tier))),
    )
}

/// Wrap user body proof (in `[x:tau] ++ ctx`, with `[ih, x <= shift(u)] ++ shift(Delta)`)
/// using `SubInd` / `ISi2Ind` / `Si2Ind` and instantiate at `u` via `prove_sub_refl`.
pub fn prove_sub_ind(
    ctx: &[Ty],
    u: &KTm,
    phi: &KFm,
    ind_mode: Mode,
    ind_ax: KAxiom,
    body_prf: KProof,
) -> Result<KProof, String> {
    let tau = infer_ktype(ctx, u)
        .ok_or_else(|| "sub_ind: ill-typed bound term".to_string())?;
    let ih_fm = crate::kernel::ind_hyp_ante(ind_mode, &tau, phi);
    let bnd_fm = KFm::Sub(tau.clone(), tau.clone(), KTm::Var(0), ktm_shift(u));
    let step_prf = KProof::ForallI(
        tau,
        Box::new(KProof::ImpI(
            bnd_fm,
            Box::new(KProof::ImpI(ih_fm, Box::new(body_prf))),
        )),
    );
    let all_sub = KProof::ImpE(Box::new(KProof::Ax(ind_ax)), Box::new(step_prf));
    let refl = prove_sub_refl(ctx, u)?;
    Ok(KProof::ImpE(
        Box::new(KProof::ForallE(Box::new(all_sub), u.clone())),
        Box::new(refl),
    ))
}
