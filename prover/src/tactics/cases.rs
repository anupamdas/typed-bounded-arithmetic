//! Layer 3: Proof-producing algebraic pattern matching tactic `cases` across `Two`, `N1`,
//! `List(Elem)`, `PureTree`, `Sum`, `Prod`, and `Mu` (`[muIPV]`-only, valid on unbounded formulas).

use crate::kernel::{
    f_list, f_n1, f_pure_tree, kfm_ren, ktm_shift, ty_list, ty_n1, ty_pure_tree, ty_two,
    unfold_mu, KAxiom, KFm, KProof, KTm, Ty,
};
use crate::tactics::induct::kproof_ren;
use crate::tactics::simplify::prove_cong;

fn eq_trans(a: KProof, b: KProof) -> KProof {
    KProof::EqTrans(Box::new(a), Box::new(b))
}

/// Prove `goal` by `Prod(a, b)` eta-destruction (`scrut = (fst scrut, snd scrut)`).
/// `pair_handler : forall x:a, forall y:b, scrut = (x, y) -> goal[scrut := (x, y)]` in `(ctx, delta)`.
pub fn prove_cases_prod(
    scrut: &KTm,
    goal_abs: &KFm,
    pair_handler: KProof,
) -> KProof {
    let fst = KTm::Fst(Box::new(scrut.clone()));
    let snd = KTm::Snd(Box::new(scrut.clone()));
    let p_app = KProof::ForallE(
        Box::new(KProof::ForallE(Box::new(pair_handler), fst)),
        snd,
    );
    let p_eta = KProof::Ax(KAxiom::D2Eta(scrut.clone()));
    let p_goal_pair = KProof::ImpE(Box::new(p_app), Box::new(p_eta.clone()));
    KProof::EqE(
        goal_abs.clone(),
        Box::new(KProof::EqSym(Box::new(p_eta))),
        Box::new(p_goal_pair),
    )
}

/// Prove `goal` by `Mu(f_body)` eta-destruction (`scrut = in(out(scrut))`).
/// `in_handler : forall z:unfold(f_body), scrut = in(z) -> goal[scrut := in(z)]` in `(ctx, delta)`.
pub fn prove_cases_mu(scrut: &KTm, goal_abs: &KFm, in_handler: KProof) -> KProof {
    let out_s = KTm::Out(Box::new(scrut.clone()));
    let p_app = KProof::ForallE(Box::new(in_handler), out_s);
    let p_eta = KProof::Ax(KAxiom::D4Eta(scrut.clone())); // In(Out(scrut)) = scrut
    let p_goal_in = KProof::ImpE(
        Box::new(p_app),
        Box::new(KProof::EqSym(Box::new(p_eta.clone()))),
    );
    KProof::EqE(goal_abs.clone(), Box::new(p_eta), Box::new(p_goal_in))
}

/// Prove `goal` by `Sum(sig, tau)` `SumCases`.
/// `l_handler : forall x:sig, scrut = inl(x) -> goal[scrut := inl(x)]`
/// `r_handler : forall y:tau, scrut = inr(y) -> goal[scrut := inr(y)]`
pub fn prove_cases_sum(
    scrut: &KTm,
    sig: &Ty,
    tau: &Ty,
    goal: &KFm,
    goal_abs: &KFm,
    l_handler: KProof,
    r_handler: KProof,
) -> KProof {
    let sum_ty = Ty::sum(sig.clone(), tau.clone());
    let scrut_1 = ktm_shift(scrut);
    let motive = KFm::Imp(
        Box::new(KFm::Eq(sum_ty.clone(), scrut_1.clone(), KTm::Var(0))),
        Box::new(kfm_ren(goal, &|i| i + 1)),
    );
    let goal_abs_1 = kfm_ren(goal_abs, &|i| if i == 0 { 0 } else { i + 1 });

    let left_branch = {
        let eq_fm = KFm::Eq(
            sum_ty.clone(),
            scrut_1.clone(),
            KTm::Inl(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
        );
        let h_shifted = kproof_ren(&l_handler, &|i| i + 1, &|h| h + 1);
        let p_applied = KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(h_shifted), KTm::Var(0))),
            Box::new(KProof::Hyp(0)),
        );
        let p_body = KProof::EqE(
            goal_abs_1.clone(),
            Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
            Box::new(p_applied),
        );
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let right_branch = {
        let eq_fm = KFm::Eq(
            sum_ty.clone(),
            scrut_1,
            KTm::Inr(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
        );
        let h_shifted = kproof_ren(&r_handler, &|i| i + 1, &|h| h + 1);
        let p_applied = KProof::ImpE(
            Box::new(KProof::ForallE(Box::new(h_shifted), KTm::Var(0))),
            Box::new(KProof::Hyp(0)),
        );
        let p_body = KProof::EqE(
            goal_abs_1,
            Box::new(KProof::EqSym(Box::new(KProof::Hyp(0)))),
            Box::new(p_applied),
        );
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let cases_prf = KProof::SumCases {
        scrut: scrut.clone(),
        motive,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    KProof::ImpE(Box::new(cases_prf), Box::new(KProof::EqI(scrut.clone())))
}

/// Prove `goal` by `Two` boolean exhaustion (`ff` | `tt`).
/// `ff_handler : (scrut = ff) -> goal[scrut := ff]`
/// `tt_handler : (scrut = tt) -> goal[scrut := tt]`
pub fn prove_cases_two(
    ctx: &[Ty],
    scrut: &KTm,
    goal: &KFm,
    goal_abs: &KFm,
    ff_handler: KProof,
    tt_handler: KProof,
) -> Result<KProof, String> {
    let two = ty_two();
    let scrut_1 = ktm_shift(scrut);
    let mut ctx_1 = Vec::with_capacity(ctx.len() + 1);
    ctx_1.push(Ty::One);
    ctx_1.extend_from_slice(ctx);

    let motive = KFm::Imp(
        Box::new(KFm::Eq(two.clone(), scrut_1.clone(), KTm::Var(0))),
        Box::new(kfm_ren(goal, &|i| i + 1)),
    );
    let goal_abs_1 = kfm_ren(goal_abs, &|i| if i == 0 { 0 } else { i + 1 });

    let left_branch = {
        let eq_fm = KFm::Eq(
            two.clone(),
            scrut_1.clone(),
            KTm::Inl(Ty::One, Ty::One, Box::new(KTm::Var(0))),
        );
        let p_unit = KProof::Ax(KAxiom::D1One(KTm::Var(0)));
        let p_inl_ff = prove_cong(
            &ctx_1,
            &KTm::Inl(Ty::One, Ty::One, Box::new(KTm::Var(0))),
            &KTm::Var(0),
            &KTm::Unit,
            p_unit,
        )?;
        let p_eq_ff = eq_trans(KProof::Hyp(0), p_inl_ff);
        let h_shifted = kproof_ren(&ff_handler, &|i| i + 1, &|h| h + 1);
        let p_goal_ff = KProof::ImpE(Box::new(h_shifted), Box::new(p_eq_ff.clone()));
        let p_body = KProof::EqE(
            goal_abs_1.clone(),
            Box::new(KProof::EqSym(Box::new(p_eq_ff))),
            Box::new(p_goal_ff),
        );
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let right_branch = {
        let eq_fm = KFm::Eq(
            two,
            scrut_1,
            KTm::Inr(Ty::One, Ty::One, Box::new(KTm::Var(0))),
        );
        let p_unit = KProof::Ax(KAxiom::D1One(KTm::Var(0)));
        let p_inr_tt = prove_cong(
            &ctx_1,
            &KTm::Inr(Ty::One, Ty::One, Box::new(KTm::Var(0))),
            &KTm::Var(0),
            &KTm::Unit,
            p_unit,
        )?;
        let p_eq_tt = eq_trans(KProof::Hyp(0), p_inr_tt);
        let h_shifted = kproof_ren(&tt_handler, &|i| i + 1, &|h| h + 1);
        let p_goal_tt = KProof::ImpE(Box::new(h_shifted), Box::new(p_eq_tt.clone()));
        let p_body = KProof::EqE(
            goal_abs_1,
            Box::new(KProof::EqSym(Box::new(p_eq_tt))),
            Box::new(p_goal_tt),
        );
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let cases_prf = KProof::SumCases {
        scrut: scrut.clone(),
        motive,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    Ok(KProof::ImpE(
        Box::new(cases_prf),
        Box::new(KProof::EqI(scrut.clone())),
    ))
}

/// Shared helper for `N1`, `List(Elem)`, and `PureTree`: exhausts `out(scrut) : One + r_ty`
/// via `SumCases`, proving `scrut = base_ctor` in the left branch.
fn prove_cases_inductive_base_and_step<F>(
    ctx: &[Ty],
    scrut: &KTm,
    f_body: &Ty,
    r_ty: &Ty,
    goal: &KFm,
    goal_abs: &KFm,
    base_handler: KProof,
    build_right_body: F,
) -> Result<KProof, String>
where
    F: FnOnce(&[Ty], &KTm, &KFm) -> Result<KProof, String>,
{
    let unf_ty = unfold_mu(f_body);
    let scrut_1 = ktm_shift(scrut);
    let out_scrut = KTm::Out(Box::new(scrut.clone()));
    let out_scrut_1 = KTm::Out(Box::new(scrut_1.clone()));

    let motive = KFm::Imp(
        Box::new(KFm::Eq(unf_ty.clone(), out_scrut_1.clone(), KTm::Var(0))),
        Box::new(kfm_ren(goal, &|i| i + 1)),
    );
    let goal_abs_1 = kfm_ren(goal_abs, &|i| if i == 0 { 0 } else { i + 1 });

    let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
    ctx_l.push(Ty::One);
    ctx_l.extend_from_slice(ctx);

    let left_branch = {
        let inl_u = KTm::Inl(Ty::One, r_ty.clone(), Box::new(KTm::Var(0)));
        let eq_fm = KFm::Eq(unf_ty.clone(), out_scrut_1.clone(), inl_u);
        let p_unit = KProof::Ax(KAxiom::D1One(KTm::Var(0)));
        let p_inl_unit = prove_cong(
            &ctx_l,
            &KTm::Inl(Ty::One, r_ty.clone(), Box::new(KTm::Var(0))),
            &KTm::Var(0),
            &KTm::Unit,
            p_unit,
        )?;
        let p_out_eq = eq_trans(KProof::Hyp(0), p_inl_unit);
        let p_in_out = prove_cong(
            &ctx_l,
            &KTm::In(f_body.clone(), Box::new(KTm::Var(0))),
            &out_scrut_1,
            &KTm::Inl(Ty::One, r_ty.clone(), Box::new(KTm::Unit)),
            p_out_eq,
        )?;
        let p_eta = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(scrut_1.clone()))));
        let p_eq_base = eq_trans(p_eta, p_in_out);
        let h_shifted = kproof_ren(&base_handler, &|i| i + 1, &|h| h + 1);
        let p_goal_base = KProof::ImpE(Box::new(h_shifted), Box::new(p_eq_base.clone()));
        let p_body = KProof::EqE(
            goal_abs_1.clone(),
            Box::new(KProof::EqSym(Box::new(p_eq_base))),
            Box::new(p_goal_base),
        );
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
    ctx_r.push(r_ty.clone());
    ctx_r.extend_from_slice(ctx);

    let right_branch = {
        let inr_r = KTm::Inr(Ty::One, r_ty.clone(), Box::new(KTm::Var(0)));
        let eq_fm = KFm::Eq(unf_ty, out_scrut_1, inr_r);
        let p_body = build_right_body(&ctx_r, &scrut_1, &goal_abs_1)?;
        KProof::ImpI(eq_fm, Box::new(p_body))
    };

    let cases_prf = KProof::SumCases {
        scrut: out_scrut.clone(),
        motive,
        left_branch: Box::new(left_branch),
        right_branch: Box::new(right_branch),
    };
    Ok(KProof::ImpE(
        Box::new(cases_prf),
        Box::new(KProof::EqI(out_scrut)),
    ))
}

/// Prove `goal` by `N1` exhaustion (`zero` | `succ k`).
pub fn prove_cases_n1(
    ctx: &[Ty],
    scrut: &KTm,
    goal: &KFm,
    goal_abs: &KFm,
    zero_handler: KProof,
    succ_handler: KProof,
) -> Result<KProof, String> {
    let f = f_n1();
    let n1 = ty_n1();
    prove_cases_inductive_base_and_step(
        ctx,
        scrut,
        &f.clone(),
        &n1,
        goal,
        goal_abs,
        zero_handler,
        move |ctx_r, scrut_1, goal_abs_1| {
            let p_in = prove_cong(
                ctx_r,
                &KTm::In(f.clone(), Box::new(KTm::Var(0))),
                &KTm::Out(Box::new(scrut_1.clone())),
                &KTm::Inr(Ty::One, ty_n1(), Box::new(KTm::Var(0))),
                KProof::Hyp(0),
            )?;
            let p_eta = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(scrut_1.clone()))));
            let p_eq_succ = eq_trans(p_eta, p_in);
            let h_shifted = kproof_ren(&succ_handler, &|i| i + 1, &|h| h + 1);
            let p_app = KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(h_shifted), KTm::Var(0))),
                Box::new(p_eq_succ.clone()),
            );
            Ok(KProof::EqE(
                goal_abs_1.clone(),
                Box::new(KProof::EqSym(Box::new(p_eq_succ))),
                Box::new(p_app),
            ))
        },
    )
}

/// Prove `goal` by `List(elem_ty)` exhaustion (`nil` | `cons h t`).
pub fn prove_cases_list(
    ctx: &[Ty],
    elem_ty: &Ty,
    scrut: &KTm,
    goal: &KFm,
    goal_abs: &KFm,
    nil_handler: KProof,
    cons_handler: KProof,
) -> Result<KProof, String> {
    let f = f_list(elem_ty);
    let list_ty = ty_list(elem_ty);
    let prod_ty = Ty::prod(elem_ty.clone(), list_ty);
    prove_cases_inductive_base_and_step(
        ctx,
        scrut,
        &f.clone(),
        &prod_ty.clone(),
        goal,
        goal_abs,
        nil_handler,
        move |ctx_r, scrut_1, goal_abs_1| {
            let h_tm = KTm::Fst(Box::new(KTm::Var(0)));
            let t_tm = KTm::Snd(Box::new(KTm::Var(0)));
            let pair_tm = KTm::Pair(Box::new(h_tm.clone()), Box::new(t_tm.clone()));
            let p_pair_eta = KProof::Ax(KAxiom::D2Eta(KTm::Var(0)));
            let p_inr_eq = prove_cong(
                ctx_r,
                &KTm::Inr(Ty::One, prod_ty.clone(), Box::new(KTm::Var(0))),
                &KTm::Var(0),
                &pair_tm,
                p_pair_eta,
            )?;
            let p_out_eq = eq_trans(KProof::Hyp(0), p_inr_eq);
            let p_in = prove_cong(
                ctx_r,
                &KTm::In(f.clone(), Box::new(KTm::Var(0))),
                &KTm::Out(Box::new(scrut_1.clone())),
                &KTm::Inr(Ty::One, prod_ty, Box::new(pair_tm)),
                p_out_eq,
            )?;
            let p_eta = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(scrut_1.clone()))));
            let p_eq_cons = eq_trans(p_eta, p_in);
            let h_shifted = kproof_ren(&cons_handler, &|i| i + 1, &|h| h + 1);
            let p_app = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::ForallE(Box::new(h_shifted), h_tm)),
                    t_tm,
                )),
                Box::new(p_eq_cons.clone()),
            );
            Ok(KProof::EqE(
                goal_abs_1.clone(),
                Box::new(KProof::EqSym(Box::new(p_eq_cons))),
                Box::new(p_app),
            ))
        },
    )
}

/// Prove `goal` by `PureTree` exhaustion (`leaf` | `node l r`).
pub fn prove_cases_pure_tree(
    ctx: &[Ty],
    scrut: &KTm,
    goal: &KFm,
    goal_abs: &KFm,
    leaf_handler: KProof,
    node_handler: KProof,
) -> Result<KProof, String> {
    let f = f_pure_tree();
    let pt = ty_pure_tree();
    let prod_ty = Ty::prod(pt.clone(), pt);
    prove_cases_inductive_base_and_step(
        ctx,
        scrut,
        &f.clone(),
        &prod_ty.clone(),
        goal,
        goal_abs,
        leaf_handler,
        move |ctx_r, scrut_1, goal_abs_1| {
            let l_tm = KTm::Fst(Box::new(KTm::Var(0)));
            let r_tm = KTm::Snd(Box::new(KTm::Var(0)));
            let pair_tm = KTm::Pair(Box::new(l_tm.clone()), Box::new(r_tm.clone()));
            let p_pair_eta = KProof::Ax(KAxiom::D2Eta(KTm::Var(0)));
            let p_inr_eq = prove_cong(
                ctx_r,
                &KTm::Inr(Ty::One, prod_ty.clone(), Box::new(KTm::Var(0))),
                &KTm::Var(0),
                &pair_tm,
                p_pair_eta,
            )?;
            let p_out_eq = eq_trans(KProof::Hyp(0), p_inr_eq);
            let p_in = prove_cong(
                ctx_r,
                &KTm::In(f.clone(), Box::new(KTm::Var(0))),
                &KTm::Out(Box::new(scrut_1.clone())),
                &KTm::Inr(Ty::One, prod_ty, Box::new(pair_tm)),
                p_out_eq,
            )?;
            let p_eta = KProof::EqSym(Box::new(KProof::Ax(KAxiom::D4Eta(scrut_1.clone()))));
            let p_eq_node = eq_trans(p_eta, p_in);
            let h_shifted = kproof_ren(&node_handler, &|i| i + 1, &|h| h + 1);
            let p_app = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::ForallE(Box::new(h_shifted), l_tm)),
                    r_tm,
                )),
                Box::new(p_eq_node.clone()),
            );
            Ok(KProof::EqE(
                goal_abs_1.clone(),
                Box::new(KProof::EqSym(Box::new(p_eq_node))),
                Box::new(p_app),
            ))
        },
    )
}
