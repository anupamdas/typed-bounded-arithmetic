//! Proof-producing substructure reflexivity `t <=_{sigma, sigma} t` in `muIPV`.

use crate::kernel::{
    infer_ktype, is_closed, ktm_shift, unfold_mu, KAxiom, KFm, KProof, KTm, Ty,
};

/// Construct a `muIPV` proof of `Sub(sigma, sigma, tm, tm)` where `infer_ktype(ctx, tm) == Some(sigma)`.
///
/// Works under arbitrary hypothesis context `Delta` because the generated proof uses no `Hyp`.
pub fn prove_sub_refl(ctx: &[Ty], tm: &KTm) -> Result<KProof, String> {
    let sigma = infer_ktype(ctx, tm)
        .ok_or_else(|| "prove_sub_refl: term is ill-typed in context".to_string())?;
    if !is_closed(&sigma) {
        return Err("prove_sub_refl: inferred type must be closed".to_string());
    }
    let goal = KFm::Sub(sigma.clone(), sigma.clone(), tm.clone(), tm.clone());
    match &sigma {
        Ty::Zero => Ok(KProof::BotE(
            goal,
            Box::new(KProof::Ax(KAxiom::D1Zero(tm.clone()))),
        )),
        Ty::One => {
            let heq = KProof::Ax(KAxiom::D1One(tm.clone()));
            let s1 = KProof::Ax(KAxiom::S1(tm.clone()));
            let tm_sub_unit = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s1))),
                Box::new(heq.clone()),
            );
            let unit_eq_tm = KProof::EqSym(Box::new(heq));
            let motive = KFm::Sub(Ty::One, Ty::One, ktm_shift(tm), KTm::Var(0));
            Ok(KProof::EqE(motive, Box::new(unit_eq_tm), Box::new(tm_sub_unit)))
        }
        Ty::Sum(s1, s2) => {
            let s1 = (**s1).clone();
            let s2 = (**s2).clone();
            let sum_ty = Ty::sum(s1.clone(), s2.clone());
            let motive = KFm::Sub(sum_ty.clone(), sum_ty.clone(), KTm::Var(0), KTm::Var(0));

            let inl0 = KTm::Inl(s1.clone(), s2.clone(), Box::new(KTm::Var(0)));
            let s3l = KProof::Ax(KAxiom::S3L(s2.clone(), inl0.clone(), KTm::Var(0)));
            let or_l = KProof::OrI1(
                Box::new(KProof::EqI(inl0.clone())),
                KFm::Sub(sum_ty.clone(), s1, inl0, KTm::Var(0)),
            );
            let left_branch = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s3l))),
                Box::new(or_l),
            );

            let inr0 = KTm::Inr(sigma_left(&sum_ty), s2.clone(), Box::new(KTm::Var(0)));
            let s3r = KProof::Ax(KAxiom::S3R(sigma_left(&sum_ty), inr0.clone(), KTm::Var(0)));
            let or_r = KProof::OrI1(
                Box::new(KProof::EqI(inr0.clone())),
                KFm::Sub(sum_ty, s2, inr0, KTm::Var(0)),
            );
            let right_branch = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s3r))),
                Box::new(or_r),
            );

            Ok(KProof::SumCases {
                scrut: tm.clone(),
                motive,
                left_branch: Box::new(left_branch),
                right_branch: Box::new(right_branch),
            })
        }
        Ty::Prod(s1, s2) => {
            let s1 = (**s1).clone();
            let s2 = (**s2).clone();
            let prod_ty = Ty::prod(s1.clone(), s2.clone());
            let fst_tm = KTm::Fst(Box::new(tm.clone()));
            let snd_tm = KTm::Snd(Box::new(tm.clone()));
            let p = KTm::Pair(Box::new(fst_tm.clone()), Box::new(snd_tm.clone()));
            let heta = KProof::Ax(KAxiom::D2Eta(tm.clone()));
            let s2_ax = KProof::Ax(KAxiom::S2(p.clone(), fst_tm.clone(), snd_tm.clone()));
            let or_eq = KProof::OrI1(
                Box::new(KProof::OrI1(
                    Box::new(KProof::EqI(p.clone())),
                    KFm::Sub(prod_ty.clone(), s1, p.clone(), fst_tm),
                )),
                KFm::Sub(prod_ty.clone(), s2, p, snd_tm),
            );
            let hp_sub = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s2_ax))),
                Box::new(or_eq),
            );
            let p_eq_tm = KProof::EqSym(Box::new(heta));
            let motive = KFm::Sub(prod_ty.clone(), prod_ty, KTm::Var(0), KTm::Var(0));
            Ok(KProof::EqE(motive, Box::new(p_eq_tm), Box::new(hp_sub)))
        }
        Ty::Mu(f_body) => {
            let f_body = (**f_body).clone();
            let mu_ty = Ty::mu(f_body.clone());
            let out_tm = KTm::Out(Box::new(tm.clone()));
            let io = KTm::In(f_body.clone(), Box::new(out_tm.clone()));
            let heta = KProof::Ax(KAxiom::D4Eta(tm.clone()));
            let s4_ax = KProof::Ax(KAxiom::S4(f_body.clone(), io.clone(), out_tm.clone()));
            let or_eq = KProof::OrI1(
                Box::new(KProof::EqI(io.clone())),
                KFm::Sub(mu_ty.clone(), unfold_mu(&f_body), io, out_tm),
            );
            let hio_sub = KProof::ImpE(
                Box::new(KProof::AndE2(Box::new(s4_ax))),
                Box::new(or_eq),
            );
            let motive = KFm::Sub(mu_ty.clone(), mu_ty, KTm::Var(0), KTm::Var(0));
            Ok(KProof::EqE(motive, Box::new(heta), Box::new(hio_sub)))
        }
        Ty::Var(_) => Err("prove_sub_refl: free type variable in inferred sort".to_string()),
    }
}

fn sigma_left(sum_ty: &Ty) -> Ty {
    match sum_ty {
        Ty::Sum(s1, _) => (**s1).clone(),
        _ => unreachable!(),
    }
}
