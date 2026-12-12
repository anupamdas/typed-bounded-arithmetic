//! Kernel axioms (`kaxiom`), Natural Deduction certificates (`kproof`),
//! extraction-friendly macro expansion, and module verification matching `KernelChecker.v`.

use std::fmt;

use crate::kernel::footprint::{Footprint, Mode};
use crate::kernel::formulas::{
    check_kfm, is_delta0, is_sigma_prec, is_sigma_prec_pos, kfm_eq_erased, kfm_guard_eq, kfm_iff,
    kfm_inst_args, kfm_not, kfm_ren, kfm_shift, kfm_subst0, kfm_bexists_sub, sub_ind_fm, KFm,
};
use crate::kernel::terms::{
    infer_kbranches, infer_ktype, iter_step_cand, ktm_eq_erased, ktm_nat, ktm_ren, ktm_shift,
    ktm_subst0, ktm_succ, ktm_zero_n1, KTm,
};
use crate::kernel::types::{
    is_closed, list_ty_subst, ty_inst, ty_n1, ty_shift, ty_subst, ty_subst0, unfold_mu, up_ren,
    wf_ctx, wf_ty, Ctx, Ty,
};

/// Axiom certificate schema matching `KernelChecker.kaxiom` (all 37 constructors).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KAxiom {
    D1Zero(KTm),
    D1One(KTm),
    D2Fst(KTm, KTm),
    D2Snd(KTm, KTm),
    D2Eta(KTm),
    D3BetaL(Ty, KTm, KTm, KTm),
    D3BetaR(Ty, KTm, KTm, KTm),
    D3Disj(KTm, KTm),
    D3Exhaust(KTm),
    D4Beta(Ty, KTm),
    D4Eta(KTm),
    D5Var(Vec<Ty>, Vec<KTm>, usize, KTm),
    D5One(Vec<Ty>, Vec<KTm>),
    D5Prod(Ty, Ty, Vec<Ty>, Vec<KTm>, KTm, KTm),
    D5SumL(Ty, Ty, Vec<Ty>, Vec<KTm>, KTm),
    D5SumR(Ty, Ty, Vec<Ty>, Vec<KTm>, KTm),
    D5Mu(Ty, Vec<Ty>, Vec<KTm>, KTm),
    S1(KTm),
    S2(KTm, KTm, KTm),
    S3L(Ty, KTm, KTm),
    S3R(Ty, KTm, KTm),
    S4(Ty, KTm, KTm),
    S5Trans(KTm, KTm, KTm),
    S5NormMono(KTm, KTm),
    N1AddZero(KTm),
    N1AddSucc(KTm, KTm),
    N1MulZero(KTm),
    N1MulSucc(KTm, KTm),
    N2Unit,
    N2Pair(KTm, KTm),
    N2Inl(Ty, KTm),
    N2Inr(Ty, KTm),
    N2In(Ty, KTm),
    I1(Ty, Ty, KTm, KTm, KTm),
    SubInd(Mode, Ty, KTm, KFm),
    Si2Ind(usize, Ty, KTm, KFm),
    ISi2Ind(usize, Ty, KTm, KFm),
}

/// Proof certificate matching `KernelChecker.kproof` plus 3 lowering macros.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KProof {
    // 20 core `KernelChecker.kproof` constructors
    Ax(KAxiom),
    Hyp(usize),
    Lemma(usize, Vec<KTm>),
    TopI,
    BotE(KFm, Box<KProof>),
    AndI(Box<KProof>, Box<KProof>),
    AndE1(Box<KProof>),
    AndE2(Box<KProof>),
    OrI1(Box<KProof>, KFm),
    OrI2(KFm, Box<KProof>),
    OrE(Box<KProof>, Box<KProof>, Box<KProof>),
    ImpI(KFm, Box<KProof>),
    ImpE(Box<KProof>, Box<KProof>),
    ForallI(Ty, Box<KProof>),
    ForallE(Box<KProof>, KTm),
    ExistsI(Ty, KFm, KTm, Box<KProof>),
    ExistsE(KFm, Box<KProof>, Box<KProof>),
    EqI(KTm),
    EqE(KFm, Box<KProof>, Box<KProof>),
    Lem(KFm),
    // 3 extraction-friendly macros lowered cleanly into the 20 core constructors
    EqSym(Box<KProof>),
    EqTrans(Box<KProof>, Box<KProof>),
    SumCases {
        scrut: KTm,
        motive: KFm,
        left_branch: Box<KProof>,
        right_branch: Box<KProof>,
    },
}

/// Top-level theorem entry in a certificate module (`KernelChecker.kthm_entry`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KThmEntry {
    pub name: String,
    pub ctx: Ctx,
    pub goal: KFm,
    pub max_footprint: Option<Footprint>,
    pub proof: KProof,
}

/// Checked theorem record produced by `check_module`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedThm {
    pub name: String,
    pub ctx: Ctx,
    pub goal: KFm,
    pub actual_footprint: Footprint,
    pub exported_footprint: Footprint,
    pub expanded_proof: KProof,
}

/// Detailed verification error returned by the trusted kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelError {
    pub theorem: Option<String>,
    pub message: String,
}

impl KernelError {
    fn err<S: Into<String>>(msg: S) -> Self {
        Self {
            theorem: None,
            message: msg.into(),
        }
    }

    fn in_theorem(mut self, name: &str) -> Self {
        if self.theorem.is_none() {
            self.theorem = Some(name.to_string());
        }
        self
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.theorem {
            Some(name) => write!(f, "[theorem `{}`] {}", name, self.message),
            None => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for KernelError {}

#[derive(Debug, Clone)]
struct EnvEntry {
    ctx: Ctx,
    goal: KFm,
    fp: Footprint,
}

fn up_ty_list(alphas: &[Ty], i: usize) -> Ty {
    if i == 0 {
        Ty::Var(0)
    } else {
        ty_shift(&list_ty_subst(alphas, i - 1))
    }
}

/// Verify an axiom schema against `ctx` (`KernelChecker.check_kaxiom`).
pub fn check_kaxiom(ctx: &[Ty], ax: &KAxiom) -> Result<(KFm, Footprint), KernelError> {
    let base = Footprint::base();
    match ax {
        KAxiom::D1Zero(r) => match infer_ktype(ctx, r) {
            Some(Ty::Zero) => Ok((KFm::Bot, base)),
            _ => Err(KernelError::err("D1_Zero requires term of empty sort 0")),
        },
        KAxiom::D1One(r) => match infer_ktype(ctx, r) {
            Some(Ty::One) => Ok((KFm::Eq(Ty::One, r.clone(), KTm::Unit), base)),
            _ => Err(KernelError::err("D1_One requires term of unit sort 1")),
        },
        KAxiom::D2Fst(s, t) => {
            let sig = infer_ktype(ctx, s)
                .ok_or_else(|| KernelError::err("D2_Fst: ill-typed first component"))?;
            let _ = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("D2_Fst: ill-typed second component"))?;
            Ok((
                KFm::Eq(
                    sig,
                    KTm::Fst(Box::new(KTm::Pair(
                        Box::new(s.clone()),
                        Box::new(t.clone()),
                    ))),
                    s.clone(),
                ),
                base,
            ))
        }
        KAxiom::D2Snd(s, t) => {
            let _ = infer_ktype(ctx, s)
                .ok_or_else(|| KernelError::err("D2_Snd: ill-typed first component"))?;
            let tau = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("D2_Snd: ill-typed second component"))?;
            Ok((
                KFm::Eq(
                    tau,
                    KTm::Snd(Box::new(KTm::Pair(
                        Box::new(s.clone()),
                        Box::new(t.clone()),
                    ))),
                    t.clone(),
                ),
                base,
            ))
        }
        KAxiom::D2Eta(z) => match infer_ktype(ctx, z) {
            Some(Ty::Prod(sig, tau)) => {
                let prod_ty = Ty::prod(*sig, *tau);
                Ok((
                    KFm::Eq(
                        prod_ty,
                        z.clone(),
                        KTm::Pair(
                            Box::new(KTm::Fst(Box::new(z.clone()))),
                            Box::new(KTm::Snd(Box::new(z.clone()))),
                        ),
                    ),
                    base,
                ))
            }
            _ => Err(KernelError::err("D2_Eta requires term of product sort")),
        },
        KAxiom::D3BetaL(tau, s, u, v) => {
            if !is_closed(tau) {
                return Err(KernelError::err("D3_BetaL: tau must be closed"));
            }
            let sig = infer_ktype(ctx, s)
                .ok_or_else(|| KernelError::err("D3_BetaL: ill-typed scrutinee payload"))?;
            let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
            ctx_l.push(sig.clone());
            ctx_l.extend_from_slice(ctx);
            let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
            ctx_r.push(tau.clone());
            ctx_r.extend_from_slice(ctx);
            let rho1 = infer_ktype(&ctx_l, u)
                .ok_or_else(|| KernelError::err("D3_BetaL: ill-typed left branch"))?;
            let rho2 = infer_ktype(&ctx_r, v)
                .ok_or_else(|| KernelError::err("D3_BetaL: ill-typed right branch"))?;
            if rho1 != rho2 {
                return Err(KernelError::err("D3_BetaL: branch types differ"));
            }
            Ok((
                KFm::Eq(
                    rho1,
                    KTm::Case(
                        Box::new(KTm::Inl(sig, tau.clone(), Box::new(s.clone()))),
                        Box::new(u.clone()),
                        Box::new(v.clone()),
                    ),
                    ktm_subst0(s, u),
                ),
                base,
            ))
        }
        KAxiom::D3BetaR(sig, t, u, v) => {
            if !is_closed(sig) {
                return Err(KernelError::err("D3_BetaR: sig must be closed"));
            }
            let tau = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("D3_BetaR: ill-typed scrutinee payload"))?;
            let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
            ctx_l.push(sig.clone());
            ctx_l.extend_from_slice(ctx);
            let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
            ctx_r.push(tau.clone());
            ctx_r.extend_from_slice(ctx);
            let rho1 = infer_ktype(&ctx_l, u)
                .ok_or_else(|| KernelError::err("D3_BetaR: ill-typed left branch"))?;
            let rho2 = infer_ktype(&ctx_r, v)
                .ok_or_else(|| KernelError::err("D3_BetaR: ill-typed right branch"))?;
            if rho1 != rho2 {
                return Err(KernelError::err("D3_BetaR: branch types differ"));
            }
            Ok((
                KFm::Eq(
                    rho1,
                    KTm::Case(
                        Box::new(KTm::Inr(sig.clone(), tau, Box::new(t.clone()))),
                        Box::new(u.clone()),
                        Box::new(v.clone()),
                    ),
                    ktm_subst0(t, v),
                ),
                base,
            ))
        }
        KAxiom::D3Disj(x, y) => {
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("D3_Disj: ill-typed left term"))?;
            let tau = infer_ktype(ctx, y)
                .ok_or_else(|| KernelError::err("D3_Disj: ill-typed right term"))?;
            Ok((
                kfm_not(KFm::Eq(
                    Ty::sum(sig.clone(), tau.clone()),
                    KTm::Inl(sig.clone(), tau.clone(), Box::new(x.clone())),
                    KTm::Inr(sig, tau, Box::new(y.clone())),
                )),
                base,
            ))
        }
        KAxiom::D3Exhaust(z) => match infer_ktype(ctx, z) {
            Some(Ty::Sum(sig, tau)) => {
                let sum_ty = Ty::sum(*sig.clone(), *tau.clone());
                let lhs_ex = kfm_bexists_sub(
                    &sig,
                    &sum_ty,
                    z,
                    KFm::Eq(
                        sum_ty.clone(),
                        ktm_shift(z),
                        KTm::Inl(*sig.clone(), *tau.clone(), Box::new(KTm::Var(0))),
                    ),
                );
                let rhs_ex = kfm_bexists_sub(
                    &tau.clone(),
                    &sum_ty,
                    z,
                    KFm::Eq(
                        sum_ty.clone(),
                        ktm_shift(z),
                        KTm::Inr(*sig, *tau, Box::new(KTm::Var(0))),
                    ),
                );
                Ok((KFm::Or(Box::new(lhs_ex), Box::new(rhs_ex)), base))
            }
            _ => Err(KernelError::err("D3_Exhaust requires sum-sorted term")),
        },
        KAxiom::D4Beta(f_body, v) => {
            let mu_f = Ty::mu(f_body.clone());
            if !is_closed(&mu_f) {
                return Err(KernelError::err("D4_Beta: mu type must be closed"));
            }
            let unf = unfold_mu(f_body);
            let vt = infer_ktype(ctx, v)
                .ok_or_else(|| KernelError::err("D4_Beta: ill-typed payload"))?;
            if vt != unf {
                return Err(KernelError::err("D4_Beta: payload type does not match unfold(F)"));
            }
            Ok((
                KFm::Eq(
                    unf,
                    KTm::Out(Box::new(KTm::In(f_body.clone(), Box::new(v.clone())))),
                    v.clone(),
                ),
                base,
            ))
        }
        KAxiom::D4Eta(u) => match infer_ktype(ctx, u) {
            Some(Ty::Mu(f_body)) => {
                let mu_f = Ty::mu(*f_body.clone());
                Ok((
                    KFm::Eq(
                        mu_f,
                        KTm::In(*f_body, Box::new(KTm::Out(Box::new(u.clone())))),
                        u.clone(),
                    ),
                    base,
                ))
            }
            _ => Err(KernelError::err("D4_Eta requires mu-sorted term")),
        },
        KAxiom::D5Var(alphas, bs, i, v) => {
            if !alphas.iter().all(is_closed) {
                return Err(KernelError::err("D5_Var: alphas must be closed"));
            }
            let betas = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_Var: branch typing failed"))?;
            let ai = alphas
                .get(*i)
                .ok_or_else(|| KernelError::err("D5_Var: variable index out of range"))?;
            let bi = betas
                .get(*i)
                .ok_or_else(|| KernelError::err("D5_Var: branch output out of range"))?;
            let si = bs
                .get(*i)
                .ok_or_else(|| KernelError::err("D5_Var: branch term out of range"))?;
            let vt = infer_ktype(ctx, v)
                .ok_or_else(|| KernelError::err("D5_Var: ill-typed argument"))?;
            if &vt != ai {
                return Err(KernelError::err("D5_Var: argument type mismatch"));
            }
            Ok((
                KFm::Eq(
                    bi.clone(),
                    KTm::Map {
                        func_ty: Ty::Var(*i),
                        alphas: alphas.clone(),
                        arg: Box::new(v.clone()),
                        branches: bs.clone(),
                    },
                    ktm_subst0(v, si),
                ),
                base,
            ))
        }
        KAxiom::D5One(alphas, bs) => {
            if !alphas.iter().all(is_closed) {
                return Err(KernelError::err("D5_One: alphas must be closed"));
            }
            let _ = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_One: branch typing failed"))?;
            Ok((
                KFm::Eq(
                    Ty::One,
                    KTm::Map {
                        func_ty: Ty::One,
                        alphas: alphas.clone(),
                        arg: Box::new(KTm::Unit),
                        branches: bs.clone(),
                    },
                    KTm::Unit,
                ),
                base,
            ))
        }
        KAxiom::D5Prod(g1, g2, alphas, bs, v1, v2) => {
            if !(wf_ty(alphas.len(), g1) && wf_ty(alphas.len(), g2) && alphas.iter().all(is_closed))
            {
                return Err(KernelError::err("D5_Prod: invalid functor arity or non-closed alphas"));
            }
            let betas = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_Prod: branch typing failed"))?;
            let vt1 = infer_ktype(ctx, v1)
                .ok_or_else(|| KernelError::err("D5_Prod: ill-typed left value"))?;
            let vt2 = infer_ktype(ctx, v2)
                .ok_or_else(|| KernelError::err("D5_Prod: ill-typed right value"))?;
            if vt1 != ty_inst(alphas, g1) || vt2 != ty_inst(alphas, g2) {
                return Err(KernelError::err("D5_Prod: value types do not match functor"));
            }
            Ok((
                KFm::Eq(
                    Ty::prod(ty_inst(&betas, g1), ty_inst(&betas, g2)),
                    KTm::Map {
                        func_ty: Ty::prod(g1.clone(), g2.clone()),
                        alphas: alphas.clone(),
                        arg: Box::new(KTm::Pair(Box::new(v1.clone()), Box::new(v2.clone()))),
                        branches: bs.clone(),
                    },
                    KTm::Pair(
                        Box::new(KTm::Map {
                            func_ty: g1.clone(),
                            alphas: alphas.clone(),
                            arg: Box::new(v1.clone()),
                            branches: bs.clone(),
                        }),
                        Box::new(KTm::Map {
                            func_ty: g2.clone(),
                            alphas: alphas.clone(),
                            arg: Box::new(v2.clone()),
                            branches: bs.clone(),
                        }),
                    ),
                ),
                base,
            ))
        }
        KAxiom::D5SumL(g1, g2, alphas, bs, v1) => {
            if !(wf_ty(alphas.len(), g1) && wf_ty(alphas.len(), g2) && alphas.iter().all(is_closed))
            {
                return Err(KernelError::err("D5_SumL: invalid functor arity or non-closed alphas"));
            }
            let betas = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_SumL: branch typing failed"))?;
            let vt1 = infer_ktype(ctx, v1)
                .ok_or_else(|| KernelError::err("D5_SumL: ill-typed left value"))?;
            if vt1 != ty_inst(alphas, g1) {
                return Err(KernelError::err("D5_SumL: value type mismatch"));
            }
            let a1 = ty_inst(alphas, g1);
            let a2 = ty_inst(alphas, g2);
            let b1 = ty_inst(&betas, g1);
            let b2 = ty_inst(&betas, g2);
            Ok((
                KFm::Eq(
                    Ty::sum(b1.clone(), b2.clone()),
                    KTm::Map {
                        func_ty: Ty::sum(g1.clone(), g2.clone()),
                        alphas: alphas.clone(),
                        arg: Box::new(KTm::Inl(a1, a2, Box::new(v1.clone()))),
                        branches: bs.clone(),
                    },
                    KTm::Inl(
                        b1,
                        b2,
                        Box::new(KTm::Map {
                            func_ty: g1.clone(),
                            alphas: alphas.clone(),
                            arg: Box::new(v1.clone()),
                            branches: bs.clone(),
                        }),
                    ),
                ),
                base,
            ))
        }
        KAxiom::D5SumR(g1, g2, alphas, bs, v2) => {
            if !(wf_ty(alphas.len(), g1) && wf_ty(alphas.len(), g2) && alphas.iter().all(is_closed))
            {
                return Err(KernelError::err("D5_SumR: invalid functor arity or non-closed alphas"));
            }
            let betas = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_SumR: branch typing failed"))?;
            let vt2 = infer_ktype(ctx, v2)
                .ok_or_else(|| KernelError::err("D5_SumR: ill-typed right value"))?;
            if vt2 != ty_inst(alphas, g2) {
                return Err(KernelError::err("D5_SumR: value type mismatch"));
            }
            let a1 = ty_inst(alphas, g1);
            let a2 = ty_inst(alphas, g2);
            let b1 = ty_inst(&betas, g1);
            let b2 = ty_inst(&betas, g2);
            Ok((
                KFm::Eq(
                    Ty::sum(b1.clone(), b2.clone()),
                    KTm::Map {
                        func_ty: Ty::sum(g1.clone(), g2.clone()),
                        alphas: alphas.clone(),
                        arg: Box::new(KTm::Inr(a1, a2, Box::new(v2.clone()))),
                        branches: bs.clone(),
                    },
                    KTm::Inr(
                        b1,
                        b2,
                        Box::new(KTm::Map {
                            func_ty: g2.clone(),
                            alphas: alphas.clone(),
                            arg: Box::new(v2.clone()),
                            branches: bs.clone(),
                        }),
                    ),
                ),
                base,
            ))
        }
        KAxiom::D5Mu(h, alphas, bs, v) => {
            if !(wf_ty(alphas.len() + 1, h) && alphas.iter().all(is_closed)) {
                return Err(KernelError::err("D5_Mu: invalid functor arity or non-closed alphas"));
            }
            let betas = infer_kbranches(ctx, alphas, bs)
                .ok_or_else(|| KernelError::err("D5_Mu: branch typing failed"))?;
            let vt = infer_ktype(ctx, v)
                .ok_or_else(|| KernelError::err("D5_Mu: ill-typed payload"))?;
            let h_alpha = ty_subst(h, &|i| up_ty_list(alphas, i));
            let h_beta = ty_subst(h, &|i| up_ty_list(&betas, i));
            if vt != unfold_mu(&h_alpha) {
                return Err(KernelError::err("D5_Mu: value type mismatch with unfold(H[alphas])"));
            }
            let mu_h = Ty::mu(h.clone());
            let lifted_bs: Vec<KTm> = bs
                .iter()
                .map(|b| ktm_ren(b, &|i| up_ren(&|j| j + 1, i)))
                .collect();
            let rec_map = KTm::Map {
                func_ty: mu_h.clone(),
                alphas: alphas.clone(),
                arg: Box::new(KTm::Var(0)),
                branches: lifted_bs,
            };
            let mut outer_alphas = Vec::with_capacity(alphas.len() + 1);
            outer_alphas.push(ty_inst(alphas, &mu_h));
            outer_alphas.extend_from_slice(alphas);
            let mut outer_bs = Vec::with_capacity(bs.len() + 1);
            outer_bs.push(rec_map);
            outer_bs.extend_from_slice(bs);
            Ok((
                KFm::Eq(
                    ty_inst(&betas, &mu_h),
                    KTm::Map {
                        func_ty: mu_h,
                        alphas: alphas.clone(),
                        arg: Box::new(KTm::In(h_alpha, Box::new(v.clone()))),
                        branches: bs.clone(),
                    },
                    KTm::In(
                        h_beta,
                        Box::new(KTm::Map {
                            func_ty: h.clone(),
                            alphas: outer_alphas,
                            arg: Box::new(v.clone()),
                            branches: outer_bs,
                        }),
                    ),
                ),
                base,
            ))
        }
        KAxiom::S1(x) => {
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S1: ill-typed term"))?;
            Ok((
                kfm_iff(
                    KFm::Sub(sig.clone(), Ty::One, x.clone(), KTm::Unit),
                    kfm_guard_eq(&sig.clone(), &Ty::One, KFm::Eq(sig, x.clone(), KTm::Unit)),
                ),
                base,
            ))
        }
        KAxiom::S2(x, y1, y2) => {
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S2: ill-typed lhs"))?;
            let tau1 = infer_ktype(ctx, y1)
                .ok_or_else(|| KernelError::err("S2: ill-typed first component"))?;
            let tau2 = infer_ktype(ctx, y2)
                .ok_or_else(|| KernelError::err("S2: ill-typed second component"))?;
            let pair = KTm::Pair(Box::new(y1.clone()), Box::new(y2.clone()));
            let prod_ty = Ty::prod(tau1.clone(), tau2.clone());
            Ok((
                kfm_iff(
                    KFm::Sub(sig.clone(), prod_ty.clone(), x.clone(), pair.clone()),
                    KFm::Or(
                        Box::new(KFm::Or(
                            Box::new(kfm_guard_eq(
                                &sig,
                                &prod_ty,
                                KFm::Eq(sig.clone(), x.clone(), pair),
                            )),
                            Box::new(KFm::Sub(sig.clone(), tau1, x.clone(), y1.clone())),
                        )),
                        Box::new(KFm::Sub(sig, tau2, x.clone(), y2.clone())),
                    ),
                ),
                base,
            ))
        }
        KAxiom::S3L(tau2, x, y1) => {
            if !is_closed(tau2) {
                return Err(KernelError::err("S3_L: tau2 must be closed"));
            }
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S3_L: ill-typed lhs"))?;
            let tau1 = infer_ktype(ctx, y1)
                .ok_or_else(|| KernelError::err("S3_L: ill-typed payload"))?;
            let sum_ty = Ty::sum(tau1.clone(), tau2.clone());
            let inl = KTm::Inl(tau1.clone(), tau2.clone(), Box::new(y1.clone()));
            Ok((
                kfm_iff(
                    KFm::Sub(sig.clone(), sum_ty.clone(), x.clone(), inl.clone()),
                    KFm::Or(
                        Box::new(kfm_guard_eq(
                            &sig,
                            &sum_ty,
                            KFm::Eq(sig.clone(), x.clone(), inl),
                        )),
                        Box::new(KFm::Sub(sig, tau1, x.clone(), y1.clone())),
                    ),
                ),
                base,
            ))
        }
        KAxiom::S3R(tau1, x, y2) => {
            if !is_closed(tau1) {
                return Err(KernelError::err("S3_R: tau1 must be closed"));
            }
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S3_R: ill-typed lhs"))?;
            let tau2 = infer_ktype(ctx, y2)
                .ok_or_else(|| KernelError::err("S3_R: ill-typed payload"))?;
            let sum_ty = Ty::sum(tau1.clone(), tau2.clone());
            let inr = KTm::Inr(tau1.clone(), tau2.clone(), Box::new(y2.clone()));
            Ok((
                kfm_iff(
                    KFm::Sub(sig.clone(), sum_ty.clone(), x.clone(), inr.clone()),
                    KFm::Or(
                        Box::new(kfm_guard_eq(
                            &sig,
                            &sum_ty,
                            KFm::Eq(sig.clone(), x.clone(), inr),
                        )),
                        Box::new(KFm::Sub(sig, tau2, x.clone(), y2.clone())),
                    ),
                ),
                base,
            ))
        }
        KAxiom::S4(f_body, x, z) => {
            let mu_f = Ty::mu(f_body.clone());
            if !is_closed(&mu_f) {
                return Err(KernelError::err("S4: mu type must be closed"));
            }
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S4: ill-typed lhs"))?;
            let zt = infer_ktype(ctx, z)
                .ok_or_else(|| KernelError::err("S4: ill-typed rhs payload"))?;
            let unf = unfold_mu(f_body);
            if zt != unf {
                return Err(KernelError::err("S4: rhs payload does not match unfold(F)"));
            }
            let inf = KTm::In(f_body.clone(), Box::new(z.clone()));
            Ok((
                kfm_iff(
                    KFm::Sub(sig.clone(), mu_f.clone(), x.clone(), inf.clone()),
                    KFm::Or(
                        Box::new(kfm_guard_eq(
                            &sig,
                            &mu_f,
                            KFm::Eq(sig.clone(), x.clone(), inf),
                        )),
                        Box::new(KFm::Sub(sig, unf, x.clone(), z.clone())),
                    ),
                ),
                base,
            ))
        }
        KAxiom::S5Trans(x, y, z) => {
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S5_Trans: ill-typed x"))?;
            let rho = infer_ktype(ctx, y)
                .ok_or_else(|| KernelError::err("S5_Trans: ill-typed y"))?;
            let tau = infer_ktype(ctx, z)
                .ok_or_else(|| KernelError::err("S5_Trans: ill-typed z"))?;
            Ok((
                KFm::Imp(
                    Box::new(KFm::And(
                        Box::new(KFm::Sub(sig.clone(), rho.clone(), x.clone(), y.clone())),
                        Box::new(KFm::Sub(rho, tau.clone(), y.clone(), z.clone())),
                    )),
                    Box::new(KFm::Sub(sig, tau, x.clone(), z.clone())),
                ),
                base,
            ))
        }
        KAxiom::S5NormMono(x, y) => {
            let sig = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("S5_NormMono: ill-typed x"))?;
            let tau = infer_ktype(ctx, y)
                .ok_or_else(|| KernelError::err("S5_NormMono: ill-typed y"))?;
            let n1 = ty_n1();
            Ok((
                KFm::Imp(
                    Box::new(KFm::Sub(sig, tau, x.clone(), y.clone())),
                    Box::new(KFm::Sub(
                        n1.clone(),
                        n1,
                        KTm::Norm(Box::new(x.clone())),
                        KTm::Norm(Box::new(y.clone())),
                    )),
                ),
                base,
            ))
        }
        KAxiom::N1AddZero(n) => {
            let n1 = ty_n1();
            if infer_ktype(ctx, n).as_ref() != Some(&n1) {
                return Err(KernelError::err("N1_AddZero requires N1 term"));
            }
            Ok((
                KFm::Eq(
                    n1,
                    KTm::Add(Box::new(ktm_zero_n1()), Box::new(n.clone())),
                    n.clone(),
                ),
                base,
            ))
        }
        KAxiom::N1AddSucc(m, n) => {
            let n1 = ty_n1();
            if infer_ktype(ctx, m).as_ref() != Some(&n1)
                || infer_ktype(ctx, n).as_ref() != Some(&n1)
            {
                return Err(KernelError::err("N1_AddSucc requires N1 terms"));
            }
            Ok((
                KFm::Eq(
                    n1,
                    KTm::Add(Box::new(ktm_succ(m.clone())), Box::new(n.clone())),
                    ktm_succ(KTm::Add(Box::new(m.clone()), Box::new(n.clone()))),
                ),
                base,
            ))
        }
        KAxiom::N1MulZero(n) => {
            let n1 = ty_n1();
            if infer_ktype(ctx, n).as_ref() != Some(&n1) {
                return Err(KernelError::err("N1_MulZero requires N1 term"));
            }
            Ok((
                KFm::Eq(
                    n1,
                    KTm::Mul(Box::new(ktm_zero_n1()), Box::new(n.clone())),
                    ktm_zero_n1(),
                ),
                base,
            ))
        }
        KAxiom::N1MulSucc(m, n) => {
            let n1 = ty_n1();
            if infer_ktype(ctx, m).as_ref() != Some(&n1)
                || infer_ktype(ctx, n).as_ref() != Some(&n1)
            {
                return Err(KernelError::err("N1_MulSucc requires N1 terms"));
            }
            Ok((
                KFm::Eq(
                    n1,
                    KTm::Mul(Box::new(ktm_succ(m.clone())), Box::new(n.clone())),
                    KTm::Add(
                        Box::new(n.clone()),
                        Box::new(KTm::Mul(Box::new(m.clone()), Box::new(n.clone()))),
                    ),
                ),
                base,
            ))
        }
        KAxiom::N2Unit => Ok((
            KFm::Eq(
                ty_n1(),
                KTm::Norm(Box::new(KTm::Unit)),
                ktm_nat(1),
            ),
            base,
        )),
        KAxiom::N2Pair(x, y) => {
            let _ = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("N2_Pair: ill-typed x"))?;
            let _ = infer_ktype(ctx, y)
                .ok_or_else(|| KernelError::err("N2_Pair: ill-typed y"))?;
            Ok((
                KFm::Eq(
                    ty_n1(),
                    KTm::Norm(Box::new(KTm::Pair(
                        Box::new(x.clone()),
                        Box::new(y.clone()),
                    ))),
                    ktm_succ(KTm::Add(
                        Box::new(KTm::Norm(Box::new(x.clone()))),
                        Box::new(KTm::Norm(Box::new(y.clone()))),
                    )),
                ),
                base,
            ))
        }
        KAxiom::N2Inl(sig2, x) => {
            if !is_closed(sig2) {
                return Err(KernelError::err("N2_Inl: sig2 must be closed"));
            }
            let sig1 = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("N2_Inl: ill-typed x"))?;
            Ok((
                KFm::Eq(
                    ty_n1(),
                    KTm::Norm(Box::new(KTm::Inl(
                        sig1,
                        sig2.clone(),
                        Box::new(x.clone()),
                    ))),
                    ktm_succ(KTm::Norm(Box::new(x.clone()))),
                ),
                base,
            ))
        }
        KAxiom::N2Inr(sig1, x) => {
            if !is_closed(sig1) {
                return Err(KernelError::err("N2_Inr: sig1 must be closed"));
            }
            let sig2 = infer_ktype(ctx, x)
                .ok_or_else(|| KernelError::err("N2_Inr: ill-typed x"))?;
            Ok((
                KFm::Eq(
                    ty_n1(),
                    KTm::Norm(Box::new(KTm::Inr(
                        sig1.clone(),
                        sig2,
                        Box::new(x.clone()),
                    ))),
                    ktm_succ(KTm::Norm(Box::new(x.clone()))),
                ),
                base,
            ))
        }
        KAxiom::N2In(f_body, z) => {
            let mu_f = Ty::mu(f_body.clone());
            if !is_closed(&mu_f) {
                return Err(KernelError::err("N2_In: mu type must be closed"));
            }
            let zt = infer_ktype(ctx, z)
                .ok_or_else(|| KernelError::err("N2_In: ill-typed z"))?;
            if zt != unfold_mu(f_body) {
                return Err(KernelError::err("N2_In: z does not match unfold(F)"));
            }
            Ok((
                KFm::Eq(
                    ty_n1(),
                    KTm::Norm(Box::new(KTm::In(f_body.clone(), Box::new(z.clone())))),
                    ktm_succ(KTm::Norm(Box::new(z.clone()))),
                ),
                base,
            ))
        }
        KAxiom::I1(f_body, sig, v, t, b) => {
            let mu_f = Ty::mu(f_body.clone());
            if !(is_closed(&mu_f) && is_closed(sig)) {
                return Err(KernelError::err("I1: mu(F) and sig must be closed"));
            }
            let vt = infer_ktype(ctx, v)
                .ok_or_else(|| KernelError::err("I1: ill-typed scrutinee payload"))?;
            if vt != unfold_mu(f_body) {
                return Err(KernelError::err("I1: v does not match unfold(F)"));
            }
            let mut step_ctx = Vec::with_capacity(ctx.len() + 1);
            step_ctx.push(ty_subst0(sig, f_body));
            step_ctx.extend_from_slice(ctx);
            let ts = infer_ktype(&step_ctx, t)
                .ok_or_else(|| KernelError::err("I1: ill-typed step term"))?;
            let _ = infer_ktype(ctx, b)
                .ok_or_else(|| KernelError::err("I1: ill-typed bound term"))?;
            if ts != *sig {
                return Err(KernelError::err("I1: step term output type does not match sig"));
            }
            let cand = iter_step_cand(f_body, sig, v, t, b);
            let n1 = ty_n1();
            Ok((
                KFm::Imp(
                    Box::new(KFm::Sub(
                        n1.clone(),
                        n1,
                        KTm::Norm(Box::new(cand.clone())),
                        KTm::Norm(Box::new(b.clone())),
                    )),
                    Box::new(KFm::Eq(
                        sig.clone(),
                        KTm::Iter {
                            f_body: f_body.clone(),
                            target_ty: sig.clone(),
                            scrut: Box::new(KTm::In(f_body.clone(), Box::new(v.clone()))),
                            step: Box::new(t.clone()),
                            bound: Box::new(b.clone()),
                        },
                        cand,
                    )),
                ),
                base,
            ))
        }
        KAxiom::SubInd(ind_mode, tau, u, phi) => {
            if !is_closed(tau) {
                return Err(KernelError::err("SubInd: tau must be closed"));
            }
            let rho = infer_ktype(ctx, u)
                .ok_or_else(|| KernelError::err("SubInd: ill-typed bound u"))?;
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(tau.clone());
            ext.extend_from_slice(ctx);
            if !check_kfm(&ext, phi) {
                return Err(KernelError::err("SubInd: ill-typed induction formula"));
            }
            if !is_delta0(phi) {
                return Err(KernelError::err("SubInd: induction formula is not Delta^sub_0"));
            }
            Ok((sub_ind_fm(*ind_mode, tau, &rho, u, phi), base))
        }
        KAxiom::Si2Ind(i, tau, u, phi) => {
            if !is_closed(tau) {
                return Err(KernelError::err("Si2_Ind: tau must be closed"));
            }
            let rho = infer_ktype(ctx, u)
                .ok_or_else(|| KernelError::err("Si2_Ind: ill-typed bound u"))?;
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(tau.clone());
            ext.extend_from_slice(ctx);
            if !check_kfm(&ext, phi) {
                return Err(KernelError::err("Si2_Ind: ill-typed induction formula"));
            }
            if !is_sigma_prec(*i, phi) {
                return Err(KernelError::err(format!(
                    "Si2_Ind: induction formula is not Sigma^prec_{}",
                    i
                )));
            }
            Ok((
                sub_ind_fm(Mode::Classical, tau, &rho, u, phi),
                Footprint::mu_si2(*i),
            ))
        }
        KAxiom::ISi2Ind(i, tau, u, phi) => {
            if !is_closed(tau) {
                return Err(KernelError::err("ISi2_Ind: tau must be closed"));
            }
            let rho = infer_ktype(ctx, u)
                .ok_or_else(|| KernelError::err("ISi2_Ind: ill-typed bound u"))?;
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(tau.clone());
            ext.extend_from_slice(ctx);
            if !check_kfm(&ext, phi) {
                return Err(KernelError::err("ISi2_Ind: ill-typed induction formula"));
            }
            if !is_sigma_prec_pos(*i, phi) {
                return Err(KernelError::err(format!(
                    "ISi2_Ind: induction formula is not positive Sigma^{{prec,+}}_{}",
                    i
                )));
            }
            Ok((
                sub_ind_fm(Mode::Intuitionistic, tau, &rho, u, phi),
                Footprint::mu_isi2(*i),
            ))
        }
    }
}

fn check_kargs(ctx: &[Ty], args: &[KTm], ctx_lem: &[Ty]) -> bool {
    if args.len() != ctx_lem.len() {
        return false;
    }
    args.iter()
        .zip(ctx_lem.iter())
        .all(|(arg, sig)| infer_ktype(ctx, arg).as_ref() == Some(sig))
}

fn kproof_shift_hyps(depth: usize, by: usize, p: &KProof) -> KProof {
    match p {
        KProof::Ax(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) | KProof::Lemma(_, _) => {
            p.clone()
        }
        KProof::Hyp(idx) => {
            if *idx >= depth {
                KProof::Hyp(idx + by)
            } else {
                KProof::Hyp(*idx)
            }
        }
        KProof::BotE(phi, p0) => KProof::BotE(phi.clone(), Box::new(kproof_shift_hyps(depth, by, p0))),
        KProof::AndI(p1, p2) => KProof::AndI(
            Box::new(kproof_shift_hyps(depth, by, p1)),
            Box::new(kproof_shift_hyps(depth, by, p2)),
        ),
        KProof::AndE1(p0) => KProof::AndE1(Box::new(kproof_shift_hyps(depth, by, p0))),
        KProof::AndE2(p0) => KProof::AndE2(Box::new(kproof_shift_hyps(depth, by, p0))),
        KProof::OrI1(p0, psi) => KProof::OrI1(Box::new(kproof_shift_hyps(depth, by, p0)), psi.clone()),
        KProof::OrI2(phi, p0) => KProof::OrI2(phi.clone(), Box::new(kproof_shift_hyps(depth, by, p0))),
        KProof::OrE(por, pl, pr) => KProof::OrE(
            Box::new(kproof_shift_hyps(depth, by, por)),
            Box::new(kproof_shift_hyps(depth + 1, by, pl)),
            Box::new(kproof_shift_hyps(depth + 1, by, pr)),
        ),
        KProof::ImpI(phi, p0) => {
            KProof::ImpI(phi.clone(), Box::new(kproof_shift_hyps(depth + 1, by, p0)))
        }
        KProof::ImpE(pimp, parg) => KProof::ImpE(
            Box::new(kproof_shift_hyps(depth, by, pimp)),
            Box::new(kproof_shift_hyps(depth, by, parg)),
        ),
        KProof::ForallI(sig, p0) => {
            KProof::ForallI(sig.clone(), Box::new(kproof_shift_hyps(depth, by, p0)))
        }
        KProof::ForallE(p0, t) => {
            KProof::ForallE(Box::new(kproof_shift_hyps(depth, by, p0)), t.clone())
        }
        KProof::ExistsI(sig, phi, t, p0) => KProof::ExistsI(
            sig.clone(),
            phi.clone(),
            t.clone(),
            Box::new(kproof_shift_hyps(depth, by, p0)),
        ),
        KProof::ExistsE(psi, pex, pbody) => KProof::ExistsE(
            psi.clone(),
            Box::new(kproof_shift_hyps(depth, by, pex)),
            Box::new(kproof_shift_hyps(depth + 1, by, pbody)),
        ),
        KProof::EqE(phi, peq, psub) => KProof::EqE(
            phi.clone(),
            Box::new(kproof_shift_hyps(depth, by, peq)),
            Box::new(kproof_shift_hyps(depth, by, psub)),
        ),
        KProof::EqSym(p0) => KProof::EqSym(Box::new(kproof_shift_hyps(depth, by, p0))),
        KProof::EqTrans(p1, p2) => KProof::EqTrans(
            Box::new(kproof_shift_hyps(depth, by, p1)),
            Box::new(kproof_shift_hyps(depth, by, p2)),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(kproof_shift_hyps(depth, by, left_branch)),
            right_branch: Box::new(kproof_shift_hyps(depth, by, right_branch)),
        },
    }
}

fn lower_eq_sym(sig: Ty, s: KTm, p_core: KProof) -> KProof {
    let sym_motive = KFm::Eq(sig, KTm::Var(0), ktm_shift(&s));
    KProof::EqE(sym_motive, Box::new(p_core), Box::new(KProof::EqI(s)))
}

fn expand_and_synth(
    env: &[EnvEntry],
    ctx: &[Ty],
    delta: &[KFm],
    p: &KProof,
) -> Result<(KFm, Footprint, KProof), KernelError> {
    match p {
        KProof::Ax(ax) => {
            let (fm, fp) = check_kaxiom(ctx, ax)?;
            Ok((fm, fp, KProof::Ax(ax.clone())))
        }
        KProof::Hyp(idx) => {
            let psi = delta
                .get(*idx)
                .ok_or_else(|| KernelError::err(format!("Hyp index {} out of range", idx)))?;
            Ok((psi.clone(), Footprint::base(), KProof::Hyp(*idx)))
        }
        KProof::Lemma(lid, args) => {
            let lem = env
                .get(*lid)
                .ok_or_else(|| KernelError::err(format!("Lemma id {} out of range", lid)))?;
            if !check_kargs(ctx, args, &lem.ctx) {
                return Err(KernelError::err(format!(
                    "Lemma {} argument count or types mismatch",
                    lid
                )));
            }
            Ok((
                kfm_inst_args(args, &lem.goal),
                lem.fp,
                KProof::Lemma(*lid, args.clone()),
            ))
        }
        KProof::TopI => Ok((KFm::Top, Footprint::base(), KProof::TopI)),
        KProof::BotE(phi, p0) => {
            if !check_kfm(ctx, phi) {
                return Err(KernelError::err("BotE: ill-formed target formula"));
            }
            let (f0, fp0, core0) = expand_and_synth(env, ctx, delta, p0)?;
            if !kfm_eq_erased(&f0, &KFm::Bot) {
                return Err(KernelError::err("BotE: subproof does not prove bot"));
            }
            Ok((phi.clone(), fp0, KProof::BotE(phi.clone(), Box::new(core0))))
        }
        KProof::AndI(p1, p2) => {
            let (f1, fp1, c1) = expand_and_synth(env, ctx, delta, p1)?;
            let (f2, fp2, c2) = expand_and_synth(env, ctx, delta, p2)?;
            Ok((
                KFm::And(Box::new(f1), Box::new(f2)),
                fp1.join(fp2),
                KProof::AndI(Box::new(c1), Box::new(c2)),
            ))
        }
        KProof::AndE1(p0) => {
            let (f0, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            match f0 {
                KFm::And(a, _) => Ok((*a, fp0, KProof::AndE1(Box::new(c0)))),
                _ => Err(KernelError::err("AndE1: subproof does not prove conjunction")),
            }
        }
        KProof::AndE2(p0) => {
            let (f0, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            match f0 {
                KFm::And(_, b) => Ok((*b, fp0, KProof::AndE2(Box::new(c0)))),
                _ => Err(KernelError::err("AndE2: subproof does not prove conjunction")),
            }
        }
        KProof::OrI1(p0, psi) => {
            if !check_kfm(ctx, psi) {
                return Err(KernelError::err("OrI1: ill-formed right disjunct"));
            }
            let (f0, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            Ok((
                KFm::Or(Box::new(f0), Box::new(psi.clone())),
                fp0,
                KProof::OrI1(Box::new(c0), psi.clone()),
            ))
        }
        KProof::OrI2(phi, p0) => {
            if !check_kfm(ctx, phi) {
                return Err(KernelError::err("OrI2: ill-formed left disjunct"));
            }
            let (f0, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            Ok((
                KFm::Or(Box::new(phi.clone()), Box::new(f0)),
                fp0,
                KProof::OrI2(phi.clone(), Box::new(c0)),
            ))
        }
        KProof::OrE(por, pl, pr) => {
            let (for_fm, fp0, cor) = expand_and_synth(env, ctx, delta, por)?;
            let (phi, psi) = match for_fm {
                KFm::Or(a, b) => (*a, *b),
                _ => return Err(KernelError::err("OrE: major premise is not a disjunction")),
            };
            let mut del_l = Vec::with_capacity(delta.len() + 1);
            del_l.push(phi);
            del_l.extend_from_slice(delta);
            let mut del_r = Vec::with_capacity(delta.len() + 1);
            del_r.push(psi);
            del_r.extend_from_slice(delta);
            let (chi1, fp1, cl) = expand_and_synth(env, ctx, &del_l, pl)?;
            let (chi2, fp2, cr) = expand_and_synth(env, ctx, &del_r, pr)?;
            if !kfm_eq_erased(&chi1, &chi2) {
                return Err(KernelError::err("OrE: left and right branches yield different formulas"));
            }
            Ok((
                chi1,
                fp0.join(fp1.join(fp2)),
                KProof::OrE(Box::new(cor), Box::new(cl), Box::new(cr)),
            ))
        }
        KProof::ImpI(phi, p0) => {
            if !check_kfm(ctx, phi) {
                return Err(KernelError::err("ImpI: ill-formed antecedent"));
            }
            let mut del = Vec::with_capacity(delta.len() + 1);
            del.push(phi.clone());
            del.extend_from_slice(delta);
            let (psi, fp0, c0) = expand_and_synth(env, ctx, &del, p0)?;
            Ok((
                KFm::Imp(Box::new(phi.clone()), Box::new(psi)),
                fp0,
                KProof::ImpI(phi.clone(), Box::new(c0)),
            ))
        }
        KProof::ImpE(pimp, parg) => {
            let (fimp, fp1, cimp) = expand_and_synth(env, ctx, delta, pimp)?;
            let (a, b) = match fimp {
                KFm::Imp(a, b) => (*a, *b),
                _ => return Err(KernelError::err("ImpE: major premise is not an implication")),
            };
            let (a2, fp2, carg) = expand_and_synth(env, ctx, delta, parg)?;
            if !kfm_eq_erased(&a, &a2) {
                return Err(KernelError::err("ImpE: argument does not match implication antecedent"));
            }
            Ok((b, fp1.join(fp2), KProof::ImpE(Box::new(cimp), Box::new(carg))))
        }
        KProof::ForallI(sig, p0) => {
            if !is_closed(sig) {
                return Err(KernelError::err("ForallI: sort must be closed"));
            }
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let del_shift: Vec<KFm> = delta.iter().map(kfm_shift).collect();
            let (phi, fp0, c0) = expand_and_synth(env, &ext, &del_shift, p0)?;
            Ok((
                KFm::Forall(sig.clone(), Box::new(phi)),
                fp0,
                KProof::ForallI(sig.clone(), Box::new(c0)),
            ))
        }
        KProof::ForallE(p0, t) => {
            let (f0, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            let (sig, phi) = match f0 {
                KFm::Forall(s, body) => (s, *body),
                _ => return Err(KernelError::err("ForallE: premise is not universal")),
            };
            let sig2 = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("ForallE: ill-typed witness term"))?;
            if sig != sig2 {
                return Err(KernelError::err("ForallE: witness sort does not match quantifier sort"));
            }
            Ok((
                kfm_subst0(t, &phi),
                fp0,
                KProof::ForallE(Box::new(c0), t.clone()),
            ))
        }
        KProof::ExistsI(sig, phi, t, p0) => {
            if !is_closed(sig) {
                return Err(KernelError::err("ExistsI: sort must be closed"));
            }
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            if !check_kfm(&ext, phi) {
                return Err(KernelError::err("ExistsI: ill-formed predicate body"));
            }
            let sig2 = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("ExistsI: ill-typed witness term"))?;
            if sig != &sig2 {
                return Err(KernelError::err("ExistsI: witness sort mismatch"));
            }
            let (body_res, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            let expected = kfm_subst0(t, phi);
            if !kfm_eq_erased(&body_res, &expected) {
                return Err(KernelError::err(
                    "ExistsI: subproof does not match substituted predicate",
                ));
            }
            Ok((
                KFm::Exists(sig.clone(), Box::new(phi.clone())),
                fp0,
                KProof::ExistsI(sig.clone(), phi.clone(), t.clone(), Box::new(c0)),
            ))
        }
        KProof::ExistsE(psi, pex, pbody) => {
            if !check_kfm(ctx, psi) {
                return Err(KernelError::err("ExistsE: ill-formed target formula"));
            }
            let (fex, fp1, cex) = expand_and_synth(env, ctx, delta, pex)?;
            let (sig, phi) = match fex {
                KFm::Exists(s, body) => (s, *body),
                _ => return Err(KernelError::err("ExistsE: major premise is not existential")),
            };
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig);
            ext.extend_from_slice(ctx);
            let mut del_ext = Vec::with_capacity(delta.len() + 1);
            del_ext.push(phi);
            del_ext.extend(delta.iter().map(kfm_shift));
            let (body_res, fp2, cbody) = expand_and_synth(env, &ext, &del_ext, pbody)?;
            if !kfm_eq_erased(&body_res, &kfm_shift(psi)) {
                return Err(KernelError::err(
                    "ExistsE: body conclusion does not match shifted target",
                ));
            }
            Ok((
                psi.clone(),
                fp1.join(fp2),
                KProof::ExistsE(psi.clone(), Box::new(cex), Box::new(cbody)),
            ))
        }
        KProof::EqI(t) => {
            let sig = infer_ktype(ctx, t)
                .ok_or_else(|| KernelError::err("EqI: ill-typed term"))?;
            Ok((
                KFm::Eq(sig, t.clone(), t.clone()),
                Footprint::base(),
                KProof::EqI(t.clone()),
            ))
        }
        KProof::EqE(phi, peq, psub) => {
            let (feq, fp1, ceq) = expand_and_synth(env, ctx, delta, peq)?;
            let (sig, s, t) = match feq {
                KFm::Eq(sig, s, t) => (sig, s, t),
                _ => return Err(KernelError::err("EqE: first premise is not an equality")),
            };
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig);
            ext.extend_from_slice(ctx);
            if !check_kfm(&ext, phi) {
                return Err(KernelError::err("EqE: ill-formed substitution motive"));
            }
            let (sub_res, fp2, csub) = expand_and_synth(env, ctx, delta, psub)?;
            let expected = kfm_subst0(&s, phi);
            if !kfm_eq_erased(&sub_res, &expected) {
                return Err(KernelError::err(
                    "EqE: second premise does not match motive instantiated with lhs",
                ));
            }
            Ok((
                kfm_subst0(&t, phi),
                fp1.join(fp2),
                KProof::EqE(phi.clone(), Box::new(ceq), Box::new(csub)),
            ))
        }
        KProof::Lem(phi) => {
            if !check_kfm(ctx, phi) {
                return Err(KernelError::err("LEM: ill-formed formula"));
            }
            Ok((
                KFm::Or(Box::new(phi.clone()), Box::new(kfm_not(phi.clone()))),
                Footprint::mu_pv(),
                KProof::Lem(phi.clone()),
            ))
        }
        KProof::EqSym(p0) => {
            let (feq, fp0, c0) = expand_and_synth(env, ctx, delta, p0)?;
            let (sig, s, t) = match feq {
                KFm::Eq(sig, s, t) => (sig, s, t),
                _ => return Err(KernelError::err("EqSym: premise is not an equality")),
            };
            let sym_core = lower_eq_sym(sig.clone(), s.clone(), c0);
            Ok((KFm::Eq(sig, t, s), fp0, sym_core))
        }
        KProof::EqTrans(p1, p2) => {
            let (f1, fp1, c1) = expand_and_synth(env, ctx, delta, p1)?;
            let (sig1, s, t1) = match f1 {
                KFm::Eq(sig, s, t) => (sig, s, t),
                _ => return Err(KernelError::err("EqTrans: first premise is not an equality")),
            };
            let (f2, fp2, c2) = expand_and_synth(env, ctx, delta, p2)?;
            let (sig2, t2, u) = match f2 {
                KFm::Eq(sig, t, u) => (sig, t, u),
                _ => return Err(KernelError::err("EqTrans: second premise is not an equality")),
            };
            if sig1 != sig2 || !ktm_eq_erased(&t1, &t2) {
                return Err(KernelError::err("EqTrans: middle terms or sorts do not match"));
            }
            let trans_motive = KFm::Eq(sig1.clone(), ktm_shift(&s), KTm::Var(0));
            let trans_core = KProof::EqE(trans_motive, Box::new(c2), Box::new(c1));
            Ok((KFm::Eq(sig1, s, u), fp1.join(fp2), trans_core))
        }
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => {
            let (sig, tau) = match infer_ktype(ctx, scrut) {
                Some(Ty::Sum(sig, tau)) => (*sig, *tau),
                _ => {
                    return Err(KernelError::err(
                        "SumCases: scrutinee must have sum sort (sig + tau)",
                    ))
                }
            };
            let sum_ty = Ty::sum(sig.clone(), tau.clone());
            let mut motive_ctx = Vec::with_capacity(ctx.len() + 1);
            motive_ctx.push(sum_ty.clone());
            motive_ctx.extend_from_slice(ctx);
            if !check_kfm(&motive_ctx, motive) {
                return Err(KernelError::err("SumCases: ill-formed motive formula"));
            }
            let goal = kfm_subst0(scrut, motive);
            let motive_lifted = kfm_ren(motive, &|i| up_ren(&|j| j + 1, i));
            let delta_shifted: Vec<KFm> = delta.iter().map(kfm_shift).collect();

            // Left branch in `sig :: ctx` under `delta_shifted`.
            let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
            ctx_l.push(sig.clone());
            ctx_l.extend_from_slice(ctx);
            let (got_l, fp_l, left_core) = expand_and_synth(env, &ctx_l, &delta_shifted, left_branch)?;
            let exp_l = kfm_subst0(
                &KTm::Inl(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
                &motive_lifted,
            );
            if !kfm_eq_erased(&got_l, &exp_l) {
                return Err(KernelError::err(
                    "SumCases: left branch conclusion does not match motive[Inl(x)]",
                ));
            }

            // Right branch in `tau :: ctx` under `delta_shifted`.
            let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
            ctx_r.push(tau.clone());
            ctx_r.extend_from_slice(ctx);
            let (got_r, fp_r, right_core) =
                expand_and_synth(env, &ctx_r, &delta_shifted, right_branch)?;
            let exp_r = kfm_subst0(
                &KTm::Inr(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
                &motive_lifted,
            );
            if !kfm_eq_erased(&got_r, &exp_r) {
                return Err(KernelError::err(
                    "SumCases: right branch conclusion does not match motive[Inr(x)]",
                ));
            }

            // Assemble core proof via `D3Exhaust` + `OrE` + `ExistsE` + `EqSym` + `EqE`.
            let scrut_shift = ktm_shift(scrut);
            let p_eq_l = lower_eq_sym(
                sum_ty.clone(),
                scrut_shift.clone(),
                KProof::AndE2(Box::new(KProof::Hyp(0))),
            );
            let left_weak = kproof_shift_hyps(0, 2, &left_core);
            let body_l = KProof::EqE(
                motive_lifted.clone(),
                Box::new(p_eq_l),
                Box::new(left_weak),
            );
            let case_l = KProof::ExistsE(
                goal.clone(),
                Box::new(KProof::Hyp(0)),
                Box::new(body_l),
            );

            let p_eq_r = lower_eq_sym(
                sum_ty,
                scrut_shift,
                KProof::AndE2(Box::new(KProof::Hyp(0))),
            );
            let right_weak = kproof_shift_hyps(0, 2, &right_core);
            let body_r = KProof::EqE(
                motive_lifted,
                Box::new(p_eq_r),
                Box::new(right_weak),
            );
            let case_r = KProof::ExistsE(
                goal.clone(),
                Box::new(KProof::Hyp(0)),
                Box::new(body_r),
            );

            let p_exhaust = KProof::Ax(KAxiom::D3Exhaust(scrut.clone()));
            let core = KProof::OrE(Box::new(p_exhaust), Box::new(case_l), Box::new(case_r));
            Ok((goal, fp_l.join(fp_r), core))
        }
    }
}

/// Pure core synthesis rejecting any unexpanded macro nodes (`KernelChecker.synth_proof`).
fn synth_core_proof(
    env: &[EnvEntry],
    ctx: &[Ty],
    delta: &[KFm],
    p: &KProof,
) -> Result<(KFm, Footprint), KernelError> {
    match p {
        KProof::EqSym(_) | KProof::EqTrans(_, _) | KProof::SumCases { .. } => {
            Err(KernelError::err("internal error: unexpanded macro node in core proof"))
        }
        _ => {
            let (fm, fp, _) = expand_and_synth(env, ctx, delta, p)?;
            Ok((fm, fp))
        }
    }
}

/// Check a full sequence of theorem certificates in dependency order (`KernelChecker.check_module`).
pub fn check_module(entries: &[KThmEntry]) -> Result<Vec<CheckedThm>, KernelError> {
    let mut env: Vec<EnvEntry> = Vec::with_capacity(entries.len());
    let mut results = Vec::with_capacity(entries.len());

    for entry in entries {
        let res = (|| -> Result<CheckedThm, KernelError> {
            if !wf_ctx(&entry.ctx) {
                return Err(KernelError::err("context contains non-closed types"));
            }
            if !check_kfm(&entry.ctx, &entry.goal) {
                return Err(KernelError::err("goal formula is ill-typed in theorem context"));
            }
            let (res_phi, fp_actual, expanded_proof) =
                expand_and_synth(&env, &entry.ctx, &[], &entry.proof)?;
            let (core_phi, core_fp) = synth_core_proof(&env, &entry.ctx, &[], &expanded_proof)?;
            if !kfm_eq_erased(&res_phi, &core_phi) || fp_actual != core_fp {
                return Err(KernelError::err(
                    "internal error: macro-expanded core proof diverged",
                ));
            }
            if !kfm_eq_erased(&res_phi, &entry.goal) {
                return Err(KernelError::err(
                    "proof synthesizes a different formula than the declared goal",
                ));
            }
            let fp_exported = match entry.max_footprint {
                None => fp_actual,
                Some(budget) => {
                    if !fp_actual.le(budget) {
                        return Err(KernelError::err(format!(
                            "footprint budget exceeded: proof requires {}, budget allows {}",
                            fp_actual, budget
                        )));
                    }
                    budget
                }
            };
            Ok(CheckedThm {
                name: entry.name.clone(),
                ctx: entry.ctx.clone(),
                goal: entry.goal.clone(),
                actual_footprint: fp_actual,
                exported_footprint: fp_exported,
                expanded_proof,
            })
        })()
        .map_err(|e| e.in_theorem(&entry.name))?;

        env.push(EnvEntry {
            ctx: entry.ctx.clone(),
            goal: entry.goal.clone(),
            fp: res.exported_footprint,
        });
        results.push(res);
    }

    Ok(results)
}
