//! Layer 4: Compositional Gödel–Gentzen `\neg\neg`-translation from verified Layer 1
//! proofs (`CheckedThm::expanded_proof`) to constructive `CProof` (free of `Lem`).

use crate::kernel::footprint::{Footprint, IndTier, Mode};
use crate::kernel::formulas::{
    kfm_eq_erased, kfm_inst_args, kfm_not, kfm_ren, kfm_shift, kfm_subst0, sub_ind_fm, KFm,
};
use crate::kernel::proof::{check_kaxiom, CheckedThm, KAxiom, KProof};
use crate::kernel::terms::{infer_ktype, KTm};
use crate::kernel::types::{is_closed, up_ren, Ctx, Ty};

/// Axiom node in the constructive target calculus (`CProof`, no classical `Lem`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CAxiom {
    /// One of the 34 quantifier-free / universal / D3Exhaust base `muIPV` axioms.
    Base(KAxiom),
    /// Induction axiom (`SubInd`, `ISi2Ind(1)`, or `\neg\neg`-translated `Si2Ind(1)`).
    Ind {
        tier: usize,
        ind_mode: Mode,
        tau: Ty,
        u: KTm,
        orig_phi: KFm,
        tr_phi: KFm,
        is_neg_translated: bool,
    },
}

/// Constructive proof IR targeting Dialectica interpretation (0 `Lem` nodes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CProof {
    Ax(CAxiom),
    Hyp(usize),
    /// Reference to theorem `id` (with `neg_translated` flag matching whether lemma is `\neg\neg`-translated).
    Lemma {
        id: usize,
        args: Vec<KTm>,
        neg_translated: bool,
    },
    TopI,
    BotE(KFm, Box<CProof>),
    AndI(Box<CProof>, Box<CProof>),
    AndE1(Box<CProof>),
    AndE2(Box<CProof>),
    OrI1(Box<CProof>, KFm),
    OrI2(KFm, Box<CProof>),
    OrE(Box<CProof>, Box<CProof>, Box<CProof>),
    ImpI(KFm, Box<CProof>),
    ImpE(Box<CProof>, Box<CProof>),
    ForallI(Ty, Box<CProof>),
    ForallE(Box<CProof>, KTm),
    ExistsI(Ty, KFm, KTm, Box<CProof>),
    ExistsE(KFm, Box<CProof>, Box<CProof>),
    EqI(KTm),
    EqE(KFm, Box<CProof>, Box<CProof>),
}

/// Theorem signature table passed between module entries during `\neg\neg` translation & checking.
#[derive(Debug, Clone)]
pub struct CThmEntry {
    pub name: String,
    pub ctx: Ctx,
    pub orig_goal: KFm,
    pub target_goal: KFm,
    pub footprint: Footprint,
    pub is_neg_translated: bool,
    pub proof: CProof,
}

/// Standard Gödel–Gentzen double-negation formula translation `(-)^N`.
pub fn gg_neg_fm(fm: &KFm) -> KFm {
    match fm {
        KFm::Bot => KFm::Bot,
        KFm::Top => KFm::Top,
        KFm::Eq(s, a, b) => kfm_not(kfm_not(KFm::Eq(s.clone(), a.clone(), b.clone()))),
        KFm::Sub(s, t, a, b) => kfm_not(kfm_not(KFm::Sub(s.clone(), t.clone(), a.clone(), b.clone()))),
        KFm::And(a, b) => KFm::And(Box::new(gg_neg_fm(a)), Box::new(gg_neg_fm(b))),
        KFm::Imp(a, b) => KFm::Imp(Box::new(gg_neg_fm(a)), Box::new(gg_neg_fm(b))),
        KFm::Forall(s, a) => KFm::Forall(s.clone(), Box::new(gg_neg_fm(a))),
        KFm::Or(a, b) => kfm_not(kfm_not(KFm::Or(
            Box::new(gg_neg_fm(a)),
            Box::new(gg_neg_fm(b)),
        ))),
        KFm::Exists(s, a) => kfm_not(kfm_not(KFm::Exists(s.clone(), Box::new(gg_neg_fm(a))))),
    }
}

/// Shift hypothesis indices `>= cutoff` by `+delta_shift` inside a `CProof`.
pub fn cproof_ren_hyps(p: &CProof, cutoff: usize, delta_shift: usize) -> CProof {
    if delta_shift == 0 {
        return p.clone();
    }
    match p {
        CProof::Ax(ax) => CProof::Ax(ax.clone()),
        CProof::Hyp(h) => {
            if *h < cutoff {
                CProof::Hyp(*h)
            } else {
                CProof::Hyp(*h + delta_shift)
            }
        }
        CProof::Lemma {
            id,
            args,
            neg_translated,
        } => CProof::Lemma {
            id: *id,
            args: args.clone(),
            neg_translated: *neg_translated,
        },
        CProof::TopI => CProof::TopI,
        CProof::BotE(f, sub) => CProof::BotE(f.clone(), Box::new(cproof_ren_hyps(sub, cutoff, delta_shift))),
        CProof::AndI(a, b) => CProof::AndI(
            Box::new(cproof_ren_hyps(a, cutoff, delta_shift)),
            Box::new(cproof_ren_hyps(b, cutoff, delta_shift)),
        ),
        CProof::AndE1(a) => CProof::AndE1(Box::new(cproof_ren_hyps(a, cutoff, delta_shift))),
        CProof::AndE2(a) => CProof::AndE2(Box::new(cproof_ren_hyps(a, cutoff, delta_shift))),
        CProof::OrI1(a, f) => CProof::OrI1(Box::new(cproof_ren_hyps(a, cutoff, delta_shift)), f.clone()),
        CProof::OrI2(f, b) => CProof::OrI2(f.clone(), Box::new(cproof_ren_hyps(b, cutoff, delta_shift))),
        CProof::OrE(d, l, r) => CProof::OrE(
            Box::new(cproof_ren_hyps(d, cutoff, delta_shift)),
            Box::new(cproof_ren_hyps(l, cutoff + 1, delta_shift)),
            Box::new(cproof_ren_hyps(r, cutoff + 1, delta_shift)),
        ),
        CProof::ImpI(a, b) => {
            CProof::ImpI(a.clone(), Box::new(cproof_ren_hyps(b, cutoff + 1, delta_shift)))
        }
        CProof::ImpE(a, b) => CProof::ImpE(
            Box::new(cproof_ren_hyps(a, cutoff, delta_shift)),
            Box::new(cproof_ren_hyps(b, cutoff, delta_shift)),
        ),
        CProof::ForallI(t, b) => {
            CProof::ForallI(t.clone(), Box::new(cproof_ren_hyps(b, cutoff, delta_shift)))
        }
        CProof::ForallE(a, t) => {
            CProof::ForallE(Box::new(cproof_ren_hyps(a, cutoff, delta_shift)), t.clone())
        }
        CProof::ExistsI(t, f, w, b) => CProof::ExistsI(
            t.clone(),
            f.clone(),
            w.clone(),
            Box::new(cproof_ren_hyps(b, cutoff, delta_shift)),
        ),
        CProof::ExistsE(c, ex, body) => CProof::ExistsE(
            c.clone(),
            Box::new(cproof_ren_hyps(ex, cutoff, delta_shift)),
            Box::new(cproof_ren_hyps(body, cutoff + 1, delta_shift)),
        ),
        CProof::EqI(t) => CProof::EqI(t.clone()),
        CProof::EqE(m, peq, pb) => CProof::EqE(
            m.clone(),
            Box::new(cproof_ren_hyps(peq, cutoff, delta_shift)),
            Box::new(cproof_ren_hyps(pb, cutoff, delta_shift)),
        ),
    }
}

/// Given `p : A`, builds `~~A` using a closed combinator so `p` is never traversed or shifted.
fn nn_return(a: &KFm, p: CProof) -> CProof {
    let comb = CProof::ImpI(
        a.clone(),
        Box::new(CProof::ImpI(
            kfm_not(a.clone()),
            Box::new(CProof::ImpE(
                Box::new(CProof::Hyp(0)),
                Box::new(CProof::Hyp(1)),
            )),
        )),
    );
    CProof::ImpE(Box::new(comb), Box::new(p))
}

fn dne_translated_combinator(orig_fm: &KFm) -> CProof {
    let fm_n = gg_neg_fm(orig_fm);
    let fm_nn = kfm_not(kfm_not(fm_n.clone()));
    match orig_fm {
        KFm::Bot => CProof::ImpI(
            fm_nn,
            Box::new(CProof::ImpE(
                Box::new(CProof::Hyp(0)),
                Box::new(CProof::ImpI(KFm::Bot, Box::new(CProof::Hyp(0)))),
            )),
        ),
        KFm::Top => CProof::ImpI(fm_nn, Box::new(CProof::TopI)),
        KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) | KFm::Or(_, _) | KFm::Exists(_, _) => {
            let inner = match fm_n {
                KFm::Imp(lhs, _) => *lhs,
                _ => unreachable!(),
            };
            CProof::ImpI(
                fm_nn,
                Box::new(CProof::ImpI(
                    inner.clone(),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(1)),
                        Box::new(CProof::ImpI(
                            kfm_not(inner),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(0)),
                                Box::new(CProof::Hyp(1)),
                            )),
                        )),
                    )),
                )),
            )
        }
        KFm::And(a, b) => {
            let ca = dne_translated_combinator(a);
            let cb = dne_translated_combinator(b);
            let a_n = gg_neg_fm(a);
            let b_n = gg_neg_fm(b);
            let ab_n = KFm::And(Box::new(a_n.clone()), Box::new(b_n.clone()));
            let p_nna = CProof::ImpI(
                kfm_not(a_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(1)),
                    Box::new(CProof::ImpI(
                        ab_n.clone(),
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Hyp(1)),
                            Box::new(CProof::AndE1(Box::new(CProof::Hyp(0)))),
                        )),
                    )),
                )),
            );
            let p_nnb = CProof::ImpI(
                kfm_not(b_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(1)),
                    Box::new(CProof::ImpI(
                        ab_n,
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Hyp(1)),
                            Box::new(CProof::AndE2(Box::new(CProof::Hyp(0)))),
                        )),
                    )),
                )),
            );
            CProof::ImpI(
                fm_nn,
                Box::new(CProof::AndI(
                    Box::new(CProof::ImpE(Box::new(ca), Box::new(p_nna))),
                    Box::new(CProof::ImpE(Box::new(cb), Box::new(p_nnb))),
                )),
            )
        }
        KFm::Imp(a, b) => {
            let cb = dne_translated_combinator(b);
            let a_n = gg_neg_fm(a);
            let b_n = gg_neg_fm(b);
            let ab_n = KFm::Imp(Box::new(a_n.clone()), Box::new(b_n.clone()));
            let p_nnb = CProof::ImpI(
                kfm_not(b_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(2)),
                    Box::new(CProof::ImpI(
                        ab_n,
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Hyp(1)),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(0)),
                                Box::new(CProof::Hyp(2)),
                            )),
                        )),
                    )),
                )),
            );
            CProof::ImpI(
                fm_nn,
                Box::new(CProof::ImpI(
                    a_n,
                    Box::new(CProof::ImpE(Box::new(cb), Box::new(p_nnb))),
                )),
            )
        }
        KFm::Forall(sig, a) => {
            let ca = dne_translated_combinator(a);
            let a_n = gg_neg_fm(a);
            let all_n = KFm::Forall(sig.clone(), Box::new(a_n.clone()));
            let all_n_shifted = kfm_shift(&all_n);
            let p_nna_under_x = CProof::ImpI(
                kfm_not(a_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(1)),
                    Box::new(CProof::ImpI(
                        all_n_shifted,
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Hyp(1)),
                            Box::new(CProof::ForallE(
                                Box::new(CProof::Hyp(0)),
                                KTm::Var(0),
                            )),
                        )),
                    )),
                )),
            );
            CProof::ImpI(
                fm_nn,
                Box::new(CProof::ForallI(
                    sig.clone(),
                    Box::new(CProof::ImpE(Box::new(ca), Box::new(p_nna_under_x))),
                )),
            )
        }
    }
}

/// Intuitionistic proof of `~~(orig_fm^N) |- orig_fm^N`.
pub fn prove_dne_translated(orig_fm: &KFm, p_nn: CProof) -> CProof {
    CProof::ImpE(Box::new(dne_translated_combinator(orig_fm)), Box::new(p_nn))
}

/// Intuitionistic lift of `p_imp : A -> B` to `~~A -> ~~B`.
fn lift_atom_imp_nn(a: &KFm, b: &KFm, p_imp: CProof) -> CProof {
    let na = kfm_not(a.clone());
    let nb = kfm_not(b.clone());
    CProof::ImpI(
        kfm_not(na),
        Box::new(CProof::ImpI(
            nb,
            Box::new(CProof::ImpE(
                Box::new(CProof::Hyp(1)),
                Box::new(CProof::ImpI(
                    a.clone(),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(1)),
                        Box::new(CProof::ImpE(
                            Box::new(cproof_ren_hyps(&p_imp, 0, 3)),
                            Box::new(CProof::Hyp(0)),
                        )),
                    )),
                )),
            )),
        )),
    )
}

/// Constructive proof of `orig_fm -> gg_neg_fm(orig_fm)` when `orig_fm` is built from
/// `Bot`, `Eq`, `Sub`, `And`, `Or` (no `Imp`/`Forall`/`Exists` inside).
fn prove_pos_to_neg(fm: &KFm) -> Option<CProof> {
    match fm {
        KFm::Bot => Some(CProof::ImpI(KFm::Bot, Box::new(CProof::Hyp(0)))),
        KFm::Top => Some(CProof::ImpI(KFm::Top, Box::new(CProof::TopI))),
        KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => {
            Some(CProof::ImpI(fm.clone(), Box::new(nn_return(fm, CProof::Hyp(0)))))
        }
        KFm::And(a, b) => {
            let pa = prove_pos_to_neg(a)?;
            let pb = prove_pos_to_neg(b)?;
            let ab = KFm::And(a.clone(), b.clone());
            Some(CProof::ImpI(
                ab,
                Box::new(CProof::AndI(
                    Box::new(CProof::ImpE(
                        Box::new(pa),
                        Box::new(CProof::AndE1(Box::new(CProof::Hyp(0)))),
                    )),
                    Box::new(CProof::ImpE(
                        Box::new(pb),
                        Box::new(CProof::AndE2(Box::new(CProof::Hyp(0)))),
                    )),
                )),
            ))
        }
        KFm::Or(a, b) => {
            let pa = prove_pos_to_neg(a)?;
            let pb = prove_pos_to_neg(b)?;
            let an = gg_neg_fm(a);
            let bn = gg_neg_fm(b);
            let ab = KFm::Or(a.clone(), b.clone());
            let inner = CProof::OrE(
                Box::new(CProof::Hyp(0)),
                Box::new(CProof::OrI1(
                    Box::new(CProof::ImpE(Box::new(pa), Box::new(CProof::Hyp(0)))),
                    bn,
                )),
                Box::new(CProof::OrI2(
                    an,
                    Box::new(CProof::ImpE(Box::new(pb), Box::new(CProof::Hyp(0)))),
                )),
            );
            Some(CProof::ImpI(ab, Box::new(nn_return(&KFm::Or(Box::new(gg_neg_fm(a)), Box::new(gg_neg_fm(b))), inner))))
        }
        _ => None,
    }
}

/// Constructive proof of `gg_neg_fm(fm) -> ~(~fm)` when `fm` is built from `Bot`, `Eq`, `Sub`, `Or` (e.g. `S2`/`S3`/`S4` RHS).
fn prove_disj_neg_to_nn_orig(fm: &KFm) -> Option<CProof> {
    let fm_n = gg_neg_fm(fm);
    match fm {
        KFm::Bot => {
            // Bot -> ~~Bot: ImpI(Bot, BotE(~~Bot, Hyp(0)))
            Some(CProof::ImpI(
                KFm::Bot,
                Box::new(CProof::BotE(
                    kfm_not(kfm_not(KFm::Bot)),
                    Box::new(CProof::Hyp(0)),
                )),
            ))
        }
        KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => Some(CProof::ImpI(fm_n, Box::new(CProof::Hyp(0)))),
        KFm::Or(a, b) => {
            // `fm_n` is `~~Or(a^N, b^N)`; target is `~~Or(a, b)`.
            // Given `fm_n` (`Hyp(1)`) and `~Or(a, b)` (`Hyp(0)`):
            // unwrap `fm_n` against `Or(a^N, b^N)`:
            // left `a^N` -> apply `pa : a^N -> ~~a` -> apply to `~a` via `~Or(a,b)` -> `Bot`!
            let pa = prove_disj_neg_to_nn_orig(a)?;
            let pb = prove_disj_neg_to_nn_orig(b)?;
            let an = gg_neg_fm(a);
            let bn = gg_neg_fm(b);
            let or_ab = KFm::Or(a.clone(), b.clone());
            let or_n = KFm::Or(Box::new(an), Box::new(bn));
            let l_branch = CProof::ImpE(
                Box::new(CProof::ImpE(Box::new(cproof_ren_hyps(&pa, 0, 3)), Box::new(CProof::Hyp(0)))),
                Box::new(CProof::ImpI(
                    (**a).clone(),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(3)),
                        Box::new(CProof::OrI1(Box::new(CProof::Hyp(0)), (**b).clone())),
                    )),
                )),
            );
            let r_branch = CProof::ImpE(
                Box::new(CProof::ImpE(Box::new(cproof_ren_hyps(&pb, 0, 3)), Box::new(CProof::Hyp(0)))),
                Box::new(CProof::ImpI(
                    (**b).clone(),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(3)),
                        Box::new(CProof::OrI2((**a).clone(), Box::new(CProof::Hyp(0)))),
                    )),
                )),
            );
            Some(CProof::ImpI(
                fm_n,
                Box::new(CProof::ImpI(
                    kfm_not(or_ab),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(1)),
                        Box::new(CProof::ImpI(
                            or_n,
                            Box::new(CProof::OrE(
                                Box::new(CProof::Hyp(0)),
                                Box::new(l_branch),
                                Box::new(r_branch),
                            )),
                        )),
                    )),
                )),
            ))
        }
        _ => None,
    }
}

/// Constructively translate a Layer 1 `KAxiom` to its `\neg\neg`-translated formula `gg_neg_fm(ax_fm)`.
fn neg_translate_kaxiom(ctx: &[Ty], ax: &KAxiom) -> Result<CProof, String> {
    let (ax_fm, _) = check_kaxiom(ctx, ax).map_err(|e| e.message)?;
    match ax {
        KAxiom::SubInd(ind_mode, tau, u, phi) => Ok(CProof::Ax(CAxiom::Ind {
            tier: 0,
            ind_mode: *ind_mode,
            tau: tau.clone(),
            u: u.clone(),
            orig_phi: phi.clone(),
            tr_phi: gg_neg_fm(phi),
            is_neg_translated: true,
        })),
        KAxiom::ISi2Ind(tier, tau, u, phi) | KAxiom::Si2Ind(tier, tau, u, phi) => {
            if *tier >= 2 {
                return Err(format!(
                    "Sigma^prec_{} induction (`{:?}`) exceeds polynomial-time S12 bound (tier <= 1 required)",
                    tier, ax
                ));
            }
            let ind_mode = match ax {
                KAxiom::ISi2Ind(_, _, _, _) => Mode::Intuitionistic,
                _ => Mode::Classical,
            };
            Ok(CProof::Ax(CAxiom::Ind {
                tier: *tier,
                ind_mode,
                tau: tau.clone(),
                u: u.clone(),
                orig_phi: phi.clone(),
                tr_phi: gg_neg_fm(phi),
                is_neg_translated: true,
            }))
        }
        KAxiom::D1Zero(_) => Ok(CProof::Ax(CAxiom::Base(ax.clone()))),
        KAxiom::D1One(_)
        | KAxiom::D2Fst(_, _)
        | KAxiom::D2Snd(_, _)
        | KAxiom::D2Eta(_)
        | KAxiom::D3BetaL(_, _, _, _)
        | KAxiom::D3BetaR(_, _, _, _)
        | KAxiom::D4Beta(_, _)
        | KAxiom::D4Eta(_)
        | KAxiom::D5Var(_, _, _, _)
        | KAxiom::D5One(_, _)
        | KAxiom::D5Prod(_, _, _, _, _, _)
        | KAxiom::D5SumL(_, _, _, _, _)
        | KAxiom::D5SumR(_, _, _, _, _)
        | KAxiom::D5Mu(_, _, _, _)
        | KAxiom::N1AddZero(_)
        | KAxiom::N1AddSucc(_, _)
        | KAxiom::N1MulZero(_)
        | KAxiom::N1MulSucc(_, _)
        | KAxiom::N2Unit
        | KAxiom::N2Pair(_, _)
        | KAxiom::N2Inl(_, _)
        | KAxiom::N2Inr(_, _)
        | KAxiom::N2In(_, _) => Ok(nn_return(&ax_fm, CProof::Ax(CAxiom::Base(ax.clone())))),
        KAxiom::D3Disj(_, _) => {
            let eq_fm = match &ax_fm {
                KFm::Imp(a, _) => (**a).clone(),
                _ => unreachable!(),
            };
            Ok(CProof::ImpI(
                kfm_not(kfm_not(eq_fm.clone())),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(0)),
                    Box::new(CProof::ImpI(
                        eq_fm,
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Ax(CAxiom::Base(ax.clone()))),
                            Box::new(CProof::Hyp(0)),
                        )),
                    )),
                )),
            ))
        }
        KAxiom::D3Exhaust(_) => {
            let (l_ex, r_ex) = match &ax_fm {
                KFm::Or(l, r) => ((**l).clone(), (**r).clone()),
                _ => unreachable!(),
            };
            let (sig, l_body) = match &l_ex {
                KFm::Exists(s, b) => (s.clone(), (**b).clone()),
                _ => unreachable!(),
            };
            let (tau, r_body) = match &r_ex {
                KFm::Exists(s, b) => (s.clone(), (**b).clone()),
                _ => unreachable!(),
            };
            let p_l = prove_pos_to_neg(&l_body)
                .ok_or_else(|| "internal error translating D3Exhaust left body".to_string())?;
            let p_r = prove_pos_to_neg(&r_body)
                .ok_or_else(|| "internal error translating D3Exhaust right body".to_string())?;
            let l_ex_n = gg_neg_fm(&l_ex);
            let r_ex_n = gg_neg_fm(&r_ex);
            let l_body_lifted = kfm_ren(&l_body, &|i| up_ren(&|j| j + 1, i));
            let r_body_lifted = kfm_ren(&r_body, &|i| up_ren(&|j| j + 1, i));
            let l_ex_inner = KFm::Exists(sig.clone(), Box::new(gg_neg_fm(&l_body_lifted)));
            let r_ex_inner = KFm::Exists(tau.clone(), Box::new(gg_neg_fm(&r_body_lifted)));
            let l_branch = CProof::ExistsE(
                l_ex_n.clone(),
                Box::new(CProof::Hyp(0)),
                Box::new(nn_return(
                    &l_ex_inner,
                    CProof::ExistsI(
                        sig,
                        gg_neg_fm(&l_body_lifted),
                        KTm::Var(0),
                        Box::new(CProof::ImpE(Box::new(p_l), Box::new(CProof::Hyp(0)))),
                    ),
                )),
            );
            let r_branch = CProof::ExistsE(
                r_ex_n.clone(),
                Box::new(CProof::Hyp(0)),
                Box::new(nn_return(
                    &r_ex_inner,
                    CProof::ExistsI(
                        tau,
                        gg_neg_fm(&r_body_lifted),
                        KTm::Var(0),
                        Box::new(CProof::ImpE(Box::new(p_r), Box::new(CProof::Hyp(0)))),
                    ),
                )),
            );
            let inner = CProof::OrE(
                Box::new(CProof::Ax(CAxiom::Base(ax.clone()))),
                Box::new(CProof::OrI1(Box::new(l_branch), r_ex_n)),
                Box::new(CProof::OrI2(l_ex_n, Box::new(r_branch))),
            );
            Ok(nn_return(&KFm::Or(Box::new(gg_neg_fm(&l_ex)), Box::new(gg_neg_fm(&r_ex))), inner))
        }
        KAxiom::S5NormMono(_, _) | KAxiom::I1(_, _, _, _, _) => {
            let (a, b) = match &ax_fm {
                KFm::Imp(a, b) => ((**a).clone(), (**b).clone()),
                _ => unreachable!(),
            };
            Ok(lift_atom_imp_nn(&a, &b, CProof::Ax(CAxiom::Base(ax.clone()))))
        }
        KAxiom::S5Trans(_, _, _) => {
            let (s1, s2, s3) = match &ax_fm {
                KFm::Imp(ab, c) => match ab.as_ref() {
                    KFm::And(a, b) => ((**a).clone(), (**b).clone(), (**c).clone()),
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            };
            let nn_s1 = kfm_not(kfm_not(s1.clone()));
            let nn_s2 = kfm_not(kfm_not(s2.clone()));
            let hyp_and = KFm::And(Box::new(nn_s1), Box::new(nn_s2));
            let body = CProof::ImpE(
                Box::new(CProof::AndE1(Box::new(CProof::Hyp(1)))),
                Box::new(CProof::ImpI(
                    s1,
                    Box::new(CProof::ImpE(
                        Box::new(CProof::AndE2(Box::new(CProof::Hyp(2)))),
                        Box::new(CProof::ImpI(
                            s2,
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(2)),
                                Box::new(CProof::ImpE(
                                    Box::new(CProof::Ax(CAxiom::Base(ax.clone()))),
                                    Box::new(CProof::AndI(
                                        Box::new(CProof::Hyp(1)),
                                        Box::new(CProof::Hyp(0)),
                                    )),
                                )),
                            )),
                        )),
                    )),
                )),
            );
            Ok(CProof::ImpI(
                hyp_and,
                Box::new(CProof::ImpI(kfm_not(s3), Box::new(body))),
            ))
        }
        KAxiom::S1(_) | KAxiom::S2(_, _, _) | KAxiom::S3L(_, _, _) | KAxiom::S3R(_, _, _) | KAxiom::S4(_, _, _) => {
            let (lhs, rhs) = match &ax_fm {
                KFm::And(f_imp, _b_imp) => match f_imp.as_ref() {
                    KFm::Imp(a, b) => ((**a).clone(), (**b).clone()),
                    _ => unreachable!(),
                },
                _ => unreachable!(),
            };
            let p_pos_rhs = prove_pos_to_neg(&rhs)
                .ok_or_else(|| "internal error translating positive rhs of S-axiom".to_string())?;
            let p_nn_rhs = prove_disj_neg_to_nn_orig(&rhs)
                .ok_or_else(|| "internal error translating nn rhs of S-axiom".to_string())?;
            let lhs_n = gg_neg_fm(&lhs);
            let rhs_n = gg_neg_fm(&rhs);
            let fwd = prove_dne_translated(
                &rhs,
                CProof::ImpI(
                    kfm_not(rhs_n.clone()),
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(1)),
                        Box::new(CProof::ImpI(
                            lhs.clone(),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(1)),
                                Box::new(CProof::ImpE(
                                    Box::new(p_pos_rhs),
                                    Box::new(CProof::ImpE(
                                        Box::new(CProof::AndE1(Box::new(CProof::Ax(CAxiom::Base(
                                            ax.clone(),
                                        ))))),
                                        Box::new(CProof::Hyp(0)),
                                    )),
                                )),
                            )),
                        )),
                    )),
                ),
            );
            let fwd_imp = CProof::ImpI(lhs_n, Box::new(fwd));
            let bwd_body = CProof::ImpE(
                Box::new(CProof::ImpE(Box::new(p_nn_rhs), Box::new(CProof::Hyp(1)))),
                Box::new(CProof::ImpI(
                    rhs,
                    Box::new(CProof::ImpE(
                        Box::new(CProof::Hyp(1)),
                        Box::new(CProof::ImpE(
                            Box::new(CProof::AndE2(Box::new(CProof::Ax(CAxiom::Base(
                                ax.clone(),
                            ))))),
                            Box::new(CProof::Hyp(0)),
                        )),
                    )),
                )),
            );
            let bwd_imp = CProof::ImpI(rhs_n, Box::new(CProof::ImpI(kfm_not(lhs), Box::new(bwd_body))));
            Ok(CProof::AndI(Box::new(fwd_imp), Box::new(bwd_imp)))
        }
    }
}

fn direct_kaxiom(ctx: &[Ty], ax: &KAxiom) -> Result<CProof, String> {
    match ax {
        KAxiom::SubInd(ind_mode, tau, u, phi) => Ok(CProof::Ax(CAxiom::Ind {
            tier: 0,
            ind_mode: *ind_mode,
            tau: tau.clone(),
            u: u.clone(),
            orig_phi: phi.clone(),
            tr_phi: phi.clone(),
            is_neg_translated: false,
        })),
        KAxiom::ISi2Ind(tier, tau, u, phi) => {
            if *tier >= 2 {
                return Err(format!(
                    "Sigma^{{prec,+}}_{} induction exceeds polynomial-time IS12 bound (tier <= 1 required)",
                    tier
                ));
            }
            Ok(CProof::Ax(CAxiom::Ind {
                tier: *tier,
                ind_mode: Mode::Intuitionistic,
                tau: tau.clone(),
                u: u.clone(),
                orig_phi: phi.clone(),
                tr_phi: phi.clone(),
                is_neg_translated: false,
            }))
        }
        KAxiom::Si2Ind(_, _, _, _) => {
            Err("classical `Si2Ind` requires `\\neg\\neg`-translation".to_string())
        }
        _ => {
            let _ = check_kaxiom(ctx, ax).map_err(|e| e.message)?;
            Ok(CProof::Ax(CAxiom::Base(ax.clone())))
        }
    }
}

/// Convert a verified `CheckedThm` module slice cleanly up to `target_idx`,
/// choosing direct constructive compilation when intuitionistic (unless `force_neg_trans` is true)
/// and compositional Gödel–Gentzen `\neg\neg` translation otherwise.
pub fn translate_module_for_extraction(
    checked: &[CheckedThm],
    target_idx: usize,
    force_neg_trans: bool,
) -> Result<Vec<CThmEntry>, String> {
    let target = checked
        .get(target_idx)
        .ok_or_else(|| "theorem index out of bounds".to_string())?;
    let need_neg = force_neg_trans || target.actual_footprint.mode == Mode::Classical;

    // Build all prerequisite entries in both constructive (when intuitionistic) and `\neg\neg`-translated forms as needed.
    // Specifically: if `need_neg == false`, direct `Lemma`s keep `neg_translated = false`; if `need_neg == true`,
    // every referenced theorem uses `\neg\neg`-translated form (`neg_translated = true`).
    let mut out = Vec::with_capacity(target_idx + 1);
    for (i, thm) in checked[..=target_idx].iter().enumerate() {
        if matches!(thm.actual_footprint.tier, IndTier::Si2(k) if k > 1) {
            if i == target_idx {
                return Err(format!(
                    "theorem `{}` uses {} induction (tier > 1), exceeding polynomial-time / constant-round extraction bounds",
                    thm.name,
                    crate::surface::pretty::pretty_footprint(thm.actual_footprint)
                ));
            }
        }
        let use_neg = need_neg || thm.actual_footprint.mode == Mode::Classical;
        let orig_goals: Vec<KFm> = checked.iter().map(|t| t.goal.clone()).collect();
        let (_, cp) = if use_neg {
            tr_neg_proof(&orig_goals, &thm.ctx, &[], &thm.expanded_proof)?
        } else {
            tr_direct_proof(&orig_goals, &thm.ctx, &[], &thm.expanded_proof)?
        };
        let target_goal = if use_neg {
            gg_neg_fm(&thm.goal)
        } else {
            thm.goal.clone()
        };
        out.push(CThmEntry {
            name: thm.name.clone(),
            ctx: thm.ctx.clone(),
            orig_goal: thm.goal.clone(),
            target_goal,
            footprint: thm.actual_footprint,
            is_neg_translated: use_neg,
            proof: cp,
        });
    }
    Ok(out)
}

/// Also translate a specific `KProof` directly under `neg_translated` flag (used for dependencies across modes).
pub fn translate_single_thm(
    checked: &[CheckedThm],
    thm_idx: usize,
    neg_translated: bool,
) -> Result<CThmEntry, String> {
    let thm = &checked[thm_idx];
    let orig_goals: Vec<KFm> = checked.iter().map(|t| t.goal.clone()).collect();
    let (_, cp) = if neg_translated {
        tr_neg_proof(&orig_goals, &thm.ctx, &[], &thm.expanded_proof)?
    } else {
        tr_direct_proof(&orig_goals, &thm.ctx, &[], &thm.expanded_proof)?
    };
    Ok(CThmEntry {
        name: thm.name.clone(),
        ctx: thm.ctx.clone(),
        orig_goal: thm.goal.clone(),
        target_goal: if neg_translated {
            gg_neg_fm(&thm.goal)
        } else {
            thm.goal.clone()
        },
        footprint: thm.actual_footprint,
        is_neg_translated: neg_translated,
        proof: cp,
    })
}

fn tr_direct_proof(
    lemma_goals: &[KFm],
    ctx: &[Ty],
    delta: &[KFm],
    p: &KProof,
) -> Result<(KFm, CProof), String> {
    match p {
        KProof::Ax(ax) => {
            let (fm, _) = check_kaxiom(ctx, ax).map_err(|e| e.message)?;
            Ok((fm, direct_kaxiom(ctx, ax)?))
        }
        KProof::Hyp(i) => Ok((
            delta
                .get(*i)
                .cloned()
                .ok_or_else(|| format!("unbound hyp {}", i))?,
            CProof::Hyp(*i),
        )),
        KProof::Lemma(id, args) => {
            let g = lemma_goals
                .get(*id)
                .ok_or_else(|| format!("unknown lemma {}", id))?;
            Ok((
                kfm_inst_args(args, g),
                CProof::Lemma {
                    id: *id,
                    args: args.clone(),
                    neg_translated: false,
                },
            ))
        }
        KProof::TopI => Ok((KFm::Top, CProof::TopI)),
        KProof::BotE(f, sub) => {
            let (_, cp) = tr_direct_proof(lemma_goals, ctx, delta, sub)?;
            Ok((f.clone(), CProof::BotE(f.clone(), Box::new(cp))))
        }
        KProof::AndI(a, b) => {
            let (fa, ca) = tr_direct_proof(lemma_goals, ctx, delta, a)?;
            let (fb, cb) = tr_direct_proof(lemma_goals, ctx, delta, b)?;
            Ok((
                KFm::And(Box::new(fa), Box::new(fb)),
                CProof::AndI(Box::new(ca), Box::new(cb)),
            ))
        }
        KProof::AndE1(a) => {
            let (fab, cab) = tr_direct_proof(lemma_goals, ctx, delta, a)?;
            match fab {
                KFm::And(fa, _) => Ok((*fa, CProof::AndE1(Box::new(cab)))),
                _ => Err("direct CProof: AndE1 expects And".to_string()),
            }
        }
        KProof::AndE2(a) => {
            let (fab, cab) = tr_direct_proof(lemma_goals, ctx, delta, a)?;
            match fab {
                KFm::And(_, fb) => Ok((*fb, CProof::AndE2(Box::new(cab)))),
                _ => Err("direct CProof: AndE2 expects And".to_string()),
            }
        }
        KProof::OrI1(a, b) => {
            let (fa, ca) = tr_direct_proof(lemma_goals, ctx, delta, a)?;
            Ok((
                KFm::Or(Box::new(fa), Box::new(b.clone())),
                CProof::OrI1(Box::new(ca), b.clone()),
            ))
        }
        KProof::OrI2(a, b) => {
            let (fb, cb) = tr_direct_proof(lemma_goals, ctx, delta, b)?;
            Ok((
                KFm::Or(Box::new(a.clone()), Box::new(fb)),
                CProof::OrI2(a.clone(), Box::new(cb)),
            ))
        }
        KProof::OrE(d, l, r) => {
            let (fd, cd) = tr_direct_proof(lemma_goals, ctx, delta, d)?;
            let (a, b) = match fd {
                KFm::Or(a, b) => (*a, *b),
                _ => return Err("direct CProof: OrE expects Or".to_string()),
            };
            let mut dl = Vec::with_capacity(delta.len() + 1);
            dl.push(a);
            dl.extend_from_slice(delta);
            let mut dr = Vec::with_capacity(delta.len() + 1);
            dr.push(b);
            dr.extend_from_slice(delta);
            let (c, cl) = tr_direct_proof(lemma_goals, ctx, &dl, l)?;
            let (_, cr) = tr_direct_proof(lemma_goals, ctx, &dr, r)?;
            Ok((c, CProof::OrE(Box::new(cd), Box::new(cl), Box::new(cr))))
        }
        KProof::ImpI(a, b) => {
            let mut d1 = Vec::with_capacity(delta.len() + 1);
            d1.push(a.clone());
            d1.extend_from_slice(delta);
            let (fb, cb) = tr_direct_proof(lemma_goals, ctx, &d1, b)?;
            Ok((
                KFm::Imp(Box::new(a.clone()), Box::new(fb)),
                CProof::ImpI(a.clone(), Box::new(cb)),
            ))
        }
        KProof::ImpE(imp, a) => {
            let (fimp, cimp) = tr_direct_proof(lemma_goals, ctx, delta, imp)?;
            let (_, ca) = tr_direct_proof(lemma_goals, ctx, delta, a)?;
            match fimp {
                KFm::Imp(_, b) => Ok((*b, CProof::ImpE(Box::new(cimp), Box::new(ca)))),
                _ => Err("direct CProof: ImpE expects Imp".to_string()),
            }
        }
        KProof::ForallI(sig, body) => {
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let ds: Vec<KFm> = delta.iter().map(kfm_shift).collect();
            let (fbody, cbody) = tr_direct_proof(lemma_goals, &ext, &ds, body)?;
            Ok((
                KFm::Forall(sig.clone(), Box::new(fbody)),
                CProof::ForallI(sig.clone(), Box::new(cbody)),
            ))
        }
        KProof::ForallE(p_all, u) => {
            let (fall, call) = tr_direct_proof(lemma_goals, ctx, delta, p_all)?;
            match fall {
                KFm::Forall(_, body) => {
                    Ok((kfm_subst0(u, &body), CProof::ForallE(Box::new(call), u.clone())))
                }
                _ => Err("direct CProof: ForallE expects Forall".to_string()),
            }
        }
        KProof::ExistsI(sig, pred, w, sub) => {
            let (_, csub) = tr_direct_proof(lemma_goals, ctx, delta, sub)?;
            Ok((
                KFm::Exists(sig.clone(), Box::new(pred.clone())),
                CProof::ExistsI(sig.clone(), pred.clone(), w.clone(), Box::new(csub)),
            ))
        }
        KProof::ExistsE(c, ex, body) => {
            let (fex, cex) = tr_direct_proof(lemma_goals, ctx, delta, ex)?;
            let (sig, pred) = match fex {
                KFm::Exists(s, p) => (s, *p),
                _ => return Err("direct CProof: ExistsE expects Exists".to_string()),
            };
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig);
            ext.extend_from_slice(ctx);
            let mut ds = Vec::with_capacity(delta.len() + 1);
            ds.push(pred);
            ds.extend(delta.iter().map(kfm_shift));
            let (_, cbody) = tr_direct_proof(lemma_goals, &ext, &ds, body)?;
            Ok((
                c.clone(),
                CProof::ExistsE(c.clone(), Box::new(cex), Box::new(cbody)),
            ))
        }
        KProof::EqI(t) => {
            let sig = infer_ktype(ctx, t).ok_or_else(|| "direct CProof: ill-typed EqI".to_string())?;
            Ok((KFm::Eq(sig, t.clone(), t.clone()), CProof::EqI(t.clone())))
        }
        KProof::EqE(m, peq, pb) => {
            let (feq, ceq) = tr_direct_proof(lemma_goals, ctx, delta, peq)?;
            let (_, cb) = tr_direct_proof(lemma_goals, ctx, delta, pb)?;
            let b = match feq {
                KFm::Eq(_, _, b) => b,
                _ => return Err("direct CProof: EqE expects Eq".to_string()),
            };
            Ok((
                kfm_subst0(&b, m),
                CProof::EqE(m.clone(), Box::new(ceq), Box::new(cb)),
            ))
        }
        KProof::Lem(_) => Err("direct constructive path cannot translate classical `Lem`".to_string()),
        KProof::EqSym(_) | KProof::EqTrans(_, _) | KProof::SumCases { .. } => {
            Err("expected macro-expanded proof (`CheckedThm::expanded_proof`)".to_string())
        }
    }
}

fn tr_neg_proof(
    lemma_goals: &[KFm],
    ctx: &[Ty],
    delta: &[KFm],
    p: &KProof,
) -> Result<(KFm, CProof), String> {
    match p {
        KProof::Ax(ax) => {
            let (fm, _) = check_kaxiom(ctx, ax).map_err(|e| e.message)?;
            Ok((fm, neg_translate_kaxiom(ctx, ax)?))
        }
        KProof::Hyp(i) => Ok((
            delta
                .get(*i)
                .cloned()
                .ok_or_else(|| format!("unbound hyp {}", i))?,
            CProof::Hyp(*i),
        )),
        KProof::Lemma(id, args) => {
            let g = lemma_goals
                .get(*id)
                .ok_or_else(|| format!("unknown lemma {}", id))?;
            Ok((
                kfm_inst_args(args, g),
                CProof::Lemma {
                    id: *id,
                    args: args.clone(),
                    neg_translated: true,
                },
            ))
        }
        KProof::TopI => Ok((KFm::Top, CProof::TopI)),
        KProof::BotE(f, sub) => {
            let (_, cp) = tr_neg_proof(lemma_goals, ctx, delta, sub)?;
            Ok((f.clone(), CProof::BotE(gg_neg_fm(f), Box::new(cp))))
        }
        KProof::AndI(a, b) => {
            let (fa, ca) = tr_neg_proof(lemma_goals, ctx, delta, a)?;
            let (fb, cb) = tr_neg_proof(lemma_goals, ctx, delta, b)?;
            Ok((
                KFm::And(Box::new(fa), Box::new(fb)),
                CProof::AndI(Box::new(ca), Box::new(cb)),
            ))
        }
        KProof::AndE1(a) => {
            let (fab, cab) = tr_neg_proof(lemma_goals, ctx, delta, a)?;
            match fab {
                KFm::And(fa, _) => Ok((*fa, CProof::AndE1(Box::new(cab)))),
                _ => Err("neg_trans: AndE1 expects And".to_string()),
            }
        }
        KProof::AndE2(a) => {
            let (fab, cab) = tr_neg_proof(lemma_goals, ctx, delta, a)?;
            match fab {
                KFm::And(_, fb) => Ok((*fb, CProof::AndE2(Box::new(cab)))),
                _ => Err("neg_trans: AndE2 expects And".to_string()),
            }
        }
        KProof::OrI1(a, b) => {
            let (fa, ca) = tr_neg_proof(lemma_goals, ctx, delta, a)?;
            let or_n = KFm::Or(Box::new(gg_neg_fm(&fa)), Box::new(gg_neg_fm(b)));
            Ok((
                KFm::Or(Box::new(fa), Box::new(b.clone())),
                nn_return(&or_n, CProof::OrI1(Box::new(ca), gg_neg_fm(b))),
            ))
        }
        KProof::OrI2(a, b) => {
            let (fb, cb) = tr_neg_proof(lemma_goals, ctx, delta, b)?;
            let an = gg_neg_fm(a);
            let or_n = KFm::Or(Box::new(an.clone()), Box::new(gg_neg_fm(&fb)));
            Ok((
                KFm::Or(Box::new(a.clone()), Box::new(fb)),
                nn_return(&or_n, CProof::OrI2(an, Box::new(cb))),
            ))
        }
        KProof::OrE(d, l, r) => {
            let (fd, cd) = tr_neg_proof(lemma_goals, ctx, delta, d)?;
            let (a, b) = match fd {
                KFm::Or(a, b) => (*a, *b),
                _ => return Err("neg_trans: OrE expects Or".to_string()),
            };
            let mut dl = Vec::with_capacity(delta.len() + 1);
            dl.push(a.clone());
            dl.extend_from_slice(delta);
            let mut dr = Vec::with_capacity(delta.len() + 1);
            dr.push(b.clone());
            dr.extend_from_slice(delta);
            let (c, cl) = tr_neg_proof(lemma_goals, ctx, &dl, l)?;
            let (_, cr) = tr_neg_proof(lemma_goals, ctx, &dr, r)?;
            let c_n = gg_neg_fm(&c);
            let or_ab_n = KFm::Or(Box::new(gg_neg_fm(&a)), Box::new(gg_neg_fm(&b)));
            if let KFm::Imp(neg_inner, bot) = &c_n {
                if matches!(bot.as_ref(), KFm::Bot) {
                    let direct = CProof::ImpI(
                        (**neg_inner).clone(),
                        Box::new(CProof::ImpE(
                            Box::new(cproof_ren_hyps(&cd, 0, 1)),
                            Box::new(CProof::ImpI(
                                or_ab_n,
                                Box::new(CProof::OrE(
                                    Box::new(CProof::Hyp(0)),
                                    Box::new(CProof::ImpE(
                                        Box::new(cproof_ren_hyps(&cl, 1, 2)),
                                        Box::new(CProof::Hyp(2)),
                                    )),
                                    Box::new(CProof::ImpE(
                                        Box::new(cproof_ren_hyps(&cr, 1, 2)),
                                        Box::new(CProof::Hyp(2)),
                                    )),
                                )),
                            )),
                        )),
                    );
                    return Ok((c.clone(), direct));
                }
            }
            let p_nn = CProof::ImpI(
                kfm_not(c_n),
                Box::new(CProof::ImpE(
                    Box::new(cproof_ren_hyps(&cd, 0, 1)),
                    Box::new(CProof::ImpI(
                        or_ab_n,
                        Box::new(CProof::OrE(
                            Box::new(CProof::Hyp(0)),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(2)),
                                Box::new(cproof_ren_hyps(&cl, 1, 2)),
                            )),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(2)),
                                Box::new(cproof_ren_hyps(&cr, 1, 2)),
                            )),
                        )),
                    )),
                )),
            );
            Ok((c.clone(), prove_dne_translated(&c, p_nn)))
        }
        KProof::ImpI(a, b) => {
            let mut d1 = Vec::with_capacity(delta.len() + 1);
            d1.push(a.clone());
            d1.extend_from_slice(delta);
            let (fb, cb) = tr_neg_proof(lemma_goals, ctx, &d1, b)?;
            Ok((
                KFm::Imp(Box::new(a.clone()), Box::new(fb)),
                CProof::ImpI(gg_neg_fm(a), Box::new(cb)),
            ))
        }
        KProof::ImpE(imp, a) => {
            let (fimp, cimp) = tr_neg_proof(lemma_goals, ctx, delta, imp)?;
            let (_, ca) = tr_neg_proof(lemma_goals, ctx, delta, a)?;
            match fimp {
                KFm::Imp(_, b) => Ok((*b, CProof::ImpE(Box::new(cimp), Box::new(ca)))),
                _ => Err("neg_trans: ImpE expects Imp".to_string()),
            }
        }
        KProof::ForallI(sig, body) => {
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let ds: Vec<KFm> = delta.iter().map(kfm_shift).collect();
            let (fbody, cbody) = tr_neg_proof(lemma_goals, &ext, &ds, body)?;
            Ok((
                KFm::Forall(sig.clone(), Box::new(fbody)),
                CProof::ForallI(sig.clone(), Box::new(cbody)),
            ))
        }
        KProof::ForallE(p_all, u) => {
            let (fall, call) = tr_neg_proof(lemma_goals, ctx, delta, p_all)?;
            match fall {
                KFm::Forall(_, body) => {
                    Ok((kfm_subst0(u, &body), CProof::ForallE(Box::new(call), u.clone())))
                }
                _ => Err("neg_trans: ForallE expects Forall".to_string()),
            }
        }
        KProof::ExistsI(sig, pred, w, sub) => {
            let (_, csub) = tr_neg_proof(lemma_goals, ctx, delta, sub)?;
            let pred_n = gg_neg_fm(pred);
            let ex_n = KFm::Exists(sig.clone(), Box::new(pred_n.clone()));
            Ok((
                KFm::Exists(sig.clone(), Box::new(pred.clone())),
                nn_return(
                    &ex_n,
                    CProof::ExistsI(sig.clone(), pred_n, w.clone(), Box::new(csub)),
                ),
            ))
        }
        KProof::ExistsE(c, ex, body) => {
            let (fex, cex) = tr_neg_proof(lemma_goals, ctx, delta, ex)?;
            let (sig, pred) = match fex {
                KFm::Exists(s, p) => (s, *p),
                _ => return Err("neg_trans: ExistsE expects Exists".to_string()),
            };
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let mut ds = Vec::with_capacity(delta.len() + 1);
            ds.push(pred.clone());
            ds.extend(delta.iter().map(kfm_shift));
            let (_, cbody) = tr_neg_proof(lemma_goals, &ext, &ds, body)?;
            let c_n = gg_neg_fm(c);
            let ex_n = KFm::Exists(sig, Box::new(gg_neg_fm(&pred)));
            if let KFm::Imp(neg_inner, bot) = &c_n {
                if matches!(bot.as_ref(), KFm::Bot) {
                    let direct = CProof::ImpI(
                        (**neg_inner).clone(),
                        Box::new(CProof::ImpE(
                            Box::new(cproof_ren_hyps(&cex, 0, 1)),
                            Box::new(CProof::ImpI(
                                ex_n,
                                Box::new(CProof::ExistsE(
                                    KFm::Bot,
                                    Box::new(CProof::Hyp(0)),
                                    Box::new(CProof::ImpE(
                                        Box::new(cproof_ren_hyps(&cbody, 1, 2)),
                                        Box::new(CProof::Hyp(2)),
                                    )),
                                )),
                            )),
                        )),
                    );
                    return Ok((c.clone(), direct));
                }
            }
            let p_nn = CProof::ImpI(
                kfm_not(c_n),
                Box::new(CProof::ImpE(
                    Box::new(cproof_ren_hyps(&cex, 0, 1)),
                    Box::new(CProof::ImpI(
                        ex_n,
                        Box::new(CProof::ExistsE(
                            KFm::Bot,
                            Box::new(CProof::Hyp(0)),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(2)),
                                Box::new(cproof_ren_hyps(&cbody, 1, 2)),
                            )),
                        )),
                    )),
                )),
            );
            Ok((c.clone(), prove_dne_translated(c, p_nn)))
        }
        KProof::EqI(t) => {
            let sig = infer_ktype(ctx, t).ok_or_else(|| "neg_trans: ill-typed EqI".to_string())?;
            let eq = KFm::Eq(sig, t.clone(), t.clone());
            Ok((eq.clone(), nn_return(&eq, CProof::EqI(t.clone()))))
        }
        KProof::EqE(m, peq, pb) => {
            let (feq, ceq) = tr_neg_proof(lemma_goals, ctx, delta, peq)?;
            let (_, cb) = tr_neg_proof(lemma_goals, ctx, delta, pb)?;
            let (sig, a, b) = match feq {
                KFm::Eq(s, a, b) => (s, a, b),
                _ => return Err("neg_trans: EqE expects Eq".to_string()),
            };
            let m_n = gg_neg_fm(m);
            let ma_n = kfm_subst0(&a, &m_n);
            let orig_goal = kfm_subst0(&b, m);
            let goal_n = gg_neg_fm(&orig_goal);
            let eq_ab = KFm::Eq(sig, a, b);
            let nn_eq_ab = kfm_not(kfm_not(eq_ab.clone()));
            let p_nn_under = CProof::ImpI(
                kfm_not(goal_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(2)),
                    Box::new(CProof::ImpI(
                        eq_ab,
                        Box::new(CProof::ImpE(
                            Box::new(CProof::Hyp(1)),
                            Box::new(CProof::EqE(
                                m_n,
                                Box::new(CProof::Hyp(0)),
                                Box::new(CProof::Hyp(2)),
                            )),
                        )),
                    )),
                )),
            );
            let comb = CProof::ImpI(
                nn_eq_ab,
                Box::new(CProof::ImpI(
                    ma_n,
                    Box::new(prove_dne_translated(&orig_goal, p_nn_under)),
                )),
            );
            Ok((
                orig_goal,
                CProof::ImpE(Box::new(CProof::ImpE(Box::new(comb), Box::new(ceq))), Box::new(cb)),
            ))
        }
        KProof::Lem(a) => {
            // Prove `~~(a^N \/ ~a^N)`: `ImpI(~(a^N \/ ~a^N), ImpE(Hyp(0), OrI2(a^N, ImpI(a^N, ImpE(Hyp(1), OrI1(Hyp(0), ~a^N))))))`!
            let an = gg_neg_fm(a);
            let nan = kfm_not(an.clone());
            let excl_n = KFm::Or(Box::new(an.clone()), Box::new(nan.clone()));
            let lem_prf = CProof::ImpI(
                kfm_not(excl_n),
                Box::new(CProof::ImpE(
                    Box::new(CProof::Hyp(0)),
                    Box::new(CProof::OrI2(
                        an,
                        Box::new(CProof::ImpI(
                            gg_neg_fm(a),
                            Box::new(CProof::ImpE(
                                Box::new(CProof::Hyp(1)),
                                Box::new(CProof::OrI1(Box::new(CProof::Hyp(0)), nan)),
                            )),
                        )),
                    )),
                )),
            );
            Ok((KFm::Or(Box::new(a.clone()), Box::new(kfm_not(a.clone()))), lem_prf))
        }
        KProof::EqSym(_) | KProof::EqTrans(_, _) | KProof::SumCases { .. } => {
            Err("expected macro-expanded proof (`CheckedThm::expanded_proof`)".to_string())
        }
    }
}

/// Self-check verifier for translated `CProof` modules confirming zero `Lem` rules, exact formula typing,
/// and exact matching of synthesized formula to `target_goal` in `ctx`.
pub fn check_cproof_entry(
    env: &[(Ctx, KFm)],
    entry: &CThmEntry,
) -> Result<(), String> {
    let syn = synth_cproof(env, &entry.ctx, &[], &entry.proof)?;
    if !kfm_eq_erased(&syn, &entry.target_goal) {
        return Err(format!(
            "CProof goal mismatch in `{}`: expected {:?}, got {:?}",
            entry.name, entry.target_goal, syn
        ));
    }
    Ok(())
}

fn synth_cproof(
    env: &[(Ctx, KFm)],
    ctx: &[Ty],
    delta: &[KFm],
    p: &CProof,
) -> Result<KFm, String> {
    match p {
        CProof::Ax(CAxiom::Base(ax)) => {
            let (fm, _) = check_kaxiom(ctx, ax).map_err(|e| e.message)?;
            Ok(fm)
        }
        CProof::Ax(CAxiom::Ind {
            ind_mode,
            tau,
            u,
            orig_phi,
            is_neg_translated,
            ..
        }) => {
            if !is_closed(tau) {
                return Err("CProof Ind: tau not closed".to_string());
            }
            let rho = infer_ktype(ctx, u).ok_or_else(|| "CProof Ind: ill-typed u".to_string())?;
            let raw = sub_ind_fm(*ind_mode, tau, &rho, u, orig_phi);
            Ok(if *is_neg_translated {
                gg_neg_fm(&raw)
            } else {
                raw
            })
        }
        CProof::Hyp(i) => delta
            .get(*i)
            .cloned()
            .ok_or_else(|| format!("CProof Hyp {} out of bounds", i)),
        CProof::Lemma {
            id,
            args,
            neg_translated,
        } => {
            let (l_ctx, l_goal) = env
                .get(*id)
                .ok_or_else(|| format!("CProof unknown Lemma {}", id))?;
            if args.len() != l_ctx.len() {
                return Err("CProof Lemma arg count mismatch".to_string());
            }
            for (arg, ty) in args.iter().zip(l_ctx.iter()) {
                if infer_ktype(ctx, arg).as_ref() != Some(ty) {
                    return Err("CProof Lemma arg sort mismatch".to_string());
                }
            }
            let inst = kfm_inst_args(args, l_goal);
            Ok(if *neg_translated {
                gg_neg_fm(&inst)
            } else {
                inst
            })
        }
        CProof::TopI => Ok(KFm::Top),
        CProof::BotE(f, sub) => {
            let s = synth_cproof(env, ctx, delta, sub)?;
            if s != KFm::Bot {
                return Err("CProof BotE expected Bot".to_string());
            }
            Ok(f.clone())
        }
        CProof::AndI(a, b) => Ok(KFm::And(
            Box::new(synth_cproof(env, ctx, delta, a)?),
            Box::new(synth_cproof(env, ctx, delta, b)?),
        )),
        CProof::AndE1(a) => match synth_cproof(env, ctx, delta, a)? {
            KFm::And(l, _) => Ok(*l),
            _ => Err("CProof AndE1 expected And".to_string()),
        },
        CProof::AndE2(a) => match synth_cproof(env, ctx, delta, a)? {
            KFm::And(_, r) => Ok(*r),
            _ => Err("CProof AndE2 expected And".to_string()),
        },
        CProof::OrI1(a, b) => Ok(KFm::Or(
            Box::new(synth_cproof(env, ctx, delta, a)?),
            Box::new(b.clone()),
        )),
        CProof::OrI2(a, b) => Ok(KFm::Or(
            Box::new(a.clone()),
            Box::new(synth_cproof(env, ctx, delta, b)?),
        )),
        CProof::OrE(d, l, r) => {
            let (a, b) = match synth_cproof(env, ctx, delta, d)? {
                KFm::Or(a, b) => (*a, *b),
                _ => return Err("CProof OrE expected Or".to_string()),
            };
            let mut dl = Vec::with_capacity(delta.len() + 1);
            dl.push(a);
            dl.extend_from_slice(delta);
            let mut dr = Vec::with_capacity(delta.len() + 1);
            dr.push(b);
            dr.extend_from_slice(delta);
            let fl = synth_cproof(env, ctx, &dl, l)?;
            let fr = synth_cproof(env, ctx, &dr, r)?;
            if !kfm_eq_erased(&fl, &fr) {
                return Err("CProof OrE branch goals differ".to_string());
            }
            Ok(fl)
        }
        CProof::ImpI(a, b) => {
            let mut d1 = Vec::with_capacity(delta.len() + 1);
            d1.push(a.clone());
            d1.extend_from_slice(delta);
            let fb = synth_cproof(env, ctx, &d1, b)?;
            Ok(KFm::Imp(Box::new(a.clone()), Box::new(fb)))
        }
        CProof::ImpE(imp, a) => match synth_cproof(env, ctx, delta, imp)? {
            KFm::Imp(ante, cons) => {
                let fa = synth_cproof(env, ctx, delta, a)?;
                if !kfm_eq_erased(&ante, &fa) {
                    return Err(format!(
                        "CProof ImpE ante mismatch: expected {:?}, got {:?}",
                        ante, fa
                    ));
                }
                Ok(*cons)
            }
            _ => Err("CProof ImpE expected Imp".to_string()),
        },
        CProof::ForallI(sig, b) => {
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let ds: Vec<KFm> = delta.iter().map(kfm_shift).collect();
            let fb = synth_cproof(env, &ext, &ds, b)?;
            Ok(KFm::Forall(sig.clone(), Box::new(fb)))
        }
        CProof::ForallE(a, u) => match synth_cproof(env, ctx, delta, a)? {
            KFm::Forall(_, body) => Ok(kfm_subst0(u, &body)),
            _ => Err("CProof ForallE expected Forall".to_string()),
        },
        CProof::ExistsI(sig, pred, w, b) => {
            let fb = synth_cproof(env, ctx, delta, b)?;
            let exp = kfm_subst0(w, pred);
            if !kfm_eq_erased(&fb, &exp) {
                return Err(format!(
                    "CProof ExistsI witness formula mismatch: got fb={:?}, expected exp={:?}",
                    fb, exp
                ));
            }
            Ok(KFm::Exists(sig.clone(), Box::new(pred.clone())))
        }
        CProof::ExistsE(c, ex, b) => {
            let (sig, pred) = match synth_cproof(env, ctx, delta, ex)? {
                KFm::Exists(s, p) => (s, *p),
                _ => return Err("CProof ExistsE expected Exists".to_string()),
            };
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig);
            ext.extend_from_slice(ctx);
            let mut ds = Vec::with_capacity(delta.len() + 1);
            ds.push(pred);
            ds.extend(delta.iter().map(kfm_shift));
            let fb = synth_cproof(env, &ext, &ds, b)?;
            if !kfm_eq_erased(&fb, &kfm_shift(c)) {
                return Err("CProof ExistsE body goal mismatch".to_string());
            }
            Ok(c.clone())
        }
        CProof::EqI(t) => {
            let sig = infer_ktype(ctx, t).ok_or_else(|| "CProof EqI ill-typed".to_string())?;
            Ok(KFm::Eq(sig, t.clone(), t.clone()))
        }
        CProof::EqE(m, peq, pb) => {
            let (a, b) = match synth_cproof(env, ctx, delta, peq)? {
                KFm::Eq(_, a, b) => (a, b),
                _ => return Err("CProof EqE expected Eq".to_string()),
            };
            let fb = synth_cproof(env, ctx, delta, pb)?;
            let exp_a = kfm_subst0(&a, m);
            if !kfm_eq_erased(&fb, &exp_a) {
                return Err("CProof EqE premise mismatch".to_string());
            }
            Ok(kfm_subst0(&b, m))
        }
    }
}
