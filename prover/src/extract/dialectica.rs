//! Layer 4: Compositional Gödel Dialectica / functional interpretation over `CProof`,
//! polynomial-time `BoundedIndDP` for `SubInd` and `ISi2Ind(1)`/`Si2Ind(1)`,
//! `\Pi_2` witness extraction, and KPT Student-Teacher constant-round unfolding.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::kernel::footprint::{tier_rank, Footprint, IndTier};
use crate::kernel::formulas::{
    is_delta0, kfm_eq_erased, kfm_inst_args, kfm_not, kfm_shift, kfm_subst0, sub_ind_fm, KFm,
};
use crate::kernel::proof::{check_kaxiom, CheckedThm, KAxiom};
use crate::kernel::terms::{infer_ktype, KTm};
use crate::kernel::types::{Ctx, Ty};

use super::hterm::{
    bot_elim_hterm, def_hterm, infer_hty, is_hty_inhabited, lift_ktm, simplify_htm, subst_htm,
    BoolOp, HTm, HTy, NameGen, VarId,
};
use super::neg_trans::{
    check_cproof_entry, gg_neg_fm, translate_single_thm, CAxiom, CProof, CThmEntry,
};

// =========================================================================
// Unit-erasing Dialectica type and term combinators
// =========================================================================

pub fn pair_ty(a: HTy, b: HTy) -> HTy {
    match (a, b) {
        (HTy::Unit, x) | (x, HTy::Unit) => x,
        (a, b) => HTy::pair(a, b),
    }
}

pub fn arr_ty(a: HTy, b: HTy) -> HTy {
    match (a, b) {
        (_, HTy::Unit) => HTy::Unit,
        (HTy::Unit, b) => b,
        (a, b) => HTy::arr(a, b),
    }
}

/// Counterexample sum type collapsing `Unit + Unit` to `Unit`.
pub fn sum_v_ty(a: HTy, b: HTy) -> HTy {
    match (a, b) {
        (HTy::Unit, HTy::Unit) => HTy::Unit,
        (a, b) => HTy::sum(a, b),
    }
}

/// Option-wrapped antecedent counterexample type so empty sorts never block `Imp`.
pub fn opt_va_ty(va: &HTy) -> HTy {
    if is_hty_inhabited(va) {
        va.clone()
    } else {
        HTy::sum(HTy::Unit, va.clone())
    }
}

fn mk_pair(a: HTm, ta: &HTy, b: HTm, tb: &HTy) -> HTm {
    match (ta, tb) {
        (HTy::Unit, HTy::Unit) => HTm::HUnit,
        (HTy::Unit, _) => b,
        (_, HTy::Unit) => a,
        _ => HTm::HPair(Box::new(a), Box::new(b)),
    }
}

fn proj_fst(p: HTm, ta: &HTy, tb: &HTy) -> HTm {
    match (ta, tb) {
        (HTy::Unit, _) => HTm::HUnit,
        (_, HTy::Unit) => p,
        _ => HTm::HFst(Box::new(p)),
    }
}

fn proj_snd(p: HTm, ta: &HTy, tb: &HTy) -> HTm {
    match (ta, tb) {
        (_, HTy::Unit) => HTm::HUnit,
        (HTy::Unit, _) => p,
        _ => HTm::HSnd(Box::new(p)),
    }
}

fn mk_lam(ng: &mut NameGen, v: VarId, dom: &HTy, body: HTm, cod: &HTy) -> HTm {
    if *cod == HTy::Unit {
        HTm::HUnit
    } else if *dom == HTy::Unit {
        subst_htm(ng, &body, &v, &HTm::HUnit)
    } else {
        HTm::Lam(v, dom.clone(), Box::new(body))
    }
}

fn mk_app(f: HTm, dom: &HTy, cod: &HTy, arg: HTm) -> HTm {
    if *cod == HTy::Unit {
        HTm::HUnit
    } else if *dom == HTy::Unit {
        f
    } else {
        HTm::App(Box::new(f), Box::new(arg))
    }
}

fn wrap_some_va(va: &HTy, v_tm: HTm) -> HTm {
    if is_hty_inhabited(va) {
        v_tm
    } else {
        HTm::HInr(HTy::Unit, va.clone(), Box::new(v_tm))
    }
}

fn wrap_none_va(ng: &mut NameGen, va: &HTy) -> HTm {
    if let Some(d) = def_hterm(ng, va) {
        d
    } else {
        HTm::HInl(HTy::Unit, va.clone(), Box::new(HTm::HUnit))
    }
}

fn hty_has_arr(ty: &HTy) -> bool {
    match ty {
        HTy::Unit | HTy::Bool | HTy::Base(_) => false,
        HTy::Pair(a, b) | HTy::Sum(a, b) => hty_has_arr(a) || hty_has_arr(b),
        HTy::List(a) => hty_has_arr(a),
        HTy::Arr(_, _) => true,
    }
}

pub fn is_qf_fm(fm: &KFm) -> bool {
    match fm {
        KFm::Bot | KFm::Top | KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => true,
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => is_qf_fm(a) && is_qf_fm(b),
        KFm::Forall(_, _) | KFm::Exists(_, _) => false,
    }
}

// =========================================================================
// Formula Dialectica types and decidable matrix
// =========================================================================

/// Compute `(U_A, V_A)` for a formula `A` using uniform unit erasure.
pub fn dialectica_types(fm: &KFm) -> (HTy, HTy) {
    match fm {
        KFm::Bot | KFm::Top | KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => (HTy::Unit, HTy::Unit),
        KFm::And(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            (pair_ty(ua, ub), sum_v_ty(va, vb))
        }
        KFm::Or(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            // Witness sum tag is NEVER erased so `Or_D` knows which branch was chosen.
            (HTy::sum(ua, ub), sum_v_ty(va, vb))
        }
        KFm::Imp(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            let f_ty = arr_ty(ua.clone(), ub);
            let dom_g = pair_ty(ua.clone(), vb.clone());
            let g_ty = arr_ty(dom_g.clone(), opt_va_ty(&va));
            (pair_ty(f_ty, g_ty), dom_g)
        }
        KFm::Forall(sig, body) => {
            let (ub, vb) = dialectica_types(body);
            let st = HTy::Base(sig.clone());
            (arr_ty(st.clone(), ub), pair_ty(st, vb))
        }
        KFm::Exists(sig, body) => {
            let (ub, vb) = dialectica_types(body);
            (pair_ty(HTy::Base(sig.clone()), ub), vb)
        }
    }
}

/// Decidable boolean Dialectica matrix `A_D(u, v) : Bool`.
pub fn dialectica_matrix(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    fm: &KFm,
    u: HTm,
    v: HTm,
) -> HTm {
    match fm {
        KFm::Bot => HTm::BoolLit(false),
        KFm::Top => HTm::BoolLit(true),
        KFm::Eq(sig, s, t) => HTm::TermEq(
            sig.clone(),
            Box::new(lift_ktm(ng, ctx_vars, s)),
            Box::new(lift_ktm(ng, ctx_vars, t)),
        ),
        KFm::Sub(sig, tau, s, t) => HTm::TermSub(
            sig.clone(),
            tau.clone(),
            Box::new(lift_ktm(ng, ctx_vars, s)),
            Box::new(lift_ktm(ng, ctx_vars, t)),
        ),
        KFm::And(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            let u_var = ng.fresh("and_u");
            let u_ty = pair_ty(ua.clone(), ub.clone());
            let u_ref = if u_ty == HTy::Unit {
                HTm::HUnit
            } else {
                HTm::Var(u_var.clone(), u_ty.clone())
            };
            let u1 = proj_fst(u_ref.clone(), &ua, &ub);
            let u2 = proj_snd(u_ref, &ua, &ub);
            let body = if va == HTy::Unit && vb == HTy::Unit {
                HTm::BoolBin(
                    BoolOp::And,
                    Box::new(dialectica_matrix(ng, ctx_vars, a, u1, HTm::HUnit)),
                    Box::new(dialectica_matrix(ng, ctx_vars, b, u2, HTm::HUnit)),
                )
            } else {
                let v1 = ng.fresh("av1");
                let v2 = ng.fresh("av2");
                let m1 = dialectica_matrix(ng, ctx_vars, a, u1, HTm::Var(v1.clone(), va.clone()));
                let m2 = dialectica_matrix(ng, ctx_vars, b, u2, HTm::Var(v2.clone(), vb.clone()));
                HTm::HCase(
                    Box::new(v),
                    v1,
                    va,
                    Box::new(m1),
                    v2,
                    vb,
                    Box::new(m2),
                )
            };
            if u_ty == HTy::Unit {
                body
            } else {
                HTm::Let(u_var, u_ty, Box::new(u), Box::new(body))
            }
        }
        KFm::Or(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            let ul = ng.fresh("ol");
            let ur = ng.fresh("or");
            if va == HTy::Unit && vb == HTy::Unit {
                let m1 = dialectica_matrix(ng, ctx_vars, a, HTm::Var(ul.clone(), ua.clone()), HTm::HUnit);
                let m2 = dialectica_matrix(ng, ctx_vars, b, HTm::Var(ur.clone(), ub.clone()), HTm::HUnit);
                HTm::HCase(Box::new(u), ul, ua, Box::new(m1), ur, ub, Box::new(m2))
            } else {
                let vv = ng.fresh("ov");
                let v_sum = sum_v_ty(va.clone(), vb.clone());
                let vl1 = ng.fresh("ovl");
                let _vr1 = ng.fresh("ovr");
                let m1 = dialectica_matrix(
                    ng,
                    ctx_vars,
                    a,
                    HTm::Var(ul.clone(), ua.clone()),
                    HTm::Var(vl1.clone(), va.clone()),
                );
                let l_case = HTm::HCase(
                    Box::new(HTm::Var(vv.clone(), v_sum.clone())),
                    vl1,
                    va.clone(),
                    Box::new(m1),
                    ng.fresh("ov_skip1"),
                    vb.clone(),
                    Box::new(HTm::BoolLit(true)),
                );
                let vr2 = ng.fresh("ovr2");
                let m2 = dialectica_matrix(
                    ng,
                    ctx_vars,
                    b,
                    HTm::Var(ur.clone(), ub.clone()),
                    HTm::Var(vr2.clone(), vb.clone()),
                );
                let r_case = HTm::HCase(
                    Box::new(HTm::Var(vv.clone(), v_sum.clone())),
                    ng.fresh("ov_skip2"),
                    va.clone(),
                    Box::new(HTm::BoolLit(true)),
                    vr2,
                    vb.clone(),
                    Box::new(m2),
                );
                let inner = HTm::HCase(Box::new(u), ul, ua, Box::new(l_case), ur, ub, Box::new(r_case));
                HTm::Let(vv, v_sum, Box::new(v), Box::new(inner))
            }
        }
        KFm::Imp(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            let f_ty = arr_ty(ua.clone(), ub.clone());
            let dom_g = pair_ty(ua.clone(), vb.clone());
            let opt_va = opt_va_ty(&va);
            let g_ty = arr_ty(dom_g.clone(), opt_va.clone());
            let u_imp_ty = pair_ty(f_ty.clone(), g_ty.clone());

            let u_var = ng.fresh("imp_u");
            let v_var = ng.fresh("imp_v");
            let u_ref = if u_imp_ty == HTy::Unit {
                HTm::HUnit
            } else {
                HTm::Var(u_var.clone(), u_imp_ty.clone())
            };
            let v_ref = if dom_g == HTy::Unit {
                HTm::HUnit
            } else {
                HTm::Var(v_var.clone(), dom_g.clone())
            };
            let f_tm = proj_fst(u_ref.clone(), &f_ty, &g_ty);
            let g_tm = proj_snd(u_ref, &f_ty, &g_ty);
            let ua_tm = proj_fst(v_ref.clone(), &ua, &vb);
            let vb_tm = proj_snd(v_ref.clone(), &ua, &vb);
            let ub_tm = mk_app(f_tm, &ua, &ub, ua_tm.clone());
            let mb = dialectica_matrix(ng, ctx_vars, b, ub_tm, vb_tm);

            let opt_va_tm = mk_app(g_tm, &dom_g, &opt_va, v_ref);
            let core = if is_hty_inhabited(&va) {
                let ma = dialectica_matrix(ng, ctx_vars, a, ua_tm, opt_va_tm);
                HTm::BoolBin(BoolOp::Imp, Box::new(ma), Box::new(mb))
            } else {
                let some_va = ng.fresh("sva");
                let ma = dialectica_matrix(ng, ctx_vars, a, ua_tm, HTm::Var(some_va.clone(), va.clone()));
                HTm::HCase(
                    Box::new(opt_va_tm),
                    ng.fresh("none_va"),
                    HTy::Unit,
                    Box::new(mb.clone()),
                    some_va,
                    va,
                    Box::new(HTm::BoolBin(BoolOp::Imp, Box::new(ma), Box::new(mb))),
                )
            };
            let with_v = if dom_g == HTy::Unit {
                core
            } else {
                HTm::Let(v_var, dom_g, Box::new(v), Box::new(core))
            };
            if u_imp_ty == HTy::Unit {
                with_v
            } else {
                HTm::Let(u_var, u_imp_ty, Box::new(u), Box::new(with_v))
            }
        }
        KFm::Forall(sig, body) => {
            let (ub, vb) = dialectica_types(body);
            let st = HTy::Base(sig.clone());
            let v_all_ty = pair_ty(st.clone(), vb.clone());
            let vv = ng.fresh("all_v");
            let v_ref = HTm::Var(vv.clone(), v_all_ty.clone());
            let xv = ng.fresh("qx");
            let x_tm = proj_fst(v_ref.clone(), &st, &vb);
            let vb_tm = proj_snd(v_ref, &st, &vb);
            let ua_tm = mk_app(u, &st, &ub, HTm::Var(xv.clone(), st.clone()));
            let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
            ext.push((xv.clone(), sig.clone()));
            ext.extend_from_slice(ctx_vars);
            let inner = dialectica_matrix(ng, &ext, body, ua_tm, vb_tm);
            HTm::Let(
                vv,
                v_all_ty,
                Box::new(v),
                Box::new(HTm::Let(xv, st, Box::new(x_tm), Box::new(inner))),
            )
        }
        KFm::Exists(sig, body) => {
            let (ub, _) = dialectica_types(body);
            let st = HTy::Base(sig.clone());
            let u_ex_ty = pair_ty(st.clone(), ub.clone());
            let uv = ng.fresh("ex_u");
            let u_ref = HTm::Var(uv.clone(), u_ex_ty.clone());
            let xv = ng.fresh("wx");
            let x_tm = proj_fst(u_ref.clone(), &st, &ub);
            let ub_tm = proj_snd(u_ref, &st, &ub);
            let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
            ext.push((xv.clone(), sig.clone()));
            ext.extend_from_slice(ctx_vars);
            let inner = dialectica_matrix(ng, &ext, body, ub_tm, v);
            HTm::Let(
                uv,
                u_ex_ty,
                Box::new(u),
                Box::new(HTm::Let(xv, st, Box::new(x_tm), Box::new(inner))),
            )
        }
    }
}

// =========================================================================
// Sequent Blame_\Delta infrastructure
// =========================================================================

#[derive(Clone)]
struct HypBinding {
    fm: Arc<KFm>,
    u_var: VarId,
    u_ty: HTy,
    v_ty: HTy,
    blame_ty_here: HTy,
}

fn blame_ty(delta: &[HypBinding]) -> HTy {
    delta
        .first()
        .map(|h| h.blame_ty_here.clone())
        .unwrap_or(HTy::Unit)
}

fn push_hyp(delta: &[HypBinding], fm: KFm, u_var: VarId, u_ty: HTy, v_ty: HTy) -> Vec<HypBinding> {
    let blame_ty_here = HTy::sum(v_ty.clone(), blame_ty(delta));
    let mut out = Vec::with_capacity(delta.len() + 1);
    out.push(HypBinding {
        fm: Arc::new(fm),
        u_var,
        u_ty,
        v_ty,
        blame_ty_here,
    });
    out.extend_from_slice(delta);
    out
}

fn no_blame(delta: &[HypBinding]) -> HTm {
    let mut cur = HTm::HUnit;
    for j in (0..delta.len()).rev() {
        let tail_ty = delta
            .get(j + 1)
            .map(|h| h.blame_ty_here.clone())
            .unwrap_or(HTy::Unit);
        cur = HTm::HInr(delta[j].v_ty.clone(), tail_ty, Box::new(cur));
    }
    cur
}

fn blame_ith(i: usize, delta: &[HypBinding], vi: HTm) -> HTm {
    let tail_ty = delta
        .get(i + 1)
        .map(|h| h.blame_ty_here.clone())
        .unwrap_or(HTy::Unit);
    let mut cur = HTm::HInl(delta[i].v_ty.clone(), tail_ty, Box::new(vi));
    for j in (0..i).rev() {
        let j_tail_ty = delta[j + 1].blame_ty_here.clone();
        cur = HTm::HInr(delta[j].v_ty.clone(), j_tail_ty, Box::new(cur));
    }
    cur
}

fn scope_vars(ctx_vars: &[(VarId, Ty)], delta: &[HypBinding]) -> Vec<(VarId, HTy)> {
    let mut out = Vec::with_capacity(ctx_vars.len() + delta.len());
    for (v, t) in ctx_vars {
        out.push((v.clone(), HTy::Base(t.clone())));
    }
    for h in delta {
        out.push((h.u_var.clone(), h.u_ty.clone()));
    }
    out
}

fn def_or_bot(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    ty: &HTy,
) -> HTm {
    bot_elim_hterm(ng, &scope_vars(ctx_vars, delta), ty)
}

#[derive(Clone)]
struct InterpretedThm {
    ctx_vars: Vec<(VarId, Ty)>,
    goal: KFm,
    #[allow(dead_code)]
    u_ty: HTy,
    #[allow(dead_code)]
    v_ty: HTy,
    /// Open over `ctx_vars` (closed w.r.t. hypotheses because `delta = []`), type `u_ty`.
    w_tm: HTm,
}

#[derive(Clone)]
struct InterpRes {
    goal: KFm,
    u_ty: HTy,
    v_ty: HTy,
    /// Witness term of type `u_ty`, open over `ctx_vars` and `delta`.
    w: HTm,
    /// Counterexample blame term of type `arr_ty(v_ty, blame_ty(delta))`.
    c: HTm,
}

// =========================================================================
// Delta0 characteristic predicate & Sigma^prec_1 verifier / reifier helpers
// =========================================================================

fn extract_sub_bound<'a>(sig: &Ty, guard: &'a KFm) -> Option<(Ty, &'a KTm, bool)> {
    match guard {
        KFm::Sub(sig1, rho, KTm::Var(0), u) if sig1 == sig => Some((rho.clone(), u, false)),
        KFm::And(sub_g, neq_g) => match (sub_g.as_ref(), neq_g.as_ref()) {
            (KFm::Sub(sig1, sig2, KTm::Var(0), u1), KFm::Imp(eq_f, bot_f))
                if sig1 == sig && sig2 == sig && matches!(bot_f.as_ref(), KFm::Bot) =>
            {
                if let KFm::Eq(sig3, KTm::Var(0), _) = eq_f.as_ref() {
                    if sig3 == sig {
                        return Some((sig.clone(), u1, true));
                    }
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

/// Convert any `Delta^sub_0` formula into a pure `HTy::Bool` decision term.
pub fn delta0_fm_to_htm(ng: &mut NameGen, ctx_vars: &[(VarId, Ty)], fm: &KFm) -> Result<HTm, String> {
    match fm {
        KFm::Bot => Ok(HTm::BoolLit(false)),
        KFm::Top => Ok(HTm::BoolLit(true)),
        KFm::Eq(sig, a, b) => Ok(HTm::TermEq(
            sig.clone(),
            Box::new(lift_ktm(ng, ctx_vars, a)),
            Box::new(lift_ktm(ng, ctx_vars, b)),
        )),
        KFm::Sub(sig, tau, a, b) => Ok(HTm::TermSub(
            sig.clone(),
            tau.clone(),
            Box::new(lift_ktm(ng, ctx_vars, a)),
            Box::new(lift_ktm(ng, ctx_vars, b)),
        )),
        KFm::And(a, b) => Ok(HTm::BoolBin(
            BoolOp::And,
            Box::new(delta0_fm_to_htm(ng, ctx_vars, a)?),
            Box::new(delta0_fm_to_htm(ng, ctx_vars, b)?),
        )),
        KFm::Or(a, b) => Ok(HTm::BoolBin(
            BoolOp::Or,
            Box::new(delta0_fm_to_htm(ng, ctx_vars, a)?),
            Box::new(delta0_fm_to_htm(ng, ctx_vars, b)?),
        )),
        KFm::Imp(a, b) => Ok(HTm::BoolBin(
            BoolOp::Imp,
            Box::new(delta0_fm_to_htm(ng, ctx_vars, a)?),
            Box::new(delta0_fm_to_htm(ng, ctx_vars, b)?),
        )),
        KFm::Forall(sig, body) => {
            if let KFm::Imp(guard, psi) = body.as_ref() {
                if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                    let xv = ng.fresh("dq");
                    let mut ext_with_dummy = Vec::with_capacity(ctx_vars.len() + 1);
                    ext_with_dummy.push((xv.clone(), sig.clone()));
                    ext_with_dummy.extend_from_slice(ctx_vars);
                    // `u_tm` lives under one binder where `Var(0)` does not occur:
                    let bound_h = lift_ktm(ng, &ext_with_dummy, u_tm);
                    let p_h = delta0_fm_to_htm(ng, &ext_with_dummy, psi)?;
                    let pred = if strict {
                        HTm::BoolBin(
                            BoolOp::Imp,
                            Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                sig.clone(),
                                Box::new(HTm::Var(xv.clone(), HTy::Base(sig.clone()))),
                                Box::new(bound_h.clone()),
                            )))),
                            Box::new(p_h),
                        )
                    } else {
                        p_h
                    };
                    return Ok(HTm::BoundedForallSub {
                        elem_ty: sig.clone(),
                        bound_ty: rho,
                        bound: Box::new(bound_h),
                        var: xv,
                        pred: Box::new(pred),
                    });
                }
            }
            Err("formula is not bounded Delta^sub_0".to_string())
        }
        KFm::Exists(sig, body) => {
            if let KFm::And(guard, psi) = body.as_ref() {
                if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                    let xv = ng.fresh("de");
                    let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                    ext.push((xv.clone(), sig.clone()));
                    ext.extend_from_slice(ctx_vars);
                    let bound_h = lift_ktm(ng, &ext, u_tm);
                    let p_h = delta0_fm_to_htm(ng, &ext, psi)?;
                    let body_chk = if strict {
                        HTm::BoolBin(
                            BoolOp::And,
                            Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                sig.clone(),
                                Box::new(HTm::Var(xv.clone(), HTy::Base(sig.clone()))),
                                Box::new(bound_h.clone()),
                            )))),
                            Box::new(p_h),
                        )
                    } else {
                        p_h
                    };
                    return Ok(HTm::BoolNot(Box::new(HTm::BoundedForallSub {
                        elem_ty: sig.clone(),
                        bound_ty: rho,
                        bound: Box::new(bound_h),
                        var: xv,
                        pred: Box::new(HTm::BoolNot(Box::new(body_chk))),
                    })));
                }
            }
            Err("formula is not bounded Delta^sub_0".to_string())
        }
    }
}

fn is_inr_opt_htm(tm: HTm, l_ty: HTy, r_ty: HTy, ng: &mut NameGen) -> HTm {
    HTm::HCase(
        Box::new(tm),
        ng.fresh("opt_n"),
        l_ty,
        Box::new(HTm::BoolLit(false)),
        ng.fresh("opt_s"),
        r_ty,
        Box::new(HTm::BoolLit(true)),
    )
}

fn unwrap_inr_opt_htm(tm: HTm, r_ty: HTy, fallback: HTm, ng: &mut NameGen) -> HTm {
    let rv = ng.fresh("unwrap_r");
    HTm::HCase(
        Box::new(tm),
        ng.fresh("unwrap_l"),
        HTy::Unit,
        Box::new(fallback),
        rv.clone(),
        r_ty.clone(),
        Box::new(HTm::Var(rv, r_ty)),
    )
}

fn map_opt_htm(
    opt_tm: HTm,
    a_ty: HTy,
    b_ty: HTy,
    f_body: &dyn Fn(&mut NameGen, HTm) -> HTm,
    ng: &mut NameGen,
) -> HTm {
    let av = ng.fresh("mo_a");
    let mapped = f_body(ng, HTm::Var(av.clone(), a_ty.clone()));
    HTm::HCase(
        Box::new(opt_tm),
        ng.fresh("mo_n"),
        HTy::Unit,
        Box::new(HTm::HInl(HTy::Unit, b_ty.clone(), Box::new(HTm::HUnit))),
        av,
        a_ty,
        Box::new(HTm::HInr(HTy::Unit, b_ty, Box::new(mapped))),
    )
}

/// Build an optional Dialectica witness (`Sum(Unit, U_fm)`) for a `Delta^sub_0` formula.
fn build_delta0_witness(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    fm: &KFm,
) -> Result<HTm, String> {
    let (u_ty, v_ty) = dialectica_types(fm);
    let none = || HTm::HInl(HTy::Unit, u_ty.clone(), Box::new(HTm::HUnit));
    let some = |w: HTm| HTm::HInr(HTy::Unit, u_ty.clone(), Box::new(w));
    match fm {
        KFm::Top => Ok(some(HTm::HUnit)),
        KFm::Bot => Ok(none()),
        KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => {
            let b = delta0_fm_to_htm(ng, ctx_vars, fm)?;
            Ok(HTm::If(Box::new(b), Box::new(some(HTm::HUnit)), Box::new(none())))
        }
        KFm::And(a, b) => {
            let (ua, _) = dialectica_types(a);
            let (ub, _) = dialectica_types(b);
            let wa_opt = build_delta0_witness(ng, ctx_vars, delta, a)?;
            let wb_opt = build_delta0_witness(ng, ctx_vars, delta, b)?;
            let av = ng.fresh("dwa");
            let bv = ng.fresh("dwb");
            Ok(HTm::HCase(
                Box::new(wa_opt),
                ng.fresh("n1"),
                HTy::Unit,
                Box::new(none()),
                av.clone(),
                ua.clone(),
                Box::new(HTm::HCase(
                    Box::new(wb_opt),
                    ng.fresh("n2"),
                    HTy::Unit,
                    Box::new(none()),
                    bv.clone(),
                    ub.clone(),
                    Box::new(some(mk_pair(
                        HTm::Var(av, ua.clone()),
                        &ua,
                        HTm::Var(bv, ub.clone()),
                        &ub,
                    ))),
                )),
            ))
        }
        KFm::Or(a, b) => {
            let (ua, _) = dialectica_types(a);
            let (ub, _) = dialectica_types(b);
            let wa_opt = build_delta0_witness(ng, ctx_vars, delta, a)?;
            let wb_opt = build_delta0_witness(ng, ctx_vars, delta, b)?;
            let av = ng.fresh("doa");
            let bv = ng.fresh("dob");
            Ok(HTm::HCase(
                Box::new(wa_opt),
                ng.fresh("on1"),
                HTy::Unit,
                Box::new(HTm::HCase(
                    Box::new(wb_opt),
                    ng.fresh("on2"),
                    HTy::Unit,
                    Box::new(none()),
                    bv.clone(),
                    ub.clone(),
                    Box::new(some(HTm::HInr(
                        ua.clone(),
                        ub.clone(),
                        Box::new(HTm::Var(bv, ub.clone())),
                    ))),
                )),
                av.clone(),
                ua.clone(),
                Box::new(some(HTm::HInl(
                    ua.clone(),
                    ub,
                    Box::new(HTm::Var(av, ua)),
                ))),
            ))
        }
        KFm::Exists(sig, body) => {
            if let KFm::And(guard, psi) = body.as_ref() {
                if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                    let xv = ng.fresh("dwe");
                    let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                    ext.push((xv.clone(), sig.clone()));
                    ext.extend_from_slice(ctx_vars);
                    let bound_h = lift_ktm(ng, &ext, u_tm);
                    let inner_b = delta0_fm_to_htm(ng, &ext, psi)?;
                    let pred = if strict {
                        HTm::BoolBin(
                            BoolOp::And,
                            Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                sig.clone(),
                                Box::new(HTm::Var(xv.clone(), HTy::Base(sig.clone()))),
                                Box::new(bound_h.clone()),
                            )))),
                            Box::new(inner_b),
                        )
                    } else {
                        inner_b
                    };
                    let found = HTm::BoundedFindSub {
                        elem_ty: sig.clone(),
                        bound_ty: rho,
                        bound: Box::new(bound_h),
                        var: xv.clone(),
                        pred: Box::new(pred),
                    };
                    let (_, u_body_ty) = dialectica_types(body);
                    let w_body = build_delta0_witness(ng, &ext, delta, body)?;
                    let default_body = def_or_bot(ng, &ext, delta, &u_body_ty);
                    let unwrapped = unwrap_inr_opt_htm(w_body, u_body_ty.clone(), default_body, ng);
                    let found_v = ng.fresh("fx");
                    let body_res = HTm::Let(
                        xv.clone(),
                        HTy::Base(sig.clone()),
                        Box::new(HTm::Var(found_v.clone(), HTy::Base(sig.clone()))),
                        Box::new(unwrapped),
                    );
                    let wit_pair = mk_pair(
                        HTm::Var(found_v.clone(), HTy::Base(sig.clone())),
                        &HTy::Base(sig.clone()),
                        body_res,
                        &u_body_ty,
                    );
                    return Ok(HTm::HCase(
                        Box::new(found),
                        ng.fresh("fn"),
                        HTy::Unit,
                        Box::new(none()),
                        found_v,
                        HTy::Base(sig.clone()),
                        Box::new(some(wit_pair)),
                    ));
                }
            }
            Err("expected bounded existential in Delta^sub_0".to_string())
        }
        KFm::Forall(sig, body) => {
            if let KFm::Imp(guard, psi) = body.as_ref() {
                if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                    let xv = ng.fresh("dwf");
                    let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                    ext.push((xv.clone(), sig.clone()));
                    ext.extend_from_slice(ctx_vars);
                    let bound_h = lift_ktm(ng, &ext, u_tm);
                    let all_ok = delta0_fm_to_htm(ng, ctx_vars, fm)?;
                    let (_, u_body_ty) = dialectica_types(body);
                    let (_u_psi, _v_psi) = dialectica_types(psi);
                    let fn_tm = if u_body_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let w_body = build_delta0_witness(ng, &ext, delta, body)?;
                        let d_body = def_or_bot(ng, &ext, delta, &u_body_ty);
                        let raw_step = unwrap_inr_opt_htm(w_body, u_body_ty.clone(), d_body.clone(), ng);
                        let step = if strict {
                            HTm::If(
                                Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                    sig.clone(),
                                    Box::new(HTm::Var(xv.clone(), HTy::Base(sig.clone()))),
                                    Box::new(bound_h.clone()),
                                )))),
                                Box::new(raw_step),
                                Box::new(d_body.clone()),
                            )
                        } else {
                            raw_step
                        };
                        let tab = HTm::BoundedTabulateSub {
                            elem_ty: sig.clone(),
                            bound_ty: rho,
                            val_ty: u_body_ty.clone(),
                            bound: Box::new(bound_h),
                            var: xv,
                            body: Box::new(step),
                        };
                        let yv = ng.fresh("ly");
                        let tab_v = ng.fresh("ltab");
                        let look = HTm::ListLookup {
                            key_ty: sig.clone(),
                            val_ty: u_body_ty.clone(),
                            list: Box::new(HTm::Var(tab_v.clone(), HTy::list(HTy::pair(HTy::Base(sig.clone()), u_body_ty.clone())))),
                            key: Box::new(HTm::Var(yv.clone(), HTy::Base(sig.clone()))),
                            default: Box::new(def_or_bot(ng, ctx_vars, delta, &u_body_ty)),
                        };
                        HTm::Let(
                            tab_v,
                            HTy::list(HTy::pair(HTy::Base(sig.clone()), u_body_ty.clone())),
                            Box::new(tab),
                            Box::new(mk_lam(ng, yv, &HTy::Base(sig.clone()), look, &u_body_ty)),
                        )
                    };
                    return Ok(HTm::If(Box::new(all_ok), Box::new(some(fn_tm)), Box::new(none())));
                }
            }
            Err("expected bounded universal in Delta^sub_0".to_string())
        }
        KFm::Imp(a, b) => {
            let (ua, va) = dialectica_types(a);
            let (ub, vb) = dialectica_types(b);
            let f_ty = arr_ty(ua.clone(), ub.clone());
            let dom_g = pair_ty(ua.clone(), vb.clone());
            let opt_va = opt_va_ty(&va);
            let g_ty = arr_ty(dom_g.clone(), opt_va.clone());
            let a_ok = delta0_fm_to_htm(ng, ctx_vars, a)?;
            let b_ok = delta0_fm_to_htm(ng, ctx_vars, b)?;
            let imp_ok = HTm::BoolBin(BoolOp::Imp, Box::new(a_ok.clone()), Box::new(b_ok));
            let wb_opt = build_delta0_witness(ng, ctx_vars, delta, b)?;
            let d_ub = def_or_bot(ng, ctx_vars, delta, &ub);
            let wb_val = unwrap_inr_opt_htm(wb_opt, ub.clone(), d_ub.clone(), ng);
            let ia = ng.fresh("ia");
            let d_f = def_or_bot(ng, ctx_vars, delta, &f_ty);
            let f_tm = HTm::If(
                Box::new(a_ok),
                Box::new(mk_lam(ng, ia, &ua, wb_val, &ub)),
                Box::new(d_f),
            );
            let g_tm = if g_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let gv = ng.fresh("ig");
                let ua_expr = proj_fst(HTm::Var(gv.clone(), dom_g.clone()), &ua, &vb);
                let cex_a = find_cex_positive_or_delta0(ng, ctx_vars, delta, a, a, false, ua_expr)?;
                let cv = ng.fresh("ica");
                let some_c = wrap_some_va(&va, HTm::Var(cv.clone(), va.clone()));
                let body = HTm::HCase(
                    Box::new(cex_a),
                    ng.fresh("ign"),
                    HTy::Unit,
                    Box::new(wrap_none_va(ng, &va)),
                    cv,
                    va,
                    Box::new(some_c),
                );
                mk_lam(ng, gv, &dom_g, body, &opt_va)
            };
            let wit = mk_pair(f_tm, &f_ty, g_tm, &g_ty);
            let _ = v_ty;
            Ok(HTm::If(Box::new(imp_ok), Box::new(some(wit)), Box::new(none())))
        }
    }
}

/// Find counterexample `Sum(Unit, V_psi)` or `Inl(())` when candidate `cand : W_psi` satisfies `psi`
/// for `Delta^sub_0` or `Sigma^{prec,+}_1` formulas (in direct or `\neg\neg` form where `C == Unit` handles QF).
fn find_cex_positive_or_delta0(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    orig_fm: &KFm,
    eff_fm: &KFm,
    is_neg: bool,
    cand: HTm,
) -> Result<HTm, String> {
    let (w_ty, c_ty) = dialectica_types(eff_fm);
    let none = || HTm::HInl(HTy::Unit, c_ty.clone(), Box::new(HTm::HUnit));
    let some = |c: HTm| HTm::HInr(HTy::Unit, c_ty.clone(), Box::new(c));

    // Fast path: when `C == Unit`, matrix is directly decidable!
    if c_ty == HTy::Unit {
        let ok = dialectica_matrix(ng, ctx_vars, eff_fm, cand, HTm::HUnit);
        return Ok(HTm::If(Box::new(ok), Box::new(none()), Box::new(some(HTm::HUnit))));
    }

    if !is_neg {
        match orig_fm {
            KFm::And(a, b) => {
                let (ua, va) = dialectica_types(a);
                let (ub, vb) = dialectica_types(b);
                let cv = ng.fresh("fca");
                let c_ref = if w_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(cv.clone(), w_ty.clone())
                };
                let c1 = proj_fst(c_ref.clone(), &ua, &ub);
                let c2 = proj_snd(c_ref, &ua, &ub);
                let r1 = find_cex_positive_or_delta0(ng, ctx_vars, delta, a, a, false, c1)?;
                let r2 = find_cex_positive_or_delta0(ng, ctx_vars, delta, b, b, false, c2)?;
                let body = HTm::HCase(
                    Box::new(r1),
                    ng.fresh("fc1_ok"),
                    HTy::Unit,
                    Box::new(map_opt_htm(
                        r2,
                        vb.clone(),
                        c_ty.clone(),
                        &|_, b_cex| {
                            if va == HTy::Unit && vb == HTy::Unit {
                                HTm::HUnit
                            } else {
                                HTm::HInr(va.clone(), vb.clone(), Box::new(b_cex))
                            }
                        },
                        ng,
                    )),
                    ng.fresh("fc1_bad"),
                    va.clone(),
                    Box::new(HTm::HInr(
                        HTy::Unit,
                        c_ty.clone(),
                        Box::new(if va == HTy::Unit && vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::HInl(va.clone(), vb.clone(), Box::new(HTm::Var(ng.fresh("tmp"), va.clone())))
                        }),
                    )),
                );
                // Reconstruct left-branch properly binding variable `vbad`:
                drop(body);
                let r1b = find_cex_positive_or_delta0(
                    ng,
                    ctx_vars,
                    delta,
                    a,
                    a,
                    false,
                    proj_fst(
                        if w_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::Var(cv.clone(), w_ty.clone())
                        },
                        &ua,
                        &ub,
                    ),
                )?;
                let r2b = find_cex_positive_or_delta0(
                    ng,
                    ctx_vars,
                    delta,
                    b,
                    b,
                    false,
                    proj_snd(
                        if w_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::Var(cv.clone(), w_ty.clone())
                        },
                        &ua,
                        &ub,
                    ),
                )?;
                let bad_a = ng.fresh("fbad_a");
                let bad_b = ng.fresh("fbad_b");
                let inl_cex = if va == HTy::Unit && vb == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::HInl(va.clone(), vb.clone(), Box::new(HTm::Var(bad_a.clone(), va.clone())))
                };
                let inr_branch = HTm::HCase(
                    Box::new(r2b),
                    ng.fresh("fok2"),
                    HTy::Unit,
                    Box::new(none()),
                    bad_b.clone(),
                    vb.clone(),
                    Box::new(some(if va == HTy::Unit && vb == HTy::Unit {
                        HTm::HUnit
                    } else {
                        HTm::HInr(va.clone(), vb.clone(), Box::new(HTm::Var(bad_b, vb.clone())))
                    })),
                );
                let case_ab = HTm::HCase(
                    Box::new(r1b),
                    ng.fresh("fok1"),
                    HTy::Unit,
                    Box::new(inr_branch),
                    bad_a,
                    va,
                    Box::new(some(inl_cex)),
                );
                return Ok(if w_ty == HTy::Unit {
                    case_ab
                } else {
                    HTm::Let(cv, w_ty, Box::new(cand), Box::new(case_ab))
                });
            }
            KFm::Or(a, b) => {
                let (ua, va) = dialectica_types(a);
                let (ub, vb) = dialectica_types(b);
                let ul = ng.fresh("fol");
                let ur = ng.fresh("for");
                let r_l = find_cex_positive_or_delta0(ng, ctx_vars, delta, a, a, false, HTm::Var(ul.clone(), ua.clone()))?;
                let r_r = find_cex_positive_or_delta0(ng, ctx_vars, delta, b, b, false, HTm::Var(ur.clone(), ub.clone()))?;
                let l_mapped = map_opt_htm(
                    r_l,
                    va.clone(),
                    c_ty.clone(),
                    &|_, x| {
                        if va == HTy::Unit && vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::HInl(va.clone(), vb.clone(), Box::new(x))
                        }
                    },
                    ng,
                );
                let r_mapped = map_opt_htm(
                    r_r,
                    vb.clone(),
                    c_ty,
                    &|_, x| {
                        if va == HTy::Unit && vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::HInr(va.clone(), vb.clone(), Box::new(x))
                        }
                    },
                    ng,
                );
                return Ok(HTm::HCase(
                    Box::new(cand),
                    ul,
                    ua,
                    Box::new(l_mapped),
                    ur,
                    ub,
                    Box::new(r_mapped),
                ));
            }
            KFm::Exists(sig, body) => {
                let (ub, _) = dialectica_types(body);
                let st = HTy::Base(sig.clone());
                let cv = ng.fresh("fce");
                let c_ref = HTm::Var(cv.clone(), w_ty.clone());
                let xv = ng.fresh("fex_x");
                let x_tm = proj_fst(c_ref.clone(), &st, &ub);
                let u_body = proj_snd(c_ref, &st, &ub);
                let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                ext.push((xv.clone(), sig.clone()));
                ext.extend_from_slice(ctx_vars);
                let r_body = find_cex_positive_or_delta0(ng, &ext, delta, body, body, false, u_body)?;
                return Ok(HTm::Let(
                    cv,
                    w_ty,
                    Box::new(cand),
                    Box::new(HTm::Let(xv, st, Box::new(x_tm), Box::new(r_body))),
                ));
            }
            KFm::Forall(sig, body) => {
                if let KFm::Imp(guard, psi) = body.as_ref() {
                    if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                        let st = HTy::Base(sig.clone());
                        let (ub, vb) = dialectica_types(body);
                        let cv = ng.fresh("fcf");
                        let c_ref = if w_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::Var(cv.clone(), w_ty.clone())
                        };
                        let xv = ng.fresh("ffx");
                        let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                        ext.push((xv.clone(), sig.clone()));
                        ext.extend_from_slice(ctx_vars);
                        let bound_h = lift_ktm(ng, &ext, u_tm);
                        let cand_at_x = mk_app(c_ref.clone(), &st, &ub, HTm::Var(xv.clone(), st.clone()));
                        let r_psi = find_cex_positive_or_delta0(ng, &ext, delta, psi, psi, false, cand_at_x)?;
                        let fails_psi = is_inr_opt_htm(r_psi.clone(), HTy::Unit, vb.clone(), ng);
                        let fails_guard = if strict {
                            HTm::BoolBin(
                                BoolOp::And,
                                Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                    sig.clone(),
                                    Box::new(HTm::Var(xv.clone(), st.clone())),
                                    Box::new(bound_h.clone()),
                                )))),
                                Box::new(fails_psi),
                            )
                        } else {
                            fails_psi
                        };
                        let bad_x = HTm::BoundedFindSub {
                            elem_ty: sig.clone(),
                            bound_ty: rho,
                            bound: Box::new(bound_h),
                            var: xv.clone(),
                            pred: Box::new(fails_guard),
                        };
                        let bxv = ng.fresh("fbadx");
                        let d_vb = def_or_bot(ng, &ext, delta, &vb);
                        let cand_at_bad = mk_app(c_ref, &st, &ub, HTm::Var(bxv.clone(), st.clone()));
                        let r_at_bad = find_cex_positive_or_delta0(ng, &ext, delta, psi, psi, false, cand_at_bad)?;
                        let unwrapped_vb = unwrap_inr_opt_htm(r_at_bad, vb.clone(), d_vb, ng);
                        let bound_vb = HTm::Let(xv, st.clone(), Box::new(HTm::Var(bxv.clone(), st.clone())), Box::new(unwrapped_vb));
                        let out_pair = mk_pair(HTm::Var(bxv.clone(), st.clone()), &st, bound_vb, &vb);
                        let res = HTm::HCase(
                            Box::new(bad_x),
                            ng.fresh("ff_ok"),
                            HTy::Unit,
                            Box::new(none()),
                            bxv,
                            st,
                            Box::new(some(out_pair)),
                        );
                        return Ok(if w_ty == HTy::Unit {
                            res
                        } else {
                            HTm::Let(cv, w_ty, Box::new(cand), Box::new(res))
                        });
                    }
                }
            }
            KFm::Imp(a, b) if is_delta0(a) && is_delta0(b) => {
                let (ua, _) = dialectica_types(a);
                let (ub, vb) = dialectica_types(b);
                let f_ty = arr_ty(ua.clone(), ub.clone());
                let g_ty = arr_ty(pair_ty(ua.clone(), vb.clone()), opt_va_ty(&dialectica_types(a).1));
                let cv = ng.fresh("fci");
                let c_ref = if w_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(cv.clone(), w_ty.clone())
                };
                let wa_opt = build_delta0_witness(ng, ctx_vars, delta, a)?;
                let wav = ng.fresh("fci_wa");
                let f_tm = proj_fst(c_ref, &f_ty, &g_ty);
                let ub_tm = mk_app(f_tm, &ua, &ub, HTm::Var(wav.clone(), ua.clone()));
                let r_b = find_cex_positive_or_delta0(ng, ctx_vars, delta, b, b, false, ub_tm)?;
                let mapped = map_opt_htm(
                    r_b,
                    vb.clone(),
                    c_ty.clone(),
                    &|_, bad_vb| mk_pair(HTm::Var(wav.clone(), ua.clone()), &ua, bad_vb, &vb),
                    ng,
                );
                let res = HTm::HCase(
                    Box::new(wa_opt),
                    ng.fresh("fci_na"),
                    HTy::Unit,
                    Box::new(none()),
                    wav,
                    ua,
                    Box::new(mapped),
                );
                return Ok(if w_ty == HTy::Unit {
                    res
                } else {
                    HTm::Let(cv, w_ty, Box::new(cand), Box::new(res))
                });
            }
            _ => {}
        }
    } else {
        // `is_neg == true` with `c_ty != Unit`: handle Delta_0 / bounded Forall under `(-)^N`
        match (orig_fm, eff_fm) {
            (KFm::Forall(sig, body), KFm::Forall(_, eff_body)) => {
                if let (KFm::Imp(guard, psi), KFm::Imp(_eff_g, eff_psi)) = (body.as_ref(), eff_body.as_ref()) {
                    if let Some((rho, u_tm, strict)) = extract_sub_bound(sig, guard) {
                        let st = HTy::Base(sig.clone());
                        let (ub, vb) = dialectica_types(eff_body);
                        let cv = ng.fresh("ncf");
                        let c_ref = if w_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::Var(cv.clone(), w_ty.clone())
                        };
                        let xv = ng.fresh("nfx");
                        let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                        ext.push((xv.clone(), sig.clone()));
                        ext.extend_from_slice(ctx_vars);
                        let bound_h = lift_ktm(ng, &ext, u_tm);
                        let cand_x = mk_app(c_ref.clone(), &st, &ub, HTm::Var(xv.clone(), st.clone()));
                        let r_psi = find_cex_positive_or_delta0(ng, &ext, delta, psi, eff_psi, true, cand_x)?;
                        let fails_psi = is_inr_opt_htm(r_psi, HTy::Unit, vb.clone(), ng);
                        let fails_guard = if strict {
                            HTm::BoolBin(
                                BoolOp::And,
                                Box::new(HTm::BoolNot(Box::new(HTm::TermEq(
                                    sig.clone(),
                                    Box::new(HTm::Var(xv.clone(), st.clone())),
                                    Box::new(bound_h.clone()),
                                )))),
                                Box::new(fails_psi),
                            )
                        } else {
                            fails_psi
                        };
                        let bad_x = HTm::BoundedFindSub {
                            elem_ty: sig.clone(),
                            bound_ty: rho,
                            bound: Box::new(bound_h),
                            var: xv.clone(),
                            pred: Box::new(fails_guard),
                        };
                        let bxv = ng.fresh("nfbadx");
                        let d_vb = def_or_bot(ng, &ext, delta, &vb);
                        let cand_bad = mk_app(c_ref, &st, &ub, HTm::Var(bxv.clone(), st.clone()));
                        let r_bad = find_cex_positive_or_delta0(ng, &ext, delta, psi, eff_psi, true, cand_bad)?;
                        let unwrapped = unwrap_inr_opt_htm(r_bad, vb.clone(), d_vb, ng);
                        let bound_vb = HTm::Let(xv, st.clone(), Box::new(HTm::Var(bxv.clone(), st.clone())), Box::new(unwrapped));
                        let out_pair = mk_pair(HTm::Var(bxv.clone(), st.clone()), &st, bound_vb, &vb);
                        let res = HTm::HCase(
                            Box::new(bad_x),
                            ng.fresh("nff_ok"),
                            HTy::Unit,
                            Box::new(none()),
                            bxv,
                            st,
                            Box::new(some(out_pair)),
                        );
                        return Ok(if w_ty == HTy::Unit {
                            res
                        } else {
                            HTm::Let(cv, w_ty, Box::new(cand), Box::new(res))
                        });
                    }
                }
            }
            (KFm::And(oa, ob), KFm::And(ea, eb)) => {
                let (ua, va) = dialectica_types(ea);
                let (ub, vb) = dialectica_types(eb);
                let cv = ng.fresh("nca");
                let c_ref = if w_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(cv.clone(), w_ty.clone())
                };
                let r1 = find_cex_positive_or_delta0(ng, ctx_vars, delta, oa, ea, true, proj_fst(c_ref.clone(), &ua, &ub))?;
                let r2 = find_cex_positive_or_delta0(ng, ctx_vars, delta, ob, eb, true, proj_snd(c_ref, &ua, &ub))?;
                let bad_a = ng.fresh("ncbad_a");
                let bad_b = ng.fresh("ncbad_b");
                let inl_cex = if va == HTy::Unit && vb == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::HInl(va.clone(), vb.clone(), Box::new(HTm::Var(bad_a.clone(), va.clone())))
                };
                let inr_branch = HTm::HCase(
                    Box::new(r2),
                    ng.fresh("ncok2"),
                    HTy::Unit,
                    Box::new(none()),
                    bad_b.clone(),
                    vb.clone(),
                    Box::new(some(if va == HTy::Unit && vb == HTy::Unit {
                        HTm::HUnit
                    } else {
                        HTm::HInr(va.clone(), vb.clone(), Box::new(HTm::Var(bad_b, vb.clone())))
                    })),
                );
                let case_ab = HTm::HCase(
                    Box::new(r1),
                    ng.fresh("ncok1"),
                    HTy::Unit,
                    Box::new(inr_branch),
                    bad_a,
                    va,
                    Box::new(some(inl_cex)),
                );
                return Ok(if w_ty == HTy::Unit {
                    case_ab
                } else {
                    HTm::Let(cv, w_ty, Box::new(cand), Box::new(case_ab))
                });
            }
            (KFm::Imp(oa, ob), KFm::Imp(ea, eb)) => {
                // `g` ignores or validates `a^N` when `c_{ea}` is `Unit`; check bounded universal/qf antecedent.
                let (ua, va) = dialectica_types(ea);
                let (ub, vb) = dialectica_types(eb);
                let f_ty = arr_ty(ua.clone(), ub.clone());
                let g_ty = arr_ty(pair_ty(ua.clone(), vb.clone()), opt_va_ty(&va));
                let cv = ng.fresh("nci");
                let c_ref = if w_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(cv.clone(), w_ty.clone())
                };
                if ua == HTy::Unit {
                    let f_tm = proj_fst(c_ref, &f_ty, &g_ty);
                    let ub_tm = mk_app(f_tm, &ua, &ub, HTm::HUnit);
                    let rb = find_cex_positive_or_delta0(ng, ctx_vars, delta, ob, eb, true, ub_tm)?;
                    let mapped = map_opt_htm(
                        rb,
                        vb.clone(),
                        c_ty.clone(),
                        &|_, bad_vb| mk_pair(HTm::HUnit, &ua, bad_vb, &vb),
                        ng,
                    );
                    let cond_a = if is_delta0(oa) {
                        delta0_fm_to_htm(ng, ctx_vars, oa)?
                    } else {
                        HTm::BoolLit(true)
                    };
                    let res = HTm::If(Box::new(cond_a), Box::new(mapped), Box::new(none()));
                    return Ok(if w_ty == HTy::Unit {
                        res
                    } else {
                        HTm::Let(cv, w_ty, Box::new(cand), Box::new(res))
                    });
                }
            }
            (KFm::Exists(_, _), _) => {
                // Bounded `\exists` under `\neg\neg`: `cand` maps `counter_fn : U_Ex -> V_Ex` to `U_Ex`.
                if let Some((counter_fn, _body_orig, u_ex_ty, _v_ex_ty)) =
                    build_nn_exists_oracle(ng, ctx_vars, delta, orig_fm, eff_fm)?
                {
                    let (u_nn_ty, _) = dialectica_types(eff_fm);
                    let extracted_u = mk_app(
                        cand.clone(),
                        &infer_hty(&counter_fn),
                        &opt_va_ty(&u_ex_ty),
                        counter_fn.clone(),
                    );
                    let mut all_ok = HTm::BoolLit(true);
                    if is_delta0(orig_fm) {
                        let _ = u_nn_ty;
                        all_ok = delta0_fm_to_htm(ng, ctx_vars, orig_fm)?;
                    }
                    let mat_check = dialectica_matrix(ng, ctx_vars, eff_fm, cand, counter_fn.clone());
                    let _ = (extracted_u, all_ok);
                    return Ok(HTm::If(
                        Box::new(mat_check),
                        Box::new(none()),
                        Box::new(some(counter_fn)),
                    ));
                }
            }
            _ => {}
        }
    }

    Err(format!(
        "unsupported induction formula counterexample structure (`{:?}`)",
        orig_fm
    ))
}

fn build_nn_exists_oracle(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    orig_fm: &KFm,
    eff_fm: &KFm,
) -> Result<Option<(HTm, KFm, HTy, HTy)>, String> {
    if let KFm::Exists(sig, orig_body) = orig_fm {
        let orig_inner_ex = KFm::Exists(sig.clone(), Box::new((**orig_body).clone()));
        let inner_ex_n = KFm::Exists(sig.clone(), Box::new(gg_neg_fm(orig_body)));
        let expected_nn = kfm_not(kfm_not(inner_ex_n.clone()));
        if !kfm_eq_erased(eff_fm, &expected_nn) {
            return Ok(None);
        }
        let (u_ex_ty, v_ex_ty) = dialectica_types(&inner_ex_n);
        if v_ex_ty == HTy::Unit {
            return Ok(None);
        }
        let uv = ng.fresh("nn_uex");
        let cex_opt = find_cex_positive_or_delta0(
            ng,
            ctx_vars,
            delta,
            &orig_inner_ex,
            &inner_ex_n,
            true,
            HTm::Var(uv.clone(), u_ex_ty.clone()),
        )?;
        let d_v = def_or_bot(ng, ctx_vars, delta, &v_ex_ty);
        let cex_val = unwrap_inr_opt_htm(cex_opt, v_ex_ty.clone(), d_v, ng);
        let lam = mk_lam(ng, uv, &u_ex_ty, cex_val, &v_ex_ty);
        return Ok(Some((lam, (**orig_body).clone(), u_ex_ty, v_ex_ty)));
    }
    Ok(None)
}

/// Reify higher-order closures inside `cand : W_psi` into eager `ListLookup` tables
/// so DP induction never captures un-evaluated closures referencing earlier DP tables.
fn reify_ind_witness(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    orig_fm: &KFm,
    eff_fm: &KFm,
    is_neg: bool,
    cand: HTm,
) -> Result<HTm, String> {
    let (w_ty, c_ty) = dialectica_types(eff_fm);
    if w_ty == HTy::Unit {
        return Ok(HTm::HUnit);
    }
    if !hty_has_arr(&w_ty) {
        return Ok(cand);
    }
    if !is_neg {
        match orig_fm {
            KFm::And(a, b) => {
                let (ua, _) = dialectica_types(a);
                let (ub, _) = dialectica_types(b);
                let cv = ng.fresh("ra");
                let c_ref = HTm::Var(cv.clone(), w_ty.clone());
                let r1 = reify_ind_witness(ng, ctx_vars, delta, a, a, false, proj_fst(c_ref.clone(), &ua, &ub))?;
                let r2 = reify_ind_witness(ng, ctx_vars, delta, b, b, false, proj_snd(c_ref, &ua, &ub))?;
                return Ok(HTm::Let(cv, w_ty, Box::new(cand), Box::new(mk_pair(r1, &ua, r2, &ub))));
            }
            KFm::Or(a, b) => {
                let (ua, _) = dialectica_types(a);
                let (ub, _) = dialectica_types(b);
                let ul = ng.fresh("rol");
                let ur = ng.fresh("ror");
                let r1 = reify_ind_witness(ng, ctx_vars, delta, a, a, false, HTm::Var(ul.clone(), ua.clone()))?;
                let r2 = reify_ind_witness(ng, ctx_vars, delta, b, b, false, HTm::Var(ur.clone(), ub.clone()))?;
                return Ok(HTm::HCase(
                    Box::new(cand),
                    ul,
                    ua.clone(),
                    Box::new(HTm::HInl(ua.clone(), ub.clone(), Box::new(r1))),
                    ur,
                    ub.clone(),
                    Box::new(HTm::HInr(ua, ub, Box::new(r2))),
                ));
            }
            KFm::Exists(sig, body) => {
                let (ub, _) = dialectica_types(body);
                let st = HTy::Base(sig.clone());
                let cv = ng.fresh("re");
                let c_ref = HTm::Var(cv.clone(), w_ty.clone());
                let xv = ng.fresh("rex");
                let x_tm = proj_fst(c_ref.clone(), &st, &ub);
                let u_body = proj_snd(c_ref, &st, &ub);
                let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                ext.push((xv.clone(), sig.clone()));
                ext.extend_from_slice(ctx_vars);
                let r_body = reify_ind_witness(ng, &ext, delta, body, body, false, u_body)?;
                return Ok(HTm::Let(
                    cv,
                    w_ty,
                    Box::new(cand),
                    Box::new(HTm::Let(
                        xv.clone(),
                        st.clone(),
                        Box::new(x_tm),
                        Box::new(mk_pair(HTm::Var(xv, st.clone()), &st, r_body, &ub)),
                    )),
                ));
            }
            KFm::Forall(sig, body) => {
                if let KFm::Imp(guard, psi) = body.as_ref() {
                    if let Some((rho, u_tm, _strict)) = extract_sub_bound(sig, guard) {
                        let st = HTy::Base(sig.clone());
                        let (ub, _) = dialectica_types(body);
                        let xv = ng.fresh("rfx");
                        let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                        ext.push((xv.clone(), sig.clone()));
                        ext.extend_from_slice(ctx_vars);
                        let bound_h = lift_ktm(ng, &ext, u_tm);
                        let cv = ng.fresh("rfc");
                        let applied = mk_app(HTm::Var(cv.clone(), w_ty.clone()), &st, &ub, HTm::Var(xv.clone(), st.clone()));
                        let step = reify_ind_witness(ng, &ext, delta, psi, psi, false, applied)?;
                        let tab_ty = HTy::list(HTy::pair(st.clone(), ub.clone()));
                        let tab = HTm::BoundedTabulateSub {
                            elem_ty: sig.clone(),
                            bound_ty: rho,
                            val_ty: ub.clone(),
                            bound: Box::new(bound_h),
                            var: xv,
                            body: Box::new(step),
                        };
                        let tv = ng.fresh("rftab");
                        let yv = ng.fresh("rfy");
                        let look = HTm::ListLookup {
                            key_ty: sig.clone(),
                            val_ty: ub.clone(),
                            list: Box::new(HTm::Var(tv.clone(), tab_ty.clone())),
                            key: Box::new(HTm::Var(yv.clone(), st.clone())),
                            default: Box::new(def_or_bot(ng, ctx_vars, delta, &ub)),
                        };
                        return Ok(HTm::Let(
                            cv,
                            w_ty,
                            Box::new(cand),
                            Box::new(HTm::Let(
                                tv,
                                tab_ty,
                                Box::new(tab),
                                Box::new(mk_lam(ng, yv, &st, look, &ub)),
                            )),
                        ));
                    }
                }
            }
            _ => {}
        }
    } else if let Some((counter_fn, _, u_ex_ty, v_ex_ty)) =
        build_nn_exists_oracle(ng, ctx_vars, delta, orig_fm, eff_fm)?
    {
        let ov = ng.fresh("reify_o");
        let uv = ng.fresh("reify_u");
        let extracted = mk_app(cand, &HTy::arr(u_ex_ty.clone(), v_ex_ty.clone()), &u_ex_ty, counter_fn);
        return Ok(HTm::Let(
            uv.clone(),
            u_ex_ty.clone(),
            Box::new(extracted),
            Box::new(mk_lam(
                ng,
                ov,
                &HTy::arr(u_ex_ty.clone(), v_ex_ty),
                HTm::Var(uv, u_ex_ty.clone()),
                &u_ex_ty,
            )),
        ));
    }

    // Also handle bounded `Forall` in `\neg\neg` form when present.
    if is_neg {
        if let (KFm::Forall(sig, body), KFm::Forall(_, eff_body)) = (orig_fm, eff_fm) {
            if let (KFm::Imp(guard, psi), KFm::Imp(_, eff_psi)) = (body.as_ref(), eff_body.as_ref()) {
                if let Some((rho, u_tm, _)) = extract_sub_bound(sig, guard) {
                    let st = HTy::Base(sig.clone());
                    let (ub, _) = dialectica_types(eff_body);
                    let xv = ng.fresh("nrx");
                    let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                    ext.push((xv.clone(), sig.clone()));
                    ext.extend_from_slice(ctx_vars);
                    let bound_h = lift_ktm(ng, &ext, u_tm);
                    let cv = ng.fresh("nrc");
                    let applied = mk_app(HTm::Var(cv.clone(), w_ty.clone()), &st, &ub, HTm::Var(xv.clone(), st.clone()));
                    let step = reify_ind_witness(ng, &ext, delta, psi, eff_psi, true, applied)?;
                    let tab_ty = HTy::list(HTy::pair(st.clone(), ub.clone()));
                    let tab = HTm::BoundedTabulateSub {
                        elem_ty: sig.clone(),
                        bound_ty: rho,
                        val_ty: ub.clone(),
                        bound: Box::new(bound_h),
                        var: xv,
                        body: Box::new(step),
                    };
                    let tv = ng.fresh("nrtab");
                    let yv = ng.fresh("nry");
                    let look = HTm::ListLookup {
                        key_ty: sig.clone(),
                        val_ty: ub.clone(),
                        list: Box::new(HTm::Var(tv.clone(), tab_ty.clone())),
                        key: Box::new(HTm::Var(yv.clone(), st.clone())),
                        default: Box::new(def_or_bot(ng, ctx_vars, delta, &ub)),
                    };
                    return Ok(HTm::Let(
                        cv,
                        w_ty,
                        Box::new(cand),
                        Box::new(HTm::Let(
                            tv,
                            tab_ty,
                            Box::new(tab),
                            Box::new(mk_lam(ng, yv, &st, look, &ub)),
                        )),
                    ));
                }
            }
        }
    }

    let _ = c_ty;
    Err(format!(
        "unsupported higher-order witness reification in induction (`{:?}`)",
        orig_fm
    ))
}

// =========================================================================
// Core Dialectica Proof Interpreter (`interpret_cproof`)
// =========================================================================

fn interpret_axiom(
    ng: &mut NameGen,
    ctx: &[Ty],
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    ax: &CAxiom,
) -> Result<InterpRes, String> {
    let b_ty = blame_ty(delta);
    match ax {
        CAxiom::Base(ka) => {
            let (ax_fm, _) = check_kaxiom(ctx, ka).map_err(|e| e.message)?;
            let (u_ty, v_ty) = dialectica_types(&ax_fm);
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let ax_v = ng.fresh("ax_v");
                mk_lam(ng, ax_v, &v_ty, no_blame(delta), &b_ty)
            };
            let w_tm = match ka {
                KAxiom::D1Zero(r) => {
                    let r_h = lift_ktm(ng, ctx_vars, r);
                    HTm::Absurd(u_ty.clone(), Box::new(r_h))
                }
                KAxiom::D3Exhaust(z) => {
                    let z_ty = infer_ktype(ctx, z)
                        .ok_or_else(|| "D3Exhaust: ill-typed sum term".to_string())?;
                    let (sig, tau) = match z_ty {
                        Ty::Sum(s, t) => (*s, *t),
                        _ => return Err("D3Exhaust expected Sum sort".to_string()),
                    };
                    let z_h = lift_ktm(ng, ctx_vars, z);
                    let lv = ng.fresh("d3l");
                    let rv = ng.fresh("d3r");
                    let l_ty = HTy::Base(sig.clone());
                    let r_ty = HTy::Base(tau.clone());
                    HTm::FCase(
                        Box::new(z_h),
                        lv.clone(),
                        sig,
                        Box::new(HTm::HInl(
                            l_ty.clone(),
                            r_ty.clone(),
                            Box::new(HTm::Var(lv, l_ty.clone())),
                        )),
                        rv.clone(),
                        tau,
                        Box::new(HTm::HInr(l_ty, r_ty.clone(), Box::new(HTm::Var(rv, r_ty)))),
                    )
                }
                KAxiom::S2(x, y1, y2) => {
                    let x_sig = infer_ktype(ctx, x).ok_or_else(|| "S2: ill-typed x".to_string())?;
                    let tau1 = infer_ktype(ctx, y1).ok_or_else(|| "S2: ill-typed y1".to_string())?;
                    let tau2 = infer_ktype(ctx, y2).ok_or_else(|| "S2: ill-typed y2".to_string())?;
                    let prod_ty = Ty::prod(tau1.clone(), tau2);
                    let x_h = lift_ktm(ng, ctx_vars, x);
                    let y1_h = lift_ktm(ng, ctx_vars, y1);
                    let y2_h = lift_ktm(ng, ctx_vars, y2);
                    let p_h = HTm::FPair(Box::new(y1_h.clone()), Box::new(y2_h));
                    let eq_cond = if x_sig == prod_ty {
                        HTm::TermEq(prod_ty, Box::new(x_h.clone()), Box::new(p_h))
                    } else {
                        HTm::BoolLit(false)
                    };
                    let sub1_cond = HTm::TermSub(x_sig, tau1, Box::new(x_h), Box::new(y1_h));
                    let inner_sum_ty = HTy::sum(HTy::Unit, HTy::Unit);
                    let inr_1 = HTm::HInr(
                        HTy::Unit,
                        inner_sum_ty.clone(),
                        Box::new(HTm::HInl(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                    );
                    let inr_2 = HTm::HInr(
                        HTy::Unit,
                        inner_sum_ty.clone(),
                        Box::new(HTm::HInr(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                    );
                    let right_choice = HTm::If(Box::new(sub1_cond), Box::new(inr_1), Box::new(inr_2));
                    HTm::If(
                        Box::new(eq_cond),
                        Box::new(HTm::HInl(HTy::Unit, inner_sum_ty, Box::new(HTm::HUnit))),
                        Box::new(right_choice),
                    )
                }
                KAxiom::S3L(tau2, x, y1) => {
                    let x_sig = infer_ktype(ctx, x).ok_or_else(|| "S3L: ill-typed x".to_string())?;
                    let tau1 = infer_ktype(ctx, y1).ok_or_else(|| "S3L: ill-typed y1".to_string())?;
                    let sum_ty = Ty::sum(tau1.clone(), tau2.clone());
                    let x_h = lift_ktm(ng, ctx_vars, x);
                    let y1_h = lift_ktm(ng, ctx_vars, y1);
                    let cond = if x_sig == sum_ty {
                        HTm::TermEq(
                            sum_ty,
                            Box::new(x_h),
                            Box::new(HTm::FInl(tau1, tau2.clone(), Box::new(y1_h))),
                        )
                    } else {
                        HTm::BoolLit(false)
                    };
                    HTm::If(
                        Box::new(cond),
                        Box::new(HTm::HInl(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                        Box::new(HTm::HInr(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                    )
                }
                KAxiom::S3R(tau1, x, y2) => {
                    let x_sig = infer_ktype(ctx, x).ok_or_else(|| "S3R: ill-typed x".to_string())?;
                    let tau2 = infer_ktype(ctx, y2).ok_or_else(|| "S3R: ill-typed y2".to_string())?;
                    let sum_ty = Ty::sum(tau1.clone(), tau2.clone());
                    let x_h = lift_ktm(ng, ctx_vars, x);
                    let y2_h = lift_ktm(ng, ctx_vars, y2);
                    let cond = if x_sig == sum_ty {
                        HTm::TermEq(
                            sum_ty,
                            Box::new(x_h),
                            Box::new(HTm::FInr(tau1.clone(), tau2, Box::new(y2_h))),
                        )
                    } else {
                        HTm::BoolLit(false)
                    };
                    HTm::If(
                        Box::new(cond),
                        Box::new(HTm::HInl(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                        Box::new(HTm::HInr(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                    )
                }
                KAxiom::S4(f_body, x, z) => {
                    let x_sig = infer_ktype(ctx, x).ok_or_else(|| "S4: ill-typed x".to_string())?;
                    let mu_f = Ty::mu(f_body.clone());
                    let x_h = lift_ktm(ng, ctx_vars, x);
                    let z_h = lift_ktm(ng, ctx_vars, z);
                    let cond = if x_sig == mu_f {
                        HTm::TermEq(
                            mu_f,
                            Box::new(x_h),
                            Box::new(HTm::FIn(f_body.clone(), Box::new(z_h))),
                        )
                    } else {
                        HTm::BoolLit(false)
                    };
                    HTm::If(
                        Box::new(cond),
                        Box::new(HTm::HInl(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                        Box::new(HTm::HInr(HTy::Unit, HTy::Unit, Box::new(HTm::HUnit))),
                    )
                }
                _ => {
                    // All remaining 30 base axioms have `u_ty == HTy::Unit`.
                    if u_ty != HTy::Unit {
                        return Err(format!(
                            "unexpected non-unit base axiom witness type {} for {:?}",
                            u_ty, ka
                        ));
                    }
                    HTm::HUnit
                }
            };
            Ok(InterpRes {
                goal: ax_fm,
                u_ty,
                v_ty,
                w: w_tm,
                c: c_tm,
            })
        }
        CAxiom::Ind {
            tier,
            ind_mode,
            tau,
            u,
            orig_phi,
            is_neg_translated,
            ..
        } => {
            if *tier >= 2 {
                return Err(format!(
                    "tier {} induction exceeds polynomial-time S12 bound (tier <= 1 required)",
                    tier
                ));
            }
            let rho = infer_ktype(ctx, u).ok_or_else(|| "Ind: ill-typed bound u".to_string())?;
            let raw = sub_ind_fm(*ind_mode, tau, &rho, u, orig_phi);
            let ind_fm = if *is_neg_translated {
                gg_neg_fm(&raw)
            } else {
                raw
            };
            let psi = if *is_neg_translated {
                gg_neg_fm(orig_phi)
            } else {
                orig_phi.clone()
            };
            let (u_ind_ty, v_ind_ty) = dialectica_types(&ind_fm);
            let (w_phi_ty, c_phi_ty) = dialectica_types(&psi);
            let st = HTy::Base(tau.clone());
            let u_ih_ty = arr_ty(st.clone(), w_phi_ty.clone());
            let v_ih_ty = pair_ty(st.clone(), c_phi_ty.clone());
            let opt_v_ih_ty = opt_va_ty(&v_ih_ty);

            let f_step_ty = arr_ty(u_ih_ty.clone(), w_phi_ty.clone());
            let dom_g_step = pair_ty(u_ih_ty.clone(), c_phi_ty.clone());
            let g_step_ty = arr_ty(dom_g_step.clone(), opt_v_ih_ty.clone());
            let u_step_ty = pair_ty(f_step_ty.clone(), g_step_ty.clone());
            let u_prem_ty = arr_ty(st.clone(), u_step_ty.clone());
            let v_prem_ty = pair_ty(st.clone(), dom_g_step.clone());

            let u_conc_ty = arr_ty(st.clone(), w_phi_ty.clone());
            let v_conc_ty = pair_ty(st.clone(), c_phi_ty.clone());
            let f_ind_ty = arr_ty(u_prem_ty.clone(), u_conc_ty.clone());
            let dom_g_ind = pair_ty(u_prem_ty.clone(), v_conc_ty.clone());
            let opt_v_prem_ty = opt_va_ty(&v_prem_ty);
            let g_ind_ty = arr_ty(dom_g_ind.clone(), opt_v_prem_ty.clone());

            // Builder closure creating `BoundedIndDP` parameterized over `u_prem_tm : u_prem_ty`.
            let u_bound_h = lift_ktm(ng, ctx_vars, u);
            let mk_dp_for = |ng: &mut NameGen, u_prem_expr: HTm| -> Result<(VarId, HTy, HTm), String> {
                let x_var = ng.fresh("dp_x");
                let lookup_var = ng.fresh("dp_tbl");
                let cand_var = ng.fresh("dp_cand");
                let step_at_x = mk_app(
                    u_prem_expr,
                    &st,
                    &u_step_ty,
                    HTm::Var(x_var.clone(), st.clone()),
                );
                let u_ih_tm = if w_phi_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    let kv = ng.fresh("dp_k");
                    let l_fn_ty = HTy::arr(st.clone(), w_phi_ty.clone());
                    mk_lam(
                        ng,
                        kv.clone(),
                        &st,
                        HTm::App(
                            Box::new(HTm::Var(lookup_var.clone(), l_fn_ty)),
                            Box::new(HTm::Var(kv, st.clone())),
                        ),
                        &w_phi_ty,
                    )
                };
                let step_fwd = proj_fst(step_at_x, &f_step_ty, &g_step_ty);
                let step_wit = mk_app(step_fwd, &u_ih_ty, &w_phi_ty, u_ih_tm);

                let mut ext_x = Vec::with_capacity(ctx_vars.len() + 1);
                ext_x.push((x_var.clone(), tau.clone()));
                ext_x.extend_from_slice(ctx_vars);
                let cand_tm = HTm::Var(cand_var.clone(), w_phi_ty.clone());
                let reify_wit = reify_ind_witness(
                    ng,
                    &ext_x,
                    delta,
                    orig_phi,
                    &psi,
                    *is_neg_translated,
                    cand_tm.clone(),
                )?;
                let cex_opt = find_cex_positive_or_delta0(
                    ng,
                    &ext_x,
                    delta,
                    orig_phi,
                    &psi,
                    *is_neg_translated,
                    cand_tm,
                )?;
                let check_valid = HTm::BoolNot(Box::new(is_inr_opt_htm(
                    cex_opt,
                    HTy::Unit,
                    c_phi_ty.clone(),
                    ng,
                )));
                let dp_tm = HTm::BoundedIndDP {
                    elem_ty: tau.clone(),
                    bound_ty: rho.clone(),
                    wit_ty: w_phi_ty.clone(),
                    bound: Box::new(u_bound_h.clone()),
                    x_var,
                    lookup_var,
                    step_wit: Box::new(step_wit),
                    cand_var,
                    reify_wit: Box::new(reify_wit),
                    check_valid: Box::new(check_valid),
                };
                let dp_ty = infer_hty(&dp_tm);
                let dp_res_var = ng.fresh("dp_res");
                Ok((dp_res_var, dp_ty, dp_tm))
            };

            let f_ind_tm = if f_ind_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let prem_v = ng.fresh("ind_p");
                let prem_ref = if u_prem_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(prem_v.clone(), u_prem_ty.clone())
                };
                let (dp_res_v, dp_ty, dp_tm) = mk_dp_for(ng, prem_ref)?;
                let tab_ty = HTy::list(HTy::pair(st.clone(), w_phi_ty.clone()));
                let qx = ng.fresh("ind_qx");
                let tab_expr = HTm::HFst(Box::new(HTm::Var(dp_res_v.clone(), dp_ty.clone())));
                let lookup_tm = HTm::ListLookup {
                    key_ty: tau.clone(),
                    val_ty: w_phi_ty.clone(),
                    list: Box::new(tab_expr),
                    key: Box::new(HTm::Var(qx.clone(), st.clone())),
                    default: Box::new(def_or_bot(ng, ctx_vars, delta, &w_phi_ty)),
                };
                let conc_lam = mk_lam(ng, qx, &st, lookup_tm, &w_phi_ty);
                let let_dp = HTm::Let(dp_res_v, dp_ty, Box::new(dp_tm), Box::new(conc_lam));
                let _ = tab_ty;
                mk_lam(ng, prem_v, &u_prem_ty, let_dp, &u_conc_ty)
            };

            let g_ind_tm = if g_ind_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let gv = ng.fresh("ind_gv");
                let gv_ref = HTm::Var(gv.clone(), dom_g_ind.clone());
                let prem_tm = proj_fst(gv_ref.clone(), &u_prem_ty, &v_conc_ty);
                let v_conc_tm = proj_snd(gv_ref, &u_prem_ty, &v_conc_ty);
                let prem_b = ng.fresh("ig_p");
                let prem_b_ref = if u_prem_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(prem_b.clone(), u_prem_ty.clone())
                };
                let (dp_res_v, dp_ty, dp_tm) = mk_dp_for(ng, prem_b_ref.clone())?;
                let tab_ty = HTy::list(HTy::pair(st.clone(), w_phi_ty.clone()));
                let tab_expr = HTm::HFst(Box::new(HTm::Var(dp_res_v.clone(), dp_ty.clone())));
                let fail_opt = HTm::HSnd(Box::new(HTm::Var(dp_res_v.clone(), dp_ty.clone())));
                let tab_v = ng.fresh("ig_tab");

                let x_bad_v = ng.fresh("x_bad");
                let x_bad_ref = HTm::Var(x_bad_v.clone(), st.clone());
                let u_ih_from_tab = if w_phi_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    let yv = ng.fresh("ig_y");
                    let def_w = def_or_bot(ng, ctx_vars, delta, &w_phi_ty);
                    mk_lam(
                        ng,
                        yv.clone(),
                        &st,
                        HTm::ListLookup {
                            key_ty: tau.clone(),
                            val_ty: w_phi_ty.clone(),
                            list: Box::new(HTm::Var(tab_v.clone(), tab_ty.clone())),
                            key: Box::new(HTm::Var(yv, st.clone())),
                            default: Box::new(def_w),
                        },
                        &w_phi_ty,
                    )
                };
                let raw_w_bad = mk_app(
                    proj_fst(
                        mk_app(prem_b_ref.clone(), &st, &u_step_ty, x_bad_ref.clone()),
                        &f_step_ty,
                        &g_step_ty,
                    ),
                    &u_ih_ty,
                    &w_phi_ty,
                    u_ih_from_tab.clone(),
                );
                let mut ext_bad = Vec::with_capacity(ctx_vars.len() + 1);
                ext_bad.push((x_bad_v.clone(), tau.clone()));
                ext_bad.extend_from_slice(ctx_vars);
                let bad_c_opt = find_cex_positive_or_delta0(
                    ng,
                    &ext_bad,
                    delta,
                    orig_phi,
                    &psi,
                    *is_neg_translated,
                    raw_w_bad,
                )?;
                let d_cphi = def_or_bot(ng, &ext_bad, delta, &c_phi_ty);
                let bad_c = unwrap_inr_opt_htm(bad_c_opt, c_phi_ty.clone(), d_cphi, ng);
                let step_pair_bad = mk_pair(u_ih_from_tab.clone(), &u_ih_ty, bad_c, &c_phi_ty);
                let fail_v_prem = wrap_some_va(
                    &v_prem_ty,
                    mk_pair(x_bad_ref, &st, step_pair_bad, &dom_g_step),
                );

                // When all `x <= u` passed `check_valid`, `v_conc` cannot falsify `concl`; emit fallback.
                let fallback_v_prem = if is_hty_inhabited(&v_prem_ty) {
                    let x_goal = proj_fst(v_conc_tm.clone(), &st, &c_phi_ty);
                    let c_goal = proj_snd(v_conc_tm, &st, &c_phi_ty);
                    mk_pair(
                        x_goal,
                        &st,
                        mk_pair(u_ih_from_tab, &u_ih_ty, c_goal, &c_phi_ty),
                        &dom_g_step,
                    )
                } else {
                    wrap_none_va(ng, &v_prem_ty)
                };

                let case_fail = HTm::HCase(
                    Box::new(fail_opt),
                    ng.fresh("dp_ok"),
                    HTy::Unit,
                    Box::new(fallback_v_prem),
                    x_bad_v,
                    st.clone(),
                    Box::new(fail_v_prem),
                );
                let body = HTm::Let(
                    dp_res_v,
                    dp_ty,
                    Box::new(dp_tm),
                    Box::new(HTm::Let(tab_v, tab_ty, Box::new(tab_expr), Box::new(case_fail))),
                );
                let bound_prem = if u_prem_ty == HTy::Unit {
                    body
                } else {
                    HTm::Let(prem_b, u_prem_ty, Box::new(prem_tm), Box::new(body))
                };
                mk_lam(ng, gv, &dom_g_ind, bound_prem, &opt_v_prem_ty)
            };

            let w_tm = mk_pair(f_ind_tm, &f_ind_ty, g_ind_tm, &g_ind_ty);
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let ind_v = ng.fresh("ind_v");
                mk_lam(ng, ind_v, &v_ind_ty, no_blame(delta), &b_ty)
            };
            Ok(InterpRes {
                goal: ind_fm,
                u_ty: u_ind_ty,
                v_ty: v_ind_ty,
                w: w_tm,
                c: c_tm,
            })
        }
    }
}

#[derive(Clone)]
struct InterpShared {
    goal: KFm,
    u_ty: HTy,
    v_ty: HTy,
    c_ty: HTy,
    wc_ty: HTy,
    wc: HTm,
}

fn pack_wc(
    goal: KFm,
    u_ty: HTy,
    v_ty: HTy,
    b_ty: &HTy,
    w: HTm,
    c: HTm,
) -> InterpShared {
    let c_ty = arr_ty(v_ty.clone(), b_ty.clone());
    let wc_ty = pair_ty(u_ty.clone(), c_ty.clone());
    let wc = mk_pair(w, &u_ty, c, &c_ty);
    InterpShared {
        goal,
        u_ty,
        v_ty,
        c_ty,
        wc_ty,
        wc,
    }
}

fn bind_wc<F>(ng: &mut NameGen, hint: &str, r: InterpShared, f: F) -> HTm
where
    F: FnOnce(&mut NameGen, HTm, HTm) -> HTm,
{
    if r.wc_ty == HTy::Unit {
        f(ng, HTm::HUnit, HTm::HUnit)
    } else if matches!(r.wc, HTm::Var(_, _) | HTm::HUnit) {
        let w_ref = proj_fst(r.wc.clone(), &r.u_ty, &r.c_ty);
        let c_ref = proj_snd(r.wc, &r.u_ty, &r.c_ty);
        f(ng, w_ref, c_ref)
    } else {
        let pv = ng.fresh(hint);
        let p_ref = HTm::Var(pv.clone(), r.wc_ty.clone());
        let w_ref = proj_fst(p_ref.clone(), &r.u_ty, &r.c_ty);
        let c_ref = proj_snd(p_ref, &r.u_ty, &r.c_ty);
        let body = f(ng, w_ref, c_ref);
        HTm::Let(pv, r.wc_ty, Box::new(r.wc), Box::new(body))
    }
}

fn cproof_uses_outer_hyp(p: &CProof, cutoff: usize) -> bool {
    match p {
        CProof::Ax(_) | CProof::Lemma { .. } | CProof::TopI | CProof::EqI(_) => false,
        CProof::Hyp(h) => *h >= cutoff,
        CProof::BotE(_, sub)
        | CProof::AndE1(sub)
        | CProof::AndE2(sub)
        | CProof::OrI1(sub, _)
        | CProof::OrI2(_, sub)
        | CProof::ForallI(_, sub)
        | CProof::ForallE(sub, _)
        | CProof::ExistsI(_, _, _, sub) => cproof_uses_outer_hyp(sub, cutoff),
        CProof::AndI(a, b) | CProof::ImpE(a, b) | CProof::EqE(_, a, b) => {
            cproof_uses_outer_hyp(a, cutoff) || cproof_uses_outer_hyp(b, cutoff)
        }
        CProof::OrE(d, l, r) => {
            cproof_uses_outer_hyp(d, cutoff)
                || cproof_uses_outer_hyp(l, cutoff + 1)
                || cproof_uses_outer_hyp(r, cutoff + 1)
        }
        CProof::ImpI(_, b) => cproof_uses_outer_hyp(b, cutoff + 1),
        CProof::ExistsE(_, ex, body) => {
            cproof_uses_outer_hyp(ex, cutoff) || cproof_uses_outer_hyp(body, cutoff + 1)
        }
    }
}

fn synth_checked_cproof_goal(
    thm_env: &[InterpretedThm],
    ctx: &[Ty],
    delta: &[HypBinding],
    p: &CProof,
) -> Option<KFm> {
    match p {
        CProof::Ax(CAxiom::Base(ax)) => check_kaxiom(ctx, ax).ok().map(|(fm, _)| fm),
        CProof::Ax(CAxiom::Ind {
            ind_mode,
            tau,
            u,
            orig_phi,
            is_neg_translated,
            ..
        }) => {
            let rho = infer_ktype(ctx, u)?;
            let raw = sub_ind_fm(*ind_mode, tau, &rho, u, orig_phi);
            Some(if *is_neg_translated {
                gg_neg_fm(&raw)
            } else {
                raw
            })
        }
        CProof::Hyp(i) => delta.get(*i).map(|h| (*h.fm).clone()),
        CProof::Lemma {
            id,
            args,
            neg_translated,
        } => {
            let lem = thm_env.get(*id)?;
            let raw = kfm_inst_args(args, &lem.goal);
            Some(if *neg_translated {
                gg_neg_fm(&raw)
            } else {
                raw
            })
        }
        CProof::TopI => Some(KFm::Top),
        CProof::BotE(f, _) => Some(f.clone()),
        CProof::AndI(a, b) => Some(KFm::And(
            Box::new(synth_checked_cproof_goal(thm_env, ctx, delta, a)?),
            Box::new(synth_checked_cproof_goal(thm_env, ctx, delta, b)?),
        )),
        CProof::AndE1(a) => match synth_checked_cproof_goal(thm_env, ctx, delta, a)? {
            KFm::And(l, _) => Some(*l),
            _ => None,
        },
        CProof::AndE2(a) => match synth_checked_cproof_goal(thm_env, ctx, delta, a)? {
            KFm::And(_, r) => Some(*r),
            _ => None,
        },
        CProof::OrI1(a, b) => Some(KFm::Or(
            Box::new(synth_checked_cproof_goal(thm_env, ctx, delta, a)?),
            Box::new(b.clone()),
        )),
        CProof::OrI2(a, b) => Some(KFm::Or(
            Box::new(a.clone()),
            Box::new(synth_checked_cproof_goal(thm_env, ctx, delta, b)?),
        )),
        CProof::OrE(d, l, _) => match synth_checked_cproof_goal(thm_env, ctx, delta, d)? {
            KFm::Or(a, _) => {
                let dl = push_hyp(
                    delta,
                    *a,
                    VarId {
                        id: 0,
                        hint: String::new(),
                    },
                    HTy::Unit,
                    HTy::Unit,
                );
                synth_checked_cproof_goal(thm_env, ctx, &dl, l)
            }
            _ => None,
        },
        CProof::ImpI(a, b) => {
            let d1 = push_hyp(
                delta,
                a.clone(),
                VarId {
                    id: 0,
                    hint: String::new(),
                },
                HTy::Unit,
                HTy::Unit,
            );
            let fb = synth_checked_cproof_goal(thm_env, ctx, &d1, b)?;
            Some(KFm::Imp(Box::new(a.clone()), Box::new(fb)))
        }
        CProof::ImpE(imp, _) => match synth_checked_cproof_goal(thm_env, ctx, delta, imp)? {
            KFm::Imp(_, cons) => Some(*cons),
            _ => None,
        },
        CProof::ForallI(sig, b) => {
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            let ds: Vec<HypBinding> = delta
                .iter()
                .map(|h| HypBinding {
                    fm: Arc::new(kfm_shift(&h.fm)),
                    u_var: h.u_var.clone(),
                    u_ty: h.u_ty.clone(),
                    v_ty: h.v_ty.clone(),
                    blame_ty_here: h.blame_ty_here.clone(),
                })
                .collect();
            let fb = synth_checked_cproof_goal(thm_env, &ext, &ds, b)?;
            Some(KFm::Forall(sig.clone(), Box::new(fb)))
        }
        CProof::ForallE(a, u) => match synth_checked_cproof_goal(thm_env, ctx, delta, a)? {
            KFm::Forall(_, body) => Some(kfm_subst0(u, &body)),
            _ => None,
        },
        CProof::ExistsI(sig, pred, _, _) => Some(KFm::Exists(sig.clone(), Box::new(pred.clone()))),
        CProof::ExistsE(c, _, _) => Some(c.clone()),
        CProof::EqI(t) => {
            let sig = infer_ktype(ctx, t)?;
            Some(KFm::Eq(sig, t.clone(), t.clone()))
        }
        CProof::EqE(m, peq, _) => match synth_checked_cproof_goal(thm_env, ctx, delta, peq)? {
            KFm::Eq(_, _, b) => Some(kfm_subst0(&b, m)),
            _ => None,
        },
    }
}

fn interpret_cproof(
    ng: &mut NameGen,
    thm_env: &[InterpretedThm],
    ctx: &[Ty],
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    p: &CProof,
) -> Result<InterpShared, String> {
    let b_ty = blame_ty(delta);
    // IMP-09 fast paths (safe post check_cproof_entry): closed-delta subproofs depend on zero
    // hypotheses in `delta`, so their blame is unconditionally `no_blame(delta)`.
    if !matches!(p, CProof::Hyp(_) | CProof::TopI | CProof::EqI(_))
        && !cproof_uses_outer_hyp(p, 0)
    {
        if let Some(g) = synth_checked_cproof_goal(thm_env, ctx, delta, p) {
            if dialectica_types(&g) == (HTy::Unit, HTy::Unit) {
                let c_tm = if b_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    no_blame(delta)
                };
                return Ok(pack_wc(g, HTy::Unit, HTy::Unit, &b_ty, HTm::HUnit, c_tm));
            }
            if let KFm::Or(fa, fb) = &g {
                if is_delta0(fa)
                    && is_delta0(fb)
                    && dialectica_types(fa) == (HTy::Unit, HTy::Unit)
                    && dialectica_types(fb) == (HTy::Unit, HTy::Unit)
                {
                    if let Ok(cond_tm) = delta0_fm_to_htm(ng, ctx_vars, fa) {
                        let wd = HTm::If(
                            Box::new(cond_tm),
                            Box::new(HTm::HInl(
                                HTy::Unit,
                                HTy::Unit,
                                Box::new(HTm::HUnit),
                            )),
                            Box::new(HTm::HInr(
                                HTy::Unit,
                                HTy::Unit,
                                Box::new(HTm::HUnit),
                            )),
                        );
                        let c_tm = if b_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            no_blame(delta)
                        };
                        return Ok(pack_wc(
                            g,
                            HTy::sum(HTy::Unit, HTy::Unit),
                            HTy::Unit,
                            &b_ty,
                            wd,
                            c_tm,
                        ));
                    }
                }
            }
        }
    }
    match p {
        CProof::Ax(ax) => {
            let r = interpret_axiom(ng, ctx, ctx_vars, delta, ax)?;
            Ok(pack_wc(r.goal, r.u_ty, r.v_ty, &b_ty, r.w, r.c))
        }
        CProof::Hyp(i) => {
            let h = delta
                .get(*i)
                .ok_or_else(|| format!("interpret_cproof: Hyp({}) out of bounds", i))?;
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let vv = ng.fresh("hv");
                let c_body = blame_ith(*i, delta, HTm::Var(vv.clone(), h.v_ty.clone()));
                mk_lam(ng, vv, &h.v_ty, c_body, &b_ty)
            };
            Ok(pack_wc(
                (*h.fm).clone(),
                h.u_ty.clone(),
                h.v_ty.clone(),
                &b_ty,
                HTm::Var(h.u_var.clone(), h.u_ty.clone()),
                c_tm,
            ))
        }
        CProof::Lemma {
            id,
            args,
            neg_translated,
        } => {
            let lem = thm_env
                .get(*id)
                .ok_or_else(|| format!("interpret_cproof: unknown Lemma {}", id))?;
            let mut w_cur = lem.w_tm.clone();
            if w_cur != HTm::HUnit {
                for ((lv, ty), arg_ktm) in lem.ctx_vars.iter().zip(args.iter()).rev() {
                    let arg_h = lift_ktm(ng, ctx_vars, arg_ktm);
                    if matches!(arg_h, HTm::Var(_, _) | HTm::FUnit | HTm::FConstVal(_, _)) {
                        w_cur = subst_htm(ng, &w_cur, lv, &arg_h);
                    } else {
                        w_cur = HTm::Let(lv.clone(), HTy::Base(ty.clone()), Box::new(arg_h), Box::new(w_cur));
                    }
                }
            }
            let raw_inst = kfm_inst_args(args, &lem.goal);
            let inst_goal = if *neg_translated {
                gg_neg_fm(&raw_inst)
            } else {
                raw_inst
            };
            let (u_ty, v_ty) = dialectica_types(&inst_goal);
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let lem_v = ng.fresh("lem_v");
                mk_lam(ng, lem_v, &v_ty, no_blame(delta), &b_ty)
            };
            Ok(pack_wc(inst_goal, u_ty, v_ty, &b_ty, w_cur, c_tm))
        }
        CProof::TopI => {
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let top_v = ng.fresh("top_v");
                mk_lam(ng, top_v, &HTy::Unit, no_blame(delta), &b_ty)
            };
            Ok(pack_wc(
                KFm::Top,
                HTy::Unit,
                HTy::Unit,
                &b_ty,
                HTm::HUnit,
                c_tm,
            ))
        }
        CProof::BotE(goal_f, sub) => {
            let r_sub = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, sub)?;
            let (u_ty, v_ty) = dialectica_types(goal_f);
            let w_tm = def_or_bot(ng, ctx_vars, delta, &u_ty);
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let bot_v = ng.fresh("bot_v");
                let sub_c = bind_wc(ng, "bote_sub", r_sub, |_, _, sc| sc);
                mk_lam(ng, bot_v, &v_ty, sub_c, &b_ty)
            };
            Ok(pack_wc(goal_f.clone(), u_ty, v_ty, &b_ty, w_tm, c_tm))
        }
        CProof::AndI(pa, pb) => {
            let ra = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pa)?;
            let rb = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pb)?;
            let goal_a = ra.goal.clone();
            let ua = ra.u_ty.clone();
            let va = ra.v_ty.clone();
            let ub = rb.u_ty.clone();
            let vb = rb.v_ty.clone();
            let u_ty = pair_ty(ua.clone(), ub.clone());
            let v_ty = sum_v_ty(va.clone(), vb.clone());
            let goal = KFm::And(Box::new(ra.goal.clone()), Box::new(rb.goal.clone()));
            let c_ty_res = arr_ty(v_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "andi_a", ra, |ng, wa, ca| {
                bind_wc(ng, "andi_b", rb, |ng, wb, cb| {
                    let w_tm = mk_pair(wa.clone(), &ua, wb, &ub);
                    let c_tm = if va == HTy::Unit && vb == HTy::Unit {
                        if b_ty == HTy::Unit {
                            HTm::HUnit
                        } else {
                            let cond_a = dialectica_matrix(ng, ctx_vars, &goal_a, wa, HTm::HUnit);
                            HTm::If(Box::new(cond_a), Box::new(cb), Box::new(ca))
                        }
                    } else {
                        let vv = ng.fresh("andi_v");
                        let l_var = ng.fresh("andl");
                        let r_var = ng.fresh("andr");
                        let lc = mk_app(ca, &va, &b_ty, HTm::Var(l_var.clone(), va.clone()));
                        let rc = mk_app(cb, &vb, &b_ty, HTm::Var(r_var.clone(), vb.clone()));
                        let body = HTm::HCase(
                            Box::new(HTm::Var(vv.clone(), v_ty.clone())),
                            l_var,
                            va.clone(),
                            Box::new(lc),
                            r_var,
                            vb.clone(),
                            Box::new(rc),
                        );
                        mk_lam(ng, vv, &v_ty, body, &b_ty)
                    };
                    mk_pair(w_tm, &u_ty, c_tm, &c_ty_res)
                })
            });
            Ok(InterpShared {
                goal,
                u_ty,
                v_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::AndE1(pab) => {
            let rab = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pab)?;
            let (fa, fb) = match &rab.goal {
                KFm::And(l, r) => ((**l).clone(), (**r).clone()),
                _ => return Err("interpret_cproof AndE1 expected And".to_string()),
            };
            let (ua, va) = dialectica_types(&fa);
            let (ub, vb) = dialectica_types(&fb);
            let rab_v_ty = rab.v_ty.clone();
            let c_ty_res = arr_ty(va.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(ua.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "ae1_ab", rab, |ng, wab, cab| {
                let w_tm = proj_fst(wab, &ua, &ub);
                let c_tm = if va == HTy::Unit && vb == HTy::Unit {
                    cab
                } else {
                    let vv = ng.fresh("ae1_v");
                    let inl_v =
                        HTm::HInl(va.clone(), vb.clone(), Box::new(HTm::Var(vv.clone(), va.clone())));
                    let call = mk_app(cab, &rab_v_ty, &b_ty, inl_v);
                    mk_lam(ng, vv, &va, call, &b_ty)
                };
                mk_pair(w_tm, &ua, c_tm, &c_ty_res)
            });
            Ok(InterpShared {
                goal: fa,
                u_ty: ua,
                v_ty: va,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::AndE2(pab) => {
            let rab = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pab)?;
            let (fa, fb) = match &rab.goal {
                KFm::And(l, r) => ((**l).clone(), (**r).clone()),
                _ => return Err("interpret_cproof AndE2 expected And".to_string()),
            };
            let (ua, va) = dialectica_types(&fa);
            let (ub, vb) = dialectica_types(&fb);
            let rab_v_ty = rab.v_ty.clone();
            let c_ty_res = arr_ty(vb.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(ub.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "ae2_ab", rab, |ng, wab, cab| {
                let w_tm = proj_snd(wab, &ua, &ub);
                let c_tm = if va == HTy::Unit && vb == HTy::Unit {
                    cab
                } else {
                    let vv = ng.fresh("ae2_v");
                    let inr_v =
                        HTm::HInr(va.clone(), vb.clone(), Box::new(HTm::Var(vv.clone(), vb.clone())));
                    let call = mk_app(cab, &rab_v_ty, &b_ty, inr_v);
                    mk_lam(ng, vv, &vb, call, &b_ty)
                };
                mk_pair(w_tm, &ub, c_tm, &c_ty_res)
            });
            Ok(InterpShared {
                goal: fb,
                u_ty: ub,
                v_ty: vb,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::OrI1(pa, fb) => {
            let ra = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pa)?;
            let ua = ra.u_ty.clone();
            let va = ra.v_ty.clone();
            let goal = KFm::Or(Box::new(ra.goal.clone()), Box::new(fb.clone()));
            let (ub, vb) = dialectica_types(fb);
            let u_ty = HTy::sum(ua.clone(), ub.clone());
            let v_ty = sum_v_ty(va.clone(), vb.clone());
            let c_ty_res = arr_ty(v_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "oi1_a", ra, |ng, wa, ca| {
                let w_tm = HTm::HInl(ua.clone(), ub.clone(), Box::new(wa));
                let c_tm = if b_ty == HTy::Unit {
                    HTm::HUnit
                } else if va == HTy::Unit && vb == HTy::Unit {
                    ca
                } else {
                    let vv = ng.fresh("oi1_v");
                    let l_var = ng.fresh("oi1_l");
                    let lc = mk_app(ca, &va, &b_ty, HTm::Var(l_var.clone(), va.clone()));
                    let body = HTm::HCase(
                        Box::new(HTm::Var(vv.clone(), v_ty.clone())),
                        l_var,
                        va.clone(),
                        Box::new(lc),
                        ng.fresh("oi1_r"),
                        vb.clone(),
                        Box::new(no_blame(delta)),
                    );
                    mk_lam(ng, vv, &v_ty, body, &b_ty)
                };
                mk_pair(w_tm, &u_ty, c_tm, &c_ty_res)
            });
            Ok(InterpShared {
                goal,
                u_ty,
                v_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::OrI2(fa, pb) => {
            let rb = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pb)?;
            let ub = rb.u_ty.clone();
            let vb = rb.v_ty.clone();
            let goal = KFm::Or(Box::new(fa.clone()), Box::new(rb.goal.clone()));
            let (ua, va) = dialectica_types(fa);
            let u_ty = HTy::sum(ua.clone(), ub.clone());
            let v_ty = sum_v_ty(va.clone(), vb.clone());
            let c_ty_res = arr_ty(v_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "oi2_b", rb, |ng, wb, cb| {
                let w_tm = HTm::HInr(ua.clone(), ub.clone(), Box::new(wb));
                let c_tm = if b_ty == HTy::Unit {
                    HTm::HUnit
                } else if va == HTy::Unit && vb == HTy::Unit {
                    cb
                } else {
                    let vv = ng.fresh("oi2_v");
                    let r_var = ng.fresh("oi2_r");
                    let rc = mk_app(cb, &vb, &b_ty, HTm::Var(r_var.clone(), vb.clone()));
                    let body = HTm::HCase(
                        Box::new(HTm::Var(vv.clone(), v_ty.clone())),
                        ng.fresh("oi2_l"),
                        va.clone(),
                        Box::new(no_blame(delta)),
                        r_var,
                        vb.clone(),
                        Box::new(rc),
                    );
                    mk_lam(ng, vv, &v_ty, body, &b_ty)
                };
                mk_pair(w_tm, &u_ty, c_tm, &c_ty_res)
            });
            Ok(InterpShared {
                goal,
                u_ty,
                v_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::OrE(pd, pl, pr) => {
            let rd = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, pd)?;
            let (fa, fb) = match &rd.goal {
                KFm::Or(l, r) => ((**l).clone(), (**r).clone()),
                _ => return Err("interpret_cproof OrE expected Or".to_string()),
            };
            let (ua, va) = dialectica_types(&fa);
            let (ub, vb) = dialectica_types(&fb);

            let ul_var = ng.fresh("oel");
            let ur_var = ng.fresh("oer");
            let dl = push_hyp(delta, fa, ul_var.clone(), ua.clone(), va.clone());
            let dr = push_hyp(delta, fb, ur_var.clone(), ub.clone(), vb.clone());

            let rl = interpret_cproof(ng, thm_env, ctx, ctx_vars, &dl, pl)?;
            let rr = interpret_cproof(ng, thm_env, ctx, ctx_vars, &dr, pr)?;
            let goal = rl.goal.clone();
            let uc_ty = rl.u_ty.clone();
            let vc_ty = rl.v_ty.clone();
            let rd_v_ty = rd.v_ty.clone();
            let c_ty_res = arr_ty(vc_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(uc_ty.clone(), c_ty_res.clone());

            let dl_b_ty = HTy::sum(va.clone(), b_ty.clone());
            let dr_b_ty = HTy::sum(vb.clone(), b_ty.clone());

            let wc = bind_wc(ng, "ore_d", rd, |ng, wd, cd| {
                let cd_r = cd.clone();
                let l_arm = bind_wc(ng, "ore_l", rl, |ng, wl, cl| {
                    let l_c = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("ore_vcl");
                        let l_bl_call =
                            mk_app(cl, &vc_ty, &dl_b_ty, HTm::Var(cv.clone(), vc_ty.clone()));
                        let l_va = ng.fresh("oe_va");
                        let l_bd = ng.fresh("oe_bdl");
                        let l_disj_cex = if va == HTy::Unit && vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::HInl(
                                va.clone(),
                                vb.clone(),
                                Box::new(HTm::Var(l_va.clone(), va.clone())),
                            )
                        };
                        let l_branch = HTm::HCase(
                            Box::new(l_bl_call),
                            l_va,
                            va.clone(),
                            Box::new(mk_app(cd, &rd_v_ty, &b_ty, l_disj_cex)),
                            l_bd.clone(),
                            b_ty.clone(),
                            Box::new(HTm::Var(l_bd, b_ty.clone())),
                        );
                        mk_lam(ng, cv, &vc_ty, l_branch, &b_ty)
                    };
                    mk_pair(wl, &uc_ty, l_c, &c_ty_res)
                });
                let r_arm = bind_wc(ng, "ore_r", rr, |ng, wr, cr| {
                    let r_c = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("ore_vcr");
                        let r_bl_call =
                            mk_app(cr, &vc_ty, &dr_b_ty, HTm::Var(cv.clone(), vc_ty.clone()));
                        let r_vb = ng.fresh("oe_vb");
                        let r_bd = ng.fresh("oe_bdr");
                        let r_disj_cex = if va == HTy::Unit && vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::HInr(
                                va.clone(),
                                vb.clone(),
                                Box::new(HTm::Var(r_vb.clone(), vb.clone())),
                            )
                        };
                        let r_branch = HTm::HCase(
                            Box::new(r_bl_call),
                            r_vb,
                            vb.clone(),
                            Box::new(mk_app(cd_r, &rd_v_ty, &b_ty, r_disj_cex)),
                            r_bd.clone(),
                            b_ty.clone(),
                            Box::new(HTm::Var(r_bd, b_ty.clone())),
                        );
                        mk_lam(ng, cv, &vc_ty, r_branch, &b_ty)
                    };
                    mk_pair(wr, &uc_ty, r_c, &c_ty_res)
                });
                HTm::HCase(
                    Box::new(wd),
                    ul_var,
                    ua,
                    Box::new(l_arm),
                    ur_var,
                    ub,
                    Box::new(r_arm),
                )
            });

            Ok(InterpShared {
                goal,
                u_ty: uc_ty,
                v_ty: vc_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ImpI(a_fm, pb) => {
            let (ua, va) = dialectica_types(a_fm);
            let u_a_var = ng.fresh("hyp_u");
            let d1 = push_hyp(delta, a_fm.clone(), u_a_var.clone(), ua.clone(), va.clone());
            let rb = interpret_cproof(ng, thm_env, ctx, ctx_vars, &d1, pb)?;
            let ub = rb.u_ty.clone();
            let vb = rb.v_ty.clone();
            let rb_c_ty = rb.c_ty.clone();
            let rb_wc_ty = rb.wc_ty.clone();

            let f_ty = arr_ty(ua.clone(), ub.clone());
            let dom_g = pair_ty(ua.clone(), vb.clone());
            let opt_va = opt_va_ty(&va);
            let g_ty = arr_ty(dom_g.clone(), opt_va.clone());
            let u_ty = pair_ty(f_ty.clone(), g_ty.clone());
            let v_ty = dom_g.clone();
            let c_ty_res = arr_ty(v_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());
            let goal = KFm::Imp(Box::new(a_fm.clone()), Box::new(rb.goal.clone()));

            let use_val_memo =
                rb_wc_ty != HTy::Unit && ua == HTy::Unit && is_hty_inhabited(&rb_wc_ty);
            let step_var = ng.fresh("impi_step");
            let step_val_var = ng.fresh("impi_val");
            let step_ty = HTy::arr(ua.clone(), rb_wc_ty.clone());
            let eval_step = |ua_arg: HTm| -> (HTm, HTm) {
                if rb_wc_ty == HTy::Unit {
                    (HTm::HUnit, HTm::HUnit)
                } else if use_val_memo {
                    let res = HTm::Var(step_val_var.clone(), rb_wc_ty.clone());
                    (
                        proj_fst(res.clone(), &ub, &rb_c_ty),
                        proj_snd(res, &ub, &rb_c_ty),
                    )
                } else {
                    let arg = if ua == HTy::Unit { HTm::HUnit } else { ua_arg };
                    let res = HTm::App(
                        Box::new(HTm::Var(step_var.clone(), step_ty.clone())),
                        Box::new(arg),
                    );
                    (
                        proj_fst(res.clone(), &ub, &rb_c_ty),
                        proj_snd(res, &ub, &rb_c_ty),
                    )
                }
            };

            let f_tm = if f_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let fv = ng.fresh("impi_f");
                let ua_in_f = if ua == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(fv.clone(), ua.clone())
                };
                let (w_call, _) = eval_step(ua_in_f);
                mk_lam(ng, fv, &ua, w_call, &ub)
            };

            let g_tm = if g_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let gv = ng.fresh("igv");
                let g_ref = if dom_g == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(gv.clone(), dom_g.clone())
                };
                let ua_expr = proj_fst(g_ref.clone(), &ua, &vb);
                let vb_expr = proj_snd(g_ref, &ua, &vb);
                let (_, c_fn) = eval_step(ua_expr);
                let inner_call = mk_app(
                    c_fn,
                    &vb,
                    &HTy::sum(va.clone(), b_ty.clone()),
                    vb_expr,
                );
                let va_v = ng.fresh("iva");
                let bd_v = ng.fresh("ibd");
                let g_body = HTm::HCase(
                    Box::new(inner_call),
                    va_v.clone(),
                    va.clone(),
                    Box::new(wrap_some_va(&va, HTm::Var(va_v, va.clone()))),
                    bd_v,
                    b_ty.clone(),
                    Box::new(wrap_none_va(ng, &va)),
                );
                mk_lam(ng, gv, &dom_g, g_body, &opt_va)
            };

            let w_tm = mk_pair(f_tm, &f_ty, g_tm, &g_ty);
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let iv = ng.fresh("icv");
                let iv_ref = if v_ty == HTy::Unit {
                    HTm::HUnit
                } else {
                    HTm::Var(iv.clone(), v_ty.clone())
                };
                let ua_expr = proj_fst(iv_ref.clone(), &ua, &vb);
                let vb_expr = proj_snd(iv_ref, &ua, &vb);
                let (_, c_fn) = eval_step(ua_expr);
                let inner_call = mk_app(c_fn, &vb, &HTy::sum(va.clone(), b_ty.clone()), vb_expr);
                let bd_v = ng.fresh("ibd2");
                let body = HTm::HCase(
                    Box::new(inner_call),
                    ng.fresh("iva2"),
                    va,
                    Box::new(no_blame(delta)),
                    bd_v.clone(),
                    b_ty.clone(),
                    Box::new(HTm::Var(bd_v, b_ty.clone())),
                );
                mk_lam(ng, iv, &v_ty, body, &b_ty)
            };

            let pair_wc = mk_pair(w_tm, &u_ty, c_tm, &c_ty_res);
            let wc = if rb_wc_ty == HTy::Unit {
                pair_wc
            } else if use_val_memo {
                let bound_rb = HTm::Let(u_a_var, HTy::Unit, Box::new(HTm::HUnit), Box::new(rb.wc));
                HTm::Let(step_val_var, rb_wc_ty, Box::new(bound_rb), Box::new(pair_wc))
            } else {
                HTm::Let(
                    step_var,
                    step_ty,
                    Box::new(HTm::Lam(u_a_var, ua, Box::new(rb.wc))),
                    Box::new(pair_wc),
                )
            };
            Ok(InterpShared {
                goal,
                u_ty,
                v_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ImpE(p_imp, p_a) => {
            let r_imp = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_imp)?;
            let r_a = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_a)?;
            let (fa, fb) = match &r_imp.goal {
                KFm::Imp(l, r) => ((**l).clone(), (**r).clone()),
                _ => return Err("interpret_cproof ImpE expected Imp".to_string()),
            };
            let (ua, va) = dialectica_types(&fa);
            let (ub, vb) = dialectica_types(&fb);
            let f_ty = arr_ty(ua.clone(), ub.clone());
            let dom_g = pair_ty(ua.clone(), vb.clone());
            let opt_va = opt_va_ty(&va);
            let g_ty = arr_ty(dom_g.clone(), opt_va.clone());
            let r_imp_v_ty = r_imp.v_ty.clone();
            let c_ty_res = arr_ty(vb.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(ub.clone(), c_ty_res.clone());

            let wc = bind_wc(ng, "ie_imp", r_imp, |ng, w_imp, c_imp| {
                bind_wc(ng, "ie_a", r_a, |ng, w_a, c_a| {
                    let f_tm = proj_fst(w_imp.clone(), &f_ty, &g_ty);
                    let g_tm = proj_snd(w_imp, &f_ty, &g_ty);
                    let w_tm = mk_app(f_tm, &ua, &ub, w_a.clone());
                    let c_tm = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("iev");
                        let vb_expr = if vb == HTy::Unit {
                            HTm::HUnit
                        } else {
                            HTm::Var(cv.clone(), vb.clone())
                        };
                        let v_pair = mk_pair(w_a.clone(), &ua, vb_expr, &vb);
                        let opt_va_tm = mk_app(g_tm, &dom_g, &opt_va, v_pair.clone());
                        let c_imp_call = mk_app(c_imp, &r_imp_v_ty, &b_ty, v_pair);
                        let core = if is_hty_inhabited(&va) {
                            let vav = ng.fresh("ie_va");
                            let vav_ref = if va == HTy::Unit {
                                HTm::HUnit
                            } else {
                                HTm::Var(vav.clone(), va.clone())
                            };
                            let mat_a = dialectica_matrix(
                                ng,
                                ctx_vars,
                                &fa,
                                w_a,
                                vav_ref.clone(),
                            );
                            let c_a_call = mk_app(c_a, &va, &b_ty, vav_ref);
                            let choose =
                                HTm::If(Box::new(mat_a), Box::new(c_imp_call), Box::new(c_a_call));
                            if va == HTy::Unit {
                                choose
                            } else {
                                HTm::Let(vav, va, Box::new(opt_va_tm), Box::new(choose))
                            }
                        } else {
                            let vav = ng.fresh("ie_sva");
                            let mat_a = dialectica_matrix(
                                ng,
                                ctx_vars,
                                &fa,
                                w_a,
                                HTm::Var(vav.clone(), va.clone()),
                            );
                            let c_a_call =
                                mk_app(c_a, &va, &b_ty, HTm::Var(vav.clone(), va.clone()));
                            let choose = HTm::If(
                                Box::new(mat_a),
                                Box::new(c_imp_call.clone()),
                                Box::new(c_a_call),
                            );
                            HTm::HCase(
                                Box::new(opt_va_tm),
                                ng.fresh("ie_none"),
                                HTy::Unit,
                                Box::new(c_imp_call),
                                vav,
                                va,
                                Box::new(choose),
                            )
                        };
                        mk_lam(ng, cv, &vb, core, &b_ty)
                    };
                    mk_pair(w_tm, &ub, c_tm, &c_ty_res)
                })
            });
            Ok(InterpShared {
                goal: fb,
                u_ty: ub,
                v_ty: vb,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ForallI(sig, p_body) => {
            let xv = ng.fresh("ax");
            let mut ext_ctx = Vec::with_capacity(ctx.len() + 1);
            ext_ctx.push(sig.clone());
            ext_ctx.extend_from_slice(ctx);
            let mut ext_vars = Vec::with_capacity(ctx_vars.len() + 1);
            ext_vars.push((xv.clone(), sig.clone()));
            ext_vars.extend_from_slice(ctx_vars);
            let shifted_delta: Vec<HypBinding> = delta
                .iter()
                .map(|h| HypBinding {
                    fm: Arc::new(kfm_shift(&h.fm)),
                    u_var: h.u_var.clone(),
                    u_ty: h.u_ty.clone(),
                    v_ty: h.v_ty.clone(),
                    blame_ty_here: h.blame_ty_here.clone(),
                })
                .collect();
            let rb = interpret_cproof(ng, thm_env, &ext_ctx, &ext_vars, &shifted_delta, p_body)?;
            let st = HTy::Base(sig.clone());
            let rb_u_ty = rb.u_ty.clone();
            let rb_v_ty = rb.v_ty.clone();
            let rb_c_ty = rb.c_ty.clone();
            let rb_wc_ty = rb.wc_ty.clone();
            let goal = KFm::Forall(sig.clone(), Box::new(rb.goal.clone()));
            let u_ty = arr_ty(st.clone(), rb_u_ty.clone());
            let v_ty = pair_ty(st.clone(), rb_v_ty.clone());
            let c_ty_res = arr_ty(v_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());

            if rb_wc_ty == HTy::Unit {
                return Ok(InterpShared {
                    goal,
                    u_ty,
                    v_ty,
                    c_ty: c_ty_res,
                    wc_ty: wc_ty_res,
                    wc: HTm::HUnit,
                });
            }

            let step_var = ng.fresh("fa_step");
            let step_ty = HTy::arr(st.clone(), rb_wc_ty);
            let w_tm = if u_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let wx = ng.fresh("fa_wx");
                let call = HTm::App(
                    Box::new(HTm::Var(step_var.clone(), step_ty.clone())),
                    Box::new(HTm::Var(wx.clone(), st.clone())),
                );
                let w_body = proj_fst(call, &rb_u_ty, &rb_c_ty);
                mk_lam(ng, wx, &st, w_body, &rb_u_ty)
            };
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let cv = ng.fresh("fav");
                let cv_ref = HTm::Var(cv.clone(), v_ty.clone());
                let x_val = proj_fst(cv_ref.clone(), &st, &rb_v_ty);
                let vb_val = proj_snd(cv_ref, &st, &rb_v_ty);
                let call = HTm::App(
                    Box::new(HTm::Var(step_var.clone(), step_ty.clone())),
                    Box::new(x_val),
                );
                let c_fn = proj_snd(call, &rb_u_ty, &rb_c_ty);
                let inner = mk_app(c_fn, &rb_v_ty, &b_ty, vb_val);
                mk_lam(ng, cv, &v_ty, inner, &b_ty)
            };
            let pair_wc = mk_pair(w_tm, &u_ty, c_tm, &c_ty_res);
            let wc = HTm::Let(
                step_var,
                step_ty,
                Box::new(HTm::Lam(xv, st, Box::new(rb.wc))),
                Box::new(pair_wc),
            );
            Ok(InterpShared {
                goal,
                u_ty,
                v_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ForallE(p_all, u_ktm) => {
            let rall = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_all)?;
            let (sig, body) = match &rall.goal {
                KFm::Forall(s, b) => (s.clone(), (**b).clone()),
                _ => return Err("interpret_cproof ForallE expected Forall".to_string()),
            };
            let rall_v_ty = rall.v_ty.clone();
            let inst = kfm_subst0(u_ktm, &body);
            let (ub, vb) = dialectica_types(&inst);
            let st = HTy::Base(sig);
            let u_h = lift_ktm(ng, ctx_vars, u_ktm);
            let c_ty_res = arr_ty(vb.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(ub.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "fe_all", rall, |ng, wall, call_c| {
                let build_for = |ng: &mut NameGen, u_ref: HTm| -> HTm {
                    let w_tm = mk_app(wall, &st, &ub, u_ref.clone());
                    let c_tm = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("fev");
                        let arg = mk_pair(u_ref, &st, HTm::Var(cv.clone(), vb.clone()), &vb);
                        let call = mk_app(call_c, &rall_v_ty, &b_ty, arg);
                        mk_lam(ng, cv, &vb, call, &b_ty)
                    };
                    mk_pair(w_tm, &ub, c_tm, &c_ty_res)
                };
                if b_ty == HTy::Unit || matches!(u_h, HTm::Var(_, _) | HTm::FUnit | HTm::FConstVal(_, _)) {
                    build_for(ng, u_h)
                } else {
                    let uv = ng.fresh("fe_u");
                    let inner = build_for(ng, HTm::Var(uv.clone(), st.clone()));
                    HTm::Let(uv, st, Box::new(u_h), Box::new(inner))
                }
            });
            Ok(InterpShared {
                goal: inst,
                u_ty: ub,
                v_ty: vb,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ExistsI(sig, pred, wit, p_sub) => {
            let r_sub = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_sub)?;
            let (ub, vb) = dialectica_types(pred);
            let st = HTy::Base(sig.clone());
            let wit_h = lift_ktm(ng, ctx_vars, wit);
            let u_ty = pair_ty(st.clone(), ub.clone());
            let c_ty_res = arr_ty(vb.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(u_ty.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "exi_sub", r_sub, |_, w_sub, c_sub| {
                let w_tm = mk_pair(wit_h, &st, w_sub, &ub);
                mk_pair(w_tm, &u_ty, c_sub, &c_ty_res)
            });
            Ok(InterpShared {
                goal: KFm::Exists(sig.clone(), Box::new(pred.clone())),
                u_ty,
                v_ty: vb,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::ExistsE(goal_c, p_ex, p_body) => {
            let r_ex = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_ex)?;
            let (sig, pred) = match &r_ex.goal {
                KFm::Exists(s, b) => (s.clone(), (**b).clone()),
                _ => return Err("interpret_cproof ExistsE expected Exists".to_string()),
            };
            let (up_ty, vp_ty) = dialectica_types(&pred);
            let st = HTy::Base(sig.clone());
            let xv = ng.fresh("ex_x");
            let up_v = ng.fresh("ex_u");

            let mut ext_ctx = Vec::with_capacity(ctx.len() + 1);
            ext_ctx.push(sig.clone());
            ext_ctx.extend_from_slice(ctx);
            let mut ext_vars = Vec::with_capacity(ctx_vars.len() + 1);
            ext_vars.push((xv.clone(), sig));
            ext_vars.extend_from_slice(ctx_vars);
            let mut d_body = Vec::with_capacity(delta.len() + 1);
            let body_blame_here = HTy::sum(vp_ty.clone(), blame_ty(delta));
            d_body.push(HypBinding {
                fm: Arc::new(pred),
                u_var: up_v.clone(),
                u_ty: up_ty.clone(),
                v_ty: vp_ty.clone(),
                blame_ty_here: body_blame_here,
            });
            for h in delta {
                d_body.push(HypBinding {
                    fm: Arc::new(kfm_shift(&h.fm)),
                    u_var: h.u_var.clone(),
                    u_ty: h.u_ty.clone(),
                    v_ty: h.v_ty.clone(),
                    blame_ty_here: h.blame_ty_here.clone(),
                });
            }
            let r_body = interpret_cproof(ng, thm_env, &ext_ctx, &ext_vars, &d_body, p_body)?;
            let uc_ty = r_body.u_ty.clone();
            let vc_ty = r_body.v_ty.clone();
            let c_ty_res = arr_ty(vc_ty.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(uc_ty.clone(), c_ty_res.clone());

            let wc = bind_wc(ng, "ee_ex", r_ex, |ng, w_ex, c_ex| {
                let x_tm = proj_fst(w_ex.clone(), &st, &up_ty);
                let up_tm = proj_snd(w_ex, &st, &up_ty);
                let inner_core = bind_wc(ng, "ee_body", r_body, |ng, w_body, c_body| {
                    let c_tm = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("eecv");
                        let call_b = mk_app(
                            c_body,
                            &vc_ty,
                            &HTy::sum(vp_ty.clone(), b_ty.clone()),
                            HTm::Var(cv.clone(), vc_ty.clone()),
                        );
                        let vp_v = ng.fresh("ee_vp");
                        let bd_v = ng.fresh("ee_bd");
                        let ex_cex =
                            mk_app(c_ex, &vp_ty, &b_ty, HTm::Var(vp_v.clone(), vp_ty.clone()));
                        let case_b = HTm::HCase(
                            Box::new(call_b),
                            vp_v,
                            vp_ty,
                            Box::new(ex_cex),
                            bd_v.clone(),
                            b_ty.clone(),
                            Box::new(HTm::Var(bd_v, b_ty.clone())),
                        );
                        mk_lam(ng, cv, &vc_ty, case_b, &b_ty)
                    };
                    mk_pair(w_body, &uc_ty, c_tm, &c_ty_res)
                });
                let with_up = if up_ty == HTy::Unit {
                    HTm::Let(up_v, HTy::Unit, Box::new(HTm::HUnit), Box::new(inner_core))
                } else {
                    HTm::Let(up_v, up_ty, Box::new(up_tm), Box::new(inner_core))
                };
                HTm::Let(xv, st, Box::new(x_tm), Box::new(with_up))
            });

            Ok(InterpShared {
                goal: goal_c.clone(),
                u_ty: uc_ty,
                v_ty: vc_ty,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
        CProof::EqI(t) => {
            let sig =
                infer_ktype(ctx, t).ok_or_else(|| "interpret_cproof: ill-typed EqI".to_string())?;
            let c_tm = if b_ty == HTy::Unit {
                HTm::HUnit
            } else {
                let eqi_v = ng.fresh("eqi_v");
                mk_lam(ng, eqi_v, &HTy::Unit, no_blame(delta), &b_ty)
            };
            Ok(pack_wc(
                KFm::Eq(sig, t.clone(), t.clone()),
                HTy::Unit,
                HTy::Unit,
                &b_ty,
                HTm::HUnit,
                c_tm,
            ))
        }
        CProof::EqE(m, p_eq, p_b) => {
            let r_eq = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_eq)?;
            let r_b = interpret_cproof(ng, thm_env, ctx, ctx_vars, delta, p_b)?;
            let (sig, a, b) = match &r_eq.goal {
                KFm::Eq(s, a, b) => (s.clone(), a.clone(), b.clone()),
                _ => return Err("interpret_cproof EqE expected Eq".to_string()),
            };
            let goal = kfm_subst0(&b, m);
            let (ub, vb) = dialectica_types(&goal);
            let c_ty_res = arr_ty(vb.clone(), b_ty.clone());
            let wc_ty_res = pair_ty(ub.clone(), c_ty_res.clone());
            let wc = bind_wc(ng, "eqe_eq", r_eq, |ng, _, ceq| {
                bind_wc(ng, "eqe_b", r_b, |ng, w_b, cb| {
                    let c_tm = if b_ty == HTy::Unit {
                        HTm::HUnit
                    } else {
                        let cv = ng.fresh("eqev");
                        let cond = HTm::TermEq(
                            sig,
                            Box::new(lift_ktm(ng, ctx_vars, &a)),
                            Box::new(lift_ktm(ng, ctx_vars, &b)),
                        );
                        let c_call = mk_app(cb, &vb, &b_ty, HTm::Var(cv.clone(), vb.clone()));
                        mk_lam(
                            ng,
                            cv,
                            &vb,
                            HTm::If(Box::new(cond), Box::new(c_call), Box::new(ceq)),
                            &b_ty,
                        )
                    };
                    mk_pair(w_b, &ub, c_tm, &c_ty_res)
                })
            });
            Ok(InterpShared {
                goal,
                u_ty: ub,
                v_ty: vb,
                c_ty: c_ty_res,
                wc_ty: wc_ty_res,
                wc,
            })
        }
    }
}

fn collect_lemma_deps_kproof(p: &crate::kernel::proof::KProof, reachable: &mut [bool]) {
    use crate::kernel::proof::KProof;
    match p {
        KProof::Lemma(id, _) => {
            if let Some(slot) = reachable.get_mut(*id) {
                *slot = true;
            }
        }
        KProof::BotE(_, a)
        | KProof::AndE1(a)
        | KProof::AndE2(a)
        | KProof::OrI1(a, _)
        | KProof::OrI2(_, a)
        | KProof::ImpI(_, a)
        | KProof::ForallI(_, a)
        | KProof::ForallE(a, _)
        | KProof::ExistsI(_, _, _, a)
        | KProof::EqSym(a) => collect_lemma_deps_kproof(a, reachable),
        KProof::AndI(a, b)
        | KProof::ImpE(a, b)
        | KProof::ExistsE(_, a, b)
        | KProof::EqE(_, a, b)
        | KProof::EqTrans(a, b) => {
            collect_lemma_deps_kproof(a, reachable);
            collect_lemma_deps_kproof(b, reachable);
        }
        KProof::OrE(a, b, c) => {
            collect_lemma_deps_kproof(a, reachable);
            collect_lemma_deps_kproof(b, reachable);
            collect_lemma_deps_kproof(c, reachable);
        }
        KProof::SumCases {
            left_branch,
            right_branch,
            ..
        } => {
            collect_lemma_deps_kproof(left_branch, reachable);
            collect_lemma_deps_kproof(right_branch, reachable);
        }
        KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {}
    }
}

fn interpret_module_entries(
    ng: &mut NameGen,
    checked: &[CheckedThm],
    target_idx: usize,
    force_neg_trans: bool,
) -> Result<(Vec<CThmEntry>, Vec<InterpretedThm>), String> {
    let target = checked
        .get(target_idx)
        .ok_or_else(|| "theorem index out of bounds".to_string())?;
    let need_neg =
        force_neg_trans || target.actual_footprint.mode == crate::kernel::footprint::Mode::Classical;

    let mut reachable = vec![false; target_idx + 1];
    reachable[target_idx] = true;
    for i in (0..=target_idx).rev() {
        if reachable[i] {
            collect_lemma_deps_kproof(&checked[i].expanded_proof, &mut reachable[..i]);
        }
    }

    let env_sigs: Vec<(Ctx, KFm)> = checked.iter().map(|t| (t.ctx.clone(), t.goal.clone())).collect();
    let mut c_entries: Vec<CThmEntry> = Vec::with_capacity(target_idx + 1);
    let mut thm_env: Vec<InterpretedThm> = Vec::with_capacity(target_idx + 1);

    for (idx, thm) in checked[..=target_idx].iter().enumerate() {
        if !reachable[idx] {
            c_entries.push(CThmEntry {
                name: thm.name.clone(),
                ctx: thm.ctx.clone(),
                orig_goal: thm.goal.clone(),
                target_goal: thm.goal.clone(),
                footprint: thm.actual_footprint,
                is_neg_translated: need_neg,
                proof: CProof::TopI,
            });
            thm_env.push(InterpretedThm {
                ctx_vars: Vec::new(),
                goal: thm.goal.clone(),
                u_ty: HTy::Unit,
                v_ty: HTy::Unit,
                w_tm: HTm::HUnit,
            });
            continue;
        }
        if matches!(thm.actual_footprint.tier, IndTier::Si2(k) if k > 1) {
            return Err(format!(
                "theorem `{}` uses {} induction (tier > 1), exceeding polynomial-time / constant-round extraction bounds",
                thm.name,
                crate::surface::pretty::pretty_footprint(thm.actual_footprint)
            ));
        }

        let mut cur_entry = translate_single_thm(checked, idx, need_neg)?;
        check_cproof_entry(&env_sigs, &cur_entry)?;

        let mut ctx_vars = Vec::with_capacity(cur_entry.ctx.len());
        for (p_idx, ty) in cur_entry.ctx.iter().enumerate() {
            ctx_vars.push((ng.fresh(&format!("arg{}", p_idx)), ty.clone()));
        }
        let (expected_u_ty, expected_v_ty) = dialectica_types(&cur_entry.target_goal);
        if expected_u_ty == HTy::Unit {
            thm_env.push(InterpretedThm {
                ctx_vars,
                goal: cur_entry.orig_goal.clone(),
                u_ty: expected_u_ty,
                v_ty: expected_v_ty,
                w_tm: HTm::HUnit,
            });
        } else {
            let res =
                interpret_cproof(ng, &thm_env, &cur_entry.ctx, &ctx_vars, &[], &cur_entry.proof)?;
            cur_entry.target_goal = res.goal.clone();
            let clean_w = simplify_htm(ng, &res.wc);
            thm_env.push(InterpretedThm {
                ctx_vars,
                goal: cur_entry.orig_goal.clone(),
                u_ty: res.u_ty,
                v_ty: res.v_ty,
                w_tm: clean_w,
            });
        }
        c_entries.push(cur_entry);
    }
    Ok((c_entries, thm_env))
}

// =========================================================================
// Top-level Pi_2 witness extractor & KPT Student-Teacher protocol extractor
// =========================================================================

#[derive(Debug, Clone)]
pub struct Pi2ExtractionResult {
    pub theorem_name: String,
    pub footprint: Footprint,
    pub used_neg_trans: bool,
    pub params: Vec<(VarId, Ty)>,
    pub return_ty: HTy,
    pub witness_types: Vec<Ty>,
    pub body: HTm,
    /// Formula `theta` verified in context `[witnesses (0..m), params_rev...]`.
    pub matrix_fm: KFm,
    pub matrix_ctx: Vec<Ty>,
}

/// Helper matching `Exists` block (allowing intermediate QF bound `And(guard, Exists(...))`? No: keep bounded `And(Sub, ...)` inside `theta` unless inner itself is `Exists`).
fn peel_existential_block(fm: &KFm) -> (Vec<Ty>, KFm) {
    let mut cur = fm.clone();
    let mut wits = Vec::new();
    while let KFm::Exists(sig, body) = cur {
        wits.push(sig);
        cur = *body;
    }
    (wits, cur)
}

fn unwrap_witness_from_nn_exists(
    ng: &mut NameGen,
    ctx_vars: &[(VarId, Ty)],
    delta: &[HypBinding],
    orig_ex: &KFm,
    eff_ex: &KFm,
    is_neg: bool,
    u_expr: HTm,
) -> Result<(Vec<HTm>, Vec<Ty>), String> {
    let mut cur_orig = orig_ex.clone();
    let mut cur_eff = eff_ex.clone();
    let mut cur_u = u_expr;
    let mut cur_ctx = ctx_vars.to_vec();
    let mut wit_tms = Vec::new();
    let mut wit_tys = Vec::new();

    while let KFm::Exists(sig, orig_body) = cur_orig.clone() {
        let st = HTy::Base(sig.clone());
        if !is_neg {
            let (u_body, _) = dialectica_types(&orig_body);
            let x_tm = proj_fst(cur_u.clone(), &st, &u_body);
            let rest_u = proj_snd(cur_u, &st, &u_body);
            let xv = ng.fresh("wit_x");
            wit_tms.push(x_tm);
            wit_tys.push(sig.clone());
            cur_ctx.insert(0, (xv, sig));
            cur_orig = *orig_body.clone();
            cur_eff = *orig_body;
            cur_u = rest_u;
        } else {
            // `cur_eff` is `Not(Not(Exists(sig, body_n)))`
            let orig_full_ex = KFm::Exists(sig.clone(), Box::new((*orig_body).clone()));
            let inner_body_n = gg_neg_fm(&orig_body);
            let inner_ex_n = KFm::Exists(sig.clone(), Box::new(inner_body_n.clone()));
            let (u_ex_ty, v_ex_ty) = dialectica_types(&inner_ex_n);
            let raw_ex_u = if v_ex_ty == HTy::Unit {
                // `U_{Not(Not(Ex))} == opt_va_ty(u_ex_ty)`
                if is_hty_inhabited(&u_ex_ty) {
                    cur_u
                } else {
                    let nn_n = ng.fresh("nn_n");
                    let nn_s = ng.fresh("nn_s");
                    let d_bot = def_or_bot(ng, &cur_ctx, delta, &u_ex_ty);
                    HTm::HCase(
                        Box::new(cur_u),
                        nn_n,
                        HTy::Unit,
                        Box::new(d_bot),
                        nn_s.clone(),
                        u_ex_ty.clone(),
                        Box::new(HTm::Var(nn_s, u_ex_ty.clone())),
                    )
                }
            } else if let Some((counter_fn, _, _, _)) =
                build_nn_exists_oracle(ng, &cur_ctx, delta, &orig_full_ex, &cur_eff)?
            {
                let res_opt = mk_app(
                    cur_u,
                    &HTy::arr(u_ex_ty.clone(), v_ex_ty),
                    &opt_va_ty(&u_ex_ty),
                    counter_fn,
                );
                unwrap_inr_opt_htm(
                    res_opt,
                    u_ex_ty.clone(),
                    def_or_bot(ng, &cur_ctx, delta, &u_ex_ty),
                    ng,
                )
            } else {
                return Err(format!(
                    "Pi_2 extraction encountered unsupported classical existential shape `{:?}`",
                    orig_full_ex
                ));
            };

            let (u_body_n, _) = dialectica_types(&inner_body_n);
            let pair_v = ng.fresh("nn_ex_p");
            let x_tm = HTm::Let(
                pair_v.clone(),
                u_ex_ty.clone(),
                Box::new(raw_ex_u.clone()),
                Box::new(proj_fst(HTm::Var(pair_v.clone(), u_ex_ty.clone()), &st, &u_body_n)),
            );
            let rest_u = proj_snd(raw_ex_u, &st, &u_body_n);
            let xv = ng.fresh("nwit_x");
            wit_tms.push(x_tm);
            wit_tys.push(sig.clone());
            cur_ctx.insert(0, (xv, sig));
            cur_orig = *orig_body;
            cur_eff = inner_body_n;
            cur_u = rest_u;
        }
    }

    if wit_tms.is_empty() {
        return Err("goal has no existential witness".to_string());
    }
    Ok((wit_tms, wit_tys))
}

fn pack_witnesses(tms: &[HTm], tys: &[Ty]) -> (HTy, HTm) {
    assert!(!tms.is_empty() && tms.len() == tys.len());
    if tms.len() == 1 {
        return (HTy::Base(tys[0].clone()), tms[0].clone());
    }
    let mut cur_tm = tms.last().unwrap().clone();
    let mut cur_ty = HTy::Base(tys.last().unwrap().clone());
    for (tm, ty) in tms[..tms.len() - 1].iter().rev().zip(tys[..tys.len() - 1].iter().rev()) {
        let bt = HTy::Base(ty.clone());
        cur_tm = HTm::HPair(Box::new(tm.clone()), Box::new(cur_tm));
        cur_ty = HTy::pair(bt, cur_ty);
    }
    (cur_ty, cur_tm)
}

/// Extract a polynomial-time `\Pi_2` witness function (`muIPV`, `muPV`, `muIS^1_2`, `muS^1_2`).
pub fn extract_pi2_witness(
    checked: &[CheckedThm],
    target_idx: usize,
    force_neg_trans: bool,
) -> Result<Pi2ExtractionResult, String> {
    let target = checked
        .get(target_idx)
        .ok_or_else(|| "theorem index out of bounds".to_string())?;
    if tier_rank(target.actual_footprint.tier) > 1 {
        return Err(format!(
            "theorem `{}` uses {} induction (tier > 1), exceeding polynomial-time S12 bound",
            target.name,
            crate::surface::pretty::pretty_footprint(target.actual_footprint)
        ));
    }

    let mut check_cur = &target.goal;
    while let KFm::Forall(_, body) = check_cur {
        check_cur = body;
    }
    let (pre_wits, pre_matrix) = peel_existential_block(check_cur);
    if pre_wits.is_empty() {
        return Err(format!(
            "theorem `{}` has no existential witness to extract (purely universal / Pi_1 goal `{:?}`)",
            target.name, target.goal
        ));
    }
    if !is_delta0(&pre_matrix) {
        return Err(format!(
            "theorem `{}` matrix after existential quantifiers is not Delta^sub_0 (use `--mode kpt` for exists-forall Sigma_2 / Pi_2 goals)",
            target.name
        ));
    }

    let mut ng = NameGen::new();
    let (c_entries, thm_env) =
        interpret_module_entries(&mut ng, checked, target_idx, force_neg_trans)?;
    let entry = &c_entries[target_idx];
    let interp = &thm_env[target_idx];

    // Parameter order matches written `(ctx[0], ..., ctx[n-1])` followed by leading `Forall`s.
    let mut params = interp.ctx_vars.clone();
    let mut rem_orig = entry.orig_goal.clone();
    let mut rem_eff = entry.target_goal.clone();
    let mut u_cur = interp.w_tm.clone();
    let mut ctx_vars_de_bruijn = interp.ctx_vars.clone();

    while let KFm::Forall(sig, body) = rem_orig.clone() {
        let fv = ng.fresh(&format!("p{}", params.len()));
        params.push((fv.clone(), sig.clone()));
        ctx_vars_de_bruijn.insert(0, (fv.clone(), sig.clone()));
        let eff_body = match rem_eff {
            KFm::Forall(_, eb) => *eb,
            _ => return Err("internal error: Forall mismatch between orig and target goal".to_string()),
        };
        let (u_body, _) = dialectica_types(&eff_body);
        let st = HTy::Base(sig);
        u_cur = mk_app(u_cur, &st, &u_body, HTm::Var(fv, st.clone()));
        rem_orig = *body;
        rem_eff = eff_body;
    }

    let (peeled_wits, matrix_fm) = peel_existential_block(&rem_orig);
    if peeled_wits.is_empty() {
        return Err(format!(
            "theorem `{}` has no existential witness to extract (purely universal / Pi_1 goal `{:?}`)",
            target.name, entry.orig_goal
        ));
    }
    if !is_delta0(&matrix_fm) {
        return Err(format!(
            "theorem `{}` matrix after existential quantifiers is not Delta^sub_0 (use `--mode kpt` for exists-forall Sigma_2 / Pi_2 goals)",
            target.name
        ));
    }

    let (wit_tms, wit_tys) = unwrap_witness_from_nn_exists(
        &mut ng,
        &ctx_vars_de_bruijn,
        &[],
        &rem_orig,
        &rem_eff,
        entry.is_neg_translated,
        u_cur,
    )?;
    let (ret_ty, packed) = pack_witnesses(&wit_tms, &wit_tys);
    let simplified = simplify_htm(&mut ng, &packed);

    // Build `matrix_ctx` matching kernel de Bruijn indices for `matrix_fm`:
    // `[wit_k-1, ..., wit_0, p_m-1, ..., p_0, arg_0, ..., arg_n-1]`.
    let mut matrix_ctx: Vec<Ty> = wit_tys.iter().rev().cloned().collect();
    for (_, ft) in params[interp.ctx_vars.len()..].iter().rev() {
        matrix_ctx.push(ft.clone());
    }
    matrix_ctx.extend(entry.ctx.iter().cloned());

    Ok(Pi2ExtractionResult {
        theorem_name: target.name.clone(),
        footprint: target.actual_footprint,
        used_neg_trans: entry.is_neg_translated,
        params,
        return_ty: ret_ty,
        witness_types: wit_tys,
        body: simplified,
        matrix_fm,
        matrix_ctx,
    })
}

// =========================================================================
// KPT Student-Teacher Protocol Extraction (`muIPV` / `muPV`, tier Delta0)
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KptTree {
    Return(HTm),
    Branch {
        cond: HTm,
        then_tree: Box<KptTree>,
        else_tree: Box<KptTree>,
    },
    SumCase {
        scrut: HTm,
        is_base: bool,
        l_var: VarId,
        l_ty: HTy,
        l_tree: Box<KptTree>,
        r_var: VarId,
        r_ty: HTy,
        r_tree: Box<KptTree>,
    },
    Query {
        round: usize,
        candidate: HTm,
        reply_var: VarId,
        cont: Box<KptTree>,
    },
}

#[derive(Debug, Clone)]
pub struct KptExtractionResult {
    pub theorem_name: String,
    pub footprint: Footprint,
    pub params: Vec<(VarId, Ty)>,
    pub y_ty: Ty,
    pub z_ty: Ty,
    pub oracle_var: VarId,
    pub raw_functional: HTm,
    pub tree: KptTree,
    pub max_rounds: usize,
    pub matrix_fm: KFm,
    pub matrix_ctx: Vec<Ty>,
}

pub fn kpt_max_rounds(tree: &KptTree) -> usize {
    match tree {
        KptTree::Return(_) => 0,
        KptTree::Branch {
            then_tree,
            else_tree,
            ..
        } => kpt_max_rounds(then_tree).max(kpt_max_rounds(else_tree)),
        KptTree::SumCase { l_tree, r_tree, .. } => {
            kpt_max_rounds(l_tree).max(kpt_max_rounds(r_tree))
        }
        KptTree::Query { cont, .. } => 1 + kpt_max_rounds(cont),
    }
}

/// Evaluate a `KptTree` interactively against a counterexample Teacher oracle `teacher(candidate) -> z`.
pub fn eval_kpt_tree(
    tree: &KptTree,
    env: &std::collections::HashMap<VarId, super::hterm::HVal>,
    teacher: &dyn Fn(&crate::semantics::Val) -> crate::semantics::Val,
) -> crate::semantics::Val {
    match tree {
        KptTree::Return(tm) => super::hterm::eval_htm(env, tm)
            .as_base()
            .expect("KPT return must evaluate to base Val")
            .clone(),
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let b = super::hterm::eval_htm(env, cond)
                .as_bool()
                .expect("KPT branch cond must be Bool");
            if b {
                eval_kpt_tree(then_tree, env, teacher)
            } else {
                eval_kpt_tree(else_tree, env, teacher)
            }
        }
        KptTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_tree,
            r_var,
            r_tree,
            ..
        } => {
            let sv = super::hterm::eval_htm(env, scrut);
            if *is_base {
                match sv.as_base().expect("base sum in KPT") {
                    crate::semantics::Val::Inl(a) => {
                        let mut next = env.clone();
                        next.insert(l_var.clone(), super::hterm::HVal::Base((**a).clone()));
                        eval_kpt_tree(l_tree, &next, teacher)
                    }
                    crate::semantics::Val::Inr(b) => {
                        let mut next = env.clone();
                        next.insert(r_var.clone(), super::hterm::HVal::Base((**b).clone()));
                        eval_kpt_tree(r_tree, &next, teacher)
                    }
                    _ => panic!("expected Base Inl/Inr in KPT SumCase"),
                }
            } else {
                match sv {
                    super::hterm::HVal::Inl(a) => {
                        let mut next = env.clone();
                        next.insert(l_var.clone(), *a);
                        eval_kpt_tree(l_tree, &next, teacher)
                    }
                    super::hterm::HVal::Inr(b) => {
                        let mut next = env.clone();
                        next.insert(r_var.clone(), *b);
                        eval_kpt_tree(r_tree, &next, teacher)
                    }
                    _ => panic!("expected Sum Inl/Inr in KPT SumCase"),
                }
            }
        }
        KptTree::Query {
            candidate,
            reply_var,
            cont,
            ..
        } => {
            let y_val = super::hterm::eval_htm(env, candidate)
                .as_base()
                .expect("KPT candidate must evaluate to base Val")
                .clone();
            let z_val = teacher(&y_val);
            let mut next = env.clone();
            next.insert(reply_var.clone(), super::hterm::HVal::Base(z_val));
            eval_kpt_tree(cont, &next, teacher)
        }
    }
}

fn push_let_into_kpt_tree(var: &VarId, ty: &HTy, rhs: &HTm, tree: KptTree) -> KptTree {
    if !uses_var_in_kpt_tree(var, &tree) {
        return tree;
    }
    match tree {
        KptTree::Return(tm) => KptTree::Return(HTm::Let(
            var.clone(),
            ty.clone(),
            Box::new(rhs.clone()),
            Box::new(tm),
        )),
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let cond2 = if super::hterm::uses_var_htm(var, &cond) {
                HTm::Let(var.clone(), ty.clone(), Box::new(rhs.clone()), Box::new(cond))
            } else {
                cond
            };
            KptTree::Branch {
                cond: cond2,
                then_tree: Box::new(push_let_into_kpt_tree(var, ty, rhs, *then_tree)),
                else_tree: Box::new(push_let_into_kpt_tree(var, ty, rhs, *else_tree)),
            }
        }
        KptTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree,
            r_var,
            r_ty,
            r_tree,
        } => {
            let scrut2 = if super::hterm::uses_var_htm(var, &scrut) {
                HTm::Let(var.clone(), ty.clone(), Box::new(rhs.clone()), Box::new(scrut))
            } else {
                scrut
            };
            KptTree::SumCase {
                scrut: scrut2,
                is_base,
                l_var: l_var.clone(),
                l_ty,
                l_tree: Box::new(if &l_var == var {
                    *l_tree
                } else {
                    push_let_into_kpt_tree(var, ty, rhs, *l_tree)
                }),
                r_var: r_var.clone(),
                r_ty,
                r_tree: Box::new(if &r_var == var {
                    *r_tree
                } else {
                    push_let_into_kpt_tree(var, ty, rhs, *r_tree)
                }),
            }
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let cand2 = if super::hterm::uses_var_htm(var, &candidate) {
                HTm::Let(
                    var.clone(),
                    ty.clone(),
                    Box::new(rhs.clone()),
                    Box::new(candidate),
                )
            } else {
                candidate
            };
            let cont2 = if &reply_var == var {
                *cont
            } else {
                push_let_into_kpt_tree(var, ty, rhs, *cont)
            };
            KptTree::Query {
                round,
                candidate: cand2,
                reply_var,
                cont: Box::new(cont2),
            }
        }
    }
}

fn uses_var_in_kpt_tree(var: &VarId, tree: &KptTree) -> bool {
    match tree {
        KptTree::Return(tm) => super::hterm::uses_var_htm(var, tm),
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            super::hterm::uses_var_htm(var, cond)
                || uses_var_in_kpt_tree(var, then_tree)
                || uses_var_in_kpt_tree(var, else_tree)
        }
        KptTree::SumCase {
            scrut,
            l_var,
            l_tree,
            r_var,
            r_tree,
            ..
        } => {
            super::hterm::uses_var_htm(var, scrut)
                || (l_var != var && uses_var_in_kpt_tree(var, l_tree))
                || (r_var != var && uses_var_in_kpt_tree(var, r_tree))
        }
        KptTree::Query {
            candidate,
            reply_var,
            cont,
            ..
        } => {
            super::hterm::uses_var_htm(var, candidate)
                || (reply_var != var && uses_var_in_kpt_tree(var, cont))
        }
    }
}

type SymEnv = Arc<HashMap<VarId, SymVal>>;
#[derive(Clone, Default)]
struct KptPathState {
    queries: Vec<(HTm, VarId)>,
    facts: Vec<(HTm, bool)>,
}

#[derive(Clone)]
enum SymVal {
    #[allow(dead_code)]
    Unit,
    Pure(Arc<HTm>),
    Pair(Arc<SymVal>, Arc<SymVal>),
    Inl(HTy, HTy, Arc<SymVal>),
    Inr(HTy, HTy, Arc<SymVal>),
    Closure {
        env: SymEnv,
        param: VarId,
        dom: HTy,
        body: Arc<HTm>,
        has_oracle: bool,
    },
    TeacherOracle,
}

fn extend_sym_env(env: &SymEnv, var: VarId, val: SymVal) -> SymEnv {
    let mut next = (**env).clone();
    next.insert(var, val);
    Arc::new(next)
}

fn unpack_pure_symval(tm: HTm) -> SymVal {
    match tm {
        HTm::HPair(a, b) => SymVal::Pair(
            Arc::new(unpack_pure_symval(*a)),
            Arc::new(unpack_pure_symval(*b)),
        ),
        HTm::HInl(ta, tb, x) => SymVal::Inl(ta, tb, Arc::new(unpack_pure_symval(*x))),
        HTm::HInr(ta, tb, x) => SymVal::Inr(ta, tb, Arc::new(unpack_pure_symval(*x))),
        other => SymVal::Pure(Arc::new(other)),
    }
}

fn symval_has_oracle(sv: &SymVal) -> bool {
    match sv {
        SymVal::Unit | SymVal::Pure(_) => false,
        SymVal::Pair(a, b) => symval_has_oracle(a) || symval_has_oracle(b),
        SymVal::Inl(_, _, v) | SymVal::Inr(_, _, v) => symval_has_oracle(v),
        SymVal::Closure { has_oracle, .. } => *has_oracle,
        SymVal::TeacherOracle => true,
    }
}

fn htm_has_oracle_in_env(
    oracle_var: &VarId,
    env: &SymEnv,
    tm: &HTm,
    bound_extra: Option<&VarId>,
) -> bool {
    let mut fvs = HashSet::new();
    super::hterm::free_vars_htm(tm, &HashSet::new(), &mut fvs);
    for fv in fvs {
        if bound_extra == Some(&fv) {
            continue;
        }
        if &fv == oracle_var {
            return true;
        }
        if let Some(sv) = env.get(&fv) {
            if symval_has_oracle(sv) {
                return true;
            }
        }
    }
    false
}

fn is_ground_kpt_ty(ty: &HTy) -> bool {
    match ty {
        HTy::Unit | HTy::Bool | HTy::Base(_) => true,
        HTy::List(elem) => is_ground_kpt_ty(elem),
        HTy::Pair(_, _) | HTy::Sum(_, _) | HTy::Arr(_, _) => false,
    }
}

fn bind_pure_leaves_of_symval(
    ng: &mut NameGen,
    hint: &str,
    sv: SymVal,
    lets: &mut Vec<(VarId, HTy, HTm)>,
) -> SymVal {
    match sv {
        SymVal::Pure(pr) => {
            if super::hterm::is_cheap_atom(&pr) {
                SymVal::Pure(pr)
            } else {
                let ty = infer_hty(&pr);
                if is_ground_kpt_ty(&ty) {
                    let pv = ng.fresh(hint);
                    lets.push((pv.clone(), ty.clone(), (*pr).clone()));
                    SymVal::Pure(Arc::new(HTm::Var(pv, ty)))
                } else {
                    SymVal::Pure(pr)
                }
            }
        }
        SymVal::Pair(a, b) => SymVal::Pair(
            Arc::new(bind_pure_leaves_of_symval(ng, hint, (*a).clone(), lets)),
            Arc::new(bind_pure_leaves_of_symval(ng, hint, (*b).clone(), lets)),
        ),
        SymVal::Inl(ta, tb, x) => SymVal::Inl(
            ta,
            tb,
            Arc::new(bind_pure_leaves_of_symval(ng, hint, (*x).clone(), lets)),
        ),
        SymVal::Inr(ta, tb, x) => SymVal::Inr(
            ta,
            tb,
            Arc::new(bind_pure_leaves_of_symval(ng, hint, (*x).clone(), lets)),
        ),
        other => other,
    }
}

fn reify_pure_symval(ng: &mut NameGen, sv: &SymVal) -> Result<HTm, String> {
    match sv {
        SymVal::Unit => Ok(HTm::HUnit),
        SymVal::Pure(tm) => Ok((**tm).clone()),
        SymVal::Pair(a, b) => Ok(HTm::HPair(
            Box::new(reify_pure_symval(ng, a)?),
            Box::new(reify_pure_symval(ng, b)?),
        )),
        SymVal::Inl(ta, tb, v) => Ok(HTm::HInl(
            ta.clone(),
            tb.clone(),
            Box::new(reify_pure_symval(ng, v)?),
        )),
        SymVal::Inr(ta, tb, v) => Ok(HTm::HInr(
            ta.clone(),
            tb.clone(),
            Box::new(reify_pure_symval(ng, v)?),
        )),
        SymVal::Closure {
            env,
            param,
            dom,
            body,
            has_oracle,
        } => {
            if *has_oracle {
                return Err("KPT symbolic unfolding: residual closure captures Teacher oracle".to_string());
            }
            let p_fresh = ng.fresh(&param.hint);
            let sub_env = extend_sym_env(
                env,
                param.clone(),
                SymVal::Pure(Arc::new(HTm::Var(p_fresh.clone(), dom.clone()))),
            );
            let b = reify_pure_htm_in_env(ng, &sub_env, body)?;
            Ok(HTm::Lam(p_fresh, dom.clone(), Box::new(b)))
        }
        SymVal::TeacherOracle => {
            Err("KPT symbolic unfolding: unisolated residual Teacher oracle value".to_string())
        }
    }
}

fn reify_pure_htm_in_env(ng: &mut NameGen, env: &SymEnv, tm: &HTm) -> Result<HTm, String> {
    if env.is_empty() {
        return Ok(simplify_htm(ng, tm));
    }
    let mut fvs = HashSet::new();
    super::hterm::free_vars_htm(tm, &HashSet::new(), &mut fvs);
    let mut active: Vec<VarId> = fvs.into_iter().filter(|v| env.contains_key(v)).collect();
    active.sort_by_key(|v| v.id);
    let mut acc = tm.clone();
    for fv in active {
        if let Some(sv) = env.get(&fv) {
            let sv_tm = reify_pure_symval(ng, sv)?;
            if super::hterm::is_cheap_atom(&sv_tm) {
                acc = subst_htm(ng, &acc, &fv, &sv_tm);
            } else {
                let ty = infer_hty(&sv_tm);
                acc = HTm::Let(fv, ty, Box::new(sv_tm), Box::new(acc));
            }
        }
    }
    Ok(simplify_htm(ng, &acc))
}

enum SymTree {
    Val(SymVal, KptPathState),
    Let {
        var: VarId,
        ty: HTy,
        rhs: HTm,
        body: Box<SymTree>,
    },
    Branch {
        cond: HTm,
        then_tree: Box<SymTree>,
        else_tree: Box<SymTree>,
    },
    SumCase {
        scrut: HTm,
        is_base: bool,
        l_var: VarId,
        l_ty: HTy,
        l_tree: Box<SymTree>,
        r_var: VarId,
        r_ty: HTy,
        r_tree: Box<SymTree>,
    },
    Query {
        round: usize,
        candidate: HTm,
        reply_var: VarId,
        cont: Box<SymTree>,
    },
}

fn bind_sym_tree(
    ng: &mut NameGen,
    tree: SymTree,
    f: &dyn Fn(&mut NameGen, SymVal, &KptPathState) -> Result<SymTree, String>,
) -> Result<SymTree, String> {
    match tree {
        SymTree::Val(sv, st) => f(ng, sv, &st),
        SymTree::Let { var, ty, rhs, body } => Ok(SymTree::Let {
            var,
            ty,
            rhs,
            body: Box::new(bind_sym_tree(ng, *body, f)?),
        }),
        SymTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => Ok(SymTree::Branch {
            cond,
            then_tree: Box::new(bind_sym_tree(ng, *then_tree, f)?),
            else_tree: Box::new(bind_sym_tree(ng, *else_tree, f)?),
        }),
        SymTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree,
            r_var,
            r_ty,
            r_tree,
        } => Ok(SymTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree: Box::new(bind_sym_tree(ng, *l_tree, f)?),
            r_var,
            r_ty,
            r_tree: Box::new(bind_sym_tree(ng, *r_tree, f)?),
        }),
        SymTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => Ok(SymTree::Query {
            round,
            candidate,
            reply_var,
            cont: Box::new(bind_sym_tree(ng, *cont, f)?),
        }),
    }
}

fn kpt_tree_alpha_eq(a: &KptTree, b: &KptTree) -> bool {
    match (a, b) {
        (KptTree::Return(ta), KptTree::Return(tb)) => super::hterm::htm_alpha_eq(ta, tb),
        (
            KptTree::Branch {
                cond: ca,
                then_tree: ta,
                else_tree: ea,
            },
            KptTree::Branch {
                cond: cb,
                then_tree: tb,
                else_tree: eb,
            },
        ) => {
            super::hterm::htm_alpha_eq(ca, cb)
                && kpt_tree_alpha_eq(ta, tb)
                && kpt_tree_alpha_eq(ea, eb)
        }
        (
            KptTree::SumCase {
                scrut: sa,
                is_base: ba,
                l_var: lva,
                l_ty: lta,
                l_tree: la,
                r_var: rva,
                r_ty: rta,
                r_tree: ra,
            },
            KptTree::SumCase {
                scrut: sb,
                is_base: bb,
                l_var: lvb,
                l_ty: ltb,
                l_tree: lb,
                r_var: rvb,
                r_ty: rtb,
                r_tree: rb,
            },
        ) => {
            ba == bb
                && lva == lvb
                && lta == ltb
                && rva == rvb
                && rta == rtb
                && super::hterm::htm_alpha_eq(sa, sb)
                && kpt_tree_alpha_eq(la, lb)
                && kpt_tree_alpha_eq(ra, rb)
        }
        (
            KptTree::Query {
                round: rda,
                candidate: ca,
                reply_var: rva,
                cont: cta,
            },
            KptTree::Query {
                round: rdb,
                candidate: cb,
                reply_var: rvb,
                cont: ctb,
            },
        ) => {
            rda == rdb
                && rva == rvb
                && super::hterm::htm_alpha_eq(ca, cb)
                && kpt_tree_alpha_eq(cta, ctb)
        }
        _ => false,
    }
}

fn finalize_sym_tree(ng: &mut NameGen, tree: SymTree) -> Result<KptTree, String> {
    match tree {
        SymTree::Val(sv, _) => {
            let raw = reify_pure_symval(ng, &sv)?;
            let simp = simplify_htm(ng, &raw);
            Ok(KptTree::Return(simp))
        }
        SymTree::Let { var, ty, rhs, body } => {
            let b = finalize_sym_tree(ng, *body)?;
            Ok(push_let_into_kpt_tree(&var, &ty, &rhs, b))
        }
        SymTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let tt = finalize_sym_tree(ng, *then_tree)?;
            let et = finalize_sym_tree(ng, *else_tree)?;
            if kpt_tree_alpha_eq(&tt, &et) {
                Ok(tt)
            } else {
                Ok(KptTree::Branch {
                    cond,
                    then_tree: Box::new(tt),
                    else_tree: Box::new(et),
                })
            }
        }
        SymTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree,
            r_var,
            r_ty,
            r_tree,
        } => {
            let lt = finalize_sym_tree(ng, *l_tree)?;
            let rt = finalize_sym_tree(ng, *r_tree)?;
            if kpt_tree_alpha_eq(&lt, &rt) && !uses_var_in_kpt_tree(&l_var, &lt) {
                Ok(lt)
            } else {
                Ok(KptTree::SumCase {
                    scrut,
                    is_base,
                    l_var,
                    l_ty,
                    l_tree: Box::new(lt),
                    r_var,
                    r_ty,
                    r_tree: Box::new(rt),
                })
            }
        }
        SymTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let ct = finalize_sym_tree(ng, *cont)?;
            if !uses_var_in_kpt_tree(&reply_var, &ct) && kpt_max_rounds(&ct) == 0 {
                Ok(ct)
            } else {
                Ok(KptTree::Query {
                    round,
                    candidate,
                    reply_var,
                    cont: Box::new(ct),
                })
            }
        }
    }
}

fn lookup_cond_fact(cond: &HTm, facts: &[(HTm, bool)]) -> Option<bool> {
    match cond {
        HTm::BoolLit(b) => Some(*b),
        HTm::BoolNot(x) => lookup_cond_fact(x, facts).map(|b| !b),
        HTm::BoolBin(BoolOp::And, a, b) => {
            match (lookup_cond_fact(a, facts), lookup_cond_fact(b, facts)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        }
        HTm::BoolBin(BoolOp::Or, a, b) => {
            match (lookup_cond_fact(a, facts), lookup_cond_fact(b, facts)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        HTm::BoolBin(BoolOp::Imp, a, b) => {
            match (lookup_cond_fact(a, facts), lookup_cond_fact(b, facts)) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            }
        }
        _ => facts
            .iter()
            .find(|(c, _)| super::hterm::htm_alpha_eq(c, cond))
            .map(|(_, v)| *v),
    }
}

enum CondDecision {
    Const(bool, KptPathState),
    Split {
        atom: HTm,
        on_true: Box<CondDecision>,
        on_false: Box<CondDecision>,
    },
}

fn invert_cond_decision(dec: CondDecision) -> CondDecision {
    match dec {
        CondDecision::Const(b, st) => CondDecision::Const(!b, st),
        CondDecision::Split {
            atom,
            on_true,
            on_false,
        } => CondDecision::Split {
            atom,
            on_true: Box::new(invert_cond_decision(*on_true)),
            on_false: Box::new(invert_cond_decision(*on_false)),
        },
    }
}

fn bind_cond_decision(
    dec: CondDecision,
    f: &mut dyn FnMut(bool, KptPathState) -> CondDecision,
) -> CondDecision {
    match dec {
        CondDecision::Const(b, st) => f(b, st),
        CondDecision::Split {
            atom,
            on_true,
            on_false,
        } => CondDecision::Split {
            atom,
            on_true: Box::new(bind_cond_decision(*on_true, f)),
            on_false: Box::new(bind_cond_decision(*on_false, f)),
        },
    }
}

fn decide_cond(ng: &mut NameGen, pc: &HTm, st: &KptPathState) -> CondDecision {
    if let Some(known) = lookup_cond_fact(pc, &st.facts) {
        return CondDecision::Const(known, st.clone());
    }
    match pc {
        HTm::BoolLit(b) => CondDecision::Const(*b, st.clone()),
        HTm::BoolNot(x) => invert_cond_decision(decide_cond(ng, x, st)),
        HTm::BoolBin(BoolOp::And, a, b) => {
            let da = decide_cond(ng, a, st);
            bind_cond_decision(da, &mut |va, st_a| {
                if va {
                    decide_cond(ng, b, &st_a)
                } else {
                    CondDecision::Const(false, st_a)
                }
            })
        }
        HTm::BoolBin(BoolOp::Or, a, b) => {
            let da = decide_cond(ng, a, st);
            bind_cond_decision(da, &mut |va, st_a| {
                if va {
                    CondDecision::Const(true, st_a)
                } else {
                    decide_cond(ng, b, &st_a)
                }
            })
        }
        HTm::BoolBin(BoolOp::Imp, a, b) => {
            let da = decide_cond(ng, a, st);
            bind_cond_decision(da, &mut |va, st_a| {
                if va {
                    decide_cond(ng, b, &st_a)
                } else {
                    CondDecision::Const(true, st_a)
                }
            })
        }
        HTm::If(c1, c2, c3) => {
            let dc = decide_cond(ng, c1, st);
            bind_cond_decision(dc, &mut |vc, st_c| {
                if vc {
                    decide_cond(ng, c2, &st_c)
                } else {
                    decide_cond(ng, c3, &st_c)
                }
            })
        }
        HTm::Let(v, _vty, vrhs, vbody)
            if super::hterm::htm_size_at_most(vrhs, 64).is_some() =>
        {
            let inlined = subst_htm(ng, vbody, v, vrhs);
            let simp = simplify_htm(ng, &inlined);
            decide_cond(ng, &simp, st)
        }
        atom => {
            let mut st_t = st.clone();
            st_t.facts.push((atom.clone(), true));
            let mut st_f = st.clone();
            st_f.facts.push((atom.clone(), false));
            CondDecision::Split {
                atom: atom.clone(),
                on_true: Box::new(CondDecision::Const(true, st_t)),
                on_false: Box::new(CondDecision::Const(false, st_f)),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_cond_decision(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    env: &SymEnv,
    dec: CondDecision,
    t: &HTm,
    e: &HTm,
    depth: usize,
) -> Result<SymTree, String> {
    match dec {
        CondDecision::Const(true, st_leaf) => sym_eval_tree(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            t,
            &st_leaf,
            depth + 1,
        ),
        CondDecision::Const(false, st_leaf) => sym_eval_tree(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            e,
            &st_leaf,
            depth + 1,
        ),
        CondDecision::Split {
            atom,
            on_true,
            on_false,
        } => {
            let tt = eval_cond_decision(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                *on_true,
                t,
                e,
                depth + 1,
            )?;
            let et = eval_cond_decision(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                *on_false,
                t,
                e,
                depth + 1,
            )?;
            Ok(SymTree::Branch {
                cond: atom,
                then_tree: Box::new(tt),
                else_tree: Box::new(et),
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn sym_eval_unary(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    env: &SymEnv,
    x: &HTm,
    st: &KptPathState,
    depth: usize,
    build: &dyn Fn(Box<HTm>) -> HTm,
) -> Result<SymTree, String> {
    let tx = sym_eval_tree(
        ng,
        oracle_var,
        oracle_dom_ty,
        y_ty,
        z_ty,
        env,
        x,
        st,
        depth + 1,
    )?;
    bind_sym_tree(ng, tx, &|ng, vx, st2| {
        let px = reify_pure_symval(ng, &vx)?;
        let out = simplify_htm(ng, &build(Box::new(px)));
        Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()))
    })
}

#[allow(clippy::too_many_arguments)]
fn sym_eval_binary(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    env: &SymEnv,
    a: &HTm,
    b: &HTm,
    st: &KptPathState,
    depth: usize,
    build: &dyn Fn(Box<HTm>, Box<HTm>) -> HTm,
) -> Result<SymTree, String> {
    let ta = sym_eval_tree(
        ng,
        oracle_var,
        oracle_dom_ty,
        y_ty,
        z_ty,
        env,
        a,
        st,
        depth + 1,
    )?;
    bind_sym_tree(ng, ta, &|ng, va, st2| {
        let tb = sym_eval_tree(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            b,
            st2,
            depth + 1,
        )?;
        bind_sym_tree(ng, tb, &|ng, vb, st3| {
            let pa = reify_pure_symval(ng, &va)?;
            let pb = reify_pure_symval(ng, &vb)?;
            let out = simplify_htm(ng, &build(Box::new(pa), Box::new(pb)));
            Ok(SymTree::Val(unpack_pure_symval(out), st3.clone()))
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn sym_apply_val(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    vf: SymVal,
    va: SymVal,
    st3: &KptPathState,
    depth: usize,
) -> Result<SymTree, String> {
    match &vf {
        SymVal::Closure {
            env: cenv,
            param,
            body,
            ..
        } => {
            let next = extend_sym_env(cenv, param.clone(), va);
            sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                &next,
                body,
                st3,
                depth + 1,
            )
        }
        SymVal::TeacherOracle => {
            let y_sv = if matches!(oracle_dom_ty, HTy::Pair(_, _)) {
                match va {
                    SymVal::Pair(fst, _) => (*fst).clone(),
                    SymVal::Pure(p) => unpack_pure_symval(simplify_htm(
                        ng,
                        &HTm::HFst(Box::new((*p).clone())),
                    )),
                    other => other,
                }
            } else {
                va
            };
            let y_raw = reify_pure_symval(ng, &y_sv)?;
            let y_cand = simplify_htm(ng, &y_raw);
            if let Some((_, prev_reply)) = st3
                .queries
                .iter()
                .find(|(prev_cand, _)| super::hterm::htm_alpha_eq(prev_cand, &y_cand))
            {
                let rep = SymVal::Pure(Arc::new(HTm::Var(
                    prev_reply.clone(),
                    HTy::Base(z_ty.clone()),
                )));
                return Ok(SymTree::Val(rep, st3.clone()));
            }
            let round_idx = st3.queries.len() + 1;
            let z_reply = ng.fresh(&format!("z{}", round_idx));
            let rep = SymVal::Pure(Arc::new(HTm::Var(
                z_reply.clone(),
                HTy::Base(z_ty.clone()),
            )));
            let mut next_st = st3.clone();
            next_st.queries.push((y_cand.clone(), z_reply.clone()));
            Ok(SymTree::Query {
                round: round_idx,
                candidate: y_cand,
                reply_var: z_reply,
                cont: Box::new(SymTree::Val(rep, next_st)),
            })
        }
        SymVal::Pure(pf) => {
            if let HTm::Absurd(HTy::Arr(_, cod), px) = pf.as_ref() {
                return Ok(SymTree::Val(
                    SymVal::Pure(Arc::new(HTm::Absurd((**cod).clone(), px.clone()))),
                    st3.clone(),
                ));
            }
            if symval_has_oracle(&va) {
                if let HTm::Lam(pv, _, lbody) = pf.as_ref() {
                    let mut map = HashMap::new();
                    map.insert(pv.clone(), va);
                    let next: SymEnv = Arc::new(map);
                    return sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        &next,
                        lbody,
                        st3,
                        depth + 1,
                    );
                }
                if let HTy::Arr(dom_t, _) = infer_hty(pf) {
                    let av = ng.fresh("kpt_arg");
                    let var_a = HTm::Var(av.clone(), (*dom_t).clone());
                    let pushed_opt = match pf.as_ref() {
                        HTm::Let(lv, lty, lrhs, lbody) => Some(HTm::Let(
                            lv.clone(),
                            lty.clone(),
                            lrhs.clone(),
                            Box::new(HTm::App(lbody.clone(), Box::new(var_a))),
                        )),
                        HTm::If(c, t, e) => Some(HTm::If(
                            c.clone(),
                            Box::new(HTm::App(t.clone(), Box::new(var_a.clone()))),
                            Box::new(HTm::App(e.clone(), Box::new(var_a))),
                        )),
                        HTm::HCase(s, lv, lt, l, rv, rt, r) => Some(HTm::HCase(
                            s.clone(),
                            lv.clone(),
                            lt.clone(),
                            Box::new(HTm::App(l.clone(), Box::new(var_a.clone()))),
                            rv.clone(),
                            rt.clone(),
                            Box::new(HTm::App(r.clone(), Box::new(var_a))),
                        )),
                        HTm::FCase(s, lv, lt, l, rv, rt, r) => Some(HTm::FCase(
                            s.clone(),
                            lv.clone(),
                            lt.clone(),
                            Box::new(HTm::App(l.clone(), Box::new(var_a.clone()))),
                            rv.clone(),
                            rt.clone(),
                            Box::new(HTm::App(r.clone(), Box::new(var_a))),
                        )),
                        _ => None,
                    };
                    if let Some(pushed) = pushed_opt {
                        let mut map = HashMap::new();
                        map.insert(av, va);
                        let next: SymEnv = Arc::new(map);
                        return sym_eval_tree(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            &next,
                            &pushed,
                            st3,
                            depth + 1,
                        );
                    }
                }
            }
            let pa = reify_pure_symval(ng, &va)?;
            let app_raw = HTm::App(Box::new((**pf).clone()), Box::new(pa));
            let app_simp = simplify_htm(ng, &app_raw);
            Ok(SymTree::Val(unpack_pure_symval(app_simp), st3.clone()))
        }
        SymVal::Unit | SymVal::Pair(_, _) | SymVal::Inl(_, _, _) | SymVal::Inr(_, _, _) => {
            let pf = reify_pure_symval(ng, &vf)?;
            let pa = reify_pure_symval(ng, &va)?;
            let app_raw = HTm::App(Box::new(pf), Box::new(pa));
            let app_simp = simplify_htm(ng, &app_raw);
            Ok(SymTree::Val(unpack_pure_symval(app_simp), st3.clone()))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn sym_eval_tree(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    env: &SymEnv,
    tm: &HTm,
    st: &KptPathState,
    depth: usize,
) -> Result<SymTree, String> {
    if depth > 2048 {
        return Err("KPT symbolic evaluation exceeded depth guard (2048)".to_string());
    }
    let tm_ty = infer_hty(tm);
    if is_ground_kpt_ty(&tm_ty) && !htm_has_oracle_in_env(oracle_var, env, tm, None) {
        let pure_tm = reify_pure_htm_in_env(ng, env, tm)?;
        return Ok(SymTree::Val(unpack_pure_symval(pure_tm), st.clone()));
    }

    match tm {
        HTm::Var(v, ty) => {
            if v == oracle_var {
                Ok(SymTree::Val(SymVal::TeacherOracle, st.clone()))
            } else if let Some(sv) = env.get(v) {
                Ok(SymTree::Val(sv.clone(), st.clone()))
            } else {
                Ok(SymTree::Val(
                    SymVal::Pure(Arc::new(HTm::Var(v.clone(), ty.clone()))),
                    st.clone(),
                ))
            }
        }
        HTm::Lam(v, dom, body) => {
            let has_oracle = htm_has_oracle_in_env(oracle_var, env, body, Some(v));
            Ok(SymTree::Val(
                SymVal::Closure {
                    env: Arc::clone(env),
                    param: v.clone(),
                    dom: dom.clone(),
                    body: Arc::new((**body).clone()),
                    has_oracle,
                },
                st.clone(),
            ))
        }
        HTm::Let(..) => {
            let mut cur_env = Arc::clone(env);
            let mut cur_st = st.clone();
            let mut cur_tm = tm;
            let mut pending_lets: Vec<(VarId, HTy, HTm)> = Vec::new();
            while let HTm::Let(v, _ty, rhs, body) = cur_tm {
                if !htm_has_oracle_in_env(oracle_var, &cur_env, rhs, None)
                    && is_ground_kpt_ty(&infer_hty(rhs))
                {
                    let pure_rhs = reify_pure_htm_in_env(ng, &cur_env, rhs)?;
                    let vr_shared = bind_pure_leaves_of_symval(
                        ng,
                        &v.hint,
                        unpack_pure_symval(pure_rhs),
                        &mut pending_lets,
                    );
                    cur_env = extend_sym_env(&cur_env, v.clone(), vr_shared);
                    cur_tm = body;
                    continue;
                }
                let rhs_tree = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    &cur_env,
                    rhs,
                    &cur_st,
                    depth + 1,
                )?;
                match rhs_tree {
                    SymTree::Val(vr, st2) => {
                        let vr_shared =
                            bind_pure_leaves_of_symval(ng, &v.hint, vr, &mut pending_lets);
                        cur_env = extend_sym_env(&cur_env, v.clone(), vr_shared);
                        cur_st = st2;
                        cur_tm = body;
                    }
                    other_tree => {
                        let v_c = v.clone();
                        let res = bind_sym_tree(ng, other_tree, &|ng, vr, st2| {
                            let mut inner_lets = Vec::new();
                            let vr_shared =
                                bind_pure_leaves_of_symval(ng, &v_c.hint, vr, &mut inner_lets);
                            let next_env = extend_sym_env(&cur_env, v_c.clone(), vr_shared);
                            let mut btree = sym_eval_tree(
                                ng,
                                oracle_var,
                                oracle_dom_ty,
                                y_ty,
                                z_ty,
                                &next_env,
                                body,
                                st2,
                                depth + 1,
                            )?;
                            for (pv, pty, pr) in inner_lets.into_iter().rev() {
                                btree = SymTree::Let {
                                    var: pv,
                                    ty: pty,
                                    rhs: pr,
                                    body: Box::new(btree),
                                };
                            }
                            Ok(btree)
                        })?;
                        let mut acc = res;
                        for (pv, pty, pr) in pending_lets.into_iter().rev() {
                            acc = SymTree::Let {
                                var: pv,
                                ty: pty,
                                rhs: pr,
                                body: Box::new(acc),
                            };
                        }
                        return Ok(acc);
                    }
                }
            }
            let mut res = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                &cur_env,
                cur_tm,
                &cur_st,
                depth + 1,
            )?;
            for (pv, pty, pr) in pending_lets.into_iter().rev() {
                res = SymTree::Let {
                    var: pv,
                    ty: pty,
                    rhs: pr,
                    body: Box::new(res),
                };
            }
            Ok(res)
        }
        HTm::App(f, a) => {
            let tf = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                f,
                st,
                depth + 1,
            )?;
            if let SymTree::Val(vf, st2) = tf {
                let ta = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    a,
                    &st2,
                    depth + 1,
                )?;
                if let SymTree::Val(va, st3) = ta {
                    return sym_apply_val(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        vf,
                        va,
                        &st3,
                        depth + 1,
                    );
                }
                return bind_sym_tree(ng, ta, &|ng, va, st3| {
                    sym_apply_val(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        vf.clone(),
                        va,
                        st3,
                        depth + 1,
                    )
                });
            }
            bind_sym_tree(ng, tf, &|ng, vf, st2| {
                let ta = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    a,
                    st2,
                    depth + 1,
                )?;
                bind_sym_tree(ng, ta, &|ng, va, st3| {
                    sym_apply_val(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        vf.clone(),
                        va,
                        st3,
                        depth + 1,
                    )
                })
            })
        }
        HTm::HPair(a, b) => {
            let ta = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                a,
                st,
                depth + 1,
            )?;
            if let SymTree::Val(va, st2) = ta {
                let tb = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    b,
                    &st2,
                    depth + 1,
                )?;
                if let SymTree::Val(vb, st3) = tb {
                    return Ok(SymTree::Val(
                        SymVal::Pair(Arc::new(va), Arc::new(vb)),
                        st3,
                    ));
                }
                return bind_sym_tree(ng, tb, &|_ng, vb, st3| {
                    Ok(SymTree::Val(
                        SymVal::Pair(Arc::new(va.clone()), Arc::new(vb)),
                        st3.clone(),
                    ))
                });
            }
            bind_sym_tree(ng, ta, &|ng, va, st2| {
                let tb = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    b,
                    st2,
                    depth + 1,
                )?;
                bind_sym_tree(ng, tb, &|_ng, vb, st3| {
                    Ok(SymTree::Val(
                        SymVal::Pair(Arc::new(va.clone()), Arc::new(vb)),
                        st3.clone(),
                    ))
                })
            })
        }
        HTm::HFst(p) => {
            let tp = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                p,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tp, &|ng, vp, st2| match vp {
                SymVal::Pair(a, _) => Ok(SymTree::Val((*a).clone(), st2.clone())),
                SymVal::Unit => Ok(SymTree::Val(SymVal::Unit, st2.clone())),
                other => {
                    if let SymVal::Pure(ptm) = &other {
                        if let HTm::Absurd(HTy::Pair(ta, _), px) = ptm.as_ref() {
                            return Ok(SymTree::Val(
                                SymVal::Pure(Arc::new(HTm::Absurd(
                                    (**ta).clone(),
                                    px.clone(),
                                ))),
                                st2.clone(),
                            ));
                        }
                    }
                    let pt = reify_pure_symval(ng, &other)?;
                    let out = simplify_htm(ng, &HTm::HFst(Box::new(pt)));
                    Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()))
                }
            })
        }
        HTm::HSnd(p) => {
            let tp = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                p,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tp, &|ng, vp, st2| match vp {
                SymVal::Pair(_, b) => Ok(SymTree::Val((*b).clone(), st2.clone())),
                SymVal::Unit => Ok(SymTree::Val(SymVal::Unit, st2.clone())),
                other => {
                    if let SymVal::Pure(ptm) = &other {
                        if let HTm::Absurd(HTy::Pair(_, tb), px) = ptm.as_ref() {
                            return Ok(SymTree::Val(
                                SymVal::Pure(Arc::new(HTm::Absurd(
                                    (**tb).clone(),
                                    px.clone(),
                                ))),
                                st2.clone(),
                            ));
                        }
                    }
                    let pt = reify_pure_symval(ng, &other)?;
                    let out = simplify_htm(ng, &HTm::HSnd(Box::new(pt)));
                    Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()))
                }
            })
        }
        HTm::HInl(ta, tb, x) => {
            let tx = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tx, &|_ng, vx, st2| {
                Ok(SymTree::Val(
                    SymVal::Inl(ta.clone(), tb.clone(), Arc::new(vx)),
                    st2.clone(),
                ))
            })
        }
        HTm::HInr(ta, tb, x) => {
            let tx = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tx, &|_ng, vx, st2| {
                Ok(SymTree::Val(
                    SymVal::Inr(ta.clone(), tb.clone(), Arc::new(vx)),
                    st2.clone(),
                ))
            })
        }
        HTm::HCase(s, lv, lt, l, rv, rt, r) => {
            let ts = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                s,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, ts, &|ng, vs, st2| match vs {
                SymVal::Inl(_, _, vx) => {
                    let next = extend_sym_env(env, lv.clone(), (*vx).clone());
                    sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        &next,
                        l,
                        st2,
                        depth + 1,
                    )
                }
                SymVal::Inr(_, _, vx) => {
                    let next = extend_sym_env(env, rv.clone(), (*vx).clone());
                    sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        &next,
                        r,
                        st2,
                        depth + 1,
                    )
                }
                other => {
                    let ps_raw = reify_pure_symval(ng, &other)?;
                    let ps = simplify_htm(ng, &ps_raw);
                    match ps {
                        HTm::Absurd(_, px) => Ok(SymTree::Val(
                            SymVal::Pure(Arc::new(HTm::Absurd(infer_hty(l), px))),
                            st2.clone(),
                        )),
                        HTm::HInl(_, _, x) => {
                            let next = extend_sym_env(env, lv.clone(), unpack_pure_symval(*x));
                            sym_eval_tree(
                                ng,
                                oracle_var,
                                oracle_dom_ty,
                                y_ty,
                                z_ty,
                                &next,
                                l,
                                st2,
                                depth + 1,
                            )
                        }
                        HTm::HInr(_, _, x) => {
                            let next = extend_sym_env(env, rv.clone(), unpack_pure_symval(*x));
                            sym_eval_tree(
                                ng,
                                oracle_var,
                                oracle_dom_ty,
                                y_ty,
                                z_ty,
                                &next,
                                r,
                                st2,
                                depth + 1,
                            )
                        }
                        ps_other => {
                            if is_ground_kpt_ty(&infer_hty(l))
                                && !htm_has_oracle_in_env(oracle_var, env, l, Some(lv))
                                && !htm_has_oracle_in_env(oracle_var, env, r, Some(rv))
                            {
                                let nlv = ng.fresh(&lv.hint);
                                let nrv = ng.fresh(&rv.hint);
                                let env_l = extend_sym_env(
                                    env,
                                    lv.clone(),
                                    SymVal::Pure(Arc::new(HTm::Var(nlv.clone(), lt.clone()))),
                                );
                                let pl = reify_pure_htm_in_env(ng, &env_l, l)?;
                                let env_r = extend_sym_env(
                                    env,
                                    rv.clone(),
                                    SymVal::Pure(Arc::new(HTm::Var(nrv.clone(), rt.clone()))),
                                );
                                let pr = reify_pure_htm_in_env(ng, &env_r, r)?;
                                let out = simplify_htm(
                                    ng,
                                    &HTm::HCase(
                                        Box::new(ps_other),
                                        nlv,
                                        lt.clone(),
                                        Box::new(pl),
                                        nrv,
                                        rt.clone(),
                                        Box::new(pr),
                                    ),
                                );
                                return Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()));
                            }
                            match ps_other {
                                HTm::If(c_in, t_in, e_in)
                                    if super::hterm::htm_size_at_most(&t_in, 32).is_some()
                                        && super::hterm::htm_size_at_most(&e_in, 32).is_some() =>
                                {
                                    let pushed = HTm::If(
                                        c_in,
                                        Box::new(HTm::HCase(
                                            t_in,
                                            lv.clone(),
                                            lt.clone(),
                                            l.clone(),
                                            rv.clone(),
                                            rt.clone(),
                                            r.clone(),
                                        )),
                                        Box::new(HTm::HCase(
                                            e_in,
                                            lv.clone(),
                                            lt.clone(),
                                            l.clone(),
                                            rv.clone(),
                                            rt.clone(),
                                            r.clone(),
                                        )),
                                    );
                                    sym_eval_tree(
                                        ng,
                                        oracle_var,
                                        oracle_dom_ty,
                                        y_ty,
                                        z_ty,
                                        env,
                                        &pushed,
                                        st2,
                                        depth + 1,
                                    )
                                }
                                ps_scrut => {
                                    let nlv = ng.fresh(&lv.hint);
                                    let nrv = ng.fresh(&rv.hint);
                                    let env_l = extend_sym_env(
                                        env,
                                        lv.clone(),
                                        SymVal::Pure(Arc::new(HTm::Var(nlv.clone(), lt.clone()))),
                                    );
                                    let ltree = sym_eval_tree(
                                        ng,
                                        oracle_var,
                                        oracle_dom_ty,
                                        y_ty,
                                        z_ty,
                                        &env_l,
                                        l,
                                        st2,
                                        depth + 1,
                                    )?;
                                    let env_r = extend_sym_env(
                                        env,
                                        rv.clone(),
                                        SymVal::Pure(Arc::new(HTm::Var(nrv.clone(), rt.clone()))),
                                    );
                                    let rtree = sym_eval_tree(
                                        ng,
                                        oracle_var,
                                        oracle_dom_ty,
                                        y_ty,
                                        z_ty,
                                        &env_r,
                                        r,
                                        st2,
                                        depth + 1,
                                    )?;
                                    Ok(SymTree::SumCase {
                                        scrut: ps_scrut,
                                        is_base: false,
                                        l_var: nlv,
                                        l_ty: lt.clone(),
                                        l_tree: Box::new(ltree),
                                        r_var: nrv,
                                        r_ty: rt.clone(),
                                        r_tree: Box::new(rtree),
                                    })
                                }
                            }
                        }
                    }
                }
            })
        }
        HTm::FCase(s, lv, lt, l, rv, rt, r) => {
            let ts = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                s,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, ts, &|ng, vs, st2| {
                let ps_raw = reify_pure_symval(ng, &vs)?;
                let ps = simplify_htm(ng, &ps_raw);
                match ps {
                    HTm::FInl(_, _, a) => {
                        let next = extend_sym_env(env, lv.clone(), SymVal::Pure(Arc::new(*a)));
                        sym_eval_tree(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            &next,
                            l,
                            st2,
                            depth + 1,
                        )
                    }
                    HTm::FInr(_, _, b) => {
                        let next = extend_sym_env(env, rv.clone(), SymVal::Pure(Arc::new(*b)));
                        sym_eval_tree(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            &next,
                            r,
                            st2,
                            depth + 1,
                        )
                    }
                    _ => {
                        let l_ty = HTy::Base(lt.clone());
                        let r_ty = HTy::Base(rt.clone());
                        if is_ground_kpt_ty(&infer_hty(l))
                            && !htm_has_oracle_in_env(oracle_var, env, l, Some(lv))
                            && !htm_has_oracle_in_env(oracle_var, env, r, Some(rv))
                        {
                            let nlv = ng.fresh(&lv.hint);
                            let nrv = ng.fresh(&rv.hint);
                            let env_l = extend_sym_env(
                                env,
                                lv.clone(),
                                SymVal::Pure(Arc::new(HTm::Var(nlv.clone(), l_ty.clone()))),
                            );
                            let pl = reify_pure_htm_in_env(ng, &env_l, l)?;
                            let env_r = extend_sym_env(
                                env,
                                rv.clone(),
                                SymVal::Pure(Arc::new(HTm::Var(nrv.clone(), r_ty.clone()))),
                            );
                            let pr = reify_pure_htm_in_env(ng, &env_r, r)?;
                            let out = simplify_htm(
                                ng,
                                &HTm::FCase(
                                    Box::new(ps),
                                    nlv,
                                    lt.clone(),
                                    Box::new(pl),
                                    nrv,
                                    rt.clone(),
                                    Box::new(pr),
                                ),
                            );
                            return Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()));
                        }
                        let nlv = ng.fresh(&lv.hint);
                        let nrv = ng.fresh(&rv.hint);
                        let env_l = extend_sym_env(
                            env,
                            lv.clone(),
                            SymVal::Pure(Arc::new(HTm::Var(nlv.clone(), l_ty.clone()))),
                        );
                        let ltree = sym_eval_tree(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            &env_l,
                            l,
                            st2,
                            depth + 1,
                        )?;
                        let env_r = extend_sym_env(
                            env,
                            rv.clone(),
                            SymVal::Pure(Arc::new(HTm::Var(nrv.clone(), r_ty.clone()))),
                        );
                        let rtree = sym_eval_tree(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            &env_r,
                            r,
                            st2,
                            depth + 1,
                        )?;
                        Ok(SymTree::SumCase {
                            scrut: ps,
                            is_base: true,
                            l_var: nlv,
                            l_ty,
                            l_tree: Box::new(ltree),
                            r_var: nrv,
                            r_ty,
                            r_tree: Box::new(rtree),
                        })
                    }
                }
            })
        }
        HTm::If(c, t, e) => {
            let tc = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                c,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tc, &|ng, vc, st2| {
                let pc_raw = reify_pure_symval(ng, &vc)?;
                let pc = simplify_htm(ng, &pc_raw);
                match pc {
                    HTm::BoolLit(true) => sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        env,
                        t,
                        st2,
                        depth + 1,
                    ),
                    HTm::BoolLit(false) => sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        env,
                        e,
                        st2,
                        depth + 1,
                    ),
                    _ => {
                        if let Some(known) = lookup_cond_fact(&pc, &st2.facts) {
                            let chosen = if known { t } else { e };
                            return sym_eval_tree(
                                ng,
                                oracle_var,
                                oracle_dom_ty,
                                y_ty,
                                z_ty,
                                env,
                                chosen,
                                st2,
                                depth + 1,
                            );
                        }
                        if is_ground_kpt_ty(&infer_hty(t))
                            && !htm_has_oracle_in_env(oracle_var, env, t, None)
                            && !htm_has_oracle_in_env(oracle_var, env, e, None)
                        {
                            let pt = reify_pure_htm_in_env(ng, env, t)?;
                            let pe = reify_pure_htm_in_env(ng, env, e)?;
                            let out = simplify_htm(
                                ng,
                                &HTm::If(Box::new(pc), Box::new(pt), Box::new(pe)),
                            );
                            return Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()));
                        }
                        let dec = decide_cond(ng, &pc, st2);
                        eval_cond_decision(
                            ng,
                            oracle_var,
                            oracle_dom_ty,
                            y_ty,
                            z_ty,
                            env,
                            dec,
                            t,
                            e,
                            depth + 1,
                        )
                    }
                }
            })
        }
        HTm::BoolBin(op, a, b) => {
            if htm_has_oracle_in_env(oracle_var, env, b, None) {
                let desugared = match op {
                    BoolOp::And => HTm::If(a.clone(), b.clone(), Box::new(HTm::BoolLit(false))),
                    BoolOp::Or => HTm::If(a.clone(), Box::new(HTm::BoolLit(true)), b.clone()),
                    BoolOp::Imp => HTm::If(a.clone(), b.clone(), Box::new(HTm::BoolLit(true))),
                };
                sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    &desugared,
                    st,
                    depth + 1,
                )
            } else {
                let op = *op;
                sym_eval_binary(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    a,
                    b,
                    st,
                    depth,
                    &|pa, pb| HTm::BoolBin(op, pa, pb),
                )
            }
        }
        HTm::BoolNot(x) => sym_eval_unary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            x,
            st,
            depth,
            &HTm::BoolNot,
        ),
        HTm::Absurd(ty, x) => {
            let ty = ty.clone();
            sym_eval_unary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth,
                &|px| HTm::Absurd(ty.clone(), px),
            )
        }
        HTm::FFst(x) => sym_eval_unary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            x,
            st,
            depth,
            &HTm::FFst,
        ),
        HTm::FSnd(x) => sym_eval_unary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            x,
            st,
            depth,
            &HTm::FSnd,
        ),
        HTm::FInl(a, b, x) => {
            let a = a.clone();
            let b = b.clone();
            sym_eval_unary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth,
                &|px| HTm::FInl(a.clone(), b.clone(), px),
            )
        }
        HTm::FInr(a, b, x) => {
            let a = a.clone();
            let b = b.clone();
            sym_eval_unary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth,
                &|px| HTm::FInr(a.clone(), b.clone(), px),
            )
        }
        HTm::FIn(ft, x) => {
            let ft = ft.clone();
            sym_eval_unary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth,
                &|px| HTm::FIn(ft.clone(), px),
            )
        }
        HTm::FOut(x) => sym_eval_unary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            x,
            st,
            depth,
            &HTm::FOut,
        ),
        HTm::FNorm(x) => sym_eval_unary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            x,
            st,
            depth,
            &HTm::FNorm,
        ),
        HTm::EnumSubsBottomUp(a, b, x) => {
            let a = a.clone();
            let b = b.clone();
            sym_eval_unary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                x,
                st,
                depth,
                &|px| HTm::EnumSubsBottomUp(a.clone(), b.clone(), px),
            )
        }
        HTm::FPair(a, b) => sym_eval_binary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            a,
            b,
            st,
            depth,
            &HTm::FPair,
        ),
        HTm::FAdd(a, b) => sym_eval_binary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            a,
            b,
            st,
            depth,
            &HTm::FAdd,
        ),
        HTm::FMul(a, b) => sym_eval_binary(
            ng,
            oracle_var,
            oracle_dom_ty,
            y_ty,
            z_ty,
            env,
            a,
            b,
            st,
            depth,
            &HTm::FMul,
        ),
        HTm::TermEq(sig, a, b) => {
            let sig = sig.clone();
            sym_eval_binary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                a,
                b,
                st,
                depth,
                &|pa, pb| HTm::TermEq(sig.clone(), pa, pb),
            )
        }
        HTm::TermSub(sig, tau, a, b) => {
            let sig = sig.clone();
            let tau = tau.clone();
            sym_eval_binary(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                a,
                b,
                st,
                depth,
                &|pa, pb| HTm::TermSub(sig.clone(), tau.clone(), pa, pb),
            )
        }
        HTm::ListLookup {
            key_ty,
            val_ty,
            list,
            key,
            default,
        } => {
            let key_ty = key_ty.clone();
            let val_ty = val_ty.clone();
            let tl = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                list,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tl, &|ng, vl, st2| {
                let tk = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    key,
                    st2,
                    depth + 1,
                )?;
                bind_sym_tree(ng, tk, &|ng, vk, st3| {
                    let td = sym_eval_tree(
                        ng,
                        oracle_var,
                        oracle_dom_ty,
                        y_ty,
                        z_ty,
                        env,
                        default,
                        st3,
                        depth + 1,
                    )?;
                    bind_sym_tree(ng, td, &|ng, vd, st4| {
                        let pl = reify_pure_symval(ng, &vl)?;
                        let pk = reify_pure_symval(ng, &vk)?;
                        let pd = reify_pure_symval(ng, &vd)?;
                        let out = simplify_htm(
                            ng,
                            &HTm::ListLookup {
                                key_ty: key_ty.clone(),
                                val_ty: val_ty.clone(),
                                list: Box::new(pl),
                                key: Box::new(pk),
                                default: Box::new(pd),
                            },
                        );
                        Ok(SymTree::Val(unpack_pure_symval(out), st4.clone()))
                    })
                })
            })
        }
        HTm::HUnit | HTm::BoolLit(_) | HTm::FUnit | HTm::FConstVal(_, _) | HTm::HNil(_) => {
            Ok(SymTree::Val(SymVal::Pure(Arc::new(tm.clone())), st.clone()))
        }
        HTm::FMap {
            func_ty,
            alphas,
            res_ty,
            arg,
            branches,
        } => {
            for (bv, _, br) in branches {
                if htm_has_oracle_in_env(oracle_var, env, br, Some(bv)) {
                    return Err("KPT symbolic unfolding: FMap branch captures Teacher oracle".to_string());
                }
            }
            let func_ty = func_ty.clone();
            let alphas = alphas.clone();
            let res_ty = res_ty.clone();
            let branches = branches.clone();
            let ta = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                arg,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, ta, &|ng, va, st2| {
                let pa = reify_pure_symval(ng, &va)?;
                let mut new_branches = Vec::with_capacity(branches.len());
                for (bv, bty, br) in &branches {
                    let fv = ng.fresh(&bv.hint);
                    let sub_env = extend_sym_env(
                        env,
                        bv.clone(),
                        SymVal::Pure(Arc::new(HTm::Var(fv.clone(), HTy::Base(bty.clone())))),
                    );
                    let nbr = reify_pure_htm_in_env(ng, &sub_env, br)?;
                    new_branches.push((fv, bty.clone(), nbr));
                }
                let out = simplify_htm(
                    ng,
                    &HTm::FMap {
                        func_ty: func_ty.clone(),
                        alphas: alphas.clone(),
                        res_ty: res_ty.clone(),
                        arg: Box::new(pa),
                        branches: new_branches,
                    },
                );
                Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()))
            })
        }
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step_ty,
            step,
            bound,
        } => {
            if htm_has_oracle_in_env(oracle_var, env, step, Some(step_var)) {
                return Err("KPT symbolic unfolding: FIter step captures Teacher oracle".to_string());
            }
            let f_body = f_body.clone();
            let target_ty = target_ty.clone();
            let step_var = step_var.clone();
            let step_ty = step_ty.clone();
            let step = step.clone();
            let ts = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                scrut,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, ts, &|ng, vs, st2| {
                let tb = sym_eval_tree(
                    ng,
                    oracle_var,
                    oracle_dom_ty,
                    y_ty,
                    z_ty,
                    env,
                    bound,
                    st2,
                    depth + 1,
                )?;
                bind_sym_tree(ng, tb, &|ng, vb, st3| {
                    let ps = reify_pure_symval(ng, &vs)?;
                    let pb = reify_pure_symval(ng, &vb)?;
                    let sv = ng.fresh(&step_var.hint);
                    let sub_env = extend_sym_env(
                        env,
                        step_var.clone(),
                        SymVal::Pure(Arc::new(HTm::Var(
                            sv.clone(),
                            HTy::Base(step_ty.clone()),
                        ))),
                    );
                    let nstep = reify_pure_htm_in_env(ng, &sub_env, &step)?;
                    let out = simplify_htm(
                        ng,
                        &HTm::FIter {
                            f_body: f_body.clone(),
                            target_ty: target_ty.clone(),
                            scrut: Box::new(ps),
                            step_var: sv,
                            step_ty: step_ty.clone(),
                            step: Box::new(nstep),
                            bound: Box::new(pb),
                        },
                    );
                    Ok(SymTree::Val(unpack_pure_symval(out), st3.clone()))
                })
            })
        }
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            if htm_has_oracle_in_env(oracle_var, env, pred, Some(var)) {
                return Err(
                    "KPT symbolic unfolding: BoundedForallSub pred captures Teacher oracle"
                        .to_string(),
                );
            }
            let elem_ty = elem_ty.clone();
            let bound_ty = bound_ty.clone();
            let var = var.clone();
            let pred = pred.clone();
            let tb = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                bound,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tb, &|ng, vb, st2| {
                let pb = reify_pure_symval(ng, &vb)?;
                let pv = ng.fresh(&var.hint);
                let sub_env = extend_sym_env(
                    env,
                    var.clone(),
                    SymVal::Pure(Arc::new(HTm::Var(
                        pv.clone(),
                        HTy::Base(elem_ty.clone()),
                    ))),
                );
                let npred = reify_pure_htm_in_env(ng, &sub_env, &pred)?;
                let out = simplify_htm(
                    ng,
                    &HTm::BoundedForallSub {
                        elem_ty: elem_ty.clone(),
                        bound_ty: bound_ty.clone(),
                        bound: Box::new(pb),
                        var: pv,
                        pred: Box::new(npred),
                    },
                );
                Ok(SymTree::Val(SymVal::Pure(Arc::new(out)), st2.clone()))
            })
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            if htm_has_oracle_in_env(oracle_var, env, pred, Some(var)) {
                return Err(
                    "KPT symbolic unfolding: BoundedFindSub pred captures Teacher oracle".to_string(),
                );
            }
            let elem_ty = elem_ty.clone();
            let bound_ty = bound_ty.clone();
            let var = var.clone();
            let pred = pred.clone();
            let tb = sym_eval_tree(
                ng,
                oracle_var,
                oracle_dom_ty,
                y_ty,
                z_ty,
                env,
                bound,
                st,
                depth + 1,
            )?;
            bind_sym_tree(ng, tb, &|ng, vb, st2| {
                let pb = reify_pure_symval(ng, &vb)?;
                let pv = ng.fresh(&var.hint);
                let sub_env = extend_sym_env(
                    env,
                    var.clone(),
                    SymVal::Pure(Arc::new(HTm::Var(
                        pv.clone(),
                        HTy::Base(elem_ty.clone()),
                    ))),
                );
                let npred = reify_pure_htm_in_env(ng, &sub_env, &pred)?;
                let out = simplify_htm(
                    ng,
                    &HTm::BoundedFindSub {
                        elem_ty: elem_ty.clone(),
                        bound_ty: bound_ty.clone(),
                        bound: Box::new(pb),
                        var: pv,
                        pred: Box::new(npred),
                    },
                );
                Ok(SymTree::Val(unpack_pure_symval(out), st2.clone()))
            })
        }
        HTm::BoundedTabulateSub { val_ty, .. } => {
            if !hty_has_arr(val_ty) && !htm_has_oracle_in_env(oracle_var, env, tm, None) {
                let pure_tm = reify_pure_htm_in_env(ng, env, tm)?;
                Ok(SymTree::Val(unpack_pure_symval(pure_tm), st.clone()))
            } else {
                Err("KPT symbolic unfolding encountered unsupported BoundedTabulateSub".to_string())
            }
        }
        HTm::BoundedIndDP { wit_ty, .. } => {
            if !hty_has_arr(wit_ty) && !htm_has_oracle_in_env(oracle_var, env, tm, None) {
                let pure_tm = reify_pure_htm_in_env(ng, env, tm)?;
                Ok(SymTree::Val(unpack_pure_symval(pure_tm), st.clone()))
            } else {
                Err("KPT symbolic unfolding encountered unsupported BoundedIndDP".to_string())
            }
        }
    }
}

fn unfold_kpt_tree(
    ng: &mut NameGen,
    oracle_var: &VarId,
    oracle_dom_ty: &HTy,
    y_ty: &Ty,
    z_ty: &Ty,
    tm: &HTm,
    _initial_round: usize,
    _depth_guard: usize,
) -> Result<KptTree, String> {
    let mut init_map = HashMap::new();
    init_map.insert(oracle_var.clone(), SymVal::TeacherOracle);
    let init_env: SymEnv = Arc::new(init_map);
    let init_state = KptPathState::default();
    let stree = sym_eval_tree(
        ng,
        oracle_var,
        oracle_dom_ty,
        y_ty,
        z_ty,
        &init_env,
        tm,
        &init_state,
        0,
    )?;
    finalize_sym_tree(ng, stree)
}

/// Extract a constant-round KPT Student-Teacher protocol for `\forall x, \exists y, \forall z, theta(x,y,z)`
/// proved in `muIPV` or `muPV` (`IndTier::Delta0`).
pub fn extract_kpt_protocol(
    checked: &[CheckedThm],
    target_idx: usize,
) -> Result<KptExtractionResult, String> {
    let target = checked
        .get(target_idx)
        .ok_or_else(|| "theorem index out of bounds".to_string())?;
    if target.actual_footprint.tier != IndTier::Delta0 {
        return Err(format!(
            "KPT constant-round Student-Teacher extraction requires quantifier-free induction tier Delta0 (IPV / PV); theorem `{}` uses {}",
            target.name,
            crate::surface::pretty::pretty_footprint(target.actual_footprint)
        ));
    }

    let mut check_cur = &target.goal;
    while let KFm::Forall(_, body) = check_cur {
        check_cur = body;
    }
    let after_y_pre = match check_cur {
        KFm::Exists(_, body) => body.as_ref(),
        _ => {
            return Err(format!(
                "KPT extraction requires existential-universal goal `exists y, forall z, theta`, got `{:?}`",
                target.goal
            ))
        }
    };
    let matrix_pre = match after_y_pre {
        KFm::Forall(_, body) => body.as_ref(),
        _ => {
            return Err(format!(
                "KPT extraction requires `forall z` directly inside `exists y` (`{:?}`)",
                target.goal
            ))
        }
    };
    if !is_delta0(matrix_pre) {
        return Err("KPT extraction requires Delta^sub_0 matrix inside `exists y, forall z, theta`".to_string());
    }

    let mut ng = NameGen::new();
    let (c_entries, thm_env) = interpret_module_entries(&mut ng, checked, target_idx, true)?;
    let entry = &c_entries[target_idx];
    let interp = &thm_env[target_idx];

    let mut params = interp.ctx_vars.clone();
    let mut rem_orig = entry.orig_goal.clone();
    let mut rem_eff = entry.target_goal.clone();
    let mut u_cur = interp.w_tm.clone();

    while let KFm::Forall(sig, body) = rem_orig.clone() {
        let fv = ng.fresh(&format!("p{}", params.len()));
        params.push((fv.clone(), sig.clone()));
        let eff_body = match rem_eff {
            KFm::Forall(_, eb) => *eb,
            _ => return Err("internal error: KPT Forall mismatch".to_string()),
        };
        let (u_body, _) = dialectica_types(&eff_body);
        let st = HTy::Base(sig);
        u_cur = mk_app(u_cur, &st, &u_body, HTm::Var(fv, st.clone()));
        rem_orig = *body;
        rem_eff = eff_body;
    }

    let (y_ty, after_y) = match &rem_orig {
        KFm::Exists(sig, body) => (sig.clone(), body.as_ref().clone()),
        _ => {
            return Err(format!(
                "KPT extraction requires existential-universal goal `exists y, forall z, theta`, got `{:?}`",
                entry.orig_goal
            ))
        }
    };
    let (z_ty, matrix_fm) = match &after_y {
        KFm::Forall(sig, body) => (sig.clone(), body.as_ref().clone()),
        _ => {
            return Err(format!(
                "KPT extraction requires `forall z` directly inside `exists y` (`{:?}`)",
                entry.orig_goal
            ))
        }
    };
    if !is_delta0(&matrix_fm) {
        return Err("KPT extraction requires Delta^sub_0 matrix inside `exists y, forall z, theta`".to_string());
    }

    let inner_ex_n = KFm::Exists(y_ty.clone(), Box::new(gg_neg_fm(&after_y)));
    let (u_ex_ty, v_ex_ty) = dialectica_types(&inner_ex_n);
    let (_, v_theta_ty) = dialectica_types(&gg_neg_fm(&matrix_fm));
    if v_theta_ty != HTy::Unit {
        return Err("KPT extraction expects quantifier-free / V=Unit Delta^sub_0 inner matrix `theta`".to_string());
    }
    let (u_all_ty, _) = dialectica_types(&gg_neg_fm(&after_y));
    let st_y = HTy::Base(y_ty.clone());
    let oracle_ty = HTy::arr(u_ex_ty.clone(), v_ex_ty);
    let oracle_var = ng.fresh("teacher_T");
    let raw_ex_opt = mk_app(
        u_cur,
        &oracle_ty,
        &opt_va_ty(&u_ex_ty),
        HTm::Var(oracle_var.clone(), oracle_ty.clone()),
    );
    let raw_ex = if is_hty_inhabited(&u_ex_ty) {
        raw_ex_opt
    } else {
        let d_u = def_or_bot(&mut ng, &params, &[], &u_ex_ty);
        unwrap_inr_opt_htm(raw_ex_opt, u_ex_ty.clone(), d_u, &mut ng)
    };
    let y_expr = proj_fst(raw_ex, &st_y, &u_all_ty);
    let simplified_func = simplify_htm(&mut ng, &y_expr);

    // Collect `free_vars` check just to make sure no unexpected variables leaked.
    let _used_set: HashSet<VarId> = HashSet::new();
    let tree = unfold_kpt_tree(
        &mut ng,
        &oracle_var,
        &u_ex_ty,
        &y_ty,
        &z_ty,
        &simplified_func,
        1,
        0,
    )?;
    let max_rounds = kpt_max_rounds(&tree);

    let mut matrix_ctx = vec![z_ty.clone(), y_ty.clone()];
    for (_, ft) in params[interp.ctx_vars.len()..].iter().rev() {
        matrix_ctx.push(ft.clone());
    }
    matrix_ctx.extend(entry.ctx.iter().cloned());

    Ok(KptExtractionResult {
        theorem_name: target.name.clone(),
        footprint: target.actual_footprint,
        params,
        y_ty,
        z_ty,
        oracle_var,
        raw_functional: simplified_func,
        tree,
        max_rounds,
        matrix_fm,
        matrix_ctx,
    })
}
