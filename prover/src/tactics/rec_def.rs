//! Layer 3: Equation compiler and automated `[muIPV]` proof generator for `rec def` declarations.
//! Supports Remark 4.6 automatic finite-sort (`mu`-free) bounds and `bounded_by` structural
//! recursion over `N1`, `List(Elem)`, `PureTree`, and general `Mu(F)` functors.

use crate::kernel::terms::ktm_subst;
use crate::kernel::{
    check_kaxiom, f_list, f_n1, f_pure_tree, infer_ktype, kfm_guard_eq, kfm_ren, kfm_subst0,
    ktm_cons, ktm_eq_erased, ktm_nil, ktm_ren, ktm_shift, ktm_subst0, ktm_succ, ktm_zero_n1,
    ty_list, ty_n1, ty_pure_tree, unfold_mu, Footprint, KAxiom, KFm, KProof, KThmEntry, KTm, Ty,
};
use crate::tactics::induct::{kproof_ren, prove_list_ind, prove_n1_ind, prove_pure_tree_ind};
use crate::tactics::n1_arith::{
    prove_mu_free_norm_upper_bound_raw, prove_n1_linarith_raw, prove_remark_4_6_iter_unfold_raw,
};
use crate::tactics::simplify::{is_mu_free, prove_cong, reduce_term_eq};
use crate::tactics::sub_refl::prove_sub_refl;

#[derive(Debug, Clone)]
pub enum RecDefKind {
    N1 {
        zero_rhs: KTm,
        k_var: String,
        succ_rhs_in_ctor: KTm,
    },
    List {
        elem_ty: Ty,
        nil_rhs: KTm,
        h_var: String,
        t_var: String,
        cons_rhs_in_ctor: KTm,
    },
    Tree {
        leaf_rhs: KTm,
        l_var: String,
        r_var: String,
        node_rhs_in_ctor: KTm,
    },
    FunctorStep {
        z_var: String,
    },
}

#[derive(Debug, Clone)]
pub struct RecDefSpec {
    pub name: String,
    pub is_root: bool,
    pub module_name: String,
    pub base_lemma_id: usize,
    pub params: Vec<(String, Ty)>,
    pub ctx: Vec<Ty>,
    pub ret_ty: Ty,
    pub u_idx: usize,
    pub f_body: Ty,
    pub step: KTm,
    pub bound: KTm,
    pub remark_4_6_auto: bool,
    pub kind: RecDefKind,
}

#[derive(Debug, Clone)]
pub struct CompiledRecDef {
    pub body: KTm,
    pub generated_thms: Vec<(String, KThmEntry)>,
}

/// Returns `true` iff de Bruijn variable `target` occurs free in `tm`.
pub fn ktm_uses_var(target: usize, tm: &KTm) -> bool {
    match tm {
        KTm::Var(i) => *i == target,
        KTm::Unit => false,
        KTm::Absurd(_, a)
        | KTm::Fst(a)
        | KTm::Snd(a)
        | KTm::Inl(_, _, a)
        | KTm::Inr(_, _, a)
        | KTm::In(_, a)
        | KTm::Out(a)
        | KTm::Norm(a) => ktm_uses_var(target, a),
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            ktm_uses_var(target, a) || ktm_uses_var(target, b)
        }
        KTm::Case(s, l, r) => {
            ktm_uses_var(target, s)
                || ktm_uses_var(target + 1, l)
                || ktm_uses_var(target + 1, r)
        }
        KTm::Map { arg, branches, .. } => {
            ktm_uses_var(target, arg) || branches.iter().any(|b| ktm_uses_var(target + 1, b))
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            ktm_uses_var(target, scrut)
                || ktm_uses_var(target + 1, step)
                || ktm_uses_var(target, bound)
        }
    }
}

/// Remove unused binder at index `drop_idx`, decrementing higher indices by 1.
pub fn ktm_drop_unused_var(drop_idx: usize, tm: &KTm) -> KTm {
    ktm_ren(tm, &|i| if i > drop_idx { i - 1 } else { i })
}

fn drop_param_in_tm(u_idx: usize, repl: &KTm, tm: &KTm) -> KTm {
    ktm_subst(tm, &|i| {
        if i == u_idx {
            repl.clone()
        } else if i > u_idx {
            KTm::Var(i - 1)
        } else {
            KTm::Var(i)
        }
    })
}

fn replace_param_with_two_in_tm(u_idx: usize, repl: &KTm, tm: &KTm) -> KTm {
    ktm_subst(tm, &|i| {
        if i == u_idx {
            repl.clone()
        } else if i > u_idx {
            KTm::Var(i + 1)
        } else {
            KTm::Var(i)
        }
    })
}

fn eq_trans(a: KProof, b: KProof) -> KProof {
    KProof::EqTrans(Box::new(a), Box::new(b))
}

fn s5_trans(x: KTm, y: KTm, z: KTm, p1: KProof, p2: KProof) -> KProof {
    KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::S5Trans(x, y, z))),
        Box::new(KProof::AndI(Box::new(p1), Box::new(p2))),
    )
}

fn prove_n1_le_succ_prf(ctx: &[Ty], k: &KTm) -> Result<KProof, String> {
    let n1 = ty_n1();
    let ax = KProof::Ax(KAxiom::S4(
        f_n1(),
        k.clone(),
        KTm::Inr(Ty::One, n1.clone(), Box::new(k.clone())),
    ));
    let s3r = KProof::Ax(KAxiom::S3R(Ty::One, k.clone(), k.clone()));
    let k_refl = prove_sub_refl(ctx, k)?;
    let le_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(k_refl))),
    );
    Ok(KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(ax))),
        Box::new(KProof::OrI2(
            kfm_guard_eq(&n1, &n1, KFm::Eq(n1.clone(), k.clone(), ktm_succ(k.clone()))),
            Box::new(le_inr),
        )),
    ))
}

fn prove_tail_sub_cons(ctx: &[Ty], elem_ty: &Ty, h: &KTm, t: &KTm) -> Result<KProof, String> {
    let list_ty = ty_list(elem_ty);
    let prod_hl = Ty::prod(elem_ty.clone(), list_ty.clone());
    let f_lst = f_list(elem_ty);
    let s2 = KProof::Ax(KAxiom::S2(t.clone(), h.clone(), t.clone()));
    let t_refl = prove_sub_refl(ctx, t)?;
    let t_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2))),
        Box::new(KProof::OrI2(
            KFm::Or(
                Box::new(kfm_guard_eq(
                    &list_ty,
                    &prod_hl,
                    KFm::Eq(list_ty.clone(), t.clone(), KTm::Pair(Box::new(h.clone()), Box::new(t.clone()))),
                )),
                Box::new(KFm::Sub(list_ty.clone(), elem_ty.clone(), t.clone(), h.clone())),
            ),
            Box::new(t_refl),
        )),
    );
    let pair_ht = KTm::Pair(Box::new(h.clone()), Box::new(t.clone()));
    let s3r = KProof::Ax(KAxiom::S3R(Ty::One, t.clone(), pair_ht.clone()));
    let t_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r))),
        Box::new(KProof::OrI2(
            kfm_guard_eq(
                &list_ty,
                &unfold_mu(&f_lst),
                KFm::Eq(
                    list_ty.clone(),
                    t.clone(),
                    KTm::Inr(Ty::One, prod_hl.clone(), Box::new(pair_ht.clone())),
                ),
            ),
            Box::new(t_sub_pair),
        )),
    );
    let s4 = KProof::Ax(KAxiom::S4(
        f_lst,
        t.clone(),
        KTm::Inr(Ty::One, prod_hl, Box::new(pair_ht)),
    ));
    let cons_ht = ktm_cons(elem_ty, h.clone(), t.clone());
    Ok(KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4))),
        Box::new(KProof::OrI2(
            KFm::Eq(list_ty, t.clone(), cons_ht),
            Box::new(t_sub_inr),
        )),
    ))
}

fn prove_left_sub_node(ctx: &[Ty], l: &KTm, r: &KTm) -> Result<KProof, String> {
    let pt = ty_pure_tree();
    let prod_pt = Ty::prod(pt.clone(), pt.clone());
    let f_pt = f_pure_tree();
    let pair_lr = KTm::Pair(Box::new(l.clone()), Box::new(r.clone()));
    let s2 = KProof::Ax(KAxiom::S2(l.clone(), l.clone(), r.clone()));
    let l_refl = prove_sub_refl(ctx, l)?;
    let l_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2))),
        Box::new(KProof::OrI1(
            Box::new(KProof::OrI2(KFm::Bot, Box::new(l_refl))),
            KFm::Sub(pt.clone(), pt.clone(), l.clone(), r.clone()),
        )),
    );
    let s3r = KProof::Ax(KAxiom::S3R(Ty::One, l.clone(), pair_lr.clone()));
    let l_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(l_sub_pair))),
    );
    let inr_lr = KTm::Inr(Ty::One, prod_pt, Box::new(pair_lr));
    let node_lr = KTm::In(f_pt.clone(), Box::new(inr_lr.clone()));
    let s4 = KProof::Ax(KAxiom::S4(f_pt, l.clone(), inr_lr));
    Ok(KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4))),
        Box::new(KProof::OrI2(KFm::Eq(pt, l.clone(), node_lr), Box::new(l_sub_inr))),
    ))
}

fn prove_right_sub_node(ctx: &[Ty], l: &KTm, r: &KTm) -> Result<KProof, String> {
    let pt = ty_pure_tree();
    let prod_pt = Ty::prod(pt.clone(), pt.clone());
    let f_pt = f_pure_tree();
    let pair_lr = KTm::Pair(Box::new(l.clone()), Box::new(r.clone()));
    let s2 = KProof::Ax(KAxiom::S2(r.clone(), l.clone(), r.clone()));
    let r_refl = prove_sub_refl(ctx, r)?;
    let r_sub_pair = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s2))),
        Box::new(KProof::OrI2(
            KFm::Or(
                Box::new(KFm::Bot),
                Box::new(KFm::Sub(pt.clone(), pt.clone(), r.clone(), l.clone())),
            ),
            Box::new(r_refl),
        )),
    );
    let s3r = KProof::Ax(KAxiom::S3R(Ty::One, r.clone(), pair_lr.clone()));
    let r_sub_inr = KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s3r))),
        Box::new(KProof::OrI2(KFm::Bot, Box::new(r_sub_pair))),
    );
    let inr_lr = KTm::Inr(Ty::One, prod_pt, Box::new(pair_lr));
    let node_lr = KTm::In(f_pt.clone(), Box::new(inr_lr.clone()));
    let s4 = KProof::Ax(KAxiom::S4(f_pt, r.clone(), inr_lr));
    Ok(KProof::ImpE(
        Box::new(KProof::AndE2(Box::new(s4))),
        Box::new(KProof::OrI2(KFm::Eq(pt, r.clone(), node_lr), Box::new(r_sub_inr))),
    ))
}

fn prove_with_facts<F>(facts: &[(KFm, KProof)], caller_hyps: &[KFm], build: F) -> Result<KProof, String>
where
    F: FnOnce(&[KFm]) -> Result<KProof, String>,
{
    let m = facts.len();
    let mut hyps = Vec::with_capacity(m + caller_hyps.len());
    for (fm, _) in facts {
        hyps.push(fm.clone());
    }
    hyps.extend_from_slice(caller_hyps);
    let mut acc = build(&hyps)?;
    for (i, (fm, prf)) in facts.iter().enumerate() {
        let p_shifted = kproof_ren(prf, &|v| v, &|h| h + (m - 1 - i));
        acc = KProof::ImpE(
            Box::new(KProof::ImpI(fm.clone(), Box::new(acc))),
            Box::new(p_shifted),
        );
    }
    Ok(acc)
}

fn entry_name(spec: &RecDefSpec, suffix: &str) -> String {
    let thm_name = format!("{}_{}", spec.name, suffix);
    if spec.is_root {
        thm_name
    } else {
        format!("{}.{}", spec.module_name, thm_name)
    }
}

fn hidden_entry_name(spec: &RecDefSpec, suffix: &str) -> String {
    let thm_name = format!("__{}_{}", spec.name, suffix);
    if spec.is_root {
        thm_name
    } else {
        format!("{}.{}", spec.module_name, thm_name)
    }
}

fn extract_i1_cand(ctx: &[Ty], f_body: &Ty, sig: &Ty, v: &KTm, step: &KTm, b: &KTm) -> Result<KTm, String> {
    let ax = KAxiom::I1(
        f_body.clone(),
        sig.clone(),
        v.clone(),
        step.clone(),
        b.clone(),
    );
    let (ax_fm, _) = check_kaxiom(ctx, &ax).map_err(|e| e.message)?;
    match ax_fm {
        KFm::Imp(_, eq_fm) => match *eq_fm {
            KFm::Eq(_, _, cand) => Ok(cand),
            _ => unreachable!(),
        },
        _ => unreachable!(),
    }
}

fn unfold_with_guard(
    ctx: &[Ty],
    f_body: &Ty,
    sig: &Ty,
    v: &KTm,
    step: &KTm,
    bound: &KTm,
    cand: &KTm,
    cand_nf: &KTm,
    p_cand_eq: KProof,
    p_cand_nf_le_b: KProof,
) -> Result<KProof, String> {
    let n1 = ty_n1();
    let p_norm_cand_le_nf = KProof::EqE(
        KFm::Sub(
            n1.clone(),
            n1,
            KTm::Var(0),
            KTm::Norm(Box::new(ktm_shift(bound))),
        ),
        Box::new(KProof::EqSym(Box::new(prove_cong(
            ctx,
            &KTm::Norm(Box::new(KTm::Var(0))),
            cand,
            cand_nf,
            p_cand_eq.clone(),
        )?))),
        Box::new(p_cand_nf_le_b),
    );
    let p_unf = KProof::ImpE(
        Box::new(KProof::Ax(KAxiom::I1(
            f_body.clone(),
            sig.clone(),
            v.clone(),
            step.clone(),
            bound.clone(),
        ))),
        Box::new(p_norm_cand_le_nf),
    );
    Ok(eq_trans(p_unf, p_cand_eq))
}

fn leaf_ktm() -> KTm {
    let pt = ty_pure_tree();
    KTm::In(
        f_pure_tree(),
        Box::new(KTm::Inl(Ty::One, Ty::prod(pt.clone(), pt), Box::new(KTm::Unit))),
    )
}

fn node_ktm(l: KTm, r: KTm) -> KTm {
    let pt = ty_pure_tree();
    KTm::In(
        f_pure_tree(),
        Box::new(KTm::Inr(
            Ty::One,
            Ty::prod(pt.clone(), pt),
            Box::new(KTm::Pair(Box::new(l), Box::new(r))),
        )),
    )
}

fn match_or_reduce_rhs(
    ctx: &[Ty],
    lhs_nf: &KTm,
    rhs_expected: &KTm,
    prf: KProof,
    err_label: &str,
) -> Result<KProof, String> {
    if ktm_eq_erased(lhs_nf, rhs_expected) {
        return Ok(prf);
    }
    let (rhs_nf, p_rhs_nf) = reduce_term_eq(ctx, rhs_expected, 128)?;
    if ktm_eq_erased(lhs_nf, &rhs_nf) {
        return Ok(eq_trans(prf, KProof::EqSym(Box::new(p_rhs_nf))));
    }
    let names: Vec<String> = (0..ctx.len()).map(|i| format!("x{}", i)).collect();
    Err(format!(
        "{}: `{}` vs `{}`",
        err_label,
        crate::surface::pretty::pretty_ktm(&names, lhs_nf),
        crate::surface::pretty::pretty_ktm(&names, &rhs_nf)
    ))
}

fn compile_remark_4_6(spec: &RecDefSpec, kbody: &KTm) -> Result<CompiledRecDef, String> {
    let n1 = ty_n1();
    let (_, p_norm_le) = prove_mu_free_norm_upper_bound_raw(&spec.ctx, kbody)?;
    let norm_goal = KFm::Sub(
        n1.clone(),
        n1,
        KTm::Norm(Box::new(kbody.clone())),
        KTm::Norm(Box::new(spec.bound.clone())),
    );
    let mut thms = Vec::new();
    thms.push((
        format!("{}_norm_le", spec.name),
        KThmEntry {
            name: entry_name(spec, "norm_le"),
            ctx: spec.ctx.clone(),
            goal: norm_goal,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: p_norm_le,
        },
    ));

    let scr_ty = &spec.ctx[spec.u_idx];
    let step_in_scrut = |ctor_ctx: &[Ty], u_to_ctor: &dyn Fn(usize) -> KTm, v: &KTm, step_here: &KTm, bound_here: &KTm, rhs_expected: &KTm, suffix: &str| -> Result<(String, KThmEntry), String> {
        let _ = u_to_ctor;
        let iter_tm = KTm::Iter {
            f_body: spec.f_body.clone(),
            target_ty: spec.ret_ty.clone(),
            scrut: Box::new(KTm::In(spec.f_body.clone(), Box::new(v.clone()))),
            step: Box::new(step_here.clone()),
            bound: Box::new(bound_here.clone()),
        };
        let (cand, p_unf) = prove_remark_4_6_iter_unfold_raw(
            ctor_ctx,
            &[],
            &spec.f_body,
            &spec.ret_ty,
            v,
            step_here,
            bound_here,
        )?;
        let (cand_nf, p_nf) = reduce_term_eq(ctor_ctx, &cand, 128)?;
        let goal = KFm::Eq(spec.ret_ty.clone(), iter_tm, rhs_expected.clone());
        let prf = match_or_reduce_rhs(
            ctor_ctx,
            &cand_nf,
            rhs_expected,
            eq_trans(p_unf, p_nf),
            &format!("`{}_{}` internal mismatch", spec.name, suffix),
        )?;
        Ok((
            format!("{}_{}", spec.name, suffix),
            KThmEntry {
                name: entry_name(spec, suffix),
                ctx: ctor_ctx.to_vec(),
                goal,
                max_footprint: Some(Footprint::mu_ipv()),
                proof: prf,
            },
        ))
    };

    match &spec.kind {
        RecDefKind::N1 { zero_rhs, succ_rhs_in_ctor, .. } => {
            let mut zero_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    zero_ctx.push(ty.clone());
                }
            }
            let step_z = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&drop_param_in_tm(spec.u_idx, &ktm_zero_n1(), &KTm::Var(i - 1)))
                }
            });
            let bound_z = drop_param_in_tm(spec.u_idx, &ktm_zero_n1(), &spec.bound);
            let zero_rhs_z = drop_param_in_tm(spec.u_idx, &ktm_zero_n1(), zero_rhs);
            let v_zero = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
            thms.push(step_in_scrut(
                &zero_ctx,
                &|_| ktm_zero_n1(),
                &v_zero,
                &step_z,
                &bound_z,
                &zero_rhs_z,
                "zero",
            )?);

            let v_succ = KTm::Inr(Ty::One, ty_n1(), Box::new(KTm::Var(spec.u_idx)));
            thms.push(step_in_scrut(
                &spec.ctx,
                &|_| ktm_succ(KTm::Var(spec.u_idx)),
                &v_succ,
                &spec.step,
                &spec.bound,
                succ_rhs_in_ctor,
                "succ",
            )?);
        }
        RecDefKind::List {
            elem_ty,
            nil_rhs,
            cons_rhs_in_ctor,
            ..
        } => {
            let mut nil_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    nil_ctx.push(ty.clone());
                }
            }
            let nil_tm = ktm_nil(elem_ty);
            let step_n = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&drop_param_in_tm(spec.u_idx, &nil_tm, &KTm::Var(i - 1)))
                }
            });
            let bound_n = drop_param_in_tm(spec.u_idx, &nil_tm, &spec.bound);
            let nil_rhs_n = drop_param_in_tm(spec.u_idx, &nil_tm, nil_rhs);
            let prod_hl = Ty::prod(elem_ty.clone(), ty_list(elem_ty));
            let v_nil = KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Unit));
            thms.push(step_in_scrut(
                &nil_ctx,
                &|_| nil_tm.clone(),
                &v_nil,
                &step_n,
                &bound_n,
                &nil_rhs_n,
                "nil",
            )?);

            let mut cons_ctx = Vec::with_capacity(spec.ctx.len() + 1);
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i == spec.u_idx {
                    cons_ctx.push(elem_ty.clone());
                    cons_ctx.push(ty_list(elem_ty));
                } else {
                    cons_ctx.push(ty.clone());
                }
            }
            let h_v = KTm::Var(spec.u_idx);
            let t_v = KTm::Var(spec.u_idx + 1);
            let cons_tm = ktm_cons(elem_ty, h_v.clone(), t_v.clone());
            let step_c = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&replace_param_with_two_in_tm(spec.u_idx, &cons_tm, &KTm::Var(i - 1)))
                }
            });
            let bound_c = replace_param_with_two_in_tm(spec.u_idx, &cons_tm, &spec.bound);
            let v_cons = KTm::Inr(
                Ty::One,
                prod_hl,
                Box::new(KTm::Pair(Box::new(h_v), Box::new(t_v))),
            );
            thms.push(step_in_scrut(
                &cons_ctx,
                &|_| cons_tm.clone(),
                &v_cons,
                &step_c,
                &bound_c,
                cons_rhs_in_ctor,
                "cons",
            )?);
        }
        RecDefKind::Tree {
            leaf_rhs,
            node_rhs_in_ctor,
            ..
        } => {
            let mut leaf_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    leaf_ctx.push(ty.clone());
                }
            }
            let lf = leaf_ktm();
            let step_lf = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&drop_param_in_tm(spec.u_idx, &lf, &KTm::Var(i - 1)))
                }
            });
            let bound_lf = drop_param_in_tm(spec.u_idx, &lf, &spec.bound);
            let leaf_rhs_lf = drop_param_in_tm(spec.u_idx, &lf, leaf_rhs);
            let pt = ty_pure_tree();
            let prod_pt = Ty::prod(pt.clone(), pt.clone());
            let v_leaf = KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit));
            thms.push(step_in_scrut(
                &leaf_ctx,
                &|_| lf.clone(),
                &v_leaf,
                &step_lf,
                &bound_lf,
                &leaf_rhs_lf,
                "leaf",
            )?);

            let mut node_ctx = Vec::with_capacity(spec.ctx.len() + 1);
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i == spec.u_idx {
                    node_ctx.push(pt.clone());
                    node_ctx.push(pt.clone());
                } else {
                    node_ctx.push(ty.clone());
                }
            }
            let l_v = KTm::Var(spec.u_idx);
            let r_v = KTm::Var(spec.u_idx + 1);
            let nd = node_ktm(l_v.clone(), r_v.clone());
            let step_nd = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&replace_param_with_two_in_tm(spec.u_idx, &nd, &KTm::Var(i - 1)))
                }
            });
            let bound_nd = replace_param_with_two_in_tm(spec.u_idx, &nd, &spec.bound);
            let v_node = KTm::Inr(
                Ty::One,
                prod_pt,
                Box::new(KTm::Pair(Box::new(l_v), Box::new(r_v))),
            );
            thms.push(step_in_scrut(
                &node_ctx,
                &|_| nd.clone(),
                &v_node,
                &step_nd,
                &bound_nd,
                node_rhs_in_ctor,
                "node",
            )?);
        }
        RecDefKind::FunctorStep { .. } => {
            let mut unf_ctx = spec.ctx.clone();
            unf_ctx[spec.u_idx] = unfold_mu(&spec.f_body);
            let v_var = KTm::Var(spec.u_idx);
            let iter_in_v = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(KTm::In(spec.f_body.clone(), Box::new(v_var.clone()))),
                step: Box::new(spec.step.clone()),
                bound: Box::new(spec.bound.clone()),
            };
            let (cand, p_unf) = prove_remark_4_6_iter_unfold_raw(
                &unf_ctx,
                &[],
                &spec.f_body,
                &spec.ret_ty,
                &v_var,
                &spec.step,
                &spec.bound,
            )?;
            let goal = KFm::Eq(spec.ret_ty.clone(), iter_in_v, cand);
            let _ = scr_ty;
            thms.push((
                format!("{}_unfold", spec.name),
                KThmEntry {
                    name: entry_name(spec, "unfold"),
                    ctx: unf_ctx,
                    goal,
                    max_footprint: Some(Footprint::mu_ipv()),
                    proof: p_unf,
                },
            ));
        }
    }

    Ok(CompiledRecDef {
        body: kbody.clone(),
        generated_thms: thms,
    })
}

/// Compile a `rec def` into Layer 1 `KTm::Iter` plus auto-proved `[muIPV]` norm and unfolding theorems.
pub fn compile_rec_def(spec: &RecDefSpec) -> Result<CompiledRecDef, String> {
    let kbody = KTm::Iter {
        f_body: spec.f_body.clone(),
        target_ty: spec.ret_ty.clone(),
        scrut: Box::new(KTm::Var(spec.u_idx)),
        step: Box::new(spec.step.clone()),
        bound: Box::new(spec.bound.clone()),
    };
    if spec.remark_4_6_auto {
        return compile_remark_4_6(spec, &kbody);
    }

    let n1 = ty_n1();
    let scrut_ty = spec.ctx[spec.u_idx].clone();
    let b_ty = infer_ktype(&spec.ctx, &spec.bound)
        .ok_or_else(|| format!("rec def `{}`: ill-typed `bounded_by` expression", spec.name))?;

    // If `FunctorStep` on non-standard Mu with `mu`-free target, discharge Remark 4.6 + n1_linarith.
    if matches!(spec.kind, RecDefKind::FunctorStep { .. }) && is_mu_free(&spec.ret_ty) {
        let (canon_b, p_le_canon) = prove_mu_free_norm_upper_bound_raw(&spec.ctx, &kbody)?;
        let p_canon_le_b = prove_n1_linarith_raw(
            &spec.ctx,
            &[],
            &KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(canon_b.clone())),
                KTm::Norm(Box::new(spec.bound.clone())),
            ),
        )
        .map_err(|e| {
            let names: Vec<String> = (0..spec.ctx.len()).map(|i| format!("x{}", i)).collect();
            format!(
                "rec def `{}` bound check failed (`|{}| <= |...|`): {}",
                spec.name,
                crate::surface::pretty::pretty_ktm(&names, &canon_b),
                e
            )
        })?;
        let p_norm = s5_trans(
            KTm::Norm(Box::new(kbody.clone())),
            KTm::Norm(Box::new(canon_b)),
            KTm::Norm(Box::new(spec.bound.clone())),
            p_le_canon,
            p_canon_le_b,
        );
        let mut thms = vec![(
            format!("{}_norm_le", spec.name),
            KThmEntry {
                name: entry_name(spec, "norm_le"),
                ctx: spec.ctx.clone(),
                goal: KFm::Sub(
                    n1.clone(),
                    n1,
                    KTm::Norm(Box::new(kbody.clone())),
                    KTm::Norm(Box::new(spec.bound.clone())),
                ),
                max_footprint: Some(Footprint::mu_ipv()),
                proof: p_norm,
            },
        )];
        let mut unf_ctx = spec.ctx.clone();
        unf_ctx[spec.u_idx] = unfold_mu(&spec.f_body);
        let v_var = KTm::Var(spec.u_idx);
        let iter_v = KTm::Iter {
            f_body: spec.f_body.clone(),
            target_ty: spec.ret_ty.clone(),
            scrut: Box::new(KTm::In(spec.f_body.clone(), Box::new(v_var.clone()))),
            step: Box::new(spec.step.clone()),
            bound: Box::new(spec.bound.clone()),
        };
        if let Ok((cand, p_unf)) = prove_remark_4_6_iter_unfold_raw(
            &unf_ctx,
            &[],
            &spec.f_body,
            &spec.ret_ty,
            &v_var,
            &spec.step,
            &spec.bound,
        ) {
            thms.push((
                format!("{}_unfold", spec.name),
                KThmEntry {
                    name: entry_name(spec, "unfold"),
                    ctx: unf_ctx,
                    goal: KFm::Eq(spec.ret_ty.clone(), iter_v, cand),
                    max_footprint: Some(Footprint::mu_ipv()),
                    proof: p_unf,
                },
            ));
        }
        return Ok(CompiledRecDef {
            body: kbody,
            generated_thms: thms,
        });
    }

    if matches!(spec.kind, RecDefKind::FunctorStep { .. }) {
        return Err(format!(
            "rec def `{}`: inductive `bounded_by` verification requires `match` over `N1`, `List`, or `PureTree` (or a `mu`-free return sort)",
            spec.name
        ));
    }

    // ---- Step 1: Prove schema_phi1 in `spec.ctx` ----
    // `schema_phi1 : forall (__b : b_ty) (x : scrut_ty), |B(x)| <= |__b| -> |F(x, __b)| <= |B(x)|`
    let b_of = |x_depth: usize, b_depth: usize, var_x: &KTm| -> KTm {
        let _ = b_depth;
        ktm_subst(&spec.bound, &|i| {
            if i == spec.u_idx {
                var_x.clone()
            } else {
                KTm::Var(i + x_depth)
            }
        })
    };
    let step_at_depth = |depth_above_ctx: usize| -> KTm {
        ktm_ren(&spec.step, &|i| if i == 0 { 0 } else { i + depth_above_ctx })
    };
    let f_of = |depth_above_ctx: usize, var_x: KTm, var_b: KTm| -> KTm {
        KTm::Iter {
            f_body: spec.f_body.clone(),
            target_ty: spec.ret_ty.clone(),
            scrut: Box::new(var_x),
            step: Box::new(step_at_depth(depth_above_ctx)),
            bound: Box::new(var_b),
        }
    };

    // Context `ctx_phi = [scrut_ty (Var 0), b_ty (Var 1)] ++ spec.ctx`
    let mut ctx_b = Vec::with_capacity(spec.ctx.len() + 1);
    ctx_b.push(b_ty.clone());
    ctx_b.extend_from_slice(&spec.ctx);

    let mut ctx_phi = Vec::with_capacity(spec.ctx.len() + 2);
    ctx_phi.push(scrut_ty.clone());
    ctx_phi.push(b_ty.clone());
    ctx_phi.extend_from_slice(&spec.ctx);

    let b_x = b_of(2, 1, &KTm::Var(0));
    let f_x_b = f_of(2, KTm::Var(0), KTm::Var(1));
    let phi1 = KFm::Imp(
        Box::new(KFm::Sub(
            n1.clone(),
            n1.clone(),
            KTm::Norm(Box::new(b_x.clone())),
            KTm::Norm(Box::new(KTm::Var(1))),
        )),
        Box::new(KFm::Sub(
            n1.clone(),
            n1.clone(),
            KTm::Norm(Box::new(f_x_b)),
            KTm::Norm(Box::new(b_x)),
        )),
    );

    let prove_ind_phi = |base_ctor_in_ind_ctx: KTm,
                         v_base: KTm,
                         ctx_ind_outer: &[Ty],
                         depth_base: usize|
     -> Result<KProof, String> {
        let b_var = KTm::Var(depth_base - 1); // Wait: caller passes explicit depth/var
        let _ = (base_ctor_in_ind_ctx, v_base, ctx_ind_outer, b_var);
        unreachable!()
    };
    let _ = prove_ind_phi;

    // Context inside `prove_*_ind` target `Var(0)`: `[scrut_ty (Var 0), b_ty (Var 1)] ++ spec.ctx`
    let schema_phi1 = match &spec.kind {
        RecDefKind::N1 { .. } => {
            // Base branch in `ctx_phi = [scrut_ty (Var 0), b_ty (Var 1)] ++ spec.ctx`
            let z0 = ktm_zero_n1();
            let b_z = b_of(2, 1, &z0);
            let f_z_b = f_of(2, z0.clone(), KTm::Var(1));
            let hyp_z = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(b_z.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
            );
            let v_z = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
            let step_2 = step_at_depth(2);
            let cand_z = extract_i1_cand(&ctx_phi, &spec.f_body, &spec.ret_ty, &v_z, &step_2, &KTm::Var(1))?;
            let (cand_z_nf, p_cand_z_eq) = reduce_term_eq(&ctx_phi, &cand_z, 128)?;
            let p_cz_le_bz = prove_n1_linarith_raw(
                &ctx_phi,
                &[hyp_z.clone()],
                &KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(cand_z_nf.clone())),
                    KTm::Norm(Box::new(b_z.clone())),
                ),
            )
            .map_err(|e| {
                format!(
                    "rec def `{}` failed Cobham norm bound on `zero` case: {}",
                    spec.name, e
                )
            })?;
            let p_cz_le_b = s5_trans(
                KTm::Norm(Box::new(cand_z_nf.clone())),
                KTm::Norm(Box::new(b_z.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
                p_cz_le_bz.clone(),
                KProof::Hyp(0),
            );
            let p_fz_eq_cnf = unfold_with_guard(
                &ctx_phi,
                &spec.f_body,
                &spec.ret_ty,
                &v_z,
                &step_2,
                &KTm::Var(1),
                &cand_z,
                &cand_z_nf,
                p_cand_z_eq,
                p_cz_le_b,
            )?;
            let p_fz_le_bz = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&b_z))),
                ),
                Box::new(KProof::EqSym(Box::new(p_fz_eq_cnf))),
                Box::new(p_cz_le_bz),
            );
            let _ = f_z_b;
            let p_zero = KProof::ImpI(hyp_z, Box::new(p_fz_le_bz));

            // Step branch in `ctx_s = [N1 (k=0), scrut_ty (Var 1), b_ty (Var 2)] ++ spec.ctx`:
            let mut ctx_s = Vec::with_capacity(ctx_phi.len() + 1);
            ctx_s.push(ty_n1());
            ctx_s.extend_from_slice(&ctx_phi);
            let k_s = KTm::Var(0);
            let b_s = KTm::Var(2);
            let sk_s = ktm_succ(k_s.clone());
            let bk_s = b_of(3, 2, &k_s);
            let bsk_s = b_of(3, 2, &sk_s);
            let hyp_s = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bsk_s.clone())),
                KTm::Norm(Box::new(b_s.clone())),
            );
            let caller_hyps_s = vec![
                hyp_s.clone(),
                kfm_subst0(&k_s, &kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 1 })),
            ];
            let p_k_le_sk = prove_n1_le_succ_prf(&ctx_s, &k_s)?;
            let f_k_le_sk = KFm::Sub(n1.clone(), n1.clone(), k_s.clone(), sk_s.clone());
            let p_bk_le_bsk = prove_with_facts(
                &[(f_k_le_sk.clone(), p_k_le_sk.clone())],
                &caller_hyps_s,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_s,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(bk_s.clone())),
                            KTm::Norm(Box::new(bsk_s.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                format!(
                    "rec def `{}`: bound is not provably monotone at `succ` (`|B(k)| <= |B(succ(k))|`): {}",
                    spec.name, e
                )
            })?;
            let p_bk_le_b = s5_trans(
                KTm::Norm(Box::new(bk_s.clone())),
                KTm::Norm(Box::new(bsk_s.clone())),
                KTm::Norm(Box::new(b_s.clone())),
                p_bk_le_bsk.clone(),
                KProof::Hyp(0),
            );
            let ih_inst_k = KProof::ImpE(Box::new(KProof::Hyp(1)), Box::new(p_bk_le_b));
            let f_k_b = f_of(3, k_s.clone(), b_s.clone());
            let f_ih_k = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(f_k_b)),
                KTm::Norm(Box::new(bk_s.clone())),
            );
            let f_bk_le_bsk = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bk_s)),
                KTm::Norm(Box::new(bsk_s.clone())),
            );

            let v_s = KTm::Inr(Ty::One, ty_n1(), Box::new(k_s.clone()));
            let step_3 = step_at_depth(3);
            let cand_s = extract_i1_cand(&ctx_s, &spec.f_body, &spec.ret_ty, &v_s, &step_3, &b_s)?;
            let (cand_s_nf, p_cand_s_eq) = reduce_term_eq(&ctx_s, &cand_s, 128)?;
            let p_cs_le_bsk = prove_with_facts(
                &[
                    (f_ih_k, ih_inst_k),
                    (f_bk_le_bsk, p_bk_le_bsk),
                    (f_k_le_sk, p_k_le_sk),
                ],
                &caller_hyps_s,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_s,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(cand_s_nf.clone())),
                            KTm::Norm(Box::new(bsk_s.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                let names: Vec<String> = (0..spec.ctx.len() + 2).map(|i| format!("x{}", i)).collect();
                format!(
                    "rec def `{}` failed Cobham norm bound on `succ` step (`|{}| <= |{}|`): {}",
                    spec.name,
                    crate::surface::pretty::pretty_ktm(&names, &cand_s_nf),
                    crate::surface::pretty::pretty_ktm(&names, &bsk_s),
                    e
                )
            })?;
            let p_cs_le_b = s5_trans(
                KTm::Norm(Box::new(cand_s_nf.clone())),
                KTm::Norm(Box::new(bsk_s.clone())),
                KTm::Norm(Box::new(b_s.clone())),
                p_cs_le_bsk.clone(),
                KProof::Hyp(0),
            );
            let p_fsk_eq = unfold_with_guard(
                &ctx_s,
                &spec.f_body,
                &spec.ret_ty,
                &v_s,
                &step_3,
                &b_s,
                &cand_s,
                &cand_s_nf,
                p_cand_s_eq,
                p_cs_le_b,
            )?;
            let p_fsk_le_bsk = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&bsk_s))),
                ),
                Box::new(KProof::EqSym(Box::new(p_fsk_eq))),
                Box::new(p_cs_le_bsk),
            );
            let p_succ = KProof::ImpI(hyp_s, Box::new(p_fsk_le_bsk));

            let p_ind = prove_n1_ind(
                &ctx_phi,
                &KTm::Var(0),
                &kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 1 }),
                p_zero,
                p_succ,
                Some(Footprint::mu_ipv()),
            )?;
            KProof::ForallI(
                b_ty.clone(),
                Box::new(KProof::ForallI(scrut_ty.clone(), Box::new(p_ind))),
            )
        }
        RecDefKind::List { elem_ty, .. } => {
            let nil_tm = ktm_nil(elem_ty);
            let prod_hl = Ty::prod(elem_ty.clone(), ty_list(elem_ty));
            let b_n = b_of(2, 1, &nil_tm);
            let hyp_n = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(b_n.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
            );
            let v_n = KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Unit));
            let step_2 = step_at_depth(2);
            let cand_n = extract_i1_cand(&ctx_phi, &spec.f_body, &spec.ret_ty, &v_n, &step_2, &KTm::Var(1))?;
            let (cand_n_nf, p_cand_n_eq) = reduce_term_eq(&ctx_phi, &cand_n, 128)?;
            let p_cn_le_bn = prove_n1_linarith_raw(
                &ctx_phi,
                &[hyp_n.clone()],
                &KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(cand_n_nf.clone())),
                    KTm::Norm(Box::new(b_n.clone())),
                ),
            )
            .map_err(|e| {
                format!(
                    "rec def `{}` failed Cobham norm bound on `nil` case: {}",
                    spec.name, e
                )
            })?;
            let p_cn_le_b = s5_trans(
                KTm::Norm(Box::new(cand_n_nf.clone())),
                KTm::Norm(Box::new(b_n.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
                p_cn_le_bn.clone(),
                KProof::Hyp(0),
            );
            let p_fn_eq = unfold_with_guard(
                &ctx_phi,
                &spec.f_body,
                &spec.ret_ty,
                &v_n,
                &step_2,
                &KTm::Var(1),
                &cand_n,
                &cand_n_nf,
                p_cand_n_eq,
                p_cn_le_b,
            )?;
            let p_fn_le_bn = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&b_n))),
                ),
                Box::new(KProof::EqSym(Box::new(p_fn_eq))),
                Box::new(p_cn_le_bn),
            );
            let p_nil = KProof::ImpI(hyp_n, Box::new(p_fn_le_bn));

            // Cons branch in `ctx_c = [List (t=0), Elem (h=1), scrut_ty (Var 2), b_ty (Var 3)] ++ spec.ctx`
            let mut ctx_c = Vec::with_capacity(ctx_phi.len() + 2);
            ctx_c.push(ty_list(elem_ty));
            ctx_c.push(elem_ty.clone());
            ctx_c.extend_from_slice(&ctx_phi);
            let t_c = KTm::Var(0);
            let h_c = KTm::Var(1);
            let b_c = KTm::Var(3);
            let cons_c = ktm_cons(elem_ty, h_c.clone(), t_c.clone());
            let bt_c = b_of(4, 3, &t_c);
            let bcons_c = b_of(4, 3, &cons_c);
            let hyp_c = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bcons_c.clone())),
                KTm::Norm(Box::new(b_c.clone())),
            );
            let caller_hyps_c = vec![
                hyp_c.clone(),
                kfm_subst0(&t_c, &kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 2 })),
            ];
            let p_t_le_cons = prove_tail_sub_cons(&ctx_c, elem_ty, &h_c, &t_c)?;
            let f_t_le_cons = KFm::Sub(
                ty_list(elem_ty),
                ty_list(elem_ty),
                t_c.clone(),
                cons_c.clone(),
            );
            let p_bt_le_bcons = prove_with_facts(
                &[(f_t_le_cons.clone(), p_t_le_cons.clone())],
                &caller_hyps_c,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_c,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(bt_c.clone())),
                            KTm::Norm(Box::new(bcons_c.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                format!(
                    "rec def `{}`: bound is not provably monotone at `cons` (`|B(t)| <= |B(cons(h, t))|`): {}",
                    spec.name, e
                )
            })?;
            let p_bt_le_b = s5_trans(
                KTm::Norm(Box::new(bt_c.clone())),
                KTm::Norm(Box::new(bcons_c.clone())),
                KTm::Norm(Box::new(b_c.clone())),
                p_bt_le_bcons.clone(),
                KProof::Hyp(0),
            );
            let ih_inst_t = KProof::ImpE(Box::new(KProof::Hyp(1)), Box::new(p_bt_le_b));
            let f_t_b = f_of(4, t_c.clone(), b_c.clone());
            let f_ih_t = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(f_t_b)),
                KTm::Norm(Box::new(bt_c.clone())),
            );
            let f_bt_le_bcons = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bt_c)),
                KTm::Norm(Box::new(bcons_c.clone())),
            );
            let v_c = KTm::Inr(
                Ty::One,
                prod_hl,
                Box::new(KTm::Pair(Box::new(h_c.clone()), Box::new(t_c.clone()))),
            );
            let step_4 = step_at_depth(4);
            let cand_c = extract_i1_cand(&ctx_c, &spec.f_body, &spec.ret_ty, &v_c, &step_4, &b_c)?;
            let (cand_c_nf, p_cand_c_eq) = reduce_term_eq(&ctx_c, &cand_c, 128)?;
            let p_cc_le_bcons = prove_with_facts(
                &[
                    (f_ih_t, ih_inst_t),
                    (f_bt_le_bcons, p_bt_le_bcons),
                    (f_t_le_cons, p_t_le_cons),
                ],
                &caller_hyps_c,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_c,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(cand_c_nf.clone())),
                            KTm::Norm(Box::new(bcons_c.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                let names: Vec<String> = (0..spec.ctx.len() + 3).map(|i| format!("x{}", i)).collect();
                format!(
                    "rec def `{}` failed Cobham norm bound on `cons` step (`|{}| <= |{}|`): {}",
                    spec.name,
                    crate::surface::pretty::pretty_ktm(&names, &cand_c_nf),
                    crate::surface::pretty::pretty_ktm(&names, &bcons_c),
                    e
                )
            })?;
            let p_cc_le_b = s5_trans(
                KTm::Norm(Box::new(cand_c_nf.clone())),
                KTm::Norm(Box::new(bcons_c.clone())),
                KTm::Norm(Box::new(b_c.clone())),
                p_cc_le_bcons.clone(),
                KProof::Hyp(0),
            );
            let p_fcons_eq = unfold_with_guard(
                &ctx_c,
                &spec.f_body,
                &spec.ret_ty,
                &v_c,
                &step_4,
                &b_c,
                &cand_c,
                &cand_c_nf,
                p_cand_c_eq,
                p_cc_le_b,
            )?;
            let p_fcons_le_bcons = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&bcons_c))),
                ),
                Box::new(KProof::EqSym(Box::new(p_fcons_eq))),
                Box::new(p_cc_le_bcons),
            );
            let p_cons = KProof::ImpI(hyp_c, Box::new(p_fcons_le_bcons));

            let p_ind = prove_list_ind(
                &ctx_phi,
                elem_ty,
                &KTm::Var(0),
                &kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 1 }),
                p_nil,
                p_cons,
                Some(Footprint::mu_ipv()),
            )?;
            KProof::ForallI(
                b_ty.clone(),
                Box::new(KProof::ForallI(scrut_ty.clone(), Box::new(p_ind))),
            )
        }
        RecDefKind::Tree { .. } => {
            let pt = ty_pure_tree();
            let prod_pt = Ty::prod(pt.clone(), pt.clone());
            let lf = leaf_ktm();
            let b_lf = b_of(2, 1, &lf);
            let hyp_lf = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(b_lf.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
            );
            let v_lf = KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit));
            let step_2 = step_at_depth(2);
            let cand_lf = extract_i1_cand(&ctx_phi, &spec.f_body, &spec.ret_ty, &v_lf, &step_2, &KTm::Var(1))?;
            let (cand_lf_nf, p_cand_lf_eq) = reduce_term_eq(&ctx_phi, &cand_lf, 128)?;
            let p_clf_le_blf = prove_n1_linarith_raw(
                &ctx_phi,
                &[hyp_lf.clone()],
                &KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(cand_lf_nf.clone())),
                    KTm::Norm(Box::new(b_lf.clone())),
                ),
            )
            .map_err(|e| {
                format!(
                    "rec def `{}` failed Cobham norm bound on `leaf` case: {}",
                    spec.name, e
                )
            })?;
            let p_clf_le_b = s5_trans(
                KTm::Norm(Box::new(cand_lf_nf.clone())),
                KTm::Norm(Box::new(b_lf.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
                p_clf_le_blf.clone(),
                KProof::Hyp(0),
            );
            let p_flf_eq = unfold_with_guard(
                &ctx_phi,
                &spec.f_body,
                &spec.ret_ty,
                &v_lf,
                &step_2,
                &KTm::Var(1),
                &cand_lf,
                &cand_lf_nf,
                p_cand_lf_eq,
                p_clf_le_b,
            )?;
            let p_flf_le_blf = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&b_lf))),
                ),
                Box::new(KProof::EqSym(Box::new(p_flf_eq))),
                Box::new(p_clf_le_blf),
            );
            let p_leaf = KProof::ImpI(hyp_lf, Box::new(p_flf_le_blf));

            // Node branch in `ctx_nd = [PT (r=0), PT (l=1), scrut_ty (2), b_ty (3)] ++ spec.ctx`
            let mut ctx_nd = Vec::with_capacity(ctx_phi.len() + 2);
            ctx_nd.push(pt.clone());
            ctx_nd.push(pt.clone());
            ctx_nd.extend_from_slice(&ctx_phi);
            let r_nd = KTm::Var(0);
            let l_nd = KTm::Var(1);
            let b_nd = KTm::Var(3);
            let node_tm = node_ktm(l_nd.clone(), r_nd.clone());
            let bl_nd = b_of(4, 3, &l_nd);
            let br_nd = b_of(4, 3, &r_nd);
            let bnode_nd = b_of(4, 3, &node_tm);
            let hyp_nd = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bnode_nd.clone())),
                KTm::Norm(Box::new(b_nd.clone())),
            );
            let phi_shifted_nd = kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 2 });
            let caller_hyps_nd = vec![
                hyp_nd.clone(),
                kfm_subst0(&r_nd, &phi_shifted_nd), // Hyp(1) = phi[r]
                kfm_subst0(&l_nd, &phi_shifted_nd), // Hyp(2) = phi[l]
            ];
            let p_l_le_nd = prove_left_sub_node(&ctx_nd, &l_nd, &r_nd)?;
            let p_r_le_nd = prove_right_sub_node(&ctx_nd, &l_nd, &r_nd)?;
            let f_l_le_nd = KFm::Sub(pt.clone(), pt.clone(), l_nd.clone(), node_tm.clone());
            let f_r_le_nd = KFm::Sub(pt.clone(), pt, r_nd.clone(), node_tm.clone());
            let p_bl_le_bnd = prove_with_facts(
                &[
                    (f_l_le_nd.clone(), p_l_le_nd.clone()),
                    (f_r_le_nd.clone(), p_r_le_nd.clone()),
                ],
                &caller_hyps_nd,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_nd,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(bl_nd.clone())),
                            KTm::Norm(Box::new(bnode_nd.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                format!(
                    "rec def `{}`: bound is not provably monotone at `node` left branch: {}",
                    spec.name, e
                )
            })?;
            let p_br_le_bnd = prove_with_facts(
                &[
                    (f_l_le_nd.clone(), p_l_le_nd.clone()),
                    (f_r_le_nd.clone(), p_r_le_nd.clone()),
                ],
                &caller_hyps_nd,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_nd,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(br_nd.clone())),
                            KTm::Norm(Box::new(bnode_nd.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                format!(
                    "rec def `{}`: bound is not provably monotone at `node` right branch: {}",
                    spec.name, e
                )
            })?;
            let p_bl_le_b = s5_trans(
                KTm::Norm(Box::new(bl_nd.clone())),
                KTm::Norm(Box::new(bnode_nd.clone())),
                KTm::Norm(Box::new(b_nd.clone())),
                p_bl_le_bnd.clone(),
                KProof::Hyp(0),
            );
            let p_br_le_b = s5_trans(
                KTm::Norm(Box::new(br_nd.clone())),
                KTm::Norm(Box::new(bnode_nd.clone())),
                KTm::Norm(Box::new(b_nd.clone())),
                p_br_le_bnd.clone(),
                KProof::Hyp(0),
            );
            let ih_inst_r = KProof::ImpE(Box::new(KProof::Hyp(1)), Box::new(p_br_le_b));
            let ih_inst_l = KProof::ImpE(Box::new(KProof::Hyp(2)), Box::new(p_bl_le_b));
            let f_ih_l = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(f_of(4, l_nd.clone(), b_nd.clone()))),
                KTm::Norm(Box::new(bl_nd.clone())),
            );
            let f_ih_r = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(f_of(4, r_nd.clone(), b_nd.clone()))),
                KTm::Norm(Box::new(br_nd.clone())),
            );
            let f_bl_le_bnd = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(bl_nd)),
                KTm::Norm(Box::new(bnode_nd.clone())),
            );
            let f_br_le_bnd = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(br_nd)),
                KTm::Norm(Box::new(bnode_nd.clone())),
            );

            let v_nd = KTm::Inr(
                Ty::One,
                prod_pt,
                Box::new(KTm::Pair(Box::new(l_nd.clone()), Box::new(r_nd.clone()))),
            );
            let step_4 = step_at_depth(4);
            let cand_nd = extract_i1_cand(&ctx_nd, &spec.f_body, &spec.ret_ty, &v_nd, &step_4, &b_nd)?;
            let (cand_nd_nf, p_cand_nd_eq) = reduce_term_eq(&ctx_nd, &cand_nd, 128)?;
            let p_cnd_le_bnd = prove_with_facts(
                &[
                    (f_ih_l, ih_inst_l),
                    (f_ih_r, ih_inst_r),
                    (f_bl_le_bnd, p_bl_le_bnd),
                    (f_br_le_bnd, p_br_le_bnd),
                    (f_l_le_nd, p_l_le_nd),
                    (f_r_le_nd, p_r_le_nd),
                ],
                &caller_hyps_nd,
                |h| {
                    prove_n1_linarith_raw(
                        &ctx_nd,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(cand_nd_nf.clone())),
                            KTm::Norm(Box::new(bnode_nd.clone())),
                        ),
                    )
                },
            )
            .map_err(|e| {
                let names: Vec<String> = (0..spec.ctx.len() + 4).map(|i| format!("x{}", i)).collect();
                format!(
                    "rec def `{}` failed Cobham norm bound on `node` step (`|{}| <= |{}|`): {}",
                    spec.name,
                    crate::surface::pretty::pretty_ktm(&names, &cand_nd_nf),
                    crate::surface::pretty::pretty_ktm(&names, &bnode_nd),
                    e
                )
            })?;
            let p_cnd_le_b = s5_trans(
                KTm::Norm(Box::new(cand_nd_nf.clone())),
                KTm::Norm(Box::new(bnode_nd.clone())),
                KTm::Norm(Box::new(b_nd.clone())),
                p_cnd_le_bnd.clone(),
                KProof::Hyp(0),
            );
            let p_fnd_eq = unfold_with_guard(
                &ctx_nd,
                &spec.f_body,
                &spec.ret_ty,
                &v_nd,
                &step_4,
                &b_nd,
                &cand_nd,
                &cand_nd_nf,
                p_cand_nd_eq,
                p_cnd_le_b,
            )?;
            let p_fnd_le_bnd = KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(KTm::Var(0))),
                    KTm::Norm(Box::new(ktm_shift(&bnode_nd))),
                ),
                Box::new(KProof::EqSym(Box::new(p_fnd_eq))),
                Box::new(p_cnd_le_bnd),
            );
            let p_node = KProof::ImpI(hyp_nd, Box::new(p_fnd_le_bnd));

            let p_ind = prove_pure_tree_ind(
                &ctx_phi,
                &KTm::Var(0),
                &kfm_ren(&phi1, &|i| if i == 0 { 0 } else { i + 1 }),
                p_leaf,
                p_node,
                Some(Footprint::mu_ipv()),
            )?;
            KProof::ForallI(
                b_ty.clone(),
                Box::new(KProof::ForallI(scrut_ty.clone(), Box::new(p_ind))),
            )
        }
        RecDefKind::FunctorStep { .. } => unreachable!(),
    };

    let phi1_id = spec.base_lemma_id;
    let phi1_goal = KFm::Forall(
        b_ty.clone(),
        Box::new(KFm::Forall(scrut_ty.clone(), Box::new(phi1.clone()))),
    );
    let mut thms = vec![(
        format!("__{}_bound_inv", spec.name),
        KThmEntry {
            name: hidden_entry_name(spec, "bound_inv"),
            ctx: spec.ctx.clone(),
            goal: phi1_goal,
            max_footprint: Some(Footprint::mu_ipv()),
            proof: schema_phi1,
        },
    )];
    let lemma_phi1 = |shift: &dyn Fn(usize) -> usize| -> KProof {
        KProof::Lemma(
            phi1_id,
            (0..spec.ctx.len()).map(|i| KTm::Var(shift(i))).collect(),
        )
    };

    let bound_uses_scrut = ktm_uses_var(spec.u_idx, &spec.bound);

    // ---- Step 2: Optional `schema_phi2` (bound irrelevance) when `bound` depends on scrutinee ----
    // `schema_phi2 : forall (b2 b1 : b_ty) (x : scrut_ty), |B(x)| <= |b1| -> |B(x)| <= |b2| -> F(x, b1) = F(x, b2)`
    let phi2_id_opt = if bound_uses_scrut {
        // `ctx_phi2 = [scrut_ty (Var 0), b_ty (Var 1 = b1), b_ty (Var 2 = b2)] ++ spec.ctx`
        let mut ctx_phi2 = Vec::with_capacity(spec.ctx.len() + 3);
        ctx_phi2.push(scrut_ty.clone());
        ctx_phi2.push(b_ty.clone());
        ctx_phi2.push(b_ty.clone());
        ctx_phi2.extend_from_slice(&spec.ctx);
        let b2_x = b_of(3, 1, &KTm::Var(0));
        let phi2 = KFm::Imp(
            Box::new(KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(b2_x.clone())),
                KTm::Norm(Box::new(KTm::Var(1))),
            )),
            Box::new(KFm::Imp(
                Box::new(KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(b2_x)),
                    KTm::Norm(Box::new(KTm::Var(2))),
                )),
                Box::new(KFm::Eq(
                    spec.ret_ty.clone(),
                    f_of(3, KTm::Var(0), KTm::Var(1)),
                    f_of(3, KTm::Var(0), KTm::Var(2)),
                )),
            )),
        );
        let phi2_goal = KFm::Forall(
            b_ty.clone(),
            Box::new(KFm::Forall(
                b_ty.clone(),
                Box::new(KFm::Forall(scrut_ty.clone(), Box::new(phi2.clone()))),
            )),
        );

        let unfold_at_phi2 = |ctx_here: &[Ty],
                              depth_here: usize,
                              v_here: &KTm,
                              ctor_here: &KTm,
                              var_b_here: KTm,
                              p_bnd_here: KProof,
                              local_facts: &[(KFm, KProof)],
                              caller_hyps: &[KFm]|
         -> Result<(KTm, KProof), String> {
            let b_ctor = b_of(depth_here, depth_here, ctor_here);
            let step_here = step_at_depth(depth_here);
            let cand = extract_i1_cand(ctx_here, &spec.f_body, &spec.ret_ty, v_here, &step_here, &var_b_here)?;
            let (cand_nf, p_cand_eq) = reduce_term_eq(ctx_here, &cand, 128)?;
            let cand_le_b = KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(cand_nf.clone())),
                KTm::Norm(Box::new(var_b_here.clone())),
            );
            let mut ext_facts = local_facts.to_vec();
            ext_facts.push((
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(b_ctor)),
                    KTm::Norm(Box::new(var_b_here.clone())),
                ),
                p_bnd_here,
            ));
            let p_cnf_le_b = prove_with_facts(&ext_facts, caller_hyps, |h| {
                prove_n1_linarith_raw(ctx_here, h, &cand_le_b)
            })?;
            let p_eq = unfold_with_guard(
                ctx_here,
                &spec.f_body,
                &spec.ret_ty,
                v_here,
                &step_here,
                &var_b_here,
                &cand,
                &cand_nf,
                p_cand_eq,
                p_cnf_le_b,
            )?;
            Ok((cand_nf, p_eq))
        };

        let schema_p2 = match &spec.kind {
            RecDefKind::N1 { .. } => {
                let z0 = ktm_zero_n1();
                let bz = b_of(3, 1, &z0);
                let h1 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bz.clone())), KTm::Norm(Box::new(KTm::Var(1))));
                let h2 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bz)), KTm::Norm(Box::new(KTm::Var(2))));
                let vz = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
                let (nf1, eq1) = unfold_at_phi2(&ctx_phi2, 3, &vz, &z0, KTm::Var(1), KProof::Hyp(1), &[], &[h2.clone(), h1.clone()])?;
                let (nf2, eq2) = unfold_at_phi2(&ctx_phi2, 3, &vz, &z0, KTm::Var(2), KProof::Hyp(0), &[], &[h2.clone(), h1.clone()])?;
                if !ktm_eq_erased(&nf1, &nf2) {
                    return Err("internal phi2 zero normalization mismatch".to_string());
                }
                let p_z = KProof::ImpI(
                    h1,
                    Box::new(KProof::ImpI(
                        h2,
                        Box::new(eq_trans(eq1, KProof::EqSym(Box::new(eq2)))),
                    )),
                );

                // Step in `ctx_s2 = [k=0, scrut=1, b1=2, b2=3] ++ spec.ctx`
                let mut ctx_s2 = Vec::with_capacity(ctx_phi2.len() + 1);
                ctx_s2.push(ty_n1());
                ctx_s2.extend_from_slice(&ctx_phi2);
                let k2 = KTm::Var(0);
                let sk2 = ktm_succ(k2.clone());
                let b1_s2 = KTm::Var(2);
                let b2_s2 = KTm::Var(3);
                let bk2 = b_of(4, 2, &k2);
                let bsk2 = b_of(4, 2, &sk2);
                let h1_s = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bsk2.clone())), KTm::Norm(Box::new(b1_s2.clone())));
                let h2_s = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bsk2.clone())), KTm::Norm(Box::new(b2_s2.clone())));
                let phi2_k = kfm_subst0(&k2, &kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 1 }));
                let caller_hyps_s2 = vec![h2_s.clone(), h1_s.clone(), phi2_k];
                let p_k_le_sk = prove_n1_le_succ_prf(&ctx_s2, &k2)?;
                let f_k_le_sk = KFm::Sub(n1.clone(), n1.clone(), k2.clone(), sk2.clone());
                let p_bk_le_bsk = prove_with_facts(&[(f_k_le_sk.clone(), p_k_le_sk.clone())], &caller_hyps_s2, |h| {
                    prove_n1_linarith_raw(
                        &ctx_s2,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(bk2.clone())),
                            KTm::Norm(Box::new(bsk2.clone())),
                        ),
                    )
                })?;
                let p_bk_le_b1 = s5_trans(
                    KTm::Norm(Box::new(bk2.clone())),
                    KTm::Norm(Box::new(bsk2.clone())),
                    KTm::Norm(Box::new(b1_s2.clone())),
                    p_bk_le_bsk.clone(),
                    KProof::Hyp(1),
                );
                let p_bk_le_b2 = s5_trans(
                    KTm::Norm(Box::new(bk2.clone())),
                    KTm::Norm(Box::new(bsk2.clone())),
                    KTm::Norm(Box::new(b2_s2.clone())),
                    p_bk_le_bsk.clone(),
                    KProof::Hyp(0),
                );
                let p_ih_eq = KProof::ImpE(
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(2)), Box::new(p_bk_le_b1.clone()))),
                    Box::new(p_bk_le_b2.clone()),
                );
                let s1_s2 = lemma_phi1(&|i| i + 4);
                let p_fk1_le_bk = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::ForallE(Box::new(s1_s2.clone()), b1_s2.clone())),
                        k2.clone(),
                    )),
                    Box::new(p_bk_le_b1),
                );
                let p_fk2_le_bk = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::ForallE(Box::new(s1_s2), b2_s2.clone())),
                        k2.clone(),
                    )),
                    Box::new(p_bk_le_b2),
                );
                let fk1 = f_of(4, k2.clone(), b1_s2.clone());
                let fk2 = f_of(4, k2.clone(), b2_s2.clone());
                let f_ih1 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fk1.clone())), KTm::Norm(Box::new(bk2.clone())));
                let f_ih2 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fk2.clone())), KTm::Norm(Box::new(bk2.clone())));
                let f_bk_le_bsk = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bk2)), KTm::Norm(Box::new(bsk2)));
                let vs = KTm::Inr(Ty::One, ty_n1(), Box::new(k2));
                let facts_1 = [(f_ih1, p_fk1_le_bk), (f_bk_le_bsk.clone(), p_bk_le_bsk.clone()), (f_k_le_sk.clone(), p_k_le_sk.clone())];
                let facts_2 = [(f_ih2, p_fk2_le_bk), (f_bk_le_bsk, p_bk_le_bsk), (f_k_le_sk, p_k_le_sk)];
                let (nf1, eq1) = unfold_at_phi2(&ctx_s2, 4, &vs, &sk2, b1_s2, KProof::Hyp(1), &facts_1, &caller_hyps_s2)?;
                let (nf2, eq2) = unfold_at_phi2(&ctx_s2, 4, &vs, &sk2, b2_s2, KProof::Hyp(0), &facts_2, &caller_hyps_s2)?;
                let mut ctx_hole = Vec::with_capacity(ctx_s2.len() + 1);
                ctx_hole.push(spec.ret_ty.clone());
                ctx_hole.extend_from_slice(&ctx_s2);
                let (tmpl, _) = crate::tactics::simplify::abstract_term_in_tm(&nf1, &fk1, 0);
                let p_cong = prove_cong(&ctx_s2, &tmpl, &fk1, &fk2, p_ih_eq)?;
                let exp2 = ktm_subst0(&fk2, &tmpl);
                if !ktm_eq_erased(&exp2, &nf2) {
                    return Err("rec def phi2 cong mismatch on `succ`".to_string());
                }
                let p_step = KProof::ImpI(
                    h1_s,
                    Box::new(KProof::ImpI(
                        h2_s,
                        Box::new(eq_trans(eq1, eq_trans(p_cong, KProof::EqSym(Box::new(eq2))))),
                    )),
                );
                let p_ind = prove_n1_ind(
                    &ctx_phi2,
                    &KTm::Var(0),
                    &kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 1 }),
                    p_z,
                    p_step,
                    Some(Footprint::mu_ipv()),
                )?;
                KProof::ForallI(
                    b_ty.clone(),
                    Box::new(KProof::ForallI(
                        b_ty.clone(),
                        Box::new(KProof::ForallI(scrut_ty.clone(), Box::new(p_ind))),
                    )),
                )
            }
            RecDefKind::List { elem_ty, .. } => {
                let nil_tm = ktm_nil(elem_ty);
                let prod_hl = Ty::prod(elem_ty.clone(), ty_list(elem_ty));
                let bn = b_of(3, 1, &nil_tm);
                let h1 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bn.clone())), KTm::Norm(Box::new(KTm::Var(1))));
                let h2 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bn)), KTm::Norm(Box::new(KTm::Var(2))));
                let vn = KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Unit));
                let (_, eq1) = unfold_at_phi2(&ctx_phi2, 3, &vn, &nil_tm, KTm::Var(1), KProof::Hyp(1), &[], &[h2.clone(), h1.clone()])?;
                let (_, eq2) = unfold_at_phi2(&ctx_phi2, 3, &vn, &nil_tm, KTm::Var(2), KProof::Hyp(0), &[], &[h2.clone(), h1.clone()])?;
                let p_nil = KProof::ImpI(
                    h1,
                    Box::new(KProof::ImpI(
                        h2,
                        Box::new(eq_trans(eq1, KProof::EqSym(Box::new(eq2)))),
                    )),
                );

                // Cons step in `ctx_c2 = [t=0, h=1, scrut=2, b1=3, b2=4] ++ spec.ctx`
                let mut ctx_c2 = Vec::with_capacity(ctx_phi2.len() + 2);
                ctx_c2.push(ty_list(elem_ty));
                ctx_c2.push(elem_ty.clone());
                ctx_c2.extend_from_slice(&ctx_phi2);
                let tc = KTm::Var(0);
                let hc = KTm::Var(1);
                let consc = ktm_cons(elem_ty, hc.clone(), tc.clone());
                let b1_c2 = KTm::Var(3);
                let b2_c2 = KTm::Var(4);
                let bt2 = b_of(5, 3, &tc);
                let bc2 = b_of(5, 3, &consc);
                let h1_c = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bc2.clone())), KTm::Norm(Box::new(b1_c2.clone())));
                let h2_c = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bc2.clone())), KTm::Norm(Box::new(b2_c2.clone())));
                let phi2_t = kfm_subst0(&tc, &kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 2 }));
                let caller_hyps_c2 = vec![h2_c.clone(), h1_c.clone(), phi2_t];
                let p_t_le_cons = prove_tail_sub_cons(&ctx_c2, elem_ty, &hc, &tc)?;
                let f_t_le_cons = KFm::Sub(ty_list(elem_ty), ty_list(elem_ty), tc.clone(), consc.clone());
                let p_bt_le_bc = prove_with_facts(&[(f_t_le_cons.clone(), p_t_le_cons.clone())], &caller_hyps_c2, |h| {
                    prove_n1_linarith_raw(
                        &ctx_c2,
                        h,
                        &KFm::Sub(
                            n1.clone(),
                            n1.clone(),
                            KTm::Norm(Box::new(bt2.clone())),
                            KTm::Norm(Box::new(bc2.clone())),
                        ),
                    )
                })?;
                let p_bt_le_b1 = s5_trans(
                    KTm::Norm(Box::new(bt2.clone())),
                    KTm::Norm(Box::new(bc2.clone())),
                    KTm::Norm(Box::new(b1_c2.clone())),
                    p_bt_le_bc.clone(),
                    KProof::Hyp(1),
                );
                let p_bt_le_b2 = s5_trans(
                    KTm::Norm(Box::new(bt2.clone())),
                    KTm::Norm(Box::new(bc2.clone())),
                    KTm::Norm(Box::new(b2_c2.clone())),
                    p_bt_le_bc.clone(),
                    KProof::Hyp(0),
                );
                let p_ih_eq = KProof::ImpE(
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(2)), Box::new(p_bt_le_b1.clone()))),
                    Box::new(p_bt_le_b2.clone()),
                );
                let s1_c2 = lemma_phi1(&|i| i + 5);
                let p_ft1 = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::ForallE(Box::new(s1_c2.clone()), b1_c2.clone())),
                        tc.clone(),
                    )),
                    Box::new(p_bt_le_b1),
                );
                let p_ft2 = KProof::ImpE(
                    Box::new(KProof::ForallE(
                        Box::new(KProof::ForallE(Box::new(s1_c2), b2_c2.clone())),
                        tc.clone(),
                    )),
                    Box::new(p_bt_le_b2),
                );
                let ft1 = f_of(5, tc.clone(), b1_c2.clone());
                let ft2 = f_of(5, tc.clone(), b2_c2.clone());
                let f_ih1 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(ft1.clone())), KTm::Norm(Box::new(bt2.clone())));
                let f_ih2 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(ft2.clone())), KTm::Norm(Box::new(bt2.clone())));
                let f_bt_le_bc = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bt2)), KTm::Norm(Box::new(bc2)));
                let vc = KTm::Inr(Ty::One, prod_hl, Box::new(KTm::Pair(Box::new(hc), Box::new(tc))));
                let facts_1 = [(f_ih1, p_ft1), (f_bt_le_bc.clone(), p_bt_le_bc.clone()), (f_t_le_cons.clone(), p_t_le_cons.clone())];
                let facts_2 = [(f_ih2, p_ft2), (f_bt_le_bc, p_bt_le_bc), (f_t_le_cons, p_t_le_cons)];
                let (nf1, eq1) = unfold_at_phi2(&ctx_c2, 5, &vc, &consc, b1_c2, KProof::Hyp(1), &facts_1, &caller_hyps_c2)?;
                let (nf2, eq2) = unfold_at_phi2(&ctx_c2, 5, &vc, &consc, b2_c2, KProof::Hyp(0), &facts_2, &caller_hyps_c2)?;
                let (tmpl, _) = crate::tactics::simplify::abstract_term_in_tm(&nf1, &ft1, 0);
                let p_cong = prove_cong(&ctx_c2, &tmpl, &ft1, &ft2, p_ih_eq)?;
                if !ktm_eq_erased(&ktm_subst0(&ft2, &tmpl), &nf2) {
                    return Err("rec def phi2 cong mismatch on `cons`".to_string());
                }
                let p_cons = KProof::ImpI(
                    h1_c,
                    Box::new(KProof::ImpI(
                        h2_c,
                        Box::new(eq_trans(eq1, eq_trans(p_cong, KProof::EqSym(Box::new(eq2))))),
                    )),
                );
                let p_ind = prove_list_ind(
                    &ctx_phi2,
                    elem_ty,
                    &KTm::Var(0),
                    &kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 1 }),
                    p_nil,
                    p_cons,
                    Some(Footprint::mu_ipv()),
                )?;
                KProof::ForallI(
                    b_ty.clone(),
                    Box::new(KProof::ForallI(
                        b_ty.clone(),
                        Box::new(KProof::ForallI(scrut_ty.clone(), Box::new(p_ind))),
                    )),
                )
            }
            RecDefKind::Tree { .. } => {
                let pt = ty_pure_tree();
                let prod_pt = Ty::prod(pt.clone(), pt.clone());
                let lf = leaf_ktm();
                let blf = b_of(3, 1, &lf);
                let h1 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(blf.clone())), KTm::Norm(Box::new(KTm::Var(1))));
                let h2 = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(blf)), KTm::Norm(Box::new(KTm::Var(2))));
                let vlf = KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit));
                let (_, eq1) = unfold_at_phi2(&ctx_phi2, 3, &vlf, &lf, KTm::Var(1), KProof::Hyp(1), &[], &[h2.clone(), h1.clone()])?;
                let (_, eq2) = unfold_at_phi2(&ctx_phi2, 3, &vlf, &lf, KTm::Var(2), KProof::Hyp(0), &[], &[h2.clone(), h1.clone()])?;
                let p_leaf = KProof::ImpI(
                    h1,
                    Box::new(KProof::ImpI(
                        h2,
                        Box::new(eq_trans(eq1, KProof::EqSym(Box::new(eq2)))),
                    )),
                );

                // Node step in `ctx_n2 = [r=0, l=1, scrut=2, b1=3, b2=4] ++ spec.ctx`
                let mut ctx_n2 = Vec::with_capacity(ctx_phi2.len() + 2);
                ctx_n2.push(pt.clone());
                ctx_n2.push(pt.clone());
                ctx_n2.extend_from_slice(&ctx_phi2);
                let rnd = KTm::Var(0);
                let lnd = KTm::Var(1);
                let nd = node_ktm(lnd.clone(), rnd.clone());
                let b1_n2 = KTm::Var(3);
                let b2_n2 = KTm::Var(4);
                let bl2 = b_of(5, 3, &lnd);
                let br2 = b_of(5, 3, &rnd);
                let bnd2 = b_of(5, 3, &nd);
                let h1_n = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b1_n2.clone())));
                let h2_n = KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b2_n2.clone())));
                let phi2_s = kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 2 });
                let caller_hyps_n2 = vec![
                    h2_n.clone(),
                    h1_n.clone(),
                    kfm_subst0(&rnd, &phi2_s), // Hyp(2) = phi2[r]
                    kfm_subst0(&lnd, &phi2_s), // Hyp(3) = phi2[l]
                ];
                let p_l_le = prove_left_sub_node(&ctx_n2, &lnd, &rnd)?;
                let p_r_le = prove_right_sub_node(&ctx_n2, &lnd, &rnd)?;
                let f_l_le = KFm::Sub(pt.clone(), pt.clone(), lnd.clone(), nd.clone());
                let f_r_le = KFm::Sub(pt.clone(), pt, rnd.clone(), nd.clone());
                let p_bl_le = prove_with_facts(&[(f_l_le.clone(), p_l_le.clone()), (f_r_le.clone(), p_r_le.clone())], &caller_hyps_n2, |h| {
                    prove_n1_linarith_raw(
                        &ctx_n2,
                        h,
                        &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bl2.clone())), KTm::Norm(Box::new(bnd2.clone()))),
                    )
                })?;
                let p_br_le = prove_with_facts(&[(f_l_le.clone(), p_l_le.clone()), (f_r_le.clone(), p_r_le.clone())], &caller_hyps_n2, |h| {
                    prove_n1_linarith_raw(
                        &ctx_n2,
                        h,
                        &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(br2.clone())), KTm::Norm(Box::new(bnd2.clone()))),
                    )
                })?;
                let p_bl_b1 = s5_trans(KTm::Norm(Box::new(bl2.clone())), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b1_n2.clone())), p_bl_le.clone(), KProof::Hyp(1));
                let p_bl_b2 = s5_trans(KTm::Norm(Box::new(bl2.clone())), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b2_n2.clone())), p_bl_le.clone(), KProof::Hyp(0));
                let p_br_b1 = s5_trans(KTm::Norm(Box::new(br2.clone())), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b1_n2.clone())), p_br_le.clone(), KProof::Hyp(1));
                let p_br_b2 = s5_trans(KTm::Norm(Box::new(br2.clone())), KTm::Norm(Box::new(bnd2.clone())), KTm::Norm(Box::new(b2_n2.clone())), p_br_le.clone(), KProof::Hyp(0));
                let p_ih_r = KProof::ImpE(
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(2)), Box::new(p_br_b1.clone()))),
                    Box::new(p_br_b2.clone()),
                );
                let p_ih_l = KProof::ImpE(
                    Box::new(KProof::ImpE(Box::new(KProof::Hyp(3)), Box::new(p_bl_b1.clone()))),
                    Box::new(p_bl_b2.clone()),
                );
                let s1_n2 = lemma_phi1(&|i| i + 5);
                let p_fl1 = KProof::ImpE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n2.clone()), b1_n2.clone())), lnd.clone())), Box::new(p_bl_b1));
                let p_fl2 = KProof::ImpE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n2.clone()), b2_n2.clone())), lnd.clone())), Box::new(p_bl_b2));
                let p_fr1 = KProof::ImpE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n2.clone()), b1_n2.clone())), rnd.clone())), Box::new(p_br_b1));
                let p_fr2 = KProof::ImpE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n2), b2_n2.clone())), rnd.clone())), Box::new(p_br_b2));
                let fl1 = f_of(5, lnd.clone(), b1_n2.clone());
                let fl2 = f_of(5, lnd.clone(), b2_n2.clone());
                let fr1 = f_of(5, rnd.clone(), b1_n2.clone());
                let fr2 = f_of(5, rnd.clone(), b2_n2.clone());
                let vnd = KTm::Inr(Ty::One, prod_pt, Box::new(KTm::Pair(Box::new(lnd), Box::new(rnd))));
                let facts_1 = [
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fl1.clone())), KTm::Norm(Box::new(bl2.clone()))), p_fl1),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fr1.clone())), KTm::Norm(Box::new(br2.clone()))), p_fr1),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bl2.clone())), KTm::Norm(Box::new(bnd2.clone()))), p_bl_le.clone()),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(br2.clone())), KTm::Norm(Box::new(bnd2.clone()))), p_br_le.clone()),
                    (f_l_le.clone(), p_l_le.clone()),
                    (f_r_le.clone(), p_r_le.clone()),
                ];
                let facts_2 = [
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fl2.clone())), KTm::Norm(Box::new(bl2.clone()))), p_fl2),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fr2.clone())), KTm::Norm(Box::new(br2.clone()))), p_fr2),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(bl2)), KTm::Norm(Box::new(bnd2.clone()))), p_bl_le),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(br2)), KTm::Norm(Box::new(bnd2))), p_br_le),
                    (f_l_le, p_l_le),
                    (f_r_le, p_r_le),
                ];
                let (nf1, eq1) = unfold_at_phi2(&ctx_n2, 5, &vnd, &nd, b1_n2, KProof::Hyp(1), &facts_1, &caller_hyps_n2)?;
                let (nf2, eq2) = unfold_at_phi2(&ctx_n2, 5, &vnd, &nd, b2_n2, KProof::Hyp(0), &facts_2, &caller_hyps_n2)?;
                let (tmpl_l, _) = crate::tactics::simplify::abstract_term_in_tm(&nf1, &fl1, 0);
                let p_cong1 = prove_cong(&ctx_n2, &tmpl_l, &fl1, &fl2, p_ih_l)?;
                let mid_nf = ktm_subst0(&fl2, &tmpl_l);
                let (tmpl_r, _) = crate::tactics::simplify::abstract_term_in_tm(&mid_nf, &fr1, 0);
                let p_cong2 = prove_cong(&ctx_n2, &tmpl_r, &fr1, &fr2, p_ih_r)?;
                if !ktm_eq_erased(&ktm_subst0(&fr2, &tmpl_r), &nf2) {
                    return Err("rec def phi2 cong mismatch on `node`".to_string());
                }
                let p_node = KProof::ImpI(
                    h1_n,
                    Box::new(KProof::ImpI(
                        h2_n,
                        Box::new(eq_trans(
                            eq1,
                            eq_trans(eq_trans(p_cong1, p_cong2), KProof::EqSym(Box::new(eq2))),
                        )),
                    )),
                );
                let p_ind = prove_pure_tree_ind(
                    &ctx_phi2,
                    &KTm::Var(0),
                    &kfm_ren(&phi2, &|i| if i == 0 { 0 } else { i + 1 }),
                    p_leaf,
                    p_node,
                    Some(Footprint::mu_ipv()),
                )?;
                KProof::ForallI(
                    b_ty.clone(),
                    Box::new(KProof::ForallI(
                        b_ty,
                        Box::new(KProof::ForallI(scrut_ty, Box::new(p_ind))),
                    )),
                )
            }
            RecDefKind::FunctorStep { .. } => unreachable!(),
        };
        let phi2_id = phi1_id + 1;
        thms.push((
            format!("__{}_bound_irrel", spec.name),
            KThmEntry {
                name: hidden_entry_name(spec, "bound_irrel"),
                ctx: spec.ctx.clone(),
                goal: phi2_goal,
                max_footprint: Some(Footprint::mu_ipv()),
                proof: schema_p2,
            },
        ));
        Some(phi2_id)
    } else {
        None
    };

    // Instantiate `schema_phi1` (`phi1_id`) at `(spec.bound, Var(spec.u_idx))` in `spec.ctx` for `<name>_norm_le`:
    let p_norm_le = KProof::ImpE(
        Box::new(KProof::ForallE(
            Box::new(KProof::ForallE(
                Box::new(lemma_phi1(&|i| i)),
                spec.bound.clone(),
            )),
            KTm::Var(spec.u_idx),
        )),
        Box::new(prove_sub_refl(&spec.ctx, &KTm::Norm(Box::new(spec.bound.clone())))?),
    );
    thms.push((
        format!("{}_norm_le", spec.name),
        KThmEntry {
            name: entry_name(spec, "norm_le"),
            ctx: spec.ctx.clone(),
            goal: KFm::Sub(
                n1.clone(),
                n1.clone(),
                KTm::Norm(Box::new(kbody.clone())),
                KTm::Norm(Box::new(spec.bound.clone())),
            ),
            max_footprint: Some(Footprint::mu_ipv()),
            proof: p_norm_le,
        },
    ));
    let lemma_phi2 = |phi2_id: usize, shift: &dyn Fn(usize) -> usize| -> KProof {
        KProof::Lemma(
            phi2_id,
            (0..spec.ctx.len()).map(|i| KTm::Var(shift(i))).collect(),
        )
    };

    // ---- Step 3: Emit unconditional constructor unfolding theorems ----
    let prove_base_unfold = |base_ctx: &[Ty], base_ctor: &KTm, v_base: &KTm, rhs_exp: &KTm, suffix: &str| -> Result<(String, KThmEntry), String> {
        let bound_b = drop_param_in_tm(spec.u_idx, base_ctor, &spec.bound);
        let step_b = ktm_subst(&spec.step, &|i| {
            if i == 0 {
                KTm::Var(0)
            } else {
                ktm_shift(&drop_param_in_tm(spec.u_idx, base_ctor, &KTm::Var(i - 1)))
            }
        });
        let rhs_b = drop_param_in_tm(spec.u_idx, base_ctor, rhs_exp);
        let iter_b = KTm::Iter {
            f_body: spec.f_body.clone(),
            target_ty: spec.ret_ty.clone(),
            scrut: Box::new(KTm::In(spec.f_body.clone(), Box::new(v_base.clone()))),
            step: Box::new(step_b.clone()),
            bound: Box::new(bound_b.clone()),
        };
        let cand = extract_i1_cand(base_ctx, &spec.f_body, &spec.ret_ty, v_base, &step_b, &bound_b)?;
        let (cand_nf, p_cand_eq) = reduce_term_eq(base_ctx, &cand, 128)?;
        let p_cnf_le_b = prove_n1_linarith_raw(
            base_ctx,
            &[],
            &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(cand_nf.clone())), KTm::Norm(Box::new(bound_b.clone()))),
        )?;
        let prf_unf = unfold_with_guard(
            base_ctx,
            &spec.f_body,
            &spec.ret_ty,
            v_base,
            &step_b,
            &bound_b,
            &cand,
            &cand_nf,
            p_cand_eq,
            p_cnf_le_b,
        )?;
        let prf = match_or_reduce_rhs(
            base_ctx,
            &cand_nf,
            &rhs_b,
            prf_unf,
            &format!("rec def `{}_{}` rhs mismatch", spec.name, suffix),
        )?;
        Ok((
            format!("{}_{}", spec.name, suffix),
            KThmEntry {
                name: entry_name(spec, suffix),
                ctx: base_ctx.to_vec(),
                goal: KFm::Eq(spec.ret_ty.clone(), iter_b, rhs_b),
                max_footprint: Some(Footprint::mu_ipv()),
                proof: prf,
            },
        ))
    };

    let lift_le_norm_rhs = |b_sub: &KTm, b_ctor: &KTm, b_ctor_nf: &KTm, p_eq: KProof, p_le: KProof| -> KProof {
        if ktm_eq_erased(b_ctor, b_ctor_nf) {
            p_le
        } else {
            KProof::EqE(
                KFm::Sub(
                    n1.clone(),
                    n1.clone(),
                    KTm::Norm(Box::new(ktm_shift(b_sub))),
                    KTm::Norm(Box::new(KTm::Var(0))),
                ),
                Box::new(p_eq),
                Box::new(p_le),
            )
        }
    };

    match &spec.kind {
        RecDefKind::N1 {
            zero_rhs,
            succ_rhs_in_ctor,
            ..
        } => {
            let mut zero_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    zero_ctx.push(ty.clone());
                }
            }
            let z0 = ktm_zero_n1();
            let vz = KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit));
            thms.push(prove_base_unfold(&zero_ctx, &z0, &vz, zero_rhs, "zero")?);

            // `succ` unfolding theorem in `spec.ctx` (where `Var(u_idx)` represents `k : N1`):
            let k_var = KTm::Var(spec.u_idx);
            let sk = ktm_succ(k_var.clone());
            let b_sk = ktm_subst(&spec.bound, &|i| if i == spec.u_idx { sk.clone() } else { KTm::Var(i) });
            let b_k = spec.bound.clone();
            let step_s = spec.step.clone();
            let iter_sk = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(KTm::In(spec.f_body.clone(), Box::new(KTm::Inr(Ty::One, ty_n1(), Box::new(k_var.clone()))))),
                step: Box::new(step_s.clone()),
                bound: Box::new(b_sk.clone()),
            };
            let v_s = KTm::Inr(Ty::One, ty_n1(), Box::new(k_var.clone()));
            let p_k_le_sk = prove_n1_le_succ_prf(&spec.ctx, &k_var)?;
            let f_k_le_sk = KFm::Sub(n1.clone(), n1.clone(), k_var.clone(), sk.clone());
            let p_bk_le_bsk = prove_with_facts(&[(f_k_le_sk.clone(), p_k_le_sk.clone())], &[], |h| {
                prove_n1_linarith_raw(
                    &spec.ctx,
                    h,
                    &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_k.clone())), KTm::Norm(Box::new(b_sk.clone()))),
                )
            })?;
            let (b_sk_nf, p_bsk_eq) = reduce_term_eq(&spec.ctx, &b_sk, 128)?;
            let p_bk_le_bsk_nf = lift_le_norm_rhs(&b_k, &b_sk, &b_sk_nf, p_bsk_eq, p_bk_le_bsk.clone());
            let p_fk_le_bk = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::ForallE(Box::new(lemma_phi1(&|i| i)), b_sk_nf.clone())),
                    k_var.clone(),
                )),
                Box::new(p_bk_le_bsk_nf.clone()),
            );
            let fk_bsk_nf = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(k_var.clone()),
                step: Box::new(step_s.clone()),
                bound: Box::new(b_sk_nf.clone()),
            };
            let cand_s = extract_i1_cand(&spec.ctx, &spec.f_body, &spec.ret_ty, &v_s, &step_s, &b_sk)?;
            let (cand_s_nf, p_cand_s_eq) = reduce_term_eq(&spec.ctx, &cand_s, 128)?;
            let p_cs_le_bsk = prove_with_facts(
                &[
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fk_bsk_nf.clone())), KTm::Norm(Box::new(b_k.clone()))), p_fk_le_bk),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_k.clone())), KTm::Norm(Box::new(b_sk.clone()))), p_bk_le_bsk.clone()),
                    (f_k_le_sk, p_k_le_sk),
                ],
                &[],
                |h| {
                    prove_n1_linarith_raw(
                        &spec.ctx,
                        h,
                        &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(cand_s_nf.clone())), KTm::Norm(Box::new(b_sk.clone()))),
                    )
                },
            )?;
            let p_unf_sk = unfold_with_guard(
                &spec.ctx,
                &spec.f_body,
                &spec.ret_ty,
                &v_s,
                &step_s,
                &b_sk,
                &cand_s,
                &cand_s_nf,
                p_cand_s_eq,
                p_cs_le_bsk,
            )?;
            let final_prf = if let Some(phi2_id) = phi2_id_opt {
                let p_irrel = KProof::ImpE(
                    Box::new(KProof::ImpE(
                        Box::new(KProof::ForallE(
                            Box::new(KProof::ForallE(
                                Box::new(KProof::ForallE(Box::new(lemma_phi2(phi2_id, &|i| i)), b_k.clone())),
                                b_sk_nf,
                            )),
                            k_var,
                        )),
                        Box::new(p_bk_le_bsk_nf),
                    )),
                    Box::new(prove_sub_refl(&spec.ctx, &KTm::Norm(Box::new(b_k)))?),
                );
                let (tmpl, _) = crate::tactics::simplify::abstract_term_in_tm(&cand_s_nf, &fk_bsk_nf, 0);
                let p_cong = prove_cong(&spec.ctx, &tmpl, &fk_bsk_nf, &kbody, p_irrel)?;
                let lhs_nf = ktm_subst0(&kbody, &tmpl);
                match_or_reduce_rhs(
                    &spec.ctx,
                    &lhs_nf,
                    succ_rhs_in_ctor,
                    eq_trans(p_unf_sk, p_cong),
                    &format!("rec def `{}_succ` rhs mismatch", spec.name),
                )?
            } else {
                match_or_reduce_rhs(
                    &spec.ctx,
                    &cand_s_nf,
                    succ_rhs_in_ctor,
                    p_unf_sk,
                    &format!("rec def `{}_succ` rhs mismatch", spec.name),
                )?
            };
            thms.push((
                format!("{}_succ", spec.name),
                KThmEntry {
                    name: entry_name(spec, "succ"),
                    ctx: spec.ctx.clone(),
                    goal: KFm::Eq(spec.ret_ty.clone(), iter_sk, succ_rhs_in_ctor.clone()),
                    max_footprint: Some(Footprint::mu_ipv()),
                    proof: final_prf,
                },
            ));
        }
        RecDefKind::List {
            elem_ty,
            nil_rhs,
            cons_rhs_in_ctor,
            ..
        } => {
            let mut nil_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    nil_ctx.push(ty.clone());
                }
            }
            let nil_tm = ktm_nil(elem_ty);
            let prod_hl = Ty::prod(elem_ty.clone(), ty_list(elem_ty));
            let v_nil = KTm::Inl(Ty::One, prod_hl.clone(), Box::new(KTm::Unit));
            thms.push(prove_base_unfold(&nil_ctx, &nil_tm, &v_nil, nil_rhs, "nil")?);

            let mut cons_ctx = Vec::with_capacity(spec.ctx.len() + 1);
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i == spec.u_idx {
                    cons_ctx.push(elem_ty.clone());
                    cons_ctx.push(ty_list(elem_ty));
                } else {
                    cons_ctx.push(ty.clone());
                }
            }
            let shift_spec_to_cons = |i: usize| -> usize { if i > spec.u_idx { i + 1 } else if i == spec.u_idx { spec.u_idx + 1 } else { i } };
            let h_c = KTm::Var(spec.u_idx);
            let t_c = KTm::Var(spec.u_idx + 1);
            let cons_tm = ktm_cons(elem_ty, h_c.clone(), t_c.clone());
            let b_cons = replace_param_with_two_in_tm(spec.u_idx, &cons_tm, &spec.bound);
            let b_t = replace_param_with_two_in_tm(spec.u_idx, &t_c, &spec.bound);
            let step_c = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&replace_param_with_two_in_tm(spec.u_idx, &cons_tm, &KTm::Var(i - 1)))
                }
            });
            let iter_cons = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(KTm::In(
                    spec.f_body.clone(),
                    Box::new(KTm::Inr(Ty::One, prod_hl.clone(), Box::new(KTm::Pair(Box::new(h_c.clone()), Box::new(t_c.clone()))))),
                )),
                step: Box::new(step_c.clone()),
                bound: Box::new(b_cons.clone()),
            };
            let v_c = KTm::Inr(Ty::One, prod_hl, Box::new(KTm::Pair(Box::new(h_c.clone()), Box::new(t_c.clone()))));
            let p_t_le_cons = prove_tail_sub_cons(&cons_ctx, elem_ty, &h_c, &t_c)?;
            let f_t_le_cons = KFm::Sub(ty_list(elem_ty), ty_list(elem_ty), t_c.clone(), cons_tm.clone());
            let p_bt_le_bc = prove_with_facts(&[(f_t_le_cons.clone(), p_t_le_cons.clone())], &[], |h| {
                prove_n1_linarith_raw(
                    &cons_ctx,
                    h,
                    &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_t.clone())), KTm::Norm(Box::new(b_cons.clone()))),
                )
            })?;
            let (b_cons_nf, p_bcons_eq) = reduce_term_eq(&cons_ctx, &b_cons, 128)?;
            let p_bt_le_bc_nf = lift_le_norm_rhs(&b_t, &b_cons, &b_cons_nf, p_bcons_eq, p_bt_le_bc.clone());
            let s1_c = lemma_phi1(&shift_spec_to_cons);
            let p_ft_le_bt = KProof::ImpE(
                Box::new(KProof::ForallE(
                    Box::new(KProof::ForallE(Box::new(s1_c), b_cons_nf.clone())),
                    t_c.clone(),
                )),
                Box::new(p_bt_le_bc_nf.clone()),
            );
            let ft_bcons_nf = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(t_c.clone()),
                step: Box::new(step_c.clone()),
                bound: Box::new(b_cons_nf.clone()),
            };
            let cand_c = extract_i1_cand(&cons_ctx, &spec.f_body, &spec.ret_ty, &v_c, &step_c, &b_cons)?;
            let (cand_c_nf, p_cand_c_eq) = reduce_term_eq(&cons_ctx, &cand_c, 128)?;
            let p_cc_le_bc = prove_with_facts(
                &[
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(ft_bcons_nf.clone())), KTm::Norm(Box::new(b_t.clone()))), p_ft_le_bt),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_t.clone())), KTm::Norm(Box::new(b_cons.clone()))), p_bt_le_bc.clone()),
                    (f_t_le_cons, p_t_le_cons),
                ],
                &[],
                |h| {
                    prove_n1_linarith_raw(
                        &cons_ctx,
                        h,
                        &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(cand_c_nf.clone())), KTm::Norm(Box::new(b_cons.clone()))),
                    )
                },
            )?;
            let p_unf_c = unfold_with_guard(
                &cons_ctx,
                &spec.f_body,
                &spec.ret_ty,
                &v_c,
                &step_c,
                &b_cons,
                &cand_c,
                &cand_c_nf,
                p_cand_c_eq,
                p_cc_le_bc,
            )?;
            let ft_bt = replace_param_with_two_in_tm(spec.u_idx, &t_c, &kbody);
            let final_prf = if let Some(phi2_id) = phi2_id_opt {
                let s2_c = lemma_phi2(phi2_id, &shift_spec_to_cons);
                let p_irrel = KProof::ImpE(
                    Box::new(KProof::ImpE(
                        Box::new(KProof::ForallE(
                            Box::new(KProof::ForallE(
                                Box::new(KProof::ForallE(Box::new(s2_c), b_t.clone())),
                                b_cons_nf,
                            )),
                            t_c,
                        )),
                        Box::new(p_bt_le_bc_nf),
                    )),
                    Box::new(prove_sub_refl(&cons_ctx, &KTm::Norm(Box::new(b_t)))?),
                );
                let (tmpl, _) = crate::tactics::simplify::abstract_term_in_tm(&cand_c_nf, &ft_bcons_nf, 0);
                let p_cong = prove_cong(&cons_ctx, &tmpl, &ft_bcons_nf, &ft_bt, p_irrel)?;
                let lhs_nf = ktm_subst0(&ft_bt, &tmpl);
                match_or_reduce_rhs(
                    &cons_ctx,
                    &lhs_nf,
                    cons_rhs_in_ctor,
                    eq_trans(p_unf_c, p_cong),
                    &format!("rec def `{}_cons` rhs mismatch", spec.name),
                )?
            } else {
                match_or_reduce_rhs(
                    &cons_ctx,
                    &cand_c_nf,
                    cons_rhs_in_ctor,
                    p_unf_c,
                    &format!("rec def `{}_cons` rhs mismatch", spec.name),
                )?
            };
            thms.push((
                format!("{}_cons", spec.name),
                KThmEntry {
                    name: entry_name(spec, "cons"),
                    ctx: cons_ctx,
                    goal: KFm::Eq(spec.ret_ty.clone(), iter_cons, cons_rhs_in_ctor.clone()),
                    max_footprint: Some(Footprint::mu_ipv()),
                    proof: final_prf,
                },
            ));
        }
        RecDefKind::Tree {
            leaf_rhs,
            node_rhs_in_ctor,
            ..
        } => {
            let mut leaf_ctx = Vec::with_capacity(spec.ctx.len().saturating_sub(1));
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i != spec.u_idx {
                    leaf_ctx.push(ty.clone());
                }
            }
            let lf = leaf_ktm();
            let pt = ty_pure_tree();
            let prod_pt = Ty::prod(pt.clone(), pt.clone());
            let v_leaf = KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit));
            thms.push(prove_base_unfold(&leaf_ctx, &lf, &v_leaf, leaf_rhs, "leaf")?);

            let mut node_ctx = Vec::with_capacity(spec.ctx.len() + 1);
            for (i, ty) in spec.ctx.iter().enumerate() {
                if i == spec.u_idx {
                    node_ctx.push(pt.clone());
                    node_ctx.push(pt.clone());
                } else {
                    node_ctx.push(ty.clone());
                }
            }
            let shift_spec_to_node = |i: usize| -> usize { if i > spec.u_idx { i + 1 } else if i == spec.u_idx { spec.u_idx + 1 } else { i } };
            let l_n = KTm::Var(spec.u_idx);
            let r_n = KTm::Var(spec.u_idx + 1);
            let nd_tm = node_ktm(l_n.clone(), r_n.clone());
            let b_nd = replace_param_with_two_in_tm(spec.u_idx, &nd_tm, &spec.bound);
            let b_l = replace_param_with_two_in_tm(spec.u_idx, &l_n, &spec.bound);
            let b_r = replace_param_with_two_in_tm(spec.u_idx, &r_n, &spec.bound);
            let step_n = ktm_subst(&spec.step, &|i| {
                if i == 0 {
                    KTm::Var(0)
                } else {
                    ktm_shift(&replace_param_with_two_in_tm(spec.u_idx, &nd_tm, &KTm::Var(i - 1)))
                }
            });
            let iter_nd = KTm::Iter {
                f_body: spec.f_body.clone(),
                target_ty: spec.ret_ty.clone(),
                scrut: Box::new(KTm::In(
                    spec.f_body.clone(),
                    Box::new(KTm::Inr(Ty::One, prod_pt.clone(), Box::new(KTm::Pair(Box::new(l_n.clone()), Box::new(r_n.clone()))))),
                )),
                step: Box::new(step_n.clone()),
                bound: Box::new(b_nd.clone()),
            };
            let v_nd = KTm::Inr(Ty::One, prod_pt, Box::new(KTm::Pair(Box::new(l_n.clone()), Box::new(r_n.clone()))));
            let p_l_le = prove_left_sub_node(&node_ctx, &l_n, &r_n)?;
            let p_r_le = prove_right_sub_node(&node_ctx, &l_n, &r_n)?;
            let f_l_le = KFm::Sub(pt.clone(), pt.clone(), l_n.clone(), nd_tm.clone());
            let f_r_le = KFm::Sub(pt.clone(), pt, r_n.clone(), nd_tm.clone());
            let p_bl_le = prove_with_facts(&[(f_l_le.clone(), p_l_le.clone()), (f_r_le.clone(), p_r_le.clone())], &[], |h| {
                prove_n1_linarith_raw(
                    &node_ctx,
                    h,
                    &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_l.clone())), KTm::Norm(Box::new(b_nd.clone()))),
                )
            })?;
            let p_br_le = prove_with_facts(&[(f_l_le.clone(), p_l_le.clone()), (f_r_le.clone(), p_r_le.clone())], &[], |h| {
                prove_n1_linarith_raw(
                    &node_ctx,
                    h,
                    &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_r.clone())), KTm::Norm(Box::new(b_nd.clone()))),
                )
            })?;
            let (b_nd_nf, p_bnd_eq) = reduce_term_eq(&node_ctx, &b_nd, 128)?;
            let p_bl_le_nf = lift_le_norm_rhs(&b_l, &b_nd, &b_nd_nf, p_bnd_eq.clone(), p_bl_le.clone());
            let p_br_le_nf = lift_le_norm_rhs(&b_r, &b_nd, &b_nd_nf, p_bnd_eq, p_br_le.clone());
            let s1_n = lemma_phi1(&shift_spec_to_node);
            let p_fl = KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n.clone()), b_nd_nf.clone())), l_n.clone())),
                Box::new(p_bl_le_nf.clone()),
            );
            let p_fr = KProof::ImpE(
                Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s1_n), b_nd_nf.clone())), r_n.clone())),
                Box::new(p_br_le_nf.clone()),
            );
            let fl_bnd_nf = KTm::Iter { f_body: spec.f_body.clone(), target_ty: spec.ret_ty.clone(), scrut: Box::new(l_n.clone()), step: Box::new(step_n.clone()), bound: Box::new(b_nd_nf.clone()) };
            let fr_bnd_nf = KTm::Iter { f_body: spec.f_body.clone(), target_ty: spec.ret_ty.clone(), scrut: Box::new(r_n.clone()), step: Box::new(step_n.clone()), bound: Box::new(b_nd_nf.clone()) };
            let cand_nd = extract_i1_cand(&node_ctx, &spec.f_body, &spec.ret_ty, &v_nd, &step_n, &b_nd)?;
            let (cand_nd_nf, p_cand_nd_eq) = reduce_term_eq(&node_ctx, &cand_nd, 128)?;
            let p_cnd_le = prove_with_facts(
                &[
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fl_bnd_nf.clone())), KTm::Norm(Box::new(b_l.clone()))), p_fl),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(fr_bnd_nf.clone())), KTm::Norm(Box::new(b_r.clone()))), p_fr),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_l.clone())), KTm::Norm(Box::new(b_nd.clone()))), p_bl_le.clone()),
                    (KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(b_r.clone())), KTm::Norm(Box::new(b_nd.clone()))), p_br_le.clone()),
                    (f_l_le, p_l_le),
                    (f_r_le, p_r_le),
                ],
                &[],
                |h| {
                    prove_n1_linarith_raw(
                        &node_ctx,
                        h,
                        &KFm::Sub(n1.clone(), n1.clone(), KTm::Norm(Box::new(cand_nd_nf.clone())), KTm::Norm(Box::new(b_nd.clone()))),
                    )
                },
            )?;
            let p_unf_nd = unfold_with_guard(
                &node_ctx,
                &spec.f_body,
                &spec.ret_ty,
                &v_nd,
                &step_n,
                &b_nd,
                &cand_nd,
                &cand_nd_nf,
                p_cand_nd_eq,
                p_cnd_le,
            )?;
            let fl_bl = replace_param_with_two_in_tm(spec.u_idx, &l_n, &kbody);
            let fr_br = replace_param_with_two_in_tm(spec.u_idx, &r_n, &kbody);
            let final_prf = if let Some(phi2_id) = phi2_id_opt {
                let s2_n = lemma_phi2(phi2_id, &shift_spec_to_node);
                let p_irrel_l = KProof::ImpE(
                    Box::new(KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s2_n.clone()), b_l.clone())), b_nd_nf.clone())), l_n)),
                        Box::new(p_bl_le_nf),
                    )),
                    Box::new(prove_sub_refl(&node_ctx, &KTm::Norm(Box::new(b_l)))?),
                );
                let p_irrel_r = KProof::ImpE(
                    Box::new(KProof::ImpE(
                        Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(KProof::ForallE(Box::new(s2_n), b_r.clone())), b_nd_nf)), r_n)),
                        Box::new(p_br_le_nf),
                    )),
                    Box::new(prove_sub_refl(&node_ctx, &KTm::Norm(Box::new(b_r)))?),
                );
                let (tmpl_l, _) = crate::tactics::simplify::abstract_term_in_tm(&cand_nd_nf, &fl_bnd_nf, 0);
                let p_cong1 = prove_cong(&node_ctx, &tmpl_l, &fl_bnd_nf, &fl_bl, p_irrel_l)?;
                let mid_nf = ktm_subst0(&fl_bl, &tmpl_l);
                let (tmpl_r, _) = crate::tactics::simplify::abstract_term_in_tm(&mid_nf, &fr_bnd_nf, 0);
                let p_cong2 = prove_cong(&node_ctx, &tmpl_r, &fr_bnd_nf, &fr_br, p_irrel_r)?;
                let lhs_nf = ktm_subst0(&fr_br, &tmpl_r);
                match_or_reduce_rhs(
                    &node_ctx,
                    &lhs_nf,
                    node_rhs_in_ctor,
                    eq_trans(p_unf_nd, eq_trans(p_cong1, p_cong2)),
                    &format!("rec def `{}_node` rhs mismatch", spec.name),
                )?
            } else {
                match_or_reduce_rhs(
                    &node_ctx,
                    &cand_nd_nf,
                    node_rhs_in_ctor,
                    p_unf_nd,
                    &format!("rec def `{}_node` rhs mismatch", spec.name),
                )?
            };
            thms.push((
                format!("{}_node", spec.name),
                KThmEntry {
                    name: entry_name(spec, "node"),
                    ctx: node_ctx,
                    goal: KFm::Eq(spec.ret_ty.clone(), iter_nd, node_rhs_in_ctor.clone()),
                    max_footprint: Some(Footprint::mu_ipv()),
                    proof: final_prf,
                },
            ));
        }
        RecDefKind::FunctorStep { .. } => unreachable!(),
    }

    Ok(CompiledRecDef {
        body: kbody,
        generated_thms: thms,
    })
}
