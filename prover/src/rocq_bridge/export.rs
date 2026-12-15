//! Proof-certificate export and live `coqc` verification bridge (`KernelChecker.v`).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::kernel::footprint::{Footprint, IndTier, Mode};
use crate::kernel::formulas::KFm;
use crate::kernel::proof::{check_module, KAxiom, KProof, KThmEntry, KernelError};
use crate::kernel::terms::KTm;
use crate::kernel::types::Ty;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fmt_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "TyZero".to_string(),
        Ty::One => "TyOne".to_string(),
        Ty::Var(n) => format!("(TyVar {})", n),
        Ty::Sum(a, b) => format!("(TySum {} {})", fmt_ty(a), fmt_ty(b)),
        Ty::Prod(a, b) => format!("(TyProd {} {})", fmt_ty(a), fmt_ty(b)),
        Ty::Mu(body) => format!("(TyMu {})", fmt_ty(body)),
    }
}

fn fmt_list<T>(items: &[T], f: impl Fn(&T) -> String) -> String {
    if items.is_empty() {
        "[]".to_string()
    } else {
        let parts: Vec<String> = items.iter().map(f).collect();
        format!("[{}]", parts.join("; "))
    }
}

fn fmt_ktm(tm: &KTm) -> String {
    match tm {
        KTm::Var(n) => format!("(KTmVar {})", n),
        KTm::Absurd(s, r) => format!("(KTmAbsurd {} {})", fmt_ty(s), fmt_ktm(r)),
        KTm::Unit => "KTmUnit".to_string(),
        KTm::Pair(a, b) => format!("(KTmPair {} {})", fmt_ktm(a), fmt_ktm(b)),
        KTm::Fst(r) => format!("(KTmFst {})", fmt_ktm(r)),
        KTm::Snd(r) => format!("(KTmSnd {})", fmt_ktm(r)),
        KTm::Inl(s, t, r) => format!("(KTmInl {} {} {})", fmt_ty(s), fmt_ty(t), fmt_ktm(r)),
        KTm::Inr(s, t, r) => format!("(KTmInr {} {} {})", fmt_ty(s), fmt_ty(t), fmt_ktm(r)),
        KTm::Case(r, u, v) => format!("(KTmCase {} {} {})", fmt_ktm(r), fmt_ktm(u), fmt_ktm(v)),
        KTm::In(f, r) => format!("(KTmIn {} {})", fmt_ty(f), fmt_ktm(r)),
        KTm::Out(r) => format!("(KTmOut {})", fmt_ktm(r)),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => format!(
            "(KTmMap {} {} {} {})",
            fmt_ty(func_ty),
            fmt_list(alphas, fmt_ty),
            fmt_ktm(arg),
            fmt_list(branches, fmt_ktm)
        ),
        KTm::Norm(r) => format!("(KTmNorm {})", fmt_ktm(r)),
        KTm::Add(a, b) => format!("(KTmAdd {} {})", fmt_ktm(a), fmt_ktm(b)),
        KTm::Mul(a, b) => format!("(KTmMul {} {})", fmt_ktm(a), fmt_ktm(b)),
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => format!(
            "(KTmIter {} {} {} {} {})",
            fmt_ty(f_body),
            fmt_ty(target_ty),
            fmt_ktm(scrut),
            fmt_ktm(step),
            fmt_ktm(bound)
        ),
    }
}

fn fmt_kfm(fm: &KFm) -> String {
    match fm {
        KFm::Bot => "KFmBot".to_string(),
        KFm::Top => "KFmTop".to_string(),
        KFm::Eq(s, a, b) => format!("(KFmEq {} {} {})", fmt_ty(s), fmt_ktm(a), fmt_ktm(b)),
        KFm::Sub(s, t, a, b) => format!(
            "(KFmSub {} {} {} {})",
            fmt_ty(s),
            fmt_ty(t),
            fmt_ktm(a),
            fmt_ktm(b)
        ),
        KFm::And(a, b) => format!("(KFmAnd {} {})", fmt_kfm(a), fmt_kfm(b)),
        KFm::Or(a, b) => format!("(KFmOr {} {})", fmt_kfm(a), fmt_kfm(b)),
        KFm::Imp(a, b) => format!("(KFmImp {} {})", fmt_kfm(a), fmt_kfm(b)),
        KFm::Forall(s, a) => format!("(KFmForall {} {})", fmt_ty(s), fmt_kfm(a)),
        KFm::Exists(s, a) => format!("(KFmExists {} {})", fmt_ty(s), fmt_kfm(a)),
    }
}

fn fmt_mode(mode: Mode) -> &'static str {
    match mode {
        Mode::Intuitionistic => "Intuitionistic",
        Mode::Classical => "Classical",
    }
}

fn fmt_tier(tier: IndTier) -> String {
    match tier {
        IndTier::Delta0 => "Tier_Delta0".to_string(),
        IndTier::Si2(n) => format!("(Tier_Si2 {})", n),
    }
}

fn fmt_footprint(fp: Footprint) -> String {
    format!(
        "{{| kfp_mode := {}; kfp_tier := {} |}}",
        fmt_mode(fp.mode),
        fmt_tier(fp.tier)
    )
}

fn fmt_kaxiom(ax: &KAxiom) -> String {
    match ax {
        KAxiom::D1Zero(r) => format!("(KAx_D1_Zero {})", fmt_ktm(r)),
        KAxiom::D1One(r) => format!("(KAx_D1_One {})", fmt_ktm(r)),
        KAxiom::D2Fst(s, t) => format!("(KAx_D2_Fst {} {})", fmt_ktm(s), fmt_ktm(t)),
        KAxiom::D2Snd(s, t) => format!("(KAx_D2_Snd {} {})", fmt_ktm(s), fmt_ktm(t)),
        KAxiom::D2Eta(z) => format!("(KAx_D2_Eta {})", fmt_ktm(z)),
        KAxiom::D3BetaL(tau, s, u, v) => format!(
            "(KAx_D3_BetaL {} {} {} {})",
            fmt_ty(tau),
            fmt_ktm(s),
            fmt_ktm(u),
            fmt_ktm(v)
        ),
        KAxiom::D3BetaR(sig, t, u, v) => format!(
            "(KAx_D3_BetaR {} {} {} {})",
            fmt_ty(sig),
            fmt_ktm(t),
            fmt_ktm(u),
            fmt_ktm(v)
        ),
        KAxiom::D3Disj(x, y) => format!("(KAx_D3_Disj {} {})", fmt_ktm(x), fmt_ktm(y)),
        KAxiom::D3Exhaust(z) => format!("(KAx_D3_Exhaust {})", fmt_ktm(z)),
        KAxiom::D4Beta(f, v) => format!("(KAx_D4_Beta {} {})", fmt_ty(f), fmt_ktm(v)),
        KAxiom::D4Eta(u) => format!("(KAx_D4_Eta {})", fmt_ktm(u)),
        KAxiom::D5Var(alphas, bs, i, v) => format!(
            "(KAx_D5_Var {} {} {} {})",
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm),
            i,
            fmt_ktm(v)
        ),
        KAxiom::D5One(alphas, bs) => format!(
            "(KAx_D5_One {} {})",
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm)
        ),
        KAxiom::D5Prod(g1, g2, alphas, bs, v1, v2) => format!(
            "(KAx_D5_Prod {} {} {} {} {} {})",
            fmt_ty(g1),
            fmt_ty(g2),
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm),
            fmt_ktm(v1),
            fmt_ktm(v2)
        ),
        KAxiom::D5SumL(g1, g2, alphas, bs, v1) => format!(
            "(KAx_D5_SumL {} {} {} {} {})",
            fmt_ty(g1),
            fmt_ty(g2),
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm),
            fmt_ktm(v1)
        ),
        KAxiom::D5SumR(g1, g2, alphas, bs, v2) => format!(
            "(KAx_D5_SumR {} {} {} {} {})",
            fmt_ty(g1),
            fmt_ty(g2),
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm),
            fmt_ktm(v2)
        ),
        KAxiom::D5Mu(h, alphas, bs, v) => format!(
            "(KAx_D5_Mu {} {} {} {})",
            fmt_ty(h),
            fmt_list(alphas, fmt_ty),
            fmt_list(bs, fmt_ktm),
            fmt_ktm(v)
        ),
        KAxiom::S1(x) => format!("(KAx_S1 {})", fmt_ktm(x)),
        KAxiom::S2(x, y1, y2) => {
            format!("(KAx_S2 {} {} {})", fmt_ktm(x), fmt_ktm(y1), fmt_ktm(y2))
        }
        KAxiom::S3L(tau2, x, y1) => {
            format!("(KAx_S3_L {} {} {})", fmt_ty(tau2), fmt_ktm(x), fmt_ktm(y1))
        }
        KAxiom::S3R(tau1, x, y2) => {
            format!("(KAx_S3_R {} {} {})", fmt_ty(tau1), fmt_ktm(x), fmt_ktm(y2))
        }
        KAxiom::S4(f, x, z) => format!("(KAx_S4 {} {} {})", fmt_ty(f), fmt_ktm(x), fmt_ktm(z)),
        KAxiom::S5Trans(x, y, z) => {
            format!("(KAx_S5_Trans {} {} {})", fmt_ktm(x), fmt_ktm(y), fmt_ktm(z))
        }
        KAxiom::S5NormMono(x, y) => format!("(KAx_S5_NormMono {} {})", fmt_ktm(x), fmt_ktm(y)),
        KAxiom::N1AddZero(n) => format!("(KAx_N1_AddZero {})", fmt_ktm(n)),
        KAxiom::N1AddSucc(m, n) => format!("(KAx_N1_AddSucc {} {})", fmt_ktm(m), fmt_ktm(n)),
        KAxiom::N1MulZero(n) => format!("(KAx_N1_MulZero {})", fmt_ktm(n)),
        KAxiom::N1MulSucc(m, n) => format!("(KAx_N1_MulSucc {} {})", fmt_ktm(m), fmt_ktm(n)),
        KAxiom::N2Unit => "KAx_N2_Unit".to_string(),
        KAxiom::N2Pair(x, y) => format!("(KAx_N2_Pair {} {})", fmt_ktm(x), fmt_ktm(y)),
        KAxiom::N2Inl(s2, x) => format!("(KAx_N2_Inl {} {})", fmt_ty(s2), fmt_ktm(x)),
        KAxiom::N2Inr(s1, x) => format!("(KAx_N2_Inr {} {})", fmt_ty(s1), fmt_ktm(x)),
        KAxiom::N2In(f, z) => format!("(KAx_N2_In {} {})", fmt_ty(f), fmt_ktm(z)),
        KAxiom::I1(f, s, v, t, b) => format!(
            "(KAx_I1 {} {} {} {} {})",
            fmt_ty(f),
            fmt_ty(s),
            fmt_ktm(v),
            fmt_ktm(t),
            fmt_ktm(b)
        ),
        KAxiom::SubInd(m, tau, u, phi) => format!(
            "(KAx_SubInd {} {} {} {})",
            fmt_mode(*m),
            fmt_ty(tau),
            fmt_ktm(u),
            fmt_kfm(phi)
        ),
        KAxiom::Si2Ind(i, tau, u, phi) => format!(
            "(KAx_Si2_Ind {} {} {} {})",
            i,
            fmt_ty(tau),
            fmt_ktm(u),
            fmt_kfm(phi)
        ),
        KAxiom::ISi2Ind(i, tau, u, phi) => format!(
            "(KAx_ISi2_Ind {} {} {} {})",
            i,
            fmt_ty(tau),
            fmt_ktm(u),
            fmt_kfm(phi)
        ),
    }
}

fn fmt_kproof(p: &KProof) -> Result<String, KernelError> {
    Ok(match p {
        KProof::Ax(ax) => format!("(KP_Ax {})", fmt_kaxiom(ax)),
        KProof::Hyp(n) => format!("(KP_Hyp {})", n),
        KProof::Lemma(lid, args) => format!("(KP_Lemma {} {})", lid, fmt_list(args, fmt_ktm)),
        KProof::TopI => "KP_TopI".to_string(),
        KProof::BotE(phi, p0) => format!("(KP_BotE {} {})", fmt_kfm(phi), fmt_kproof(p0)?),
        KProof::AndI(p1, p2) => format!("(KP_AndI {} {})", fmt_kproof(p1)?, fmt_kproof(p2)?),
        KProof::AndE1(p0) => format!("(KP_AndE1 {})", fmt_kproof(p0)?),
        KProof::AndE2(p0) => format!("(KP_AndE2 {})", fmt_kproof(p0)?),
        KProof::OrI1(p0, psi) => format!("(KP_OrI1 {} {})", fmt_kproof(p0)?, fmt_kfm(psi)),
        KProof::OrI2(phi, p0) => format!("(KP_OrI2 {} {})", fmt_kfm(phi), fmt_kproof(p0)?),
        KProof::OrE(por, pl, pr) => format!(
            "(KP_OrE {} {} {})",
            fmt_kproof(por)?,
            fmt_kproof(pl)?,
            fmt_kproof(pr)?
        ),
        KProof::ImpI(phi, p0) => format!("(KP_ImpI {} {})", fmt_kfm(phi), fmt_kproof(p0)?),
        KProof::ImpE(p1, p2) => format!("(KP_ImpE {} {})", fmt_kproof(p1)?, fmt_kproof(p2)?),
        KProof::ForallI(sig, p0) => format!("(KP_ForallI {} {})", fmt_ty(sig), fmt_kproof(p0)?),
        KProof::ForallE(p0, t) => format!("(KP_ForallE {} {})", fmt_kproof(p0)?, fmt_ktm(t)),
        KProof::ExistsI(sig, phi, t, p0) => format!(
            "(KP_ExistsI {} {} {} {})",
            fmt_ty(sig),
            fmt_kfm(phi),
            fmt_ktm(t),
            fmt_kproof(p0)?
        ),
        KProof::ExistsE(psi, pex, pbody) => format!(
            "(KP_ExistsE {} {} {})",
            fmt_kfm(psi),
            fmt_kproof(pex)?,
            fmt_kproof(pbody)?
        ),
        KProof::EqI(t) => format!("(KP_EqI {})", fmt_ktm(t)),
        KProof::EqE(phi, peq, psub) => format!(
            "(KP_EqE {} {} {})",
            fmt_kfm(phi),
            fmt_kproof(peq)?,
            fmt_kproof(psub)?
        ),
        KProof::Lem(phi) => format!("(KP_LEM {})", fmt_kfm(phi)),
        KProof::EqSym(_) | KProof::EqTrans(_, _) | KProof::SumCases { .. } => {
            return Err(KernelError {
                theorem: None,
                message: "internal error: unexpanded macro node in Rocq export".to_string(),
            });
        }
    })
}

fn collect_kproof_lemmas(p: &KProof, out: &mut Vec<usize>) {
    let mut stack = vec![p];
    while let Some(cur) = stack.pop() {
        match cur {
            KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {}
            KProof::Lemma(lid, _) => out.push(*lid),
            KProof::BotE(_, p0)
            | KProof::AndE1(p0)
            | KProof::AndE2(p0)
            | KProof::OrI1(p0, _)
            | KProof::OrI2(_, p0)
            | KProof::ImpI(_, p0)
            | KProof::ForallI(_, p0)
            | KProof::ForallE(p0, _)
            | KProof::ExistsI(_, _, _, p0)
            | KProof::EqSym(p0) => stack.push(p0),
            KProof::AndI(a, b)
            | KProof::ImpE(a, b)
            | KProof::ExistsE(_, a, b)
            | KProof::EqE(_, a, b)
            | KProof::EqTrans(a, b)
            | KProof::SumCases {
                left_branch: a,
                right_branch: b,
                ..
            } => {
                stack.push(a);
                stack.push(b);
            }
            KProof::OrE(a, b, c) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
            }
        }
    }
}

fn remap_kproof_lemmas(p: &KProof, map: &[Option<usize>]) -> Result<KProof, String> {
    Ok(match p {
        KProof::Ax(ax) => KProof::Ax(ax.clone()),
        KProof::Hyp(n) => KProof::Hyp(*n),
        KProof::Lemma(lid, args) => {
            let new_id = map
                .get(*lid)
                .copied()
                .flatten()
                .ok_or_else(|| format!("slice_module_closure: unmapped lemma dependency {}", lid))?;
            KProof::Lemma(new_id, args.clone())
        }
        KProof::TopI => KProof::TopI,
        KProof::BotE(phi, p0) => {
            KProof::BotE(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::AndE1(p0) => KProof::AndE1(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::AndE2(p0) => KProof::AndE2(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::OrI1(p0, psi) => {
            KProof::OrI1(Box::new(remap_kproof_lemmas(p0, map)?), psi.clone())
        }
        KProof::OrI2(phi, p0) => {
            KProof::OrI2(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::OrE(a, b, c) => KProof::OrE(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
            Box::new(remap_kproof_lemmas(c, map)?),
        ),
        KProof::ImpI(phi, p0) => {
            KProof::ImpI(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::ForallI(sig, p0) => {
            KProof::ForallI(sig.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::ForallE(p0, t) => {
            KProof::ForallE(Box::new(remap_kproof_lemmas(p0, map)?), t.clone())
        }
        KProof::ExistsI(sig, phi, t, p0) => KProof::ExistsI(
            sig.clone(),
            phi.clone(),
            t.clone(),
            Box::new(remap_kproof_lemmas(p0, map)?),
        ),
        KProof::ExistsE(psi, pex, pbody) => KProof::ExistsE(
            psi.clone(),
            Box::new(remap_kproof_lemmas(pex, map)?),
            Box::new(remap_kproof_lemmas(pbody, map)?),
        ),
        KProof::EqI(t) => KProof::EqI(t.clone()),
        KProof::EqE(phi, peq, psub) => KProof::EqE(
            phi.clone(),
            Box::new(remap_kproof_lemmas(peq, map)?),
            Box::new(remap_kproof_lemmas(psub, map)?),
        ),
        KProof::Lem(phi) => KProof::Lem(phi.clone()),
        KProof::EqSym(p0) => KProof::EqSym(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(remap_kproof_lemmas(left_branch, map)?),
            right_branch: Box::new(remap_kproof_lemmas(right_branch, map)?),
        },
    })
}

/// Extract the transitive `KProof::Lemma` closure of `target_indices` with strictly ascending remapped lemma indices.
pub fn slice_module_closure(
    entries: &[KThmEntry],
    target_indices: &[usize],
) -> Result<Vec<KThmEntry>, String> {
    for &idx in target_indices {
        if idx >= entries.len() {
            return Err(format!(
                "slice_module_closure: target index {} out of bounds (len={})",
                idx,
                entries.len()
            ));
        }
    }
    let mut keep = vec![false; entries.len()];
    let mut stack = target_indices.to_vec();
    while let Some(idx) = stack.pop() {
        if keep[idx] {
            continue;
        }
        keep[idx] = true;
        let mut deps = Vec::new();
        collect_kproof_lemmas(&entries[idx].proof, &mut deps);
        for dep in deps {
            if dep >= idx {
                return Err(format!(
                    "slice_module_closure: theorem `{}` at index {} references non-preceding lemma {}",
                    entries[idx].name, idx, dep
                ));
            }
            if !keep[dep] {
                stack.push(dep);
            }
        }
    }

    run_with_large_stack("polly-slice-remap", || {
        let mut map = vec![None; entries.len()];
        let mut out = Vec::new();
        for old_idx in 0..entries.len() {
            if !keep[old_idx] {
                continue;
            }
            let new_idx = out.len();
            map[old_idx] = Some(new_idx);
            let mut entry = entries[old_idx].clone();
            entry.proof = remap_kproof_lemmas(&entry.proof, &map)?;
            out.push(entry);
        }
        Ok(out)
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn run_with_large_stack<T: Send>(name: &str, f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .name(name.to_string())
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, f)
            .expect("failed to spawn large-stack helper thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

#[cfg(target_arch = "wasm32")]
fn run_with_large_stack<T>(_name: &str, f: impl FnOnce() -> T) -> T {
    f()
}

/// Slice a module to the transitive dependency closure of `target_names`.
pub fn slice_module_by_names(
    entries: &[KThmEntry],
    root_start_idx: usize,
    target_names: &[String],
) -> Result<Vec<KThmEntry>, String> {
    if target_names.is_empty() {
        return Err("slice_module_by_names: at least one target theorem name is required".to_string());
    }
    let root_start = root_start_idx.min(entries.len());
    let root_slice = &entries[root_start..];
    let mut idxs = Vec::with_capacity(target_names.len());
    for tname in target_names {
        let idx = if let Some(rel) = root_slice.iter().position(|t| t.name == *tname) {
            root_start + rel
        } else if let Some(abs) = entries.iter().position(|t| t.name == *tname) {
            abs
        } else {
            let suffix = format!(".{}", tname);
            let matches: Vec<usize> = entries[..root_start]
                .iter()
                .enumerate()
                .filter_map(|(i, t)| if t.name.ends_with(&suffix) { Some(i) } else { None })
                .collect();
            if matches.len() == 1 {
                matches[0]
            } else if matches.len() > 1 {
                return Err(format!(
                    "theorem `{}` is ambiguous across imported modules; use qualified `<module>.{}`",
                    tname, tname
                ));
            } else {
                return Err(format!("theorem `{}` not found in module", tname));
            }
        };
        idxs.push(idx);
    }
    slice_module_closure(entries, &idxs)
}

fn sanitize_comment(s: &str) -> String {
    s.replace("(*", "( *").replace("*)", "* )")
}

/// Check `entries`, expand all macros cleanly, and emit a self-contained Rocq verification file.
pub fn export_module_to_rocq(
    module_name: &str,
    entries: &[KThmEntry],
) -> Result<String, KernelError> {
    let checked = run_with_large_stack("polly-export-check", || check_module(entries))?;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "(* Auto-generated certificate from polly-prover for module `{}` *)",
        sanitize_comment(module_name)
    );
    let _ = writeln!(out, "From Coq Require Import List.");
    let _ = writeln!(out, "Import ListNotations.");
    let _ = writeln!(
        out,
        "From MuPV Require Import Types Terms Semantics Formulas ProofSystems KernelChecker."
    );
    let _ = writeln!(out);

    for (idx, (entry, chk)) in entries.iter().zip(checked.iter()).enumerate() {
        let budget_str = match entry.max_footprint {
            Some(b) => format!("Some {}", fmt_footprint(b)),
            None => format!("Some {}", fmt_footprint(chk.exported_footprint)),
        };
        let prf_str = fmt_kproof(&chk.expanded_proof)?;
        let _ = writeln!(
            out,
            "(* thm[{}]: {} (actual={}, exported={}) *)",
            idx,
            sanitize_comment(&entry.name),
            crate::surface::pretty::pretty_footprint(chk.actual_footprint),
            crate::surface::pretty::pretty_footprint(chk.exported_footprint)
        );
        let _ = writeln!(
            out,
            "Local Definition exported_thm_{} : kthm_entry :=",
            idx
        );
        let _ = writeln!(
            out,
            "  {{| kthm_ctx := {}; kthm_goal := {}; kthm_budget := {}; kthm_proof := {} |}}.",
            fmt_list(&entry.ctx, fmt_ty),
            fmt_kfm(&entry.goal),
            budget_str,
            prf_str
        );
        let _ = writeln!(out);
    }

    if checked.is_empty() {
        let _ = writeln!(out, "Definition exported_module : list kthm_entry := [].");
    } else {
        let _ = writeln!(out, "Definition exported_module : list kthm_entry := [");
        for idx in 0..checked.len() {
            let sep = if idx + 1 < checked.len() { ";" } else { "" };
            let _ = writeln!(out, "  exported_thm_{}{}", idx, sep);
        }
        let _ = writeln!(out, "].");
    }
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Theorem exported_module_verified : module_valid exported_module."
    );
    let _ = writeln!(out, "Proof.");
    let _ = writeln!(out, "  apply check_module_sound.");
    let _ = writeln!(out, "  vm_compute.");
    let _ = writeln!(out, "  reflexivity.");
    let _ = writeln!(out, "Qed.");
    let _ = writeln!(out);
    let _ = writeln!(out, "Print Assumptions exported_module_verified.");
    Ok(out)
}

/// Resolve `rocq/theories` relative to current directory or `CARGO_MANIFEST_DIR`.
pub fn default_rocq_theories_dir() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let from_manifest = manifest_dir
        .parent()
        .map(|p| p.join("rocq").join("theories"));
    if let Some(p) = from_manifest {
        if p.is_dir() {
            return p;
        }
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let candidate1 = cwd.join("rocq").join("theories");
    if candidate1.is_dir() {
        return candidate1;
    }
    let candidate2 = cwd.join("..").join("rocq").join("theories");
    if candidate2.is_dir() {
        return candidate2;
    }
    candidate1
}

struct TempCoqGuard {
    dir: PathBuf,
    stem: String,
}

impl Drop for TempCoqGuard {
    fn drop(&mut self) {
        let exts = ["v", "vo", "vok", "vos", "glob"];
        for ext in exts {
            let p = self.dir.join(format!("{}.{}", self.stem, ext));
            let _ = fs::remove_file(p);
        }
        let aux = self.dir.join(format!(".{}.aux", self.stem));
        let _ = fs::remove_file(aux);
    }
}

/// Run `coqc -Q <rocq_theories_dir> MuPV` on `rocq_src` using `std::env::temp_dir()`.
///
/// Asserts exit status 0 and `"Closed under the global context"` in output,
/// and cleans up all temporary files unconditionally.
pub fn verify_with_coqc(rocq_src: &str, rocq_theories_dir: &Path) -> Result<String, String> {
    if !rocq_theories_dir.is_dir() {
        return Err(format!(
            "Rocq theories directory not found: {}",
            rocq_theories_dir.display()
        ));
    }
    let temp_dir = std::env::temp_dir();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let stem = format!("polly_cert_{}_{}", std::process::id(), seq);
    let v_path = temp_dir.join(format!("{}.v", stem));

    let _guard = TempCoqGuard {
        dir: temp_dir,
        stem,
    };

    fs::write(&v_path, rocq_src)
        .map_err(|e| format!("failed to write temporary .v certificate: {}", e))?;

    let output = Command::new("coqc")
        .arg("-Q")
        .arg(rocq_theories_dir)
        .arg("MuPV")
        .arg(&v_path)
        .output()
        .map_err(|e| format!("failed to execute coqc: {}", e))?;

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();

    if !output.status.success() {
        return Err(format!(
            "coqc exited with status {}:\nstdout:\n{}\nstderr:\n{}",
            output.status, stdout, stderr
        ));
    }
    if !stdout.contains("Closed under the global context") {
        return Err(format!(
            "coqc succeeded but theorem is not axiom-free:\nstdout:\n{}\nstderr:\n{}",
            stdout, stderr
        ));
    }
    Ok(stdout)
}
