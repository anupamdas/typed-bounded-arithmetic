//! Layer 4: Compositional `\neg\neg`-translation, Gödel Dialectica / realizability,
//! KPT student-teacher unfolding, and Rust / Python / OCaml / Lisp / Haskell / IR code generation.

pub mod codegen;
pub mod dialectica;
pub mod hterm;
pub mod neg_trans;

use crate::kernel::footprint::IndTier;
use crate::kernel::formulas::{is_delta0, KFm};
use crate::kernel::proof::CheckedThm;

pub use codegen::{
    emit_haskell, emit_ir, emit_lisp, emit_ocaml, emit_python, emit_rust, emit_target,
    ExtractedArtifact, TargetLang,
};
pub use dialectica::{
    dialectica_types, eval_kpt_tree, extract_kpt_protocol, extract_pi2_witness, kpt_max_rounds,
    KptExtractionResult, KptTree, Pi2ExtractionResult,
};
pub use hterm::{eval_htm, infer_hty, print_htm, simplify_htm, HTm, HTy, HVal, NameGen, VarId};
pub use neg_trans::{
    check_cproof_entry, gg_neg_fm, translate_module_for_extraction, translate_single_thm, CAxiom,
    CProof, CThmEntry,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractionMode {
    Auto,
    Witness,
    Kpt,
}

fn is_kpt_shaped(thm: &CheckedThm) -> bool {
    if thm.actual_footprint.tier != IndTier::Delta0 {
        return false;
    }
    let mut cur = &thm.goal;
    while let KFm::Forall(_, body) = cur {
        cur = body;
    }
    if let KFm::Exists(_, inner) = cur {
        if let KFm::Forall(_, matrix) = inner.as_ref() {
            return is_delta0(matrix);
        }
    }
    false
}

/// Extract a single theorem into `ExtractedArtifact` honoring `mode` and `force_neg_trans`.
pub fn extract_theorem(
    checked: &[CheckedThm],
    idx: usize,
    mode: ExtractionMode,
    force_neg_trans: bool,
) -> Result<ExtractedArtifact, String> {
    match mode {
        ExtractionMode::Witness => Ok(ExtractedArtifact::Witness(extract_pi2_witness(
            checked,
            idx,
            force_neg_trans,
        )?)),
        ExtractionMode::Kpt => Ok(ExtractedArtifact::Kpt(extract_kpt_protocol(checked, idx)?)),
        ExtractionMode::Auto => {
            if is_kpt_shaped(&checked[idx]) {
                Ok(ExtractedArtifact::Kpt(extract_kpt_protocol(checked, idx)?))
            } else {
                Ok(ExtractedArtifact::Witness(extract_pi2_witness(
                    checked,
                    idx,
                    force_neg_trans,
                )?))
            }
        }
    }
}

/// Extract either one named theorem (`theorem_name = Some(...)`) or all extractable theorems in a module.
pub fn extract_module_code(
    mod_name: &str,
    checked: &[CheckedThm],
    theorem_name: Option<&str>,
    mode: ExtractionMode,
    target: TargetLang,
    force_neg_trans: bool,
) -> Result<String, String> {
    extract_program_code(mod_name, checked, 0, theorem_name, mode, target, force_neg_trans)
}

/// Extract either one named theorem or all extractable theorems from `checked[root_start_idx..]`
/// while linking against prerequisite dependencies in `checked[..root_start_idx]`.
pub fn extract_program_code(
    mod_name: &str,
    checked: &[CheckedThm],
    root_start_idx: usize,
    theorem_name: Option<&str>,
    mode: ExtractionMode,
    target: TargetLang,
    force_neg_trans: bool,
) -> Result<String, String> {
    let mut artifacts = Vec::new();
    let mut skipped = Vec::new();
    let root_end = checked.len();
    let root_start = root_start_idx.min(root_end);
    let root_slice = &checked[root_start..];
    if let Some(tname) = theorem_name {
        let idx = if let Some(rel) = root_slice.iter().position(|t| t.name == tname) {
            root_start + rel
        } else if let Some(abs) = checked.iter().position(|t| t.name == tname) {
            abs
        } else {
            let suffix = format!(".{}", tname);
            let matches: Vec<usize> = checked[..root_start]
                .iter()
                .enumerate()
                .filter_map(|(i, t)| if t.name.ends_with(&suffix) { Some(i) } else { None })
                .collect();
            if matches.len() == 1 {
                matches[0]
            } else if matches.len() > 1 {
                return Err(format!(
                    "theorem `{}` is ambiguous across imported modules of `{}`; use qualified `<module>.{}`",
                    tname, mod_name, tname
                ));
            } else {
                return Err(format!(
                    "theorem `{}` not found in module `{}`",
                    tname, mod_name
                ));
            }
        };
        artifacts.push(extract_theorem(checked, idx, mode, force_neg_trans)?);
    } else {
        for (rel, thm) in root_slice.iter().enumerate() {
            let idx = root_start + rel;
            match extract_theorem(checked, idx, mode, force_neg_trans) {
                Ok(art) => artifacts.push(art),
                Err(reason) => {
                    // Only skip purely universal / Pi_1 helper lemmas in whole-module `Auto` mode;
                    // propagate tier/complexity bound errors and any internal errors!
                    if mode == ExtractionMode::Auto
                        && reason.contains("no existential witness to extract")
                    {
                        skipped.push((thm.name.clone(), reason));
                    } else {
                        return Err(format!("extraction failed on `{}`: {}", thm.name, reason));
                    }
                }
            }
        }
        if artifacts.is_empty() {
            return Err(format!(
                "no extractable theorems found in module `{}`",
                mod_name
            ));
        }
    }
    Ok(emit_target(target, mod_name, &artifacts, &skipped))
}
