//! Bidirectional type/term/formula/tactic elaborator from `.polly` AST down to
//! verified Layer 1 `KThmEntry` certificates (`prover::kernel::check_module`).

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::kernel::formulas::kfm_inst_args;
use crate::kernel::terms::list_ktm_subst as kernel_list_ktm_subst;
use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kaxiom, check_kfm, check_module, def_ktm, emp_ktm, f_list, f_n1, f_pure_tree,
    ind_hyp_ante, infer_ktype, is_closed, is_delta0, kfm_bexists_prec, kfm_bexists_strict_sub,
    kfm_bexists_sub, kfm_bforall_prec, kfm_bforall_strict_sub, kfm_bforall_sub, kfm_eq_erased,
    kfm_iff, kfm_not, kfm_prec, kfm_ren, kfm_shift, kfm_strict_sub, kfm_subst, kfm_subst0, ktm_cons,
    ktm_eq_erased, ktm_ff, ktm_nat, ktm_nil, ktm_ren, ktm_shift, ktm_subst, ktm_subst0, ktm_succ,
    ktm_tt, ty_inst, ty_list, ty_n1, ty_pure_tree, ty_rose, ty_subst0, ty_two, ty_w2, unfold_mu,
    wf_ty, CheckedThm, Ctx, Footprint, IndTier, KAxiom, KFm, KProof, KThmEntry, KTm, Mode, Ty,
};
use crate::semantics::{cost_poly, format_mpoly_named, size_poly};
use crate::surface::ast::*;
use crate::surface::lexer::{Span, SurfaceError};
use crate::surface::parser::{parse_surface_module, parse_surface_term};
use crate::surface::pretty::{
    is_trivial_abbrev_body, ktm_node_count, pretty_footprint, pretty_kfm_with_abbrevs,
    pretty_ktm_with_abbrevs, pretty_ty, PrettyAbbrev,
};
use crate::tactics::induct::{kproof_ren, select_constructive_ind_axiom};
use crate::tactics::n1_arith::{
    finalize_bootstrap_module, is_bootstrap_sentinel, prove_n1_linarith_raw, prove_n1_ring_raw,
    prove_remark_4_6_i1_guard_raw,
};
use crate::tactics::sub_auto::{prove_contradiction_raw, prove_sub_auto_raw};
use crate::tactics::{
    abstract_term_in_fm, build_rw_step, compile_rec_def, is_mu_free, ktm_drop_unused_var,
    ktm_uses_var, mu_free_bound_term, prove_cases_list, prove_cases_mu, prove_cases_n1,
    prove_cases_prod, prove_cases_pure_tree, prove_cases_sum, prove_cases_two, prove_cong,
    prove_delta0_lem, prove_ground_decide, prove_list_ind, prove_n1_ind, prove_pure_tree_ind,
    prove_sub_ind, prove_sub_refl, reduce_term_eq_d1, select_general_ind_axiom_with_spec,
    RecDefKind, RecDefSpec,
};

#[derive(Debug, Clone)]
pub struct GoalHole {
    pub module_name: String,
    pub span: Span,
    pub label: Option<String>,
    pub theorem_name: String,
    pub budget: Option<Footprint>,
    pub budget_theory: Option<STheoryBudget>,
    pub used_footprint: Footprint,
    pub used_theory: STheoryBudget,
    pub context: Vec<(String, Ty)>,
    pub hypotheses: Vec<(String, KFm)>,
    pub goal: KFm,
    pub formatted: String,
}

#[derive(Debug, Clone)]
pub struct TacticStateSnapshot {
    pub theorem_name: String,
    pub span: Span,
    pub tactic_head: String,
    pub budget_theory: Option<STheoryBudget>,
    pub used_theory: STheoryBudget,
    pub context: Vec<(String, Ty)>,
    pub hypotheses: Vec<(String, KFm)>,
    pub goal: KFm,
    pub goal_pretty: String,
    pub formatted: String,
}

#[derive(Debug, Clone)]
pub struct HoleScaffold {
    pub label: String,
    pub snippet: String,
}

#[derive(Debug, Clone)]
pub struct ImportedDefInfo {
    pub name: String,
    pub params: Vec<Ty>,
    pub ret_ty: Ty,
    pub size_poly: String,
    pub cost_poly: String,
    pub synthesized_theorems: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ImportedThmInfo {
    pub name: String,
    pub ctx: Vec<Ty>,
    pub goal_pretty: String,
    pub exported_theory: STheoryBudget,
}

/// Generate goal-directed tactic skeleton suggestions for an open `?hole`.
pub fn suggest_hole_scaffolds(hole: &GoalHole) -> Vec<HoleScaffold> {
    let mut out = Vec::new();
    match &hole.goal {
        KFm::And(_, _) => out.push(HoleScaffold {
            label: "Split conjunction".to_string(),
            snippet: "split { ?left } { ?right }".to_string(),
        }),
        KFm::Or(_, _) => {
            out.push(HoleScaffold {
                label: "Prove left".to_string(),
                snippet: "left; ?left".to_string(),
            });
            out.push(HoleScaffold {
                label: "Prove right".to_string(),
                snippet: "right; ?right".to_string(),
            });
        }
        KFm::Imp(_, _) => out.push(HoleScaffold {
            label: "Introduce hypothesis".to_string(),
            snippet: "intro h; ?next".to_string(),
        }),
        KFm::Forall(_, body) => {
            if matches!(body.as_ref(), KFm::Imp(_, _)) {
                out.push(HoleScaffold {
                    label: "Bounded intro".to_string(),
                    snippet: "bintro x hx; ?next".to_string(),
                });
            }
            out.push(HoleScaffold {
                label: "Introduce variable".to_string(),
                snippet: "intro x; ?next".to_string(),
            });
        }
        KFm::Exists(_, body) => {
            if matches!(body.as_ref(), KFm::And(_, _)) {
                out.push(HoleScaffold {
                    label: "Bounded witness".to_string(),
                    snippet: "bexists _ { ?bound } { ?body }".to_string(),
                });
            } else {
                out.push(HoleScaffold {
                    label: "Provide witness".to_string(),
                    snippet: "exists _; ?body".to_string(),
                });
            }
        }
        KFm::Eq(_, a, b) if ktm_eq_erased(a, b) => out.push(HoleScaffold {
            label: "Close by refl".to_string(),
            snippet: "refl".to_string(),
        }),
        KFm::Eq(_, _, _) => {
            out.push(HoleScaffold {
                label: "Simplify".to_string(),
                snippet: "simp".to_string(),
            });
            out.push(HoleScaffold {
                label: "Decide ground".to_string(),
                snippet: "decide".to_string(),
            });
        }
        KFm::Sub(_, _, _, _) => {
            out.push(HoleScaffold {
                label: "Auto substructure".to_string(),
                snippet: "sub_auto".to_string(),
            });
            out.push(HoleScaffold {
                label: "Linear N1 arith".to_string(),
                snippet: "n1_linarith".to_string(),
            });
        }
        KFm::Bot => out.push(HoleScaffold {
            label: "Contradiction".to_string(),
            snippet: "contradiction".to_string(),
        }),
        KFm::Top => out.push(HoleScaffold {
            label: "Trivial".to_string(),
            snippet: "trivial".to_string(),
        }),
    }

    for (vname, vty) in &hole.context {
        if *vty == ty_two() {
            out.push(HoleScaffold {
                label: format!("Case split `{}`", vname),
                snippet: format!("cases {} {{ ff => ?ff_case | tt => ?tt_case }}", vname),
            });
            break;
        }
    }
    for (vname, vty) in &hole.context {
        if *vty == ty_n1() {
            out.push(HoleScaffold {
                label: format!("Induct on `{}`", vname),
                snippet: format!(
                    "n1_ind {} {{ zero => ?base | succ k ih => ?step }}",
                    vname
                ),
            });
            break;
        }
    }
    for (vname, vty) in &hole.context {
        if match_list_elem(vty).is_some() {
            out.push(HoleScaffold {
                label: format!("List induct on `{}`", vname),
                snippet: format!(
                    "list_ind {} {{ nil => ?base | cons h t ih => ?step }}",
                    vname
                ),
            });
            break;
        }
    }
    for (vname, vty) in &hole.context {
        if *vty == ty_pure_tree() {
            out.push(HoleScaffold {
                label: format!("Tree induct on `{}`", vname),
                snippet: format!(
                    "tree_ind {} {{ leaf => ?base | node l r ihl ihr => ?step }}",
                    vname
                ),
            });
            break;
        }
    }
    out
}

fn ktm_leaf_pure_tree() -> KTm {
    let pt = ty_pure_tree();
    KTm::In(
        f_pure_tree(),
        Box::new(KTm::Inl(Ty::One, Ty::prod(pt.clone(), pt), Box::new(KTm::Unit))),
    )
}

fn ktm_node_pure_tree(l: KTm, r: KTm) -> KTm {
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

fn build_pretty_abbrevs(term_defs: &HashMap<String, TermDef>) -> Vec<PrettyAbbrev> {
    let mut best_by_body: Vec<(PrettyAbbrev, usize, usize)> = Vec::new();
    let mut keys: Vec<&String> = term_defs.keys().collect();
    keys.sort();
    for name in keys {
        let def = &term_defs[name];
        if is_trivial_abbrev_body(&def.body) {
            continue;
        }
        let dots = name.chars().filter(|&c| c == '.').count();
        let node_cnt = ktm_node_count(&def.body);
        let key_rank = (dots, name.len());
        if let Some(pos) = best_by_body
            .iter()
            .position(|(a, _, _)| a.arity == def.params.len() && ktm_eq_erased(&a.body, &def.body))
        {
            let (_, _, existing_dots) = &best_by_body[pos];
            let existing_name = &best_by_body[pos].0.name;
            if key_rank < (*existing_dots, existing_name.len()) {
                best_by_body[pos] = (
                    PrettyAbbrev {
                        name: name.clone(),
                        arity: def.params.len(),
                        body: def.body.clone(),
                    },
                    node_cnt,
                    dots,
                );
            }
        } else {
            best_by_body.push((
                PrettyAbbrev {
                    name: name.clone(),
                    arity: def.params.len(),
                    body: def.body.clone(),
                },
                node_cnt,
                dots,
            ));
        }
    }
    best_by_body.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)).then_with(|| a.0.name.cmp(&b.0.name)));
    best_by_body.into_iter().map(|(a, _, _)| a).collect()
}

fn tactic_head_name(tac: &STactic) -> &'static str {
    match tac {
        STactic::Intro(..) => "intro",
        STactic::BIntro(..) => "bintro",
        STactic::Have(..) => "have",
        STactic::Rw(..) => "rw",
        STactic::Simp(..) => "simp",
        STactic::N1Ring(..) => "n1_ring",
        STactic::N1Linarith(..) => "n1_linarith",
        STactic::SubAuto(..) => "sub_auto",
        STactic::Contradiction(..) => "contradiction",
        STactic::Decide(..) => "decide",
        STactic::Delta0Lem(..) => "delta0_lem",
        STactic::UnfoldIter(..) => "unfold_iter",
        STactic::Cases { .. } => "cases",
        STactic::Hole(..) => "?",
        STactic::Sym(..) => "sym",
        STactic::Left(..) => "left",
        STactic::Right(..) => "right",
        STactic::Exfalso(..) => "exfalso",
        STactic::Exists(..) => "exists",
        STactic::Exact(..) => "exact",
        STactic::Assumption(..) => "assumption",
        STactic::Trivial(..) => "trivial",
        STactic::Refl(..) => "refl",
        STactic::SimpEq(..) => "simp_eq",
        STactic::Cong { .. } => "cong",
        STactic::Trans(..) => "trans",
        STactic::TransSub(..) => "trans_sub",
        STactic::Split(..) => "split",
        STactic::BExists(..) => "bexists",
        STactic::Apply(..) => "apply",
        STactic::CasesAnd { .. } => "cases_and",
        STactic::CasesOr { .. } => "cases_or",
        STactic::CasesExists { .. } => "cases_exists",
        STactic::BCasesExists { .. } => "bcases_exists",
        STactic::CasesSum { .. } => "cases_sum",
        STactic::ByLem { .. } => "by_lem",
        STactic::ByCases { .. } => "by_cases",
        STactic::N1Ind { .. } => "n1_ind",
        STactic::ListInd { .. } => "list_ind",
        STactic::TreeInd { .. } => "tree_ind",
        STactic::SubInd { .. } => "sub_ind",
    }
}

#[derive(Debug, Clone)]
pub struct LoadedProgram {
    pub root_module: String,
    pub entries: Vec<KThmEntry>,
    pub checked: Vec<CheckedThm>,
    pub root_start_idx: usize,
}

#[derive(Debug, Clone)]
struct TypeDef {
    arity: usize,
    kty: Ty,
}

#[derive(Debug, Clone)]
struct TermDef {
    params: Vec<Ty>,
    ret: Ty,
    body: KTm,
}

#[derive(Debug, Clone)]
struct ThmSig {
    id: usize,
    ctx: Ctx,
    goal: KFm,
    exported_footprint: Footprint,
    exported_theory: STheoryBudget,
}

fn axiom_footprint(ax: &KAxiom) -> Footprint {
    match ax {
        KAxiom::SubInd(mode, ..) => Footprint {
            mode: *mode,
            tier: IndTier::Delta0,
        },
        KAxiom::ISi2Ind(i, ..) => Footprint::mu_isi2(*i),
        KAxiom::Si2Ind(i, ..) => Footprint::mu_si2(*i),
        _ => Footprint::mu_ipv(),
    }
}

#[derive(Debug, Clone)]
struct TermScope<'a> {
    type_defs: &'a HashMap<String, TypeDef>,
    term_defs: &'a HashMap<String, TermDef>,
    ambiguous_types: &'a HashSet<String>,
    ambiguous_terms: &'a HashSet<String>,
    ty_vars: Vec<String>,
    ctx: Ctx,
    var_names: Vec<String>,
}

impl<'a> TermScope<'a> {
    fn lookup_var(&self, name: &str) -> Option<(usize, &Ty)> {
        for (i, n) in self.var_names.iter().enumerate() {
            if n == name {
                return Some((i, &self.ctx[i]));
            }
        }
        None
    }

    fn push_var(&mut self, name: String, ty: Ty) {
        self.var_names.insert(0, name);
        self.ctx.insert(0, ty);
    }

    fn pop_var(&mut self) {
        self.var_names.remove(0);
        self.ctx.remove(0);
    }

    fn elab_ty(&self, sty: &STy) -> Result<Ty, SurfaceError> {
        let mut tvs = self.ty_vars.clone();
        self.elab_ty_with(&mut tvs, sty)
    }

    fn elab_ty_with(&self, tvs: &mut Vec<String>, sty: &STy) -> Result<Ty, SurfaceError> {
        match sty {
            STy::Zero(_) => Ok(Ty::Zero),
            STy::One(_) => Ok(Ty::One),
            STy::Two(_) => Ok(ty_two()),
            STy::N1(_) => Ok(ty_n1()),
            STy::W2(_) => Ok(ty_w2()),
            STy::PureTree(_) => Ok(ty_pure_tree()),
            STy::List(_, inner) => {
                let inner_ty = self.elab_ty_with(tvs, inner)?;
                Ok(ty_list(&inner_ty))
            }
            STy::Rose(_, inner) => {
                let inner_ty = self.elab_ty_with(tvs, inner)?;
                Ok(ty_rose(&inner_ty))
            }
            STy::Sum(_, a, b) => Ok(Ty::sum(
                self.elab_ty_with(tvs, a)?,
                self.elab_ty_with(tvs, b)?,
            )),
            STy::Prod(_, a, b) => Ok(Ty::prod(
                self.elab_ty_with(tvs, a)?,
                self.elab_ty_with(tvs, b)?,
            )),
            STy::Mu(_, binder, body) => {
                tvs.insert(0, binder.clone());
                let res = self.elab_ty_with(tvs, body);
                tvs.remove(0);
                Ok(Ty::mu(res?))
            }
            STy::App(sp, name, args) => {
                if args.is_empty() {
                    if let Some(pos) = tvs.iter().position(|v| v == name) {
                        return Ok(Ty::Var(pos));
                    }
                }
                let tdef = match self.type_defs.get(name) {
                    Some(d) => d,
                    None => {
                        if self.ambiguous_types.contains(name) {
                            return Err(SurfaceError::new(
                                *sp,
                                format!(
                                    "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                                    name
                                ),
                            ));
                        }
                        return Err(SurfaceError::new(
                            *sp,
                            format!("unbound type or constructor `{}`", name),
                        ));
                    }
                };
                if tdef.arity != args.len() {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "type `{}` expects {} parameter(s), got {}",
                            name,
                            tdef.arity,
                            args.len()
                        ),
                    ));
                }
                let elab_args: Result<Vec<Ty>, SurfaceError> =
                    args.iter().map(|a| self.elab_ty_with(tvs, a)).collect();
                let elab_args = elab_args?;
                Ok(ty_inst(&elab_args, &tdef.kty))
            }
        }
    }

    fn elab_closed_ty(&self, sty: &STy) -> Result<Ty, SurfaceError> {
        let ty = self.elab_ty(sty)?;
        if !is_closed(&ty) {
            return Err(SurfaceError::new(
                sty.span(),
                format!("type `{}` is not closed", ty),
            ));
        }
        Ok(ty)
    }

    fn elab_tm_infer(&mut self, stm: &STm) -> Result<(KTm, Ty), SurfaceError> {
        match stm {
            STm::Ident(sp, name) => {
                if let Some((idx, ty)) = self.lookup_var(name) {
                    return Ok((KTm::Var(idx), ty.clone()));
                }
                if let Some(d) = self.term_defs.get(name) {
                    if d.params.is_empty() {
                        return Ok((d.body.clone(), d.ret.clone()));
                    }
                    return Err(SurfaceError::new(
                        *sp,
                        format!("`{}` expects {} argument(s)", name, d.params.len()),
                    ));
                }
                if self.ambiguous_terms.contains(name) {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                            name
                        ),
                    ));
                }
                if name == "leaf" {
                    return Ok((ktm_leaf_pure_tree(), ty_pure_tree()));
                }
                Err(SurfaceError::new(
                    *sp,
                    format!("unbound term variable or definition `{}`", name),
                ))
            }
            STm::Call(sp, name, args) => {
                let d = match self.term_defs.get(name) {
                    Some(d) => d,
                    None => {
                        if self.ambiguous_terms.contains(name) {
                            return Err(SurfaceError::new(
                                *sp,
                                format!(
                                    "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                                    name
                                ),
                            ));
                        }
                        if name == "leaf" && args.is_empty() {
                            return Ok((ktm_leaf_pure_tree(), ty_pure_tree()));
                        }
                        if name == "node" {
                            if args.len() != 2 {
                                return Err(SurfaceError::new(
                                    *sp,
                                    format!(
                                        "built-in constructor `node` expects 2 arguments, got {}",
                                        args.len()
                                    ),
                                ));
                            }
                            let pt = ty_pure_tree();
                            let kl = self.elab_tm_check(&args[0], &pt)?;
                            let kr = self.elab_tm_check(&args[1], &pt)?;
                            return Ok((ktm_node_pure_tree(kl, kr), pt));
                        }
                        return Err(SurfaceError::new(
                            *sp,
                            format!("unknown function definition `{}`", name),
                        ));
                    }
                };
                if args.len() != d.params.len() {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "`{}` expects {} argument(s), got {}",
                            name,
                            d.params.len(),
                            args.len()
                        ),
                    ));
                }
                let mut elab_args = Vec::with_capacity(args.len());
                for (arg_stm, param_ty) in args.iter().zip(d.params.iter()) {
                    elab_args.push(self.elab_tm_check(arg_stm, param_ty)?);
                }
                let instantiated = ktm_subst(&d.body, &|i| list_ktm_subst(&elab_args, i));
                Ok((instantiated, d.ret.clone()))
            }
            STm::Nat(_, n) => Ok((ktm_nat(*n), ty_n1())),
            STm::Unit(_) => Ok((KTm::Unit, Ty::One)),
            STm::FF(_) => Ok((ktm_ff(), ty_two())),
            STm::TT(_) => Ok((ktm_tt(), ty_two())),
            STm::Pair(_, a, b) => {
                let (ka, ta) = self.elab_tm_infer(a)?;
                let (kb, tb) = self.elab_tm_infer(b)?;
                Ok((KTm::Pair(Box::new(ka), Box::new(kb)), Ty::prod(ta, tb)))
            }
            STm::Fst(sp, r) => {
                let (kr, tr) = self.elab_tm_infer(r)?;
                match tr {
                    Ty::Prod(a, _) => Ok((KTm::Fst(Box::new(kr)), *a)),
                    other => Err(SurfaceError::new(
                        *sp,
                        format!("`fst` expects product sort, got `{}`", other),
                    )),
                }
            }
            STm::Snd(sp, r) => {
                let (kr, tr) = self.elab_tm_infer(r)?;
                match tr {
                    Ty::Prod(_, b) => Ok((KTm::Snd(Box::new(kr)), *b)),
                    other => Err(SurfaceError::new(
                        *sp,
                        format!("`snd` expects product sort, got `{}`", other),
                    )),
                }
            }
            STm::Succ(_, r) => {
                let kr = self.elab_tm_check(r, &ty_n1())?;
                Ok((ktm_succ(kr), ty_n1()))
            }
            STm::Norm(_, r) => {
                let (kr, _) = self.elab_tm_infer(r)?;
                Ok((KTm::Norm(Box::new(kr)), ty_n1()))
            }
            STm::Add(_, a, b) => {
                let n1 = ty_n1();
                let ka = self.elab_tm_check(a, &n1)?;
                let kb = self.elab_tm_check(b, &n1)?;
                Ok((KTm::Add(Box::new(ka), Box::new(kb)), n1))
            }
            STm::Mul(_, a, b) => {
                let n1 = ty_n1();
                let ka = self.elab_tm_check(a, &n1)?;
                let kb = self.elab_tm_check(b, &n1)?;
                Ok((KTm::Mul(Box::new(ka), Box::new(kb)), n1))
            }
            STm::Out(sp, r) => {
                let (kr, tr) = self.elab_tm_infer(r)?;
                match tr {
                    Ty::Mu(f) => Ok((KTm::Out(Box::new(kr)), unfold_mu(&f))),
                    other => Err(SurfaceError::new(
                        *sp,
                        format!("`out` expects inductive mu sort, got `{}`", other),
                    )),
                }
            }
            STm::Inl(_sp, Some((lt, rt)), a) => {
                let lty = self.elab_closed_ty(lt)?;
                let rty = self.elab_closed_ty(rt)?;
                let ka = self.elab_tm_check(a, &lty)?;
                Ok((
                    KTm::Inl(lty.clone(), rty.clone(), Box::new(ka)),
                    Ty::sum(lty, rty),
                ))
            }
            STm::Inr(_sp, Some((lt, rt)), b) => {
                let lty = self.elab_closed_ty(lt)?;
                let rty = self.elab_closed_ty(rt)?;
                let kb = self.elab_tm_check(b, &rty)?;
                Ok((
                    KTm::Inr(lty.clone(), rty.clone(), Box::new(kb)),
                    Ty::sum(lty, rty),
                ))
            }
            STm::Inl(sp, None, _) | STm::Inr(sp, None, _) => Err(SurfaceError::new(
                *sp,
                "cannot infer sum sort without expected type or `[A, B]` annotation",
            )),
            STm::In(_, Some(mu_sty), a) => {
                let mu_ty = self.elab_closed_ty(mu_sty)?;
                match mu_ty {
                    Ty::Mu(ref f_body) => {
                        let unf = unfold_mu(f_body);
                        let ka = self.elab_tm_check(a, &unf)?;
                        Ok((KTm::In((**f_body).clone(), Box::new(ka)), mu_ty))
                    }
                    other => Err(SurfaceError::new(
                        mu_sty.span(),
                        format!("`in[T]` expects mu type, got `{}`", other),
                    )),
                }
            }
            STm::In(sp, None, _) => Err(SurfaceError::new(
                *sp,
                "cannot infer inductive sort for `in(...)`: provide expected type or `in[mu X. F](...)`",
            )),
            STm::Absurd(_, Some(s), r) => {
                let target = self.elab_closed_ty(s)?;
                let kr = self.elab_tm_check(r, &Ty::Zero)?;
                Ok((KTm::Absurd(target.clone(), Box::new(kr)), target))
            }
            STm::Absurd(sp, None, _) => Err(SurfaceError::new(
                *sp,
                "cannot infer sort for `absurd(...)`: provide expected type or `absurd[T](...)`",
            )),
            STm::Nil(_, Some(elem)) => {
                let elem_ty = self.elab_closed_ty(elem)?;
                Ok((ktm_nil(&elem_ty), ty_list(&elem_ty)))
            }
            STm::Nil(sp, None) => Err(SurfaceError::new(
                *sp,
                "cannot infer element sort for `nil`: provide expected type or `nil[T]`",
            )),
            STm::Cons(_, h, t) => {
                if let Ok((kh, elem_ty)) = self.elab_tm_infer(h) {
                    let list_ty = ty_list(&elem_ty);
                    let kt = self.elab_tm_check(t, &list_ty)?;
                    Ok((ktm_cons(&elem_ty, kh, kt), list_ty))
                } else {
                    let (kt, list_ty) = self.elab_tm_infer(t)?;
                    let elem_ty = match_list_elem(&list_ty).ok_or_else(|| {
                        SurfaceError::new(
                            t.span(),
                            format!("`cons` tail expects List sort, got `{}`", list_ty),
                        )
                    })?;
                    let kh = self.elab_tm_check(h, &elem_ty)?;
                    Ok((ktm_cons(&elem_ty, kh, kt), list_ty))
                }
            }
            STm::DefVal(sp, sty) => {
                let ty = self.elab_closed_ty(sty)?;
                let k = def_ktm(&ty).ok_or_else(|| {
                    SurfaceError::new(*sp, format!("sort `{}` is uninhabited (no default value)", ty))
                })?;
                Ok((k, ty))
            }
            STm::EmpZero(sp, sty, t) => {
                let ty = self.elab_closed_ty(sty)?;
                let emp = emp_ktm(&ty).ok_or_else(|| {
                    SurfaceError::new(
                        *sp,
                        format!("sort `{}` is inhabited (no emptiness destructor)", ty),
                    )
                })?;
                let kt = self.elab_tm_check(t, &ty)?;
                Ok((ktm_subst0(&kt, &emp), Ty::Zero))
            }
            STm::Case {
                span,
                scrut,
                l_var,
                l_body,
                r_var,
                r_body,
            } => {
                let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
                let (lty, rty) = match s_ty {
                    Ty::Sum(a, b) => (*a, *b),
                    other => {
                        return Err(SurfaceError::new(
                            *span,
                            format!("`case` scrutinee must have sum sort, got `{}`", other),
                        ))
                    }
                };
                self.push_var(l_var.clone(), lty);
                let l_res = self.elab_tm_infer(l_body);
                self.pop_var();
                let (kl, rho) = l_res?;
                self.push_var(r_var.clone(), rty);
                let r_res = self.elab_tm_check(r_body, &rho);
                self.pop_var();
                let kr = r_res?;
                Ok((KTm::Case(Box::new(k_scrut), Box::new(kl), Box::new(kr)), rho))
            }
            STm::Map {
                span,
                params,
                func_ty,
                arg,
                branches,
            } => {
                if params.len() != branches.len() {
                    return Err(SurfaceError::new(
                        *span,
                        format!(
                            "`map` has {} parameter(s) but {} branch(es)",
                            params.len(),
                            branches.len()
                        ),
                    ));
                }
                let mut alphas = Vec::with_capacity(params.len());
                let mut f_ty_vars = Vec::with_capacity(params.len());
                for (x, sty) in params {
                    alphas.push(self.elab_closed_ty(sty)?);
                    f_ty_vars.push(x.clone());
                }
                let k_func_ty = self.elab_ty_with(&mut f_ty_vars, func_ty)?;
                if !wf_ty(alphas.len(), &k_func_ty) {
                    return Err(SurfaceError::new(
                        func_ty.span(),
                        "functor type contains out-of-scope type variable",
                    ));
                }
                let expected_arg_ty = ty_inst(&alphas, &k_func_ty);
                let k_arg = self.elab_tm_check(arg, &expected_arg_ty)?;

                let mut betas = Vec::with_capacity(branches.len());
                let mut k_branches = Vec::with_capacity(branches.len());
                for (i, (bvar, bbody)) in branches.iter().enumerate() {
                    self.push_var(bvar.clone(), alphas[i].clone());
                    let res = self.elab_tm_infer(bbody);
                    self.pop_var();
                    let (kb, beta) = res?;
                    betas.push(beta);
                    k_branches.push(kb);
                }
                let res_ty = ty_inst(&betas, &k_func_ty);
                Ok((
                    KTm::Map {
                        func_ty: k_func_ty,
                        alphas,
                        arg: Box::new(k_arg),
                        branches: k_branches,
                    },
                    res_ty,
                ))
            }
            STm::Iter {
                span,
                target_ty,
                scrut,
                step_var,
                step_body,
                bound,
            } => {
                let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
                let f_body = match s_ty {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            *span,
                            format!("`iter` scrutinee must have mu sort, got `{}`", other),
                        ))
                    }
                };
                let sigma = if let Some(t_sty) = target_ty {
                    self.elab_closed_ty(t_sty)?
                } else {
                    return Err(SurfaceError::new(
                        *span,
                        "cannot infer `iter` target sort without expected type or `iter[T](...)`",
                    ));
                };
                self.push_var(step_var.clone(), ty_subst0(&sigma, &f_body));
                let step_res = self.elab_tm_check(step_body, &sigma);
                self.pop_var();
                let k_step = step_res?;
                let (k_bound, _) = self.elab_tm_infer(bound)?;
                Ok((
                    KTm::Iter {
                        f_body,
                        target_ty: sigma.clone(),
                        scrut: Box::new(k_scrut),
                        step: Box::new(k_step),
                        bound: Box::new(k_bound),
                    },
                    sigma,
                ))
            }
            STm::If(sp, cond, then_tm, else_tm) => {
                let k_cond = self.elab_tm_check(cond, &ty_two())?;
                let (k_then, t_ty) = self.elab_tm_infer(then_tm)?;
                let k_else = self.elab_tm_check(else_tm, &t_ty)?;
                // `Two = One + One` has `ff = inl(())` (left) and `tt = inr(())` (right).
                let _ = sp;
                Ok((
                    KTm::Case(
                        Box::new(k_cond),
                        Box::new(ktm_shift(&k_else)),
                        Box::new(ktm_shift(&k_then)),
                    ),
                    t_ty,
                ))
            }
            STm::Match { span, scrut, arms } => self.elab_match_tm(*span, scrut, arms, None),
            STm::Ann(_, inner, sty) => {
                let target = self.elab_closed_ty(sty)?;
                let k = self.elab_tm_check(inner, &target)?;
                Ok((k, target))
            }
        }
    }

    fn elab_match_tm(
        &mut self,
        span: Span,
        scrut: &STm,
        arms: &[STmMatchArm],
        expected: Option<&Ty>,
    ) -> Result<(KTm, Ty), SurfaceError> {
        let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
        if arms.len() != 2 {
            return Err(SurfaceError::new(
                span,
                "term `match` requires exactly two exhaustive constructor branches",
            ));
        }
        let check_pair = |this: &mut Self,
                          b0: &STm,
                          b1: &STm,
                          exp: Option<&Ty>|
         -> Result<(KTm, KTm, Ty), SurfaceError> {
            match exp {
                Some(ty) => Ok((
                    this.elab_tm_check(b0, ty)?,
                    this.elab_tm_check(b1, ty)?,
                    ty.clone(),
                )),
                None => {
                    let (k0, ty0) = this.elab_tm_infer(b0)?;
                    let k1 = this.elab_tm_check(b1, &ty0)?;
                    Ok((k0, k1, ty0))
                }
            }
        };
        let a0 = &arms[0];
        let a1 = &arms[1];
        match (&a0.pat, &a1.pat) {
            (STmMatchPat::Ff, STmMatchPat::Tt) | (STmMatchPat::Tt, STmMatchPat::Ff) => {
                if s_ty != ty_two() {
                    return Err(SurfaceError::new(
                        scrut.span(),
                        format!("`ff`/`tt` match requires sort `Two`, got `{}`", s_ty),
                    ));
                }
                let (ff_b, tt_b) = if matches!(a0.pat, STmMatchPat::Ff) {
                    (&a0.body, &a1.body)
                } else {
                    (&a1.body, &a0.body)
                };
                let (k_ff, k_tt, out_ty) = check_pair(self, ff_b, tt_b, expected)?;
                Ok((
                    KTm::Case(
                        Box::new(k_scrut),
                        Box::new(ktm_shift(&k_ff)),
                        Box::new(ktm_shift(&k_tt)),
                    ),
                    out_ty,
                ))
            }
            (STmMatchPat::Zero, STmMatchPat::Succ(k))
            | (STmMatchPat::Succ(k), STmMatchPat::Zero) => {
                let n1 = ty_n1();
                if s_ty != n1 {
                    return Err(SurfaceError::new(
                        scrut.span(),
                        format!("`zero`/`succ` match requires sort `N1`, got `{}`", s_ty),
                    ));
                }
                let (z_b, s_b) = if matches!(a0.pat, STmMatchPat::Zero) {
                    (&a0.body, &a1.body)
                } else {
                    (&a1.body, &a0.body)
                };
                let (k_z, out_ty) = match expected {
                    Some(ty) => (self.elab_tm_check(z_b, ty)?, ty.clone()),
                    None => self.elab_tm_infer(z_b)?,
                };
                self.push_var(k.clone(), n1);
                let s_res = self.elab_tm_check(s_b, &out_ty);
                self.pop_var();
                let k_s = s_res?;
                Ok((
                    KTm::Case(
                        Box::new(KTm::Out(Box::new(k_scrut))),
                        Box::new(ktm_shift(&k_z)),
                        Box::new(k_s),
                    ),
                    out_ty,
                ))
            }
            (STmMatchPat::Nil, STmMatchPat::Cons(h, t))
            | (STmMatchPat::Cons(h, t), STmMatchPat::Nil) => {
                let elem = match_list_elem(&s_ty).ok_or_else(|| {
                    SurfaceError::new(
                        scrut.span(),
                        format!("`nil`/`cons` match requires `List` sort, got `{}`", s_ty),
                    )
                })?;
                let (nil_b, cons_b) = if matches!(a0.pat, STmMatchPat::Nil) {
                    (&a0.body, &a1.body)
                } else {
                    (&a1.body, &a0.body)
                };
                let (k_nil, out_ty) = match expected {
                    Some(ty) => (self.elab_tm_check(nil_b, ty)?, ty.clone()),
                    None => self.elab_tm_infer(nil_b)?,
                };
                self.push_var(h.clone(), elem);
                self.push_var(t.clone(), s_ty);
                let c_res = self.elab_tm_check(cons_b, &out_ty);
                self.pop_var();
                self.pop_var();
                let c_raw = c_res?;
                let k_cons = ktm_subst(&c_raw, &|i| {
                    if i == 0 {
                        KTm::Snd(Box::new(KTm::Var(0)))
                    } else if i == 1 {
                        KTm::Fst(Box::new(KTm::Var(0)))
                    } else {
                        KTm::Var(i - 1)
                    }
                });
                Ok((
                    KTm::Case(
                        Box::new(KTm::Out(Box::new(k_scrut))),
                        Box::new(ktm_shift(&k_nil)),
                        Box::new(k_cons),
                    ),
                    out_ty,
                ))
            }
            (STmMatchPat::Leaf, STmMatchPat::Node(l, r))
            | (STmMatchPat::Node(l, r), STmMatchPat::Leaf) => {
                let pt = ty_pure_tree();
                if s_ty != pt {
                    return Err(SurfaceError::new(
                        scrut.span(),
                        format!("`leaf`/`node` match requires sort `PureTree`, got `{}`", s_ty),
                    ));
                }
                let (lf_b, nd_b) = if matches!(a0.pat, STmMatchPat::Leaf) {
                    (&a0.body, &a1.body)
                } else {
                    (&a1.body, &a0.body)
                };
                let (k_lf, out_ty) = match expected {
                    Some(ty) => (self.elab_tm_check(lf_b, ty)?, ty.clone()),
                    None => self.elab_tm_infer(lf_b)?,
                };
                self.push_var(l.clone(), pt.clone());
                self.push_var(r.clone(), pt);
                let n_res = self.elab_tm_check(nd_b, &out_ty);
                self.pop_var();
                self.pop_var();
                let n_raw = n_res?;
                let k_nd = ktm_subst(&n_raw, &|i| {
                    if i == 0 {
                        KTm::Snd(Box::new(KTm::Var(0)))
                    } else if i == 1 {
                        KTm::Fst(Box::new(KTm::Var(0)))
                    } else {
                        KTm::Var(i - 1)
                    }
                });
                Ok((
                    KTm::Case(
                        Box::new(KTm::Out(Box::new(k_scrut))),
                        Box::new(ktm_shift(&k_lf)),
                        Box::new(k_nd),
                    ),
                    out_ty,
                ))
            }
            (STmMatchPat::Inl(lv), STmMatchPat::Inr(rv))
            | (STmMatchPat::Inr(rv), STmMatchPat::Inl(lv)) => {
                let (lty, rty) = match s_ty {
                    Ty::Sum(a, b) => (*a, *b),
                    other => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            format!("`inl`/`inr` match requires sum sort, got `{}`", other),
                        ))
                    }
                };
                let (l_b, r_b) = if matches!(a0.pat, STmMatchPat::Inl(_)) {
                    (&a0.body, &a1.body)
                } else {
                    (&a1.body, &a0.body)
                };
                self.push_var(lv.clone(), lty);
                let l_res = match expected {
                    Some(ty) => self.elab_tm_check(l_b, ty).map(|k| (k, ty.clone())),
                    None => self.elab_tm_infer(l_b),
                };
                self.pop_var();
                let (k_l, out_ty) = l_res?;
                self.push_var(rv.clone(), rty);
                let r_res = self.elab_tm_check(r_b, &out_ty);
                self.pop_var();
                let k_r = r_res?;
                Ok((KTm::Case(Box::new(k_scrut), Box::new(k_l), Box::new(k_r)), out_ty))
            }
            _ => Err(SurfaceError::new(
                span,
                "mismatched constructor pair in term `match`",
            )),
        }
    }

    fn elab_tm_check(&mut self, stm: &STm, expected: &Ty) -> Result<KTm, SurfaceError> {
        match stm {
            STm::If(_, cond, then_tm, else_tm) => {
                let k_cond = self.elab_tm_check(cond, &ty_two())?;
                let k_then = self.elab_tm_check(then_tm, expected)?;
                let k_else = self.elab_tm_check(else_tm, expected)?;
                return Ok(KTm::Case(
                    Box::new(k_cond),
                    Box::new(ktm_shift(&k_else)),
                    Box::new(ktm_shift(&k_then)),
                ));
            }
            STm::Match { span, scrut, arms } => {
                return Ok(self.elab_match_tm(*span, scrut, arms, Some(expected))?.0);
            }
            STm::Inl(_, None, a) => {
                if let Ty::Sum(lty, rty) = expected {
                    let ka = self.elab_tm_check(a, lty)?;
                    return Ok(KTm::Inl((**lty).clone(), (**rty).clone(), Box::new(ka)));
                }
                return Err(SurfaceError::new(
                    stm.span(),
                    format!("`inl` requires sum sort, expected `{}`", expected),
                ));
            }
            STm::Inr(_, None, b) => {
                if let Ty::Sum(lty, rty) = expected {
                    let kb = self.elab_tm_check(b, rty)?;
                    return Ok(KTm::Inr((**lty).clone(), (**rty).clone(), Box::new(kb)));
                }
                return Err(SurfaceError::new(
                    stm.span(),
                    format!("`inr` requires sum sort, expected `{}`", expected),
                ));
            }
            STm::In(_, None, a) => {
                if let Ty::Mu(f_body) = expected {
                    let unf = unfold_mu(f_body);
                    let ka = self.elab_tm_check(a, &unf)?;
                    return Ok(KTm::In((**f_body).clone(), Box::new(ka)));
                }
                return Err(SurfaceError::new(
                    stm.span(),
                    format!("`in` requires mu sort, expected `{}`", expected),
                ));
            }
            STm::Nil(_, None) => {
                if let Some(elem) = match_list_elem(expected) {
                    return Ok(ktm_nil(&elem));
                }
                return Err(SurfaceError::new(
                    stm.span(),
                    format!("`nil` requires List sort, expected `{}`", expected),
                ));
            }
            STm::Cons(_, h, t) => {
                if let Some(elem) = match_list_elem(expected) {
                    let kh = self.elab_tm_check(h, &elem)?;
                    let kt = self.elab_tm_check(t, expected)?;
                    return Ok(ktm_cons(&elem, kh, kt));
                }
            }
            STm::Absurd(_, None, r) => {
                let kr = self.elab_tm_check(r, &Ty::Zero)?;
                return Ok(KTm::Absurd(expected.clone(), Box::new(kr)));
            }
            STm::Pair(_, a, b) => {
                if let Ty::Prod(ta, tb) = expected {
                    let ka = self.elab_tm_check(a, ta)?;
                    let kb = self.elab_tm_check(b, tb)?;
                    return Ok(KTm::Pair(Box::new(ka), Box::new(kb)));
                }
            }
            STm::Case {
                span,
                scrut,
                l_var,
                l_body,
                r_var,
                r_body,
            } => {
                let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
                let (lty, rty) = match s_ty {
                    Ty::Sum(a, b) => (*a, *b),
                    other => {
                        return Err(SurfaceError::new(
                            *span,
                            format!("`case` scrutinee must have sum sort, got `{}`", other),
                        ))
                    }
                };
                self.push_var(l_var.clone(), lty);
                let l_res = self.elab_tm_check(l_body, expected);
                self.pop_var();
                let kl = l_res?;
                self.push_var(r_var.clone(), rty);
                let r_res = self.elab_tm_check(r_body, expected);
                self.pop_var();
                let kr = r_res?;
                return Ok(KTm::Case(Box::new(k_scrut), Box::new(kl), Box::new(kr)));
            }
            STm::Iter {
                span,
                target_ty: None,
                scrut,
                step_var,
                step_body,
                bound,
            } => {
                let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
                let f_body = match s_ty {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            *span,
                            format!("`iter` scrutinee must have mu sort, got `{}`", other),
                        ))
                    }
                };
                self.push_var(step_var.clone(), ty_subst0(expected, &f_body));
                let step_res = self.elab_tm_check(step_body, expected);
                self.pop_var();
                let k_step = step_res?;
                let (k_bound, _) = self.elab_tm_infer(bound)?;
                return Ok(KTm::Iter {
                    f_body,
                    target_ty: expected.clone(),
                    scrut: Box::new(k_scrut),
                    step: Box::new(k_step),
                    bound: Box::new(k_bound),
                });
            }
            _ => {}
        }

        let (tm, actual) = self.elab_tm_infer(stm)?;
        if &actual != expected {
            return Err(SurfaceError::new(
                stm.span(),
                format!("type mismatch: expected `{}`, got `{}`", expected, actual),
            ));
        }
        Ok(tm)
    }

    fn elab_fm(&mut self, sfm: &SFm) -> Result<KFm, SurfaceError> {
        match sfm {
            SFm::Bot(_) => Ok(KFm::Bot),
            SFm::Top(_) => Ok(KFm::Top),
            SFm::Eq(sp, a, b) => {
                let (ka, kb, sig) = self.elab_same_sort_pair(*sp, a, b)?;
                Ok(KFm::Eq(sig, ka, kb))
            }
            SFm::Neq(sp, a, b) => {
                let (ka, kb, sig) = self.elab_same_sort_pair(*sp, a, b)?;
                Ok(kfm_not(KFm::Eq(sig, ka, kb)))
            }
            SFm::Sub(_, a, b) => {
                let (ka, ta) = self.elab_tm_infer(a)?;
                let (kb, tb) = self.elab_tm_infer(b)?;
                Ok(KFm::Sub(ta, tb, ka, kb))
            }
            SFm::StrictSub(_, a, b) => {
                let (ka, ta) = self.elab_tm_infer(a)?;
                let (kb, tb) = self.elab_tm_infer(b)?;
                Ok(kfm_strict_sub(&ta, &tb, ka, kb))
            }
            SFm::Prec(_, a, b) => {
                let (ka, _) = self.elab_tm_infer(a)?;
                let (kb, _) = self.elab_tm_infer(b)?;
                Ok(kfm_prec(ka, kb))
            }
            SFm::Not(_, f) => Ok(kfm_not(self.elab_fm(f)?)),
            SFm::And(_, a, b) => Ok(KFm::And(
                Box::new(self.elab_fm(a)?),
                Box::new(self.elab_fm(b)?),
            )),
            SFm::Or(_, a, b) => Ok(KFm::Or(
                Box::new(self.elab_fm(a)?),
                Box::new(self.elab_fm(b)?),
            )),
            SFm::Imp(_, a, b) => Ok(KFm::Imp(
                Box::new(self.elab_fm(a)?),
                Box::new(self.elab_fm(b)?),
            )),
            SFm::Iff(_, a, b) => Ok(kfm_iff(self.elab_fm(a)?, self.elab_fm(b)?)),
            SFm::Forall {
                var,
                ty,
                bound,
                body,
                ..
            } => {
                let sig = self.elab_closed_ty(ty)?;
                let elab_bound = match bound {
                    Some((kind, b_tm)) => {
                        let (kb, tb) = match kind {
                            SBoundKind::StrictSub => {
                                // Default equal sort when infer fails
                                if let Ok(r) = self.elab_tm_infer(b_tm) {
                                    r
                                } else {
                                    (self.elab_tm_check(b_tm, &sig)?, sig.clone())
                                }
                            }
                            SBoundKind::Sub => {
                                if let Ok(r) = self.elab_tm_infer(b_tm) {
                                    r
                                } else {
                                    (self.elab_tm_check(b_tm, &sig)?, sig.clone())
                                }
                            }
                            SBoundKind::Prec => self.elab_tm_infer(b_tm)?,
                        };
                        Some((kind, kb, tb))
                    }
                    None => None,
                };
                self.push_var(var.clone(), sig.clone());
                let kbody = self.elab_fm(body);
                self.pop_var();
                let kbody = kbody?;
                Ok(match elab_bound {
                    None => KFm::Forall(sig, Box::new(kbody)),
                    Some((SBoundKind::Sub, kb, tb)) => kfm_bforall_sub(&sig, &tb, &kb, kbody),
                    Some((SBoundKind::StrictSub, kb, tb)) => {
                        kfm_bforall_strict_sub(&sig, &tb, &kb, kbody)
                    }
                    Some((SBoundKind::Prec, kb, _)) => kfm_bforall_prec(&sig, &kb, kbody),
                })
            }
            SFm::Exists {
                var,
                ty,
                bound,
                body,
                ..
            } => {
                let sig = self.elab_closed_ty(ty)?;
                let elab_bound = match bound {
                    Some((kind, b_tm)) => {
                        let (kb, tb) = if matches!(kind, SBoundKind::Prec) {
                            self.elab_tm_infer(b_tm)?
                        } else if let Ok(r) = self.elab_tm_infer(b_tm) {
                            r
                        } else {
                            (self.elab_tm_check(b_tm, &sig)?, sig.clone())
                        };
                        Some((kind, kb, tb))
                    }
                    None => None,
                };
                self.push_var(var.clone(), sig.clone());
                let kbody = self.elab_fm(body);
                self.pop_var();
                let kbody = kbody?;
                Ok(match elab_bound {
                    None => KFm::Exists(sig, Box::new(kbody)),
                    Some((SBoundKind::Sub, kb, tb)) => kfm_bexists_sub(&sig, &tb, &kb, kbody),
                    Some((SBoundKind::StrictSub, kb, tb)) => {
                        kfm_bexists_strict_sub(&sig, &tb, &kb, kbody)
                    }
                    Some((SBoundKind::Prec, kb, _)) => kfm_bexists_prec(&sig, &kb, kbody),
                })
            }
        }
    }

    fn elab_same_sort_pair(
        &mut self,
        _sp: Span,
        a: &STm,
        b: &STm,
    ) -> Result<(KTm, KTm, Ty), SurfaceError> {
        if let Ok((ka, ta)) = self.elab_tm_infer(a) {
            let kb = self.elab_tm_check(b, &ta)?;
            Ok((ka, kb, ta))
        } else {
            let (kb, tb) = self.elab_tm_infer(b)?;
            let ka = self.elab_tm_check(a, &tb)?;
            Ok((ka, kb, tb))
        }
    }
}

fn match_list_elem(ty: &Ty) -> Option<Ty> {
    if let Ty::Mu(body) = ty {
        if let Ty::Sum(one, prod) = body.as_ref() {
            if matches!(one.as_ref(), Ty::One) {
                if let Ty::Prod(shifted_elem, v0) = prod.as_ref() {
                    if matches!(v0.as_ref(), Ty::Var(0)) {
                        let candidate = ty_subst0(&Ty::One, shifted_elem);
                        if *ty == ty_list(&candidate) {
                            return Some(candidate);
                        }
                    }
                }
            }
        }
    }
    None
}

fn list_ktm_subst(args: &[KTm], i: usize) -> KTm {
    kernel_list_ktm_subst(args, i)
}

fn ktm_try_unshift(tm: &KTm, depth: usize) -> Option<KTm> {
    if depth == 0 {
        return Some(tm.clone());
    }
    fn check_and_map(t: &KTm, bound: usize, drop: usize) -> Option<KTm> {
        match t {
            KTm::Var(v) => {
                if *v < bound {
                    Some(KTm::Var(*v))
                } else if *v < bound + drop {
                    None
                } else {
                    Some(KTm::Var(*v - drop))
                }
            }
            KTm::Unit => Some(KTm::Unit),
            KTm::Absurd(s, r) => Some(KTm::Absurd(s.clone(), Box::new(check_and_map(r, bound, drop)?))),
            KTm::Pair(a, b) => Some(KTm::Pair(
                Box::new(check_and_map(a, bound, drop)?),
                Box::new(check_and_map(b, bound, drop)?),
            )),
            KTm::Fst(r) => Some(KTm::Fst(Box::new(check_and_map(r, bound, drop)?))),
            KTm::Snd(r) => Some(KTm::Snd(Box::new(check_and_map(r, bound, drop)?))),
            KTm::Inl(s, ty, r) => Some(KTm::Inl(
                s.clone(),
                ty.clone(),
                Box::new(check_and_map(r, bound, drop)?),
            )),
            KTm::Inr(s, ty, r) => Some(KTm::Inr(
                s.clone(),
                ty.clone(),
                Box::new(check_and_map(r, bound, drop)?),
            )),
            KTm::Case(r, u, v) => Some(KTm::Case(
                Box::new(check_and_map(r, bound, drop)?),
                Box::new(check_and_map(u, bound + 1, drop)?),
                Box::new(check_and_map(v, bound + 1, drop)?),
            )),
            KTm::In(f, r) => Some(KTm::In(f.clone(), Box::new(check_and_map(r, bound, drop)?))),
            KTm::Out(r) => Some(KTm::Out(Box::new(check_and_map(r, bound, drop)?))),
            KTm::Map {
                func_ty,
                alphas,
                arg,
                branches,
            } => {
                let narg = check_and_map(arg, bound, drop)?;
                let mut nb = Vec::with_capacity(branches.len());
                for b in branches {
                    nb.push(check_and_map(b, bound + 1, drop)?);
                }
                Some(KTm::Map {
                    func_ty: func_ty.clone(),
                    alphas: alphas.clone(),
                    arg: Box::new(narg),
                    branches: nb,
                })
            }
            KTm::Norm(r) => Some(KTm::Norm(Box::new(check_and_map(r, bound, drop)?))),
            KTm::Add(a, b) => Some(KTm::Add(
                Box::new(check_and_map(a, bound, drop)?),
                Box::new(check_and_map(b, bound, drop)?),
            )),
            KTm::Mul(a, b) => Some(KTm::Mul(
                Box::new(check_and_map(a, bound, drop)?),
                Box::new(check_and_map(b, bound, drop)?),
            )),
            KTm::Iter {
                f_body,
                target_ty,
                scrut,
                step,
                bound: bnd,
            } => Some(KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(check_and_map(scrut, bound, drop)?),
                step: Box::new(check_and_map(step, bound + 1, drop)?),
                bound: Box::new(check_and_map(bnd, bound, drop)?),
            }),
        }
    }
    check_and_map(tm, 0, depth)
}

fn match_ktm_pattern(
    pat: &KTm,
    target: &KTm,
    arity: usize,
    depth: usize,
    slots: &mut [Option<KTm>],
) -> bool {
    if let KTm::Var(idx) = pat {
        if *idx < depth {
            return matches!(target, KTm::Var(t) if *t == *idx);
        }
        if *idx < depth + arity {
            let slot = *idx - depth;
            let Some(unshifted) = ktm_try_unshift(target, depth) else {
                return false;
            };
            if let Some(prev) = &slots[slot] {
                return ktm_eq_erased(prev, &unshifted);
            }
            slots[slot] = Some(unshifted);
            return true;
        }
        let outer = *idx - (depth + arity);
        return matches!(target, KTm::Var(t) if *t == depth + outer);
    }

    match (pat, target) {
        (KTm::Unit, KTm::Unit) => true,
        (KTm::Absurd(_, r1), KTm::Absurd(_, r2)) => {
            match_ktm_pattern(r1, r2, arity, depth, slots)
        }
        (KTm::Pair(a1, b1), KTm::Pair(a2, b2))
        | (KTm::Add(a1, b1), KTm::Add(a2, b2))
        | (KTm::Mul(a1, b1), KTm::Mul(a2, b2)) => {
            match_ktm_pattern(a1, a2, arity, depth, slots)
                && match_ktm_pattern(b1, b2, arity, depth, slots)
        }
        (KTm::Fst(r1), KTm::Fst(r2))
        | (KTm::Snd(r1), KTm::Snd(r2))
        | (KTm::Inl(_, _, r1), KTm::Inl(_, _, r2))
        | (KTm::Inr(_, _, r1), KTm::Inr(_, _, r2))
        | (KTm::In(_, r1), KTm::In(_, r2))
        | (KTm::Out(r1), KTm::Out(r2))
        | (KTm::Norm(r1), KTm::Norm(r2)) => match_ktm_pattern(r1, r2, arity, depth, slots),
        (KTm::Case(r1, u1, v1), KTm::Case(r2, u2, v2)) => {
            match_ktm_pattern(r1, r2, arity, depth, slots)
                && match_ktm_pattern(u1, u2, arity, depth + 1, slots)
                && match_ktm_pattern(v1, v2, arity, depth + 1, slots)
        }
        (
            KTm::Map {
                arg: a1,
                branches: b1,
                ..
            },
            KTm::Map {
                arg: a2,
                branches: b2,
                ..
            },
        ) => {
            b1.len() == b2.len()
                && match_ktm_pattern(a1, a2, arity, depth, slots)
                && b1
                    .iter()
                    .zip(b2.iter())
                    .all(|(x, y)| match_ktm_pattern(x, y, arity, depth + 1, slots))
        }
        (
            KTm::Iter {
                scrut: s1,
                step: st1,
                bound: bn1,
                ..
            },
            KTm::Iter {
                scrut: s2,
                step: st2,
                bound: bn2,
                ..
            },
        ) => {
            match_ktm_pattern(s1, s2, arity, depth, slots)
                && match_ktm_pattern(st1, st2, arity, depth + 1, slots)
                && match_ktm_pattern(bn1, bn2, arity, depth, slots)
        }
        _ => false,
    }
}

fn match_kfm_pattern(
    pat: &KFm,
    target: &KFm,
    arity: usize,
    depth: usize,
    slots: &mut [Option<KTm>],
) -> bool {
    match (pat, target) {
        (KFm::Bot, KFm::Bot) | (KFm::Top, KFm::Top) => true,
        (KFm::Eq(s1, a1, b1), KFm::Eq(s2, a2, b2)) => {
            s1 == s2
                && match_ktm_pattern(a1, a2, arity, depth, slots)
                && match_ktm_pattern(b1, b2, arity, depth, slots)
        }
        (KFm::Sub(s1, t1, a1, b1), KFm::Sub(s2, t2, a2, b2)) => {
            s1 == s2
                && t1 == t2
                && match_ktm_pattern(a1, a2, arity, depth, slots)
                && match_ktm_pattern(b1, b2, arity, depth, slots)
        }
        (KFm::And(a1, b1), KFm::And(a2, b2))
        | (KFm::Or(a1, b1), KFm::Or(a2, b2))
        | (KFm::Imp(a1, b1), KFm::Imp(a2, b2)) => {
            match_kfm_pattern(a1, a2, arity, depth, slots)
                && match_kfm_pattern(b1, b2, arity, depth, slots)
        }
        (KFm::Forall(s1, a1), KFm::Forall(s2, a2))
        | (KFm::Exists(s1, a1), KFm::Exists(s2, a2)) => {
            s1 == s2 && match_kfm_pattern(a1, a2, arity, depth + 1, slots)
        }
        _ => false,
    }
}

fn collect_open_subterms_tm(tm: &KTm, depth: usize, out: &mut Vec<KTm>) {
    if depth == 0 {
        out.push(tm.clone());
    } else if let Some(unsh) = ktm_try_unshift(tm, depth) {
        out.push(unsh);
    }
    match tm {
        KTm::Var(_) | KTm::Unit => {}
        KTm::Absurd(_, r)
        | KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r)
        | KTm::Norm(r) => collect_open_subterms_tm(r, depth, out),
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => {
            collect_open_subterms_tm(a, depth, out);
            collect_open_subterms_tm(b, depth, out);
        }
        KTm::Case(r, u, v) => {
            collect_open_subterms_tm(r, depth, out);
            collect_open_subterms_tm(u, depth + 1, out);
            collect_open_subterms_tm(v, depth + 1, out);
        }
        KTm::Map { arg, branches, .. } => {
            collect_open_subterms_tm(arg, depth, out);
            for b in branches {
                collect_open_subterms_tm(b, depth + 1, out);
            }
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => {
            collect_open_subterms_tm(scrut, depth, out);
            collect_open_subterms_tm(step, depth + 1, out);
            collect_open_subterms_tm(bound, depth, out);
        }
    }
}

fn collect_open_subterms_fm(fm: &KFm, depth: usize, out: &mut Vec<KTm>) {
    match fm {
        KFm::Bot | KFm::Top => {}
        KFm::Eq(_, a, b) | KFm::Sub(_, _, a, b) => {
            collect_open_subterms_tm(a, depth, out);
            collect_open_subterms_tm(b, depth, out);
        }
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => {
            collect_open_subterms_fm(a, depth, out);
            collect_open_subterms_fm(b, depth, out);
        }
        KFm::Forall(_, a) | KFm::Exists(_, a) => {
            collect_open_subterms_fm(a, depth + 1, out);
        }
    }
}

enum UnifTarget {
    Hyp { idx: usize },
    Lemma {
        id: usize,
        fp: Footprint,
        theory: STheoryBudget,
    },
}

struct UnifPlan {
    name: String,
    target: UnifTarget,
    param_tys: Vec<Ty>,
    pat_fm: KFm,
    slots: Vec<Option<KTm>>,
}

impl UnifPlan {
    fn instantiate_fm(&self, args: &[KTm]) -> KFm {
        let arity = self.param_tys.len();
        kfm_subst(&self.pat_fm, &|i| {
            if i < arity {
                args[i].clone()
            } else {
                KTm::Var(i - arity)
            }
        })
    }

    fn finalize_args(&self, sp: Span, ctx: &Ctx, slots: &[Option<KTm>]) -> Result<Vec<KTm>, SurfaceError> {
        let mut args = Vec::with_capacity(self.param_tys.len());
        for (i, (slot, pty)) in slots.iter().zip(self.param_tys.iter()).enumerate() {
            let tm = match slot {
                Some(t) => t.clone(),
                None if *pty == Ty::One => KTm::Unit,
                None => {
                    return Err(SurfaceError::new(
                        sp,
                        format!(
                            "cannot infer argument {} (of sort `{}`) of `{}`; supply it explicitly",
                            i + 1,
                            pretty_ty(pty),
                            self.name
                        ),
                    ));
                }
            };
            if infer_ktype(ctx, &tm).as_ref() != Some(pty) {
                return Err(SurfaceError::new(
                    sp,
                    format!(
                        "inferred argument {} of `{}` does not have expected sort `{}`",
                        i + 1,
                        self.name,
                        pretty_ty(pty)
                    ),
                ));
            }
            args.push(tm);
        }
        Ok(args)
    }

    fn build_proof(&self, env: &ProofEnv<'_>, args: Vec<KTm>) -> KProof {
        match &self.target {
            UnifTarget::Hyp { idx } => {
                let mut prf = KProof::Hyp(*idx);
                for a in args {
                    prf = KProof::ForallE(Box::new(prf), a);
                }
                prf
            }
            UnifTarget::Lemma { id, fp, theory } => {
                env.note_fp(*fp);
                env.note_theory(*theory);
                KProof::Lemma(*id, args)
            }
        }
    }
}

type KProofWrap = Box<dyn FnOnce(KProof) -> KProof>;

#[derive(Debug, Clone)]
struct ProofEnv<'a> {
    module_name: &'a str,
    theorem_name: &'a str,
    type_defs: &'a HashMap<String, TypeDef>,
    term_defs: &'a HashMap<String, TermDef>,
    thms: &'a HashMap<String, ThmSig>,
    ambiguous_types: &'a HashSet<String>,
    ambiguous_terms: &'a HashSet<String>,
    ambiguous_thms: &'a HashSet<String>,
    abbrevs: &'a [PrettyAbbrev],
    max_footprint: Option<STheoryBudget>,
    used_fp: &'a Cell<Footprint>,
    used_theory: &'a Cell<STheoryBudget>,
    holes: &'a RefCell<Vec<GoalHole>>,
    tactic_states: Option<&'a RefCell<Vec<TacticStateSnapshot>>>,
    ctx: Ctx,
    var_names: Vec<String>,
    hyp_names: Vec<String>,
    hyp_fms: Vec<KFm>,
}

impl<'a> ProofEnv<'a> {
    fn note_fp(&self, fp: Footprint) {
        self.used_fp.set(self.used_fp.get().join(fp));
        self.used_theory
            .set(self.used_theory.get().join(STheoryBudget::Exact(fp)));
    }

    fn note_theory(&self, th: STheoryBudget) {
        self.used_theory.set(self.used_theory.get().join(th));
        match th {
            STheoryBudget::Exact(fp) => self.used_fp.set(self.used_fp.get().join(fp)),
            STheoryBudget::IS2 | STheoryBudget::S2 => {
                self.used_fp.set(self.used_fp.get().join(Footprint {
                    mode: th.mode(),
                    tier: IndTier::Delta0,
                }));
            }
        }
    }

    fn record_tactic_state(&self, sp: Span, tac_head: &str, goal: &KFm) {
        let Some(ts) = self.tactic_states else {
            return;
        };
        if sp.line == 0 {
            return;
        }
        let budget_str = match self.max_footprint {
            Some(fp) => fp.theory_name(),
            None => "unbounded".to_string(),
        };
        let used_th = self.used_theory.get();
        let goal_pretty = pretty_kfm_with_abbrevs(&self.var_names, goal, self.abbrevs);
        let mut formatted = String::new();
        let _ = writeln!(
            formatted,
            "{}:{}: `{}` in theorem `{}.{}` [budget: {}, used: {}]",
            sp.line,
            sp.col,
            tac_head,
            self.module_name,
            self.theorem_name,
            budget_str,
            used_th.theory_name()
        );
        let _ = writeln!(formatted, "  context:");
        if self.ctx.is_empty() {
            let _ = writeln!(formatted, "    (empty)");
        } else {
            for (v, ty) in self.var_names.iter().rev().zip(self.ctx.iter().rev()) {
                let _ = writeln!(formatted, "    {} : {}", v, pretty_ty(ty));
            }
        }
        let _ = writeln!(formatted, "  hypotheses:");
        if self.hyp_fms.is_empty() {
            let _ = writeln!(formatted, "    (none)");
        } else {
            for (h, hfm) in self.hyp_names.iter().rev().zip(self.hyp_fms.iter().rev()) {
                let _ = writeln!(
                    formatted,
                    "    {} : {}",
                    h,
                    pretty_kfm_with_abbrevs(&self.var_names, hfm, self.abbrevs)
                );
            }
        }
        let _ = writeln!(formatted, "  goal:");
        let _ = write!(formatted, "    {}", goal_pretty);

        let context: Vec<(String, Ty)> = self
            .var_names
            .iter()
            .rev()
            .cloned()
            .zip(self.ctx.iter().rev().cloned())
            .collect();
        let hypotheses: Vec<(String, KFm)> = self
            .hyp_names
            .iter()
            .rev()
            .cloned()
            .zip(self.hyp_fms.iter().rev().cloned())
            .collect();

        ts.borrow_mut().push(TacticStateSnapshot {
            theorem_name: self.theorem_name.to_string(),
            span: sp,
            tactic_head: tac_head.to_string(),
            budget_theory: self.max_footprint,
            used_theory: used_th,
            context,
            hypotheses,
            goal: goal.clone(),
            goal_pretty,
            formatted,
        });
    }

    fn record_hole(&self, sp: Span, label: Option<&str>, goal: &KFm) -> KProof {
        let mut formatted = String::new();
        let hole_lbl = match label {
            Some(l) => format!("?{}", l),
            None => "?".to_string(),
        };
        let budget_str = match self.max_footprint {
            Some(fp) => fp.theory_name(),
            None => "unbounded".to_string(),
        };
        let used = self.used_fp.get();
        let used_th = self.used_theory.get();
        let _ = writeln!(
            formatted,
            "{}:{}: hole `{}` in theorem `{}.{}` [budget: {}, used: {}]",
            sp.line,
            sp.col,
            hole_lbl,
            self.module_name,
            self.theorem_name,
            budget_str,
            used_th.theory_name()
        );
        let _ = writeln!(formatted, "  context:");
        if self.ctx.is_empty() {
            let _ = writeln!(formatted, "    (empty)");
        } else {
            for (v, ty) in self.var_names.iter().rev().zip(self.ctx.iter().rev()) {
                let _ = writeln!(formatted, "    {} : {}", v, pretty_ty(ty));
            }
        }
        let _ = writeln!(formatted, "  hypotheses:");
        if self.hyp_fms.is_empty() {
            let _ = writeln!(formatted, "    (none)");
        } else {
            for (h, hfm) in self.hyp_names.iter().rev().zip(self.hyp_fms.iter().rev()) {
                let _ = writeln!(
                    formatted,
                    "    {} : {}",
                    h,
                    pretty_kfm_with_abbrevs(&self.var_names, hfm, self.abbrevs)
                );
            }
        }
        let _ = writeln!(formatted, "  goal:");
        let _ = write!(
            formatted,
            "    {}",
            pretty_kfm_with_abbrevs(&self.var_names, goal, self.abbrevs)
        );

        let context: Vec<(String, Ty)> = self
            .var_names
            .iter()
            .rev()
            .cloned()
            .zip(self.ctx.iter().rev().cloned())
            .collect();
        let hypotheses: Vec<(String, KFm)> = self
            .hyp_names
            .iter()
            .rev()
            .cloned()
            .zip(self.hyp_fms.iter().rev().cloned())
            .collect();

        self.holes.borrow_mut().push(GoalHole {
            module_name: self.module_name.to_string(),
            span: sp,
            label: label.map(str::to_string),
            theorem_name: self.theorem_name.to_string(),
            budget: self.max_footprint.and_then(|b| b.exact_footprint()),
            budget_theory: self.max_footprint,
            used_footprint: used,
            used_theory: used_th,
            context,
            hypotheses,
            goal: goal.clone(),
            formatted,
        });
        KProof::TopI
    }

    fn term_scope(&self) -> TermScope<'a> {
        TermScope {
            type_defs: self.type_defs,
            term_defs: self.term_defs,
            ambiguous_types: self.ambiguous_types,
            ambiguous_terms: self.ambiguous_terms,
            ty_vars: Vec::new(),
            ctx: self.ctx.clone(),
            var_names: self.var_names.clone(),
        }
    }

    fn elab_closed_ty(&self, sty: &STy) -> Result<Ty, SurfaceError> {
        self.term_scope().elab_closed_ty(sty)
    }

    fn elab_tm_infer(&self, stm: &STm) -> Result<(KTm, Ty), SurfaceError> {
        self.term_scope().elab_tm_infer(stm)
    }

    fn elab_tm_check(&self, stm: &STm, expected: &Ty) -> Result<KTm, SurfaceError> {
        self.term_scope().elab_tm_check(stm, expected)
    }

    fn elab_fm(&self, sfm: &SFm) -> Result<KFm, SurfaceError> {
        self.term_scope().elab_fm(sfm)
    }

    fn with_term_binder(&self, name: String, ty: Ty) -> Self {
        let mut next = self.clone();
        next.var_names.insert(0, name);
        next.ctx.insert(0, ty);
        next.hyp_fms = next.hyp_fms.iter().map(kfm_shift).collect();
        next
    }

    fn with_hyp(&self, name: String, fm: KFm) -> Self {
        let mut next = self.clone();
        next.hyp_names.insert(0, name);
        next.hyp_fms.insert(0, fm);
        next
    }

    fn lookup_hyp(&self, name: &str) -> Option<(usize, &KFm)> {
        for (i, n) in self.hyp_names.iter().enumerate() {
            if n == name {
                return Some((i, &self.hyp_fms[i]));
            }
        }
        None
    }

    fn check_closed_kfm(&self, sp: Span, fm: &KFm) -> Result<(), SurfaceError> {
        if !check_kfm(&self.ctx, fm) {
            return Err(SurfaceError::new(
                sp,
                "elaborated formula is not well-typed in current context",
            ));
        }
        Ok(())
    }

    fn sproof_needs_unif(&self, sprf: &SProof) -> bool {
        let SProof::Ref(_, name, args) = sprf else {
            return false;
        };
        if args
            .iter()
            .any(|a| matches!(a, STm::Ident(_, s) if s == "_"))
        {
            return true;
        }
        if args.is_empty() {
            if let Some((_, hfm)) = self.lookup_hyp(name) {
                return matches!(hfm, KFm::Forall(..));
            }
            if let Some(thm) = self.thms.get(name) {
                return !thm.ctx.is_empty();
            }
        }
        false
    }

    fn elab_unif_plan(&self, sprf: &SProof) -> Result<UnifPlan, SurfaceError> {
        let SProof::Ref(sp, name, args) = sprf else {
            return Err(SurfaceError::new(
                sprf.span(),
                "wildcard/omitted argument inference requires a hypothesis or lemma reference",
            ));
        };
        if let Some((idx, fm)) = self.lookup_hyp(name) {
            let m = if args.is_empty() {
                let mut cur = fm;
                let mut c = 0usize;
                while let KFm::Forall(_, b) = cur {
                    c += 1;
                    cur = b;
                }
                c
            } else {
                args.len()
            };
            let mut cur_fm = kfm_ren(fm, &|i| i + m);
            let mut param_tys = Vec::with_capacity(m);
            for k in 0..m {
                match cur_fm {
                    KFm::Forall(sig, body) => {
                        param_tys.push(sig);
                        cur_fm = kfm_subst0(&KTm::Var(k), &body);
                    }
                    _ => {
                        return Err(SurfaceError::new(
                            *sp,
                            format!(
                                "hypothesis `{}` is not universally quantified (cannot apply {} argument(s))",
                                name, m
                            ),
                        ));
                    }
                }
            }
            let mut slots = vec![None; m];
            if !args.is_empty() {
                for (i, arg_stm) in args.iter().enumerate() {
                    if !matches!(arg_stm, STm::Ident(_, s) if s == "_") {
                        slots[i] = Some(self.elab_tm_check(arg_stm, &param_tys[i])?);
                    }
                }
            }
            return Ok(UnifPlan {
                name: name.clone(),
                target: UnifTarget::Hyp { idx },
                param_tys,
                pat_fm: cur_fm,
                slots,
            });
        }
        let thm = match self.thms.get(name) {
            Some(t) => t,
            None => {
                if self.ambiguous_thms.contains(name) {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                            name
                        ),
                    ));
                }
                return Err(SurfaceError::new(
                    *sp,
                    format!("unbound hypothesis or lemma `{}`", name),
                ));
            }
        };
        if !args.is_empty() && args.len() != thm.ctx.len() {
            return Err(SurfaceError::new(
                *sp,
                format!(
                    "lemma `{}` expects {} argument(s), got {}",
                    name,
                    thm.ctx.len(),
                    args.len()
                ),
            ));
        }
        let arity = thm.ctx.len();
        let pat_fm = kfm_ren(&thm.goal, &|i| i);
        let mut slots = vec![None; arity];
        if !args.is_empty() {
            for (i, (arg_stm, pty)) in args.iter().zip(thm.ctx.iter()).enumerate() {
                if !matches!(arg_stm, STm::Ident(_, s) if s == "_") {
                    slots[i] = Some(self.elab_tm_check(arg_stm, pty)?);
                }
            }
        }
        Ok(UnifPlan {
            name: name.clone(),
            target: UnifTarget::Lemma {
                id: thm.id,
                fp: thm.exported_footprint,
                theory: thm.exported_theory,
            },
            param_tys: thm.ctx.clone(),
            pat_fm,
            slots,
        })
    }

    fn elab_rw_eq_for_goal(
        &self,
        sp: Span,
        forward: bool,
        sprf: &SProof,
        goal: &KFm,
    ) -> Result<(Ty, KTm, KTm, KProof), SurfaceError> {
        if !self.sproof_needs_unif(sprf) {
            let (eq_fm, p_eq) = self.elab_proof(sprf, None)?;
            return match eq_fm {
                KFm::Eq(sig, s, t) => Ok((sig, s, t, p_eq)),
                _ => Err(SurfaceError::new(
                    sprf.span(),
                    "`rw` expects a proof of an equality `s = t`",
                )),
            };
        }
        let plan = self.elab_unif_plan(sprf)?;
        let (sig, pat_l, pat_r) = match &plan.pat_fm {
            KFm::Eq(s, l, r) => (s.clone(), l.clone(), r.clone()),
            _ => {
                return Err(SurfaceError::new(
                    sprf.span(),
                    "`rw` expects a proof of an equality `s = t`",
                ));
            }
        };
        let pat_side = if forward { &pat_l } else { &pat_r };
        let repl_side = if forward { &pat_r } else { &pat_l };
        let mut cands = Vec::new();
        collect_open_subterms_fm(goal, 0, &mut cands);
        let arity = plan.param_tys.len();
        for cand in &cands {
            let mut try_slots = plan.slots.clone();
            if match_ktm_pattern(pat_side, cand, arity, 0, &mut try_slots) {
                if let Ok(args) = plan.finalize_args(sp, &self.ctx, &try_slots) {
                    let inst_fm = plan.instantiate_fm(&args);
                    if let KFm::Eq(eq_sig, s, t) = inst_fm {
                        let pat_inst = if forward { &s } else { &t };
                        let repl_inst = if forward { &t } else { &s };
                        if ktm_eq_erased(pat_inst, repl_inst) {
                            let _ = repl_side;
                            continue;
                        }
                        if abstract_term_in_fm(goal, pat_inst, 0).1 > 0 {
                            let p_eq = plan.build_proof(self, args);
                            return Ok((eq_sig, s, t, p_eq));
                        }
                    }
                }
            }
        }
        let _ = sig;
        Err(SurfaceError::new(
            sp,
            format!(
                "rw: could not match `{}` against any subterm of goal",
                plan.name
            ),
        ))
    }

    fn elab_proof(
        &self,
        sprf: &SProof,
        expected: Option<&KFm>,
    ) -> Result<(KFm, KProof), SurfaceError> {
        if let Some(exp) = expected {
            if self.sproof_needs_unif(sprf) {
                let plan = self.elab_unif_plan(sprf)?;
                let mut slots = plan.slots.clone();
                if !match_kfm_pattern(&plan.pat_fm, exp, plan.param_tys.len(), 0, &mut slots) {
                    return Err(SurfaceError::new(
                        sprf.span(),
                        format!(
                            "`{}` does not match expected goal `{}`",
                            plan.name,
                            pretty_kfm_with_abbrevs(&self.var_names, exp, self.abbrevs)
                        ),
                    ));
                }
                let args = plan.finalize_args(sprf.span(), &self.ctx, &slots)?;
                let res_fm = plan.instantiate_fm(&args);
                if !kfm_eq_erased(&res_fm, exp) {
                    return Err(SurfaceError::new(
                        sprf.span(),
                        format!("`{}` conclusion does not match expected goal", plan.name),
                    ));
                }
                let prf = plan.build_proof(self, args);
                return Ok((res_fm, prf));
            }
        }
        match sprf {
            SProof::Hole(sp, label) => {
                let goal = expected.ok_or_else(|| {
                    SurfaceError::new(
                        *sp,
                        "`?` hole requires an expected formula annotation (e.g. `have h : <formula> := ?`)",
                    )
                })?;
                let prf = self.record_hole(*sp, label.as_deref(), goal);
                Ok((goal.clone(), prf))
            }
            SProof::By(sp, stmts) => {
                let goal = expected.ok_or_else(|| {
                    SurfaceError::new(
                        *sp,
                        "`by { ... }` block requires an expected goal formula",
                    )
                })?;
                let prf = self.elab_tactic_seq(stmts, goal)?;
                Ok((goal.clone(), prf))
            }
            SProof::Ref(sp, name, args) => {
                if let Some((idx, fm)) = self.lookup_hyp(name) {
                    let mut cur_fm = fm.clone();
                    let mut cur_prf = KProof::Hyp(idx);
                    for arg_stm in args {
                        match cur_fm {
                            KFm::Forall(sig, body) => {
                                let karg = self.elab_tm_check(arg_stm, &sig)?;
                                cur_fm = kfm_subst0(&karg, &body);
                                cur_prf = KProof::ForallE(Box::new(cur_prf), karg);
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    *sp,
                                    format!(
                                        "hypothesis `{}` is not universally quantified (cannot apply term argument)",
                                        name
                                    ),
                                ));
                            }
                        }
                    }
                    if let Some(exp) = expected {
                        if !kfm_eq_erased(&cur_fm, exp) {
                            return Err(SurfaceError::new(
                                *sp,
                                format!("hypothesis `{}` does not match goal", name),
                            ));
                        }
                    }
                    return Ok((cur_fm, cur_prf));
                }
                let thm = match self.thms.get(name) {
                    Some(t) => t,
                    None => {
                        if self.ambiguous_thms.contains(name) {
                            return Err(SurfaceError::new(
                                *sp,
                                format!(
                                    "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                                    name
                                ),
                            ));
                        }
                        return Err(SurfaceError::new(
                            *sp,
                            format!("unbound hypothesis or lemma `{}`", name),
                        ));
                    }
                };
                if args.len() != thm.ctx.len() {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "lemma `{}` expects {} argument(s), got {}",
                            name,
                            thm.ctx.len(),
                            args.len()
                        ),
                    ));
                }
                self.note_fp(thm.exported_footprint);
                self.note_theory(thm.exported_theory);
                let mut elab_args = Vec::with_capacity(args.len());
                for (arg_stm, param_ty) in args.iter().zip(thm.ctx.iter()) {
                    elab_args.push(self.elab_tm_check(arg_stm, param_ty)?);
                }
                let res_fm = kfm_inst_args(&elab_args, &thm.goal);
                if let Some(exp) = expected {
                    if !kfm_eq_erased(&res_fm, exp) {
                        return Err(SurfaceError::new(
                            *sp,
                            format!("lemma `{}` conclusion does not match expected goal", name),
                        ));
                    }
                }
                Ok((res_fm, KProof::Lemma(thm.id, elab_args)))
            }
            SProof::AxCall(sp, raw_name, args) => {
                let ax = self.elab_axiom(*sp, raw_name, args)?;
                let (fm, ax_fp) = check_kaxiom(&self.ctx, &ax)
                    .map_err(|e| SurfaceError::new(*sp, e.message))?;
                self.note_fp(ax_fp);
                if let Some(exp) = expected {
                    if !kfm_eq_erased(&fm, exp) {
                        return Err(SurfaceError::new(
                            *sp,
                            format!("axiom `{}` does not match expected goal", raw_name),
                        ));
                    }
                }
                Ok((fm, KProof::Ax(ax)))
            }
        }
    }

    fn elab_axiom(
        &self,
        sp: Span,
        raw_name: &str,
        args: &[SAxArg],
    ) -> Result<KAxiom, SurfaceError> {
        let nm = raw_name.strip_prefix("ax_").unwrap_or(raw_name);
        let term_at = |i: usize| -> Result<(KTm, Ty), SurfaceError> {
            match args.get(i) {
                Some(SAxArg::Term(t)) => self.elab_tm_infer(t),
                _ => Err(SurfaceError::new(sp, format!("axiom `{}` missing term argument {}", nm, i))),
            }
        };
        let ty_at = |i: usize| -> Result<Ty, SurfaceError> {
            match args.get(i) {
                Some(SAxArg::Type(t)) => self.elab_closed_ty(t),
                _ => Err(SurfaceError::new(sp, format!("axiom `{}` missing type argument {}", nm, i))),
            }
        };
        let ensure_len = |n: usize| -> Result<(), SurfaceError> {
            if args.len() != n {
                Err(SurfaceError::new(
                    sp,
                    format!("axiom `{}` expects {} argument(s), got {}", nm, n, args.len()),
                ))
            } else {
                Ok(())
            }
        };

        match nm {
            "d1_zero" => {
                ensure_len(1)?;
                Ok(KAxiom::D1Zero(term_at(0)?.0))
            }
            "d1_one" => {
                ensure_len(1)?;
                Ok(KAxiom::D1One(term_at(0)?.0))
            }
            "d2_fst" => {
                ensure_len(2)?;
                Ok(KAxiom::D2Fst(term_at(0)?.0, term_at(1)?.0))
            }
            "d2_snd" => {
                ensure_len(2)?;
                Ok(KAxiom::D2Snd(term_at(0)?.0, term_at(1)?.0))
            }
            "d2_eta" => {
                ensure_len(1)?;
                Ok(KAxiom::D2Eta(term_at(0)?.0))
            }
            "d3_beta_l" => {
                ensure_len(4)?;
                let tau = ty_at(0)?;
                let (s, sig) = term_at(1)?;
                let (u_var, u_tm) = match &args[2] {
                    SAxArg::TermBinder(_, v, t) => (v.clone(), t),
                    _ => return Err(SurfaceError::new(sp, "expected binder `x => u`")),
                };
                let (v_var, v_tm) = match &args[3] {
                    SAxArg::TermBinder(_, v, t) => (v.clone(), t),
                    _ => return Err(SurfaceError::new(sp, "expected binder `y => v`")),
                };
                let (ku, _) = self.with_term_binder(u_var, sig).elab_tm_infer(u_tm)?;
                let (kv, _) = self
                    .with_term_binder(v_var, tau.clone())
                    .elab_tm_infer(v_tm)?;
                Ok(KAxiom::D3BetaL(tau, s, ku, kv))
            }
            "d3_beta_r" => {
                ensure_len(4)?;
                let sig = ty_at(0)?;
                let (t, tau) = term_at(1)?;
                let (u_var, u_tm) = match &args[2] {
                    SAxArg::TermBinder(_, v, tm) => (v.clone(), tm),
                    _ => return Err(SurfaceError::new(sp, "expected binder `x => u`")),
                };
                let (v_var, v_tm) = match &args[3] {
                    SAxArg::TermBinder(_, v, tm) => (v.clone(), tm),
                    _ => return Err(SurfaceError::new(sp, "expected binder `y => v`")),
                };
                let (ku, _) = self
                    .with_term_binder(u_var, sig.clone())
                    .elab_tm_infer(u_tm)?;
                let (kv, _) = self.with_term_binder(v_var, tau).elab_tm_infer(v_tm)?;
                Ok(KAxiom::D3BetaR(sig, t, ku, kv))
            }
            "d3_disj" => {
                ensure_len(2)?;
                Ok(KAxiom::D3Disj(term_at(0)?.0, term_at(1)?.0))
            }
            "d3_exhaust" => {
                ensure_len(1)?;
                Ok(KAxiom::D3Exhaust(term_at(0)?.0))
            }
            "d4_beta" => {
                ensure_len(2)?;
                let mu = ty_at(0)?;
                let f = match mu {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            sp,
                            format!("`d4_beta` expects mu type, got `{}`", other),
                        ))
                    }
                };
                let v = match args.get(1) {
                    Some(SAxArg::Term(t)) => self.elab_tm_check(t, &unfold_mu(&f))?,
                    _ => return Err(SurfaceError::new(sp, "missing value argument")),
                };
                Ok(KAxiom::D4Beta(f, v))
            }
            "d4_eta" => {
                ensure_len(1)?;
                Ok(KAxiom::D4Eta(term_at(0)?.0))
            }
            "s1" => {
                ensure_len(1)?;
                Ok(KAxiom::S1(term_at(0)?.0))
            }
            "s2" => {
                ensure_len(3)?;
                Ok(KAxiom::S2(term_at(0)?.0, term_at(1)?.0, term_at(2)?.0))
            }
            "s3_l" => {
                ensure_len(3)?;
                Ok(KAxiom::S3L(ty_at(0)?, term_at(1)?.0, term_at(2)?.0))
            }
            "s3_r" => {
                ensure_len(3)?;
                Ok(KAxiom::S3R(ty_at(0)?, term_at(1)?.0, term_at(2)?.0))
            }
            "s4" => {
                ensure_len(3)?;
                let mu = ty_at(0)?;
                let f = match mu {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            sp,
                            format!("`s4` expects mu type, got `{}`", other),
                        ))
                    }
                };
                let (x, _) = term_at(1)?;
                let z = match args.get(2) {
                    Some(SAxArg::Term(t)) => self.elab_tm_check(t, &unfold_mu(&f))?,
                    _ => return Err(SurfaceError::new(sp, "missing payload argument")),
                };
                Ok(KAxiom::S4(f, x, z))
            }
            "s5_trans" => {
                ensure_len(3)?;
                Ok(KAxiom::S5Trans(
                    term_at(0)?.0,
                    term_at(1)?.0,
                    term_at(2)?.0,
                ))
            }
            "s5_norm_mono" => {
                ensure_len(2)?;
                Ok(KAxiom::S5NormMono(term_at(0)?.0, term_at(1)?.0))
            }
            "add_zero" | "n1_add_zero" => {
                ensure_len(1)?;
                Ok(KAxiom::N1AddZero(term_at(0)?.0))
            }
            "add_succ" | "n1_add_succ" => {
                ensure_len(2)?;
                Ok(KAxiom::N1AddSucc(term_at(0)?.0, term_at(1)?.0))
            }
            "mul_zero" | "n1_mul_zero" => {
                ensure_len(1)?;
                Ok(KAxiom::N1MulZero(term_at(0)?.0))
            }
            "mul_succ" | "n1_mul_succ" => {
                ensure_len(2)?;
                Ok(KAxiom::N1MulSucc(term_at(0)?.0, term_at(1)?.0))
            }
            "n2_unit" => {
                ensure_len(0)?;
                Ok(KAxiom::N2Unit)
            }
            "n2_pair" => {
                ensure_len(2)?;
                Ok(KAxiom::N2Pair(term_at(0)?.0, term_at(1)?.0))
            }
            "n2_inl" => {
                ensure_len(2)?;
                Ok(KAxiom::N2Inl(ty_at(0)?, term_at(1)?.0))
            }
            "n2_inr" => {
                ensure_len(2)?;
                Ok(KAxiom::N2Inr(ty_at(0)?, term_at(1)?.0))
            }
            "n2_in" => {
                ensure_len(2)?;
                let mu = ty_at(0)?;
                let f = match mu {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            sp,
                            format!("`n2_in` expects mu type, got `{}`", other),
                        ))
                    }
                };
                let z = match args.get(1) {
                    Some(SAxArg::Term(t)) => self.elab_tm_check(t, &unfold_mu(&f))?,
                    _ => return Err(SurfaceError::new(sp, "missing payload argument")),
                };
                Ok(KAxiom::N2In(f, z))
            }
            "i1" => {
                ensure_len(5)?;
                let mu = ty_at(0)?;
                let f = match mu {
                    Ty::Mu(f) => *f,
                    other => {
                        return Err(SurfaceError::new(
                            sp,
                            format!("`i1` expects mu type, got `{}`", other),
                        ))
                    }
                };
                let sig = ty_at(1)?;
                let v = match args.get(2) {
                    Some(SAxArg::Term(t)) => self.elab_tm_check(t, &unfold_mu(&f))?,
                    _ => return Err(SurfaceError::new(sp, "missing `v` argument")),
                };
                let (z_var, step_tm) = match &args[3] {
                    SAxArg::TermBinder(_, z, t) => (z.clone(), t),
                    _ => return Err(SurfaceError::new(sp, "expected `z => step` binder")),
                };
                let step = self
                    .with_term_binder(z_var, ty_subst0(&sig, &f))
                    .elab_tm_check(step_tm, &sig)?;
                let b = term_at(4)?.0;
                Ok(KAxiom::I1(f, sig, v, step, b))
            }
            "sub_ind" => {
                ensure_len(4)?;
                let mode = match &args[0] {
                    SAxArg::ModeOrNat(msp, s) => match s.as_str() {
                        "intuitionistic" | "Intuitionistic" | "i" => Mode::Intuitionistic,
                        "classical" | "Classical" | "c" => Mode::Classical,
                        _ => {
                            return Err(SurfaceError::new(
                                *msp,
                                format!("unknown mode `{}`", s),
                            ))
                        }
                    },
                    _ => return Err(SurfaceError::new(sp, "expected mode")),
                };
                let tau = ty_at(1)?;
                let u = term_at(2)?.0;
                let (x_var, phi_sf) = match &args[3] {
                    SAxArg::FmBinder(_, v, f) => (v.clone(), f),
                    _ => return Err(SurfaceError::new(sp, "expected `x => phi` binder")),
                };
                let phi = self.with_term_binder(x_var, tau.clone()).elab_fm(phi_sf)?;
                Ok(KAxiom::SubInd(mode, tau, u, phi))
            }
            "isi2_ind" | "si2_ind" => {
                ensure_len(4)?;
                let tier = match &args[0] {
                    SAxArg::ModeOrNat(tsp, s) => s.parse::<usize>().map_err(|_| {
                        SurfaceError::new(*tsp, "expected integer tier index")
                    })?,
                    _ => return Err(SurfaceError::new(sp, "expected tier index")),
                };
                let tau = ty_at(1)?;
                let u = term_at(2)?.0;
                let (x_var, phi_sf) = match &args[3] {
                    SAxArg::FmBinder(_, v, f) => (v.clone(), f),
                    _ => return Err(SurfaceError::new(sp, "expected `x => phi` binder")),
                };
                let phi = self.with_term_binder(x_var, tau.clone()).elab_fm(phi_sf)?;
                if nm == "isi2_ind" {
                    Ok(KAxiom::ISi2Ind(tier, tau, u, phi))
                } else {
                    Ok(KAxiom::Si2Ind(tier, tau, u, phi))
                }
            }
            _ => Err(SurfaceError::new(
                sp,
                format!("unknown kernel axiom `{}`", raw_name),
            )),
        }
    }

    fn elab_tactic_seq(&self, stmts: &[STactic], goal: &KFm) -> Result<KProof, SurfaceError> {
        let Some((first, rest)) = stmts.split_first() else {
            return Err(SurfaceError::new(
                Span::zero(),
                format!(
                    "incomplete proof block; remaining goal: {}",
                    pretty_kfm_with_abbrevs(&self.var_names, goal, self.abbrevs)
                ),
            ));
        };

        let sp = first.span();
        if !matches!(first, STactic::Hole(..)) {
            self.record_tactic_state(sp, tactic_head_name(first), goal);
        }
        let ensure_terminal = |name: &str| -> Result<(), SurfaceError> {
            if !rest.is_empty() {
                Err(SurfaceError::new(
                    rest[0].span(),
                    format!("unexpected tactic after `{}`", name),
                ))
            } else {
                Ok(())
            }
        };

        match first {
            STactic::Intro(_, vars) => {
                // Build chained intro across multiple names cleanly
                fn go_intro(
                    env: &ProofEnv<'_>,
                    vars: &[String],
                    rest: &[STactic],
                    goal: &KFm,
                    sp: Span,
                ) -> Result<KProof, SurfaceError> {
                    if let Some((v, vs)) = vars.split_first() {
                        match goal {
                            KFm::Forall(sig, body) => {
                                let next_env = env.with_term_binder(v.clone(), sig.clone());
                                let sub = go_intro(&next_env, vs, rest, body, sp)?;
                                Ok(KProof::ForallI(sig.clone(), Box::new(sub)))
                            }
                            KFm::Imp(ante, cons) => {
                                let next_env = env.with_hyp(v.clone(), (**ante).clone());
                                let sub = go_intro(&next_env, vs, rest, cons, sp)?;
                                Ok(KProof::ImpI((**ante).clone(), Box::new(sub)))
                            }
                            _ => Err(SurfaceError::new(
                                sp,
                                format!("`intro {}` expects `forall` or `->` goal", v),
                            )),
                        }
                    } else {
                        env.elab_tactic_seq(rest, goal)
                    }
                }
                go_intro(self, vars, rest, goal, sp)
            }
            STactic::BIntro(_, v, h) => match goal {
                KFm::Forall(sig, inner) => match inner.as_ref() {
                    KFm::Imp(guard, body) => {
                        let env1 = self.with_term_binder(v.clone(), sig.clone());
                        let env2 = env1.with_hyp(h.clone(), (**guard).clone());
                        let sub = env2.elab_tactic_seq(rest, body)?;
                        Ok(KProof::ForallI(
                            sig.clone(),
                            Box::new(KProof::ImpI((**guard).clone(), Box::new(sub))),
                        ))
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`bintro` expects bounded `forall (x : T <= u), phi` goal",
                    )),
                },
                _ => Err(SurfaceError::new(
                    sp,
                    "`bintro` expects bounded `forall` goal",
                )),
            },
            STactic::Have(_, name, sf, sprf) => {
                let fm = self.elab_fm(sf)?;
                self.check_closed_kfm(sf.span(), &fm)?;
                let (_, p_lem) = self.elab_proof(sprf, Some(&fm))?;
                let next_env = self.with_hyp(name.clone(), fm.clone());
                let p_body = next_env.elab_tactic_seq(rest, goal)?;
                Ok(KProof::ImpE(
                    Box::new(KProof::ImpI(fm, Box::new(p_body))),
                    Box::new(p_lem),
                ))
            }
            STactic::Rw(_, forward, sprf) => {
                let (sig, s, t, p_eq) = self.elab_rw_eq_for_goal(sp, *forward, sprf, goal)?;
                let (pat, repl) = if *forward { (&s, &t) } else { (&t, &s) };
                let (motive, count) = abstract_term_in_fm(goal, pat, 0);
                if count == 0 {
                    return Err(SurfaceError::new(
                        sp,
                        "rw: pattern does not occur in goal",
                    ));
                }
                let next_goal = kfm_subst0(repl, &motive);
                let p_after = self.elab_tactic_seq(rest, &next_goal)?;
                build_rw_step(goal, &sig, &s, &t, *forward, p_eq, p_after)
                    .map_err(|msg| SurfaceError::new(sp, msg))
            }
            STactic::Simp(_, items) => {
                if items.is_empty() && !matches!(goal, KFm::Eq(..) | KFm::Sub(..)) {
                    return Err(SurfaceError::new(
                        sp,
                        "`simp` expects an equality goal `lhs = rhs` or substructure goal `lhs <= rhs`",
                    ));
                }

                // Expand bare `rec def` names into their synthesized equation lemmas.
                let mut expanded: Vec<(bool, SProof)> = Vec::new();
                for item in items {
                    if let SProof::Ref(isp, name, args) = &item.proof {
                        if args.is_empty()
                            && !self.thms.contains_key(name)
                            && self.lookup_hyp(name).is_none()
                        {
                            let eq_suffixes = ["_zero", "_succ", "_nil", "_cons", "_leaf", "_node"];
                            let mut found = Vec::new();
                            for suf in eq_suffixes {
                                let cand = format!("{}{}", name, suf);
                                if self.thms.contains_key(&cand) {
                                    found.push(SProof::Ref(*isp, cand, Vec::new()));
                                }
                            }
                            if !found.is_empty() {
                                for f in found {
                                    expanded.push((!item.reverse, f));
                                }
                                continue;
                            }
                        }
                    }
                    // Validate unknown names up front so typos fail loudly.
                    if let SProof::Ref(isp, name, _) = &item.proof {
                        if !self.thms.contains_key(name) && self.lookup_hyp(name).is_none() {
                            if self.ambiguous_thms.contains(name) {
                                return Err(SurfaceError::new(
                                    *isp,
                                    format!(
                                        "ambiguous reference `{}` (imported from multiple modules; use qualified name)",
                                        name
                                    ),
                                ));
                            }
                            return Err(SurfaceError::new(
                                *isp,
                                format!("simp: unknown lemma or hypothesis `{}`", name),
                            ));
                        }
                    }
                    expanded.push((!item.reverse, item.proof.clone()));
                }

                let mut cur_goal = goal.clone();
                let mut wraps: Vec<KProofWrap> = Vec::new();

                let reduce_step =
                    |env: &ProofEnv<'_>, g: &KFm, wraps: &mut Vec<KProofWrap>| -> Result<KFm, SurfaceError> {
                        match g {
                            KFm::Eq(sig, lhs, rhs) => {
                                let (lhs_nf, p_l) = reduce_term_eq_d1(&env.ctx, lhs, 64)
                                    .map_err(|e| SurfaceError::new(sp, e))?;
                                let (rhs_nf, p_r) = reduce_term_eq_d1(&env.ctx, rhs, 64)
                                    .map_err(|e| SurfaceError::new(sp, e))?;
                                let l_chg = !ktm_eq_erased(lhs, &lhs_nf);
                                let r_chg = !ktm_eq_erased(rhs, &rhs_nf);
                                if l_chg || r_chg {
                                    wraps.push(Box::new(move |p_mid| {
                                        let mut acc = if l_chg {
                                            KProof::EqTrans(Box::new(p_l), Box::new(p_mid))
                                        } else {
                                            p_mid
                                        };
                                        if r_chg {
                                            acc = KProof::EqTrans(
                                                Box::new(acc),
                                                Box::new(KProof::EqSym(Box::new(p_r))),
                                            );
                                        }
                                        acc
                                    }));
                                }
                                Ok(KFm::Eq(sig.clone(), lhs_nf, rhs_nf))
                            }
                            KFm::Sub(sig, tau, lhs, rhs) => {
                                let (lhs_nf, p_l) = reduce_term_eq_d1(&env.ctx, lhs, 64)
                                    .map_err(|e| SurfaceError::new(sp, e))?;
                                let (rhs_nf, p_r) = reduce_term_eq_d1(&env.ctx, rhs, 64)
                                    .map_err(|e| SurfaceError::new(sp, e))?;
                                let l_chg = !ktm_eq_erased(lhs, &lhs_nf);
                                let r_chg = !ktm_eq_erased(rhs, &rhs_nf);
                                if l_chg || r_chg {
                                    let sig_c = sig.clone();
                                    let tau_c = tau.clone();
                                    let lhs_nf_c = lhs_nf.clone();
                                    let rhs_c = rhs.clone();
                                    wraps.push(Box::new(move |mut acc| {
                                        if r_chg {
                                            let m_r = KFm::Sub(
                                                sig_c.clone(),
                                                tau_c.clone(),
                                                ktm_shift(&lhs_nf_c),
                                                KTm::Var(0),
                                            );
                                            acc = KProof::EqE(
                                                m_r,
                                                Box::new(KProof::EqSym(Box::new(p_r))),
                                                Box::new(acc),
                                            );
                                        }
                                        if l_chg {
                                            let m_l = KFm::Sub(
                                                sig_c,
                                                tau_c,
                                                KTm::Var(0),
                                                ktm_shift(&rhs_c),
                                            );
                                            acc = KProof::EqE(
                                                m_l,
                                                Box::new(KProof::EqSym(Box::new(p_l))),
                                                Box::new(acc),
                                            );
                                        }
                                        acc
                                    }));
                                }
                                Ok(KFm::Sub(sig.clone(), tau.clone(), lhs_nf, rhs_nf))
                            }
                            other => Ok(other.clone()),
                        }
                    };

                if expanded.is_empty() {
                    cur_goal = reduce_step(self, &cur_goal, &mut wraps)?;
                } else {
                    for _outer in 0..8 {
                        for _round in 0..48 {
                            let mut progressed = false;
                            for (forward, sprf) in &expanded {
                                let saved_fp = self.used_fp.get();
                                let saved_th = self.used_theory.get();
                                let saved_holes = self.holes.borrow().len();
                                let Ok((sig, s, t, p_eq)) =
                                    self.elab_rw_eq_for_goal(sp, *forward, sprf, &cur_goal)
                                else {
                                    self.used_fp.set(saved_fp);
                                    self.used_theory.set(saved_th);
                                    self.holes.borrow_mut().truncate(saved_holes);
                                    continue;
                                };
                                let (pat, repl) = if *forward { (&s, &t) } else { (&t, &s) };
                                if ktm_eq_erased(pat, repl) {
                                    self.used_fp.set(saved_fp);
                                    self.used_theory.set(saved_th);
                                    self.holes.borrow_mut().truncate(saved_holes);
                                    continue;
                                }
                                let (motive, count) = abstract_term_in_fm(&cur_goal, pat, 0);
                                if count == 0 {
                                    self.used_fp.set(saved_fp);
                                    self.used_theory.set(saved_th);
                                    self.holes.borrow_mut().truncate(saved_holes);
                                    continue;
                                }
                                let next_goal = kfm_subst0(repl, &motive);
                                if kfm_eq_erased(&cur_goal, &next_goal) {
                                    self.used_fp.set(saved_fp);
                                    self.used_theory.set(saved_th);
                                    self.holes.borrow_mut().truncate(saved_holes);
                                    continue;
                                }
                                let prev_goal = cur_goal.clone();
                                let fwd = *forward;
                                wraps.push(Box::new(move |p_after| {
                                    build_rw_step(&prev_goal, &sig, &s, &t, fwd, p_eq, p_after)
                                        .expect("build_rw_step verified match in simp")
                                }));
                                cur_goal = next_goal;
                                progressed = true;
                                break;
                            }
                            if !progressed {
                                break;
                            }
                        }
                        let reduced_goal = reduce_step(self, &cur_goal, &mut wraps)?;
                        let did_reduce = !kfm_eq_erased(&cur_goal, &reduced_goal);
                        cur_goal = reduced_goal;
                        if !did_reduce {
                            break;
                        }
                    }
                }

                let mut acc = if rest.is_empty() {
                    match &cur_goal {
                        KFm::Eq(_, a, b) if ktm_eq_erased(a, b) => KProof::EqI(a.clone()),
                        KFm::Sub(s, t, a, b) if s == t && ktm_eq_erased(a, b) => {
                            prove_sub_refl(&self.ctx, a).map_err(|e| SurfaceError::new(sp, e))?
                        }
                        _ => {
                            return Err(SurfaceError::new(
                                sp,
                                format!(
                                    "incomplete proof block; remaining goal: {}",
                                    pretty_kfm_with_abbrevs(&self.var_names, &cur_goal, self.abbrevs)
                                ),
                            ));
                        }
                    }
                } else {
                    self.elab_tactic_seq(rest, &cur_goal)?
                };
                for w in wraps.into_iter().rev() {
                    acc = w(acc);
                }
                Ok(acc)
            }
            STactic::N1Ring(_) => {
                ensure_terminal("n1_ring")?;
                match goal {
                    KFm::Eq(sig, lhs, rhs) if *sig == ty_n1() => {
                        prove_n1_ring_raw(&self.ctx, lhs, rhs).map_err(|e| SurfaceError::new(sp, e))
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`n1_ring` expects an equality goal of sort `N1`",
                    )),
                }
            }
            STactic::N1Linarith(_) => {
                ensure_terminal("n1_linarith")?;
                prove_n1_linarith_raw(&self.ctx, &self.hyp_fms, goal)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::SubAuto(_) => {
                ensure_terminal("sub_auto")?;
                prove_sub_auto_raw(&self.ctx, &self.hyp_fms, goal)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::Contradiction(_) => {
                ensure_terminal("contradiction")?;
                prove_contradiction_raw(&self.ctx, &self.hyp_fms, goal)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::Decide(_) => {
                ensure_terminal("decide")?;
                prove_ground_decide(&self.ctx, goal).map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::Delta0Lem(_) => {
                ensure_terminal("delta0_lem")?;
                let (phi, neg_phi) = match goal {
                    KFm::Or(l, r) => match r.as_ref() {
                        KFm::Imp(l2, bot) if matches!(bot.as_ref(), KFm::Bot) => {
                            if !kfm_eq_erased(l, l2) {
                                return Err(SurfaceError::new(
                                    sp,
                                    "`delta0_lem` expects goal `phi \\/ ~phi` with identical `phi`",
                                ));
                            }
                            (l.as_ref(), r.as_ref())
                        }
                        _ => {
                            return Err(SurfaceError::new(
                                sp,
                                "`delta0_lem` expects goal of shape `phi \\/ ~phi`",
                            ))
                        }
                    },
                    _ => {
                        return Err(SurfaceError::new(
                            sp,
                            "`delta0_lem` expects goal of shape `phi \\/ ~phi`",
                        ))
                    }
                };
                let _ = neg_phi;
                let prf = prove_delta0_lem(&self.ctx, phi).map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(Footprint::mu_ipv());
                Ok(prf)
            }
            STactic::UnfoldIter(_, bnd_tacs) => match goal {
                KFm::Eq(sig, lhs, rhs) => {
                    fn extract_iter_in(tm: &KTm) -> Option<(&Ty, &Ty, &KTm, &KTm, &KTm)> {
                        if let KTm::Iter {
                            f_body,
                            target_ty,
                            scrut,
                            step,
                            bound,
                        } = tm
                        {
                            if let KTm::In(_, v) = scrut.as_ref() {
                                return Some((f_body, target_ty, v.as_ref(), step.as_ref(), bound.as_ref()));
                            }
                        }
                        None
                    }
                    let (on_lhs, (f_body, target_ty, v, step, bound)) =
                        if let Some(parts) = extract_iter_in(lhs) {
                            (true, parts)
                        } else if let Some(parts) = extract_iter_in(rhs) {
                            (false, parts)
                        } else {
                            return Err(SurfaceError::new(
                                sp,
                                "`unfold_iter` expects `iter(... in(v) ..., ...) = rhs` or symmetric",
                            ));
                        };
                    let ax = KAxiom::I1(
                        f_body.clone(),
                        target_ty.clone(),
                        v.clone(),
                        step.clone(),
                        bound.clone(),
                    );
                    let (ax_fm, _) = check_kaxiom(&self.ctx, &ax)
                        .map_err(|e| SurfaceError::new(sp, e.message))?;
                    let (guard_fm, cand) = match ax_fm {
                        KFm::Imp(g, eq_f) => match *eq_f {
                            KFm::Eq(_, _, c) => (*g, c),
                            _ => unreachable!(),
                        },
                        _ => unreachable!(),
                    };
                    let p_bnd = if bnd_tacs.is_empty() {
                        if is_mu_free(target_ty) {
                            prove_remark_4_6_i1_guard_raw(
                                &self.ctx,
                                &self.hyp_fms,
                                f_body,
                                target_ty,
                                v,
                                step,
                                bound,
                            )
                            .map_err(|e| SurfaceError::new(sp, e))?
                        } else {
                            prove_n1_linarith_raw(&self.ctx, &self.hyp_fms, &guard_fm)
                                .map_err(|e| SurfaceError::new(sp, e))?
                        }
                    } else {
                        self.elab_tactic_seq(bnd_tacs, &guard_fm)?
                    };
                    let p_unf = KProof::ImpE(Box::new(KProof::Ax(ax)), Box::new(p_bnd));
                    if on_lhs {
                        if rest.is_empty() && ktm_eq_erased(&cand, rhs) {
                            Ok(p_unf)
                        } else {
                            let p_rest = self.elab_tactic_seq(
                                rest,
                                &KFm::Eq(sig.clone(), cand, rhs.clone()),
                            )?;
                            Ok(KProof::EqTrans(Box::new(p_unf), Box::new(p_rest)))
                        }
                    } else if rest.is_empty() && ktm_eq_erased(lhs, &cand) {
                        Ok(KProof::EqSym(Box::new(p_unf)))
                    } else {
                        let p_rest = self.elab_tactic_seq(
                            rest,
                            &KFm::Eq(sig.clone(), lhs.clone(), cand),
                        )?;
                        Ok(KProof::EqTrans(
                            Box::new(p_rest),
                            Box::new(KProof::EqSym(Box::new(p_unf))),
                        ))
                    }
                }
                _ => Err(SurfaceError::new(
                    sp,
                    "`unfold_iter` expects an equality goal involving `iter(...)`",
                )),
            },
            STactic::Hole(hsp, label) => {
                ensure_terminal("`?` hole")?;
                Ok(self.record_hole(*hsp, label.as_deref(), goal))
            }
            STactic::Sym(_) => match goal {
                KFm::Eq(sig, a, b) => {
                    let rev = self.elab_tactic_seq(rest, &KFm::Eq(sig.clone(), b.clone(), a.clone()))?;
                    Ok(KProof::EqSym(Box::new(rev)))
                }
                _ => Err(SurfaceError::new(sp, "`sym` expects an equality goal")),
            },
            STactic::Left(_) => match goal {
                KFm::Or(a, b) => {
                    let sub = self.elab_tactic_seq(rest, a)?;
                    Ok(KProof::OrI1(Box::new(sub), (**b).clone()))
                }
                _ => Err(SurfaceError::new(sp, "`left` expects a disjunction goal")),
            },
            STactic::Right(_) => match goal {
                KFm::Or(a, b) => {
                    let sub = self.elab_tactic_seq(rest, b)?;
                    Ok(KProof::OrI2((**a).clone(), Box::new(sub)))
                }
                _ => Err(SurfaceError::new(sp, "`right` expects a disjunction goal")),
            },
            STactic::Exfalso(_) => {
                let bot_prf = self.elab_tactic_seq(rest, &KFm::Bot)?;
                Ok(KProof::BotE(goal.clone(), Box::new(bot_prf)))
            }
            STactic::Exists(_, w_stm) => match goal {
                KFm::Exists(sig, body) => {
                    let kw = self.elab_tm_check(w_stm, sig)?;
                    let next_goal = kfm_subst0(&kw, body);
                    let p_sub = self.elab_tactic_seq(rest, &next_goal)?;
                    Ok(KProof::ExistsI(
                        sig.clone(),
                        (**body).clone(),
                        kw,
                        Box::new(p_sub),
                    ))
                }
                _ => Err(SurfaceError::new(sp, "`exists` expects existential goal")),
            },
            STactic::Exact(_, sprf) => {
                ensure_terminal("exact")?;
                let (_, prf) = self.elab_proof(sprf, Some(goal))?;
                Ok(prf)
            }
            STactic::Assumption(_) => {
                ensure_terminal("assumption")?;
                for (idx, hfm) in self.hyp_fms.iter().enumerate() {
                    if kfm_eq_erased(hfm, goal) {
                        return Ok(KProof::Hyp(idx));
                    }
                }
                Err(SurfaceError::new(
                    sp,
                    "assumption: no hypothesis matches current goal",
                ))
            }
            STactic::Trivial(_) => {
                ensure_terminal("trivial")?;
                if matches!(goal, KFm::Top) {
                    return Ok(KProof::TopI);
                }
                for (idx, hfm) in self.hyp_fms.iter().enumerate() {
                    if kfm_eq_erased(hfm, goal) {
                        return Ok(KProof::Hyp(idx));
                    }
                }
                match goal {
                    KFm::Eq(_, a, b) if ktm_eq_erased(a, b) => Ok(KProof::EqI(a.clone())),
                    KFm::Sub(s, t, a, b) if s == t && ktm_eq_erased(a, b) => {
                        prove_sub_refl(&self.ctx, a).map_err(|e| SurfaceError::new(sp, e))
                    }
                    _ => Err(SurfaceError::new(sp, "`trivial` could not solve goal")),
                }
            }
            STactic::Refl(_) => {
                ensure_terminal("refl")?;
                match goal {
                    KFm::Eq(_, a, b) => {
                        if ktm_eq_erased(a, b) {
                            Ok(KProof::EqI(a.clone()))
                        } else {
                            Err(SurfaceError::new(sp, "refl: equation sides are not syntactically equal"))
                        }
                    }
                    KFm::Sub(s, t, a, b) => {
                        if s == t && ktm_eq_erased(a, b) {
                            prove_sub_refl(&self.ctx, a).map_err(|e| SurfaceError::new(sp, e))
                        } else {
                            Err(SurfaceError::new(sp, "refl: substructure sides or sorts differ"))
                        }
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`refl` expects equality `t = t` or substructure `t <= t`",
                    )),
                }
            }
            STactic::SimpEq(_) => {
                ensure_terminal("simp_eq")?;
                match goal {
                    KFm::Eq(_, lhs, rhs) => {
                        let (lhs_nf, p_l) = reduce_term_eq_d1(&self.ctx, lhs, 64)
                            .map_err(|e| SurfaceError::new(sp, e))?;
                        let (rhs_nf, p_r) = reduce_term_eq_d1(&self.ctx, rhs, 64)
                            .map_err(|e| SurfaceError::new(sp, e))?;
                        if !ktm_eq_erased(&lhs_nf, &rhs_nf) {
                            return Err(SurfaceError::new(
                                sp,
                                format!(
                                    "simp_eq: normal forms differ (`{}` vs `{}`)",
                                    pretty_ktm_with_abbrevs(&self.var_names, &lhs_nf, self.abbrevs),
                                    pretty_ktm_with_abbrevs(&self.var_names, &rhs_nf, self.abbrevs)
                                ),
                            ));
                        }
                        if ktm_eq_erased(lhs, &lhs_nf) && ktm_eq_erased(rhs, &rhs_nf) {
                            Ok(KProof::EqI(lhs.clone()))
                        } else if ktm_eq_erased(rhs, &rhs_nf) {
                            Ok(p_l)
                        } else if ktm_eq_erased(lhs, &lhs_nf) {
                            Ok(KProof::EqSym(Box::new(p_r)))
                        } else {
                            Ok(KProof::EqTrans(
                                Box::new(p_l),
                                Box::new(KProof::EqSym(Box::new(p_r))),
                            ))
                        }
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`simp_eq` expects an equality goal `lhs = rhs`",
                    )),
                }
            }
            STactic::Cong {
                var,
                var_ty,
                template,
                eq_proof,
                ..
            } => {
                ensure_terminal("cong")?;
                let (rho, lhs, rhs) = match goal {
                    KFm::Eq(r, l, r_tm) => (r, l, r_tm),
                    _ => {
                        return Err(SurfaceError::new(
                            sp,
                            "`cong` expects an equality goal",
                        ))
                    }
                };
                let (eq_fm, p_eq) = self.elab_proof(eq_proof, None)?;
                let (sig, s, t) = match eq_fm {
                    KFm::Eq(sig, s, t) => (sig, s, t),
                    _ => {
                        return Err(SurfaceError::new(
                            eq_proof.span(),
                            "`cong` proof argument must be an equality `s = t`",
                        ))
                    }
                };
                if let Some(v_sty) = var_ty {
                    let v_ty = self.elab_closed_ty(v_sty)?;
                    if v_ty != sig {
                        return Err(SurfaceError::new(
                            v_sty.span(),
                            format!("cong binder sort mismatch: expected `{}`, got `{}`", sig, v_ty),
                        ));
                    }
                }
                let inner_env = self.with_term_binder(var.clone(), sig);
                let tmpl = inner_env.elab_tm_check(template, rho)?;
                let exp_l = ktm_subst0(&s, &tmpl);
                let exp_r = ktm_subst0(&t, &tmpl);
                if !ktm_eq_erased(&exp_l, lhs) || !ktm_eq_erased(&exp_r, rhs) {
                    return Err(SurfaceError::new(
                        sp,
                        "cong: instantiated template does not match goal sides",
                    ));
                }
                prove_cong(&self.ctx, &tmpl, &s, &t, p_eq).map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::Trans(_, mid_stm, left_tacs, right_tacs) => {
                ensure_terminal("trans")?;
                match goal {
                    KFm::Eq(sig, a, c) => {
                        let b = self.elab_tm_check(mid_stm, sig)?;
                        let p1 = self.elab_tactic_seq(
                            left_tacs,
                            &KFm::Eq(sig.clone(), a.clone(), b.clone()),
                        )?;
                        let p2 = self.elab_tactic_seq(
                            right_tacs,
                            &KFm::Eq(sig.clone(), b, c.clone()),
                        )?;
                        Ok(KProof::EqTrans(Box::new(p1), Box::new(p2)))
                    }
                    _ => Err(SurfaceError::new(sp, "`trans` expects equality goal")),
                }
            }
            STactic::TransSub(_, mid_stm, left_tacs, right_tacs) => {
                ensure_terminal("trans_sub")?;
                match goal {
                    KFm::Sub(sig, tau, x, z) => {
                        let (y, rho) = self.elab_tm_infer(mid_stm)?;
                        let p1 = self.elab_tactic_seq(
                            left_tacs,
                            &KFm::Sub(sig.clone(), rho.clone(), x.clone(), y.clone()),
                        )?;
                        let p2 = self.elab_tactic_seq(
                            right_tacs,
                            &KFm::Sub(rho, tau.clone(), y.clone(), z.clone()),
                        )?;
                        Ok(KProof::ImpE(
                            Box::new(KProof::Ax(KAxiom::S5Trans(
                                x.clone(),
                                y,
                                z.clone(),
                            ))),
                            Box::new(KProof::AndI(Box::new(p1), Box::new(p2))),
                        ))
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`trans_sub` expects substructure goal `x <= z`",
                    )),
                }
            }
            STactic::Split(_, t1, t2) => {
                ensure_terminal("split")?;
                match goal {
                    KFm::And(a, b) => {
                        let p1 = self.elab_tactic_seq(t1, a)?;
                        let p2 = self.elab_tactic_seq(t2, b)?;
                        Ok(KProof::AndI(Box::new(p1), Box::new(p2)))
                    }
                    _ => Err(SurfaceError::new(
                        sp,
                        "`split` expects conjunction `/\\` or bi-implication `<->` goal",
                    )),
                }
            }
            STactic::BExists(_, w_stm, bnd_tacs, body_tacs) => {
                ensure_terminal("bexists")?;
                match goal {
                    KFm::Exists(sig, inner) => match inner.as_ref() {
                        KFm::And(guard, body) => {
                            let kw = self.elab_tm_check(w_stm, sig)?;
                            let gw = kfm_subst0(&kw, guard);
                            let bw = kfm_subst0(&kw, body);
                            let pg = self.elab_tactic_seq(bnd_tacs, &gw)?;
                            let pb = self.elab_tactic_seq(body_tacs, &bw)?;
                            Ok(KProof::ExistsI(
                                sig.clone(),
                                (**inner).clone(),
                                kw,
                                Box::new(KProof::AndI(Box::new(pg), Box::new(pb))),
                            ))
                        }
                        _ => Err(SurfaceError::new(
                            sp,
                            "`bexists` expects bounded existential goal `exists (x : T <= u), phi`",
                        )),
                    },
                    _ => Err(SurfaceError::new(
                        sp,
                        "`bexists` expects bounded existential goal",
                    )),
                }
            }
            STactic::Apply(_, sprf, arg_blocks) => {
                ensure_terminal("apply")?;
                let (mut cur_prf, sub_goals) = if self.sproof_needs_unif(sprf) {
                    let plan = self.elab_unif_plan(sprf)?;
                    let arity = plan.param_tys.len();
                    let try_peel_unif = |mut cur_fm: KFm,
                                         proj: u8|
                     -> Option<(Vec<KTm>, Vec<KFm>)> {
                        let mut pat_subs = Vec::with_capacity(arg_blocks.len());
                        for _ in arg_blocks {
                            match cur_fm {
                                KFm::Imp(ante, cons) => {
                                    pat_subs.push(*ante);
                                    cur_fm = *cons;
                                }
                                _ => return None,
                            }
                        }
                        let mut try_slots = plan.slots.clone();
                        if !match_kfm_pattern(&cur_fm, goal, arity, 0, &mut try_slots) {
                            return None;
                        }
                        let args = plan.finalize_args(sp, &self.ctx, &try_slots).ok()?;
                        let inst_fm = |f: &KFm| -> KFm {
                            kfm_subst(f, &|i| {
                                if i < arity {
                                    args[i].clone()
                                } else {
                                    KTm::Var(i - arity)
                                }
                            })
                        };
                        let concl = inst_fm(&cur_fm);
                        if !kfm_eq_erased(&concl, goal) {
                            return None;
                        }
                        let _ = proj;
                        let subs: Vec<KFm> = pat_subs.iter().map(inst_fm).collect();
                        Some((args, subs))
                    };
                    if let Some((args, subs)) = try_peel_unif(plan.pat_fm.clone(), 0) {
                        (plan.build_proof(self, args), subs)
                    } else if let KFm::And(l, r) = plan.pat_fm.clone() {
                        if let Some((args, subs)) = try_peel_unif(*l, 1) {
                            (KProof::AndE1(Box::new(plan.build_proof(self, args))), subs)
                        } else if let Some((args, subs)) = try_peel_unif(*r, 2) {
                            (KProof::AndE2(Box::new(plan.build_proof(self, args))), subs)
                        } else {
                            return Err(SurfaceError::new(
                                sp,
                                format!(
                                    "`apply {}` does not match goal `{}`",
                                    plan.name,
                                    pretty_kfm_with_abbrevs(&self.var_names, goal, self.abbrevs)
                                ),
                            ));
                        }
                    } else {
                        return Err(SurfaceError::new(
                            sp,
                            format!(
                                "`apply {}` does not match goal `{}` with given argument blocks",
                                plan.name,
                                pretty_kfm_with_abbrevs(&self.var_names, goal, self.abbrevs)
                            ),
                        ));
                    }
                } else {
                    let (orig_fm, orig_prf) = self.elab_proof(sprf, None)?;
                    let try_peel = |mut cur_fm: KFm, cur_prf: KProof| -> Option<(KProof, Vec<KFm>)> {
                        let mut sub_goals = Vec::with_capacity(arg_blocks.len());
                        for _ in arg_blocks {
                            match cur_fm {
                                KFm::Imp(ante, cons) => {
                                    sub_goals.push(*ante);
                                    cur_fm = *cons;
                                }
                                _ => return None,
                            }
                        }
                        if kfm_eq_erased(&cur_fm, goal) {
                            Some((cur_prf, sub_goals))
                        } else {
                            None
                        }
                    };
                    if let Some(res) = try_peel(orig_fm.clone(), orig_prf.clone()) {
                        res
                    } else if let KFm::And(l, r) = orig_fm {
                        if let Some(res) =
                            try_peel(*l, KProof::AndE1(Box::new(orig_prf.clone())))
                        {
                            res
                        } else if let Some(res) =
                            try_peel(*r, KProof::AndE2(Box::new(orig_prf)))
                        {
                            res
                        } else {
                            return Err(SurfaceError::new(
                                sp,
                                "`apply` lemma/biconditional does not match goal",
                            ));
                        }
                    } else {
                        return Err(SurfaceError::new(
                            sp,
                            "`apply` lemma does not match goal with given argument blocks",
                        ));
                    }
                };
                for (blk, sg) in arg_blocks.iter().zip(sub_goals.iter()) {
                    let arg_prf = self.elab_tactic_seq(blk, sg)?;
                    cur_prf = KProof::ImpE(Box::new(cur_prf), Box::new(arg_prf));
                }
                Ok(cur_prf)
            }
            STactic::CasesAnd {
                scrut,
                h1,
                h2,
                body,
                ..
            } => {
                ensure_terminal("cases_and")?;
                let (and_fm, p_and) = self.elab_proof(scrut, None)?;
                let (a, b) = match and_fm {
                    KFm::And(a, b) => (*a, *b),
                    _ => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            "`cases_and` expects conjunction or biconditional proof",
                        ))
                    }
                };
                let full_and = KFm::And(Box::new(a.clone()), Box::new(b.clone()));
                let env_s = self.with_hyp("__and_scrut".to_string(), full_and.clone());
                let env_1 = env_s.with_hyp(h1.clone(), a.clone());
                let env_2 = env_1.with_hyp(h2.clone(), b.clone());
                let p_body = env_2.elab_tactic_seq(body, goal)?;
                Ok(KProof::ImpE(
                    Box::new(KProof::ImpI(
                        full_and,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::ImpI(
                                a,
                                Box::new(KProof::ImpE(
                                    Box::new(KProof::ImpI(b, Box::new(p_body))),
                                    Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                                )),
                            )),
                            Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                        )),
                    )),
                    Box::new(p_and),
                ))
            }
            STactic::CasesOr {
                scrut,
                l_hyp,
                l_tacs,
                r_hyp,
                r_tacs,
                ..
            } => {
                ensure_terminal("cases_or")?;
                let (or_fm, p_or) = self.elab_proof(scrut, None)?;
                let (a, b) = match or_fm {
                    KFm::Or(a, b) => (*a, *b),
                    _ => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            "`cases_or` expects disjunction proof",
                        ))
                    }
                };
                let pl = self.with_hyp(l_hyp.clone(), a).elab_tactic_seq(l_tacs, goal)?;
                let pr = self.with_hyp(r_hyp.clone(), b).elab_tactic_seq(r_tacs, goal)?;
                Ok(KProof::OrE(Box::new(p_or), Box::new(pl), Box::new(pr)))
            }
            STactic::CasesExists {
                scrut,
                var,
                hyp,
                body,
                ..
            } => {
                ensure_terminal("cases_exists")?;
                let (ex_fm, p_ex) = self.elab_proof(scrut, None)?;
                let (sig, pred) = match ex_fm {
                    KFm::Exists(sig, pred) => (sig, *pred),
                    _ => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            "`cases_exists` expects existential proof",
                        ))
                    }
                };
                let env1 = self.with_term_binder(var.clone(), sig);
                let env2 = env1.with_hyp(hyp.clone(), pred);
                let p_body = env2.elab_tactic_seq(body, &kfm_shift(goal))?;
                Ok(KProof::ExistsE(
                    goal.clone(),
                    Box::new(p_ex),
                    Box::new(p_body),
                ))
            }
            STactic::BCasesExists {
                scrut,
                var,
                bnd_hyp,
                body_hyp,
                body,
                ..
            } => {
                ensure_terminal("bcases_exists")?;
                let (ex_fm, p_ex) = self.elab_proof(scrut, None)?;
                let (sig, bnd_fm, body_fm) = match ex_fm {
                    KFm::Exists(sig, pred) => match *pred {
                        KFm::And(bnd, bdy) => (sig, *bnd, *bdy),
                        _ => {
                            return Err(SurfaceError::new(
                                scrut.span(),
                                "`bcases_exists` expects bounded existential (conjunction body)",
                            ))
                        }
                    },
                    _ => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            "`bcases_exists` expects existential proof",
                        ))
                    }
                };
                let env_v = self.with_term_binder(var.clone(), sig);
                let and_fm = KFm::And(Box::new(bnd_fm.clone()), Box::new(body_fm.clone()));
                let env_ex = env_v.with_hyp("__exists_and".to_string(), and_fm);
                let env_bnd = env_ex.with_hyp(bnd_hyp.clone(), bnd_fm.clone());
                let env_body = env_bnd.with_hyp(body_hyp.clone(), body_fm.clone());
                let goal_s = kfm_shift(goal);
                let p_body = env_body.elab_tactic_seq(body, &goal_s)?;
                // Build: ImpE(ImpI(bnd, ImpE(ImpI(body, p_body), AndE2(Hyp(1)))), AndE1(Hyp(0)))
                let wrapped = KProof::ImpE(
                    Box::new(KProof::ImpI(
                        bnd_fm,
                        Box::new(KProof::ImpE(
                            Box::new(KProof::ImpI(body_fm, Box::new(p_body))),
                            Box::new(KProof::AndE2(Box::new(KProof::Hyp(1)))),
                        )),
                    )),
                    Box::new(KProof::AndE1(Box::new(KProof::Hyp(0)))),
                );
                Ok(KProof::ExistsE(
                    goal.clone(),
                    Box::new(p_ex),
                    Box::new(wrapped),
                ))
            }
            STactic::CasesSum {
                scrut,
                l_var,
                l_tacs,
                r_var,
                r_tacs,
                ..
            } => {
                ensure_terminal("cases_sum")?;
                let (k_scrut, s_ty) = self.elab_tm_infer(scrut)?;
                let (sig, tau) = match s_ty {
                    Ty::Sum(a, b) => (*a, *b),
                    other => {
                        return Err(SurfaceError::new(
                            scrut.span(),
                            format!("`cases_sum` expects sum sort, got `{}`", other),
                        ))
                    }
                };
                let (motive, _) = abstract_term_in_fm(goal, &k_scrut, 0);
                let motive_lifted = kfm_ren(&motive, &|i| up_ren(&|j| j + 1, i));

                let elab_sum_branch = |var_name: &str,
                                       branch_ty: &Ty,
                                       inj_var: KTm,
                                       inj_unit: KTm,
                                       tacs: &[STactic]|
                 -> Result<KProof, SurfaceError> {
                    let env_b = self.with_term_binder(var_name.to_string(), branch_ty.clone());
                    let raw_goal = kfm_subst0(&inj_var, &motive_lifted);
                    let try_unit_norm = || -> Result<KProof, SurfaceError> {
                        let norm_goal = kfm_subst0(&inj_unit, &motive_lifted);
                        let p_norm = env_b.elab_tactic_seq(tacs, &norm_goal)?;
                        if kfm_eq_erased(&raw_goal, &norm_goal) {
                            Ok(p_norm)
                        } else {
                            build_rw_step(
                                &raw_goal,
                                &Ty::One,
                                &KTm::Var(0),
                                &KTm::Unit,
                                true,
                                KProof::Ax(KAxiom::D1One(KTm::Var(0))),
                                p_norm,
                            )
                            .map_err(|msg| SurfaceError::new(sp, msg))
                        }
                    };
                    if *branch_ty == Ty::One && var_name == "_" {
                        return try_unit_norm();
                    }
                    let saved_fp = self.used_fp.get();
                    let saved_th = self.used_theory.get();
                    let saved_holes = self.holes.borrow().len();
                    let saved_ts = self.tactic_states.map(|t| t.borrow().len());
                    match env_b.elab_tactic_seq(tacs, &raw_goal) {
                        Ok(p) => Ok(p),
                        Err(orig_err) if *branch_ty == Ty::One => {
                            self.used_fp.set(saved_fp);
                            self.used_theory.set(saved_th);
                            self.holes.borrow_mut().truncate(saved_holes);
                            if let (Some(ts), Some(len)) = (self.tactic_states, saved_ts) {
                                ts.borrow_mut().truncate(len);
                            }
                            try_unit_norm().map_err(|_| orig_err)
                        }
                        Err(e) => Err(e),
                    }
                };

                let pl = elab_sum_branch(
                    l_var,
                    &sig,
                    KTm::Inl(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
                    KTm::Inl(sig.clone(), tau.clone(), Box::new(KTm::Unit)),
                    l_tacs,
                )?;
                let pr = elab_sum_branch(
                    r_var,
                    &tau,
                    KTm::Inr(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
                    KTm::Inr(sig, tau.clone(), Box::new(KTm::Unit)),
                    r_tacs,
                )?;

                Ok(KProof::SumCases {
                    scrut: k_scrut,
                    motive,
                    left_branch: Box::new(pl),
                    right_branch: Box::new(pr),
                })
            }
            STactic::ByLem {
                phi,
                pos_hyp,
                pos_tacs,
                neg_hyp,
                neg_tacs,
                ..
            } => {
                ensure_terminal("by_lem")?;
                let kphi = self.elab_fm(phi)?;
                self.check_closed_kfm(phi.span(), &kphi)?;
                self.note_fp(Footprint::mu_pv());
                let p_lem = KProof::Lem(kphi.clone());
                let pl = self
                    .with_hyp(pos_hyp.clone(), kphi.clone())
                    .elab_tactic_seq(pos_tacs, goal)?;
                let pr = self
                    .with_hyp(neg_hyp.clone(), kfm_not(kphi))
                    .elab_tactic_seq(neg_tacs, goal)?;
                Ok(KProof::OrE(Box::new(p_lem), Box::new(pl), Box::new(pr)))
            }
            STactic::ByCases {
                phi,
                pos_hyp,
                pos_tacs,
                neg_hyp,
                neg_tacs,
                ..
            } => {
                ensure_terminal("by_cases")?;
                let kphi = self.elab_fm(phi)?;
                self.check_closed_kfm(phi.span(), &kphi)?;
                if !is_delta0(&kphi) {
                    return Err(SurfaceError::new(
                        phi.span(),
                        "`by_cases` requires a `Delta^sub_0` formula (Theorem 5.2); use `by_lem` under `[PV]`/`[S12]`/`[S2]` for non-Delta0 classical splits",
                    ));
                }
                let p_lem = prove_delta0_lem(&self.ctx, &kphi)
                    .map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(Footprint::mu_ipv());
                let pl = self
                    .with_hyp(pos_hyp.clone(), kphi.clone())
                    .elab_tactic_seq(pos_tacs, goal)?;
                let pr = self
                    .with_hyp(neg_hyp.clone(), kfm_not(kphi))
                    .elab_tactic_seq(neg_tacs, goal)?;
                Ok(KProof::OrE(Box::new(p_lem), Box::new(pl), Box::new(pr)))
            }
            STactic::N1Ind {
                target,
                zero_tacs,
                k_var,
                ih_hyp,
                succ_tacs,
                ..
            } => {
                ensure_terminal("n1_ind")?;
                let n1 = ty_n1();
                let u = self.elab_tm_check(target, &n1)?;
                let (phi, count) = abstract_term_in_fm(goal, &u, 0);
                if count == 0 {
                    return Err(SurfaceError::new(
                        sp,
                        "n1_ind: induction variable/term does not occur in goal",
                    ));
                }
                let ind_cap = self.max_footprint.and_then(|b| b.exact_footprint());
                let ind_ax = select_constructive_ind_axiom(&n1, &u, &phi, ind_cap)
                    .map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(axiom_footprint(&ind_ax));

                let base_goal = kfm_subst0(&crate::kernel::ktm_zero_n1(), &phi);
                let p_base = self.elab_tactic_seq(zero_tacs, &base_goal)?;

                let env_k = self.with_term_binder(k_var.clone(), n1);
                let env_ih = env_k.with_hyp(ih_hyp.clone(), phi.clone());
                let phi_lifted = kfm_ren(&phi, &|i| up_ren(&|j| j + 1, i));
                let succ_goal = kfm_subst0(&ktm_succ(KTm::Var(0)), &phi_lifted);
                let p_step = env_ih.elab_tactic_seq(succ_tacs, &succ_goal)?;

                prove_n1_ind(&self.ctx, &u, &phi, p_base, p_step, ind_cap)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::ListInd {
                target,
                nil_tacs,
                h_var,
                t_var,
                ih_hyp,
                cons_tacs,
                ..
            } => {
                ensure_terminal("list_ind")?;
                let (u, u_ty) = self.elab_tm_infer(target)?;
                let elem_ty = match_list_elem(&u_ty).ok_or_else(|| {
                    SurfaceError::new(
                        target.span(),
                        format!("`list_ind` expects List sort, got `{}`", u_ty),
                    )
                })?;
                let (phi, count) = abstract_term_in_fm(goal, &u, 0);
                if count == 0 {
                    return Err(SurfaceError::new(
                        sp,
                        "list_ind: induction variable/term does not occur in goal",
                    ));
                }
                let ind_cap = self.max_footprint.and_then(|b| b.exact_footprint());
                let ind_ax =
                    select_constructive_ind_axiom(&ty_list(&elem_ty), &u, &phi, ind_cap)
                        .map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(axiom_footprint(&ind_ax));

                let base_goal = kfm_subst0(&ktm_nil(&elem_ty), &phi);
                let p_nil = self.elab_tactic_seq(nil_tacs, &base_goal)?;

                let env_h = self.with_term_binder(h_var.clone(), elem_ty.clone());
                let env_t = env_h.with_term_binder(t_var.clone(), u_ty);
                let phi_t = kfm_ren(&phi, &|i| if i == 0 { 0 } else { i + 1 });
                let env_ih = env_t.with_hyp(ih_hyp.clone(), phi_t);
                let phi_lift2 = kfm_ren(
                    &kfm_ren(&phi, &|i| up_ren(&|j| j + 1, i)),
                    &|i| up_ren(&|j| j + 1, i),
                );
                let cons_goal = kfm_subst0(&ktm_cons(&elem_ty, KTm::Var(1), KTm::Var(0)), &phi_lift2);
                let p_cons = env_ih.elab_tactic_seq(cons_tacs, &cons_goal)?;

                prove_list_ind(&self.ctx, &elem_ty, &u, &phi, p_nil, p_cons, ind_cap)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::TreeInd {
                target,
                leaf_tacs,
                l_var,
                r_var,
                ihl_hyp,
                ihr_hyp,
                node_tacs,
                ..
            } => {
                ensure_terminal("tree_ind")?;
                let (u, u_ty) = self.elab_tm_infer(target)?;
                let pt = ty_pure_tree();
                if u_ty != pt {
                    return Err(SurfaceError::new(
                        target.span(),
                        format!("`tree_ind` expects PureTree sort, got `{}`", u_ty),
                    ));
                }
                let (phi, count) = abstract_term_in_fm(goal, &u, 0);
                if count == 0 {
                    return Err(SurfaceError::new(
                        sp,
                        "tree_ind: induction variable/term does not occur in goal",
                    ));
                }
                let ind_cap = self.max_footprint.and_then(|b| b.exact_footprint());
                let ind_ax =
                    select_constructive_ind_axiom(&pt, &u, &phi, ind_cap)
                        .map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(axiom_footprint(&ind_ax));

                let f_pt = f_pure_tree();
                let prod_pt = Ty::prod(pt.clone(), pt.clone());
                let leaf_tm = KTm::In(
                    f_pt.clone(),
                    Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit))),
                );
                let leaf_goal = kfm_subst0(&leaf_tm, &phi);
                let p_leaf = self.elab_tactic_seq(leaf_tacs, &leaf_goal)?;

                let env_l = self.with_term_binder(l_var.clone(), pt.clone());
                let env_r = env_l.with_term_binder(r_var.clone(), pt.clone());
                let phi_l = kfm_ren(&phi, &|i| if i == 0 { 1 } else { i + 1 });
                let phi_r = kfm_ren(&phi, &|i| if i == 0 { 0 } else { i + 1 });
                let env_ihl = env_r.with_hyp(ihl_hyp.clone(), phi_l);
                let env_ihr = env_ihl.with_hyp(ihr_hyp.clone(), phi_r);
                let phi_lift2 = kfm_ren(
                    &kfm_ren(&phi, &|i| up_ren(&|j| j + 1, i)),
                    &|i| up_ren(&|j| j + 1, i),
                );
                let node_tm = KTm::In(
                    f_pt,
                    Box::new(KTm::Inr(
                        Ty::One,
                        prod_pt,
                        Box::new(KTm::Pair(Box::new(KTm::Var(1)), Box::new(KTm::Var(0)))),
                    )),
                );
                let node_goal = kfm_subst0(&node_tm, &phi_lift2);
                let p_node = env_ihr.elab_tactic_seq(node_tacs, &node_goal)?;

                prove_pure_tree_ind(&self.ctx, &u, &phi, p_leaf, p_node, ind_cap)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::SubInd {
                hint,
                target,
                x_var,
                bnd_hyp,
                ih_hyp,
                body,
                ..
            } => {
                ensure_terminal("sub_ind")?;
                let (u, tau) = self.elab_tm_infer(target)?;
                let (phi, count) = abstract_term_in_fm(goal, &u, 0);
                if count == 0 {
                    return Err(SurfaceError::new(
                        sp,
                        "sub_ind: induction variable/term does not occur in goal",
                    ));
                }
                let (ind_mode, ind_ax) = select_general_ind_axiom_with_spec(
                    &tau,
                    &u,
                    &phi,
                    hint.map(|b| (b.mode(), b.max_ind_tier())),
                    self.max_footprint.map(|b| (b.mode(), b.max_ind_tier())),
                )
                .map_err(|e| SurfaceError::new(sp, e))?;
                self.note_fp(axiom_footprint(&ind_ax));

                let env_x = self.with_term_binder(x_var.clone(), tau.clone());
                let bnd_fm = KFm::Sub(tau.clone(), tau.clone(), KTm::Var(0), ktm_shift(&u));
                let ih_fm = ind_hyp_ante(ind_mode, &tau, &phi);
                let env_bnd = env_x.with_hyp(bnd_hyp.clone(), bnd_fm);
                let env_ih = env_bnd.with_hyp(ih_hyp.clone(), ih_fm);
                let p_body = env_ih.elab_tactic_seq(body, &phi)?;

                prove_sub_ind(&self.ctx, &u, &phi, ind_mode, ind_ax, p_body)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
            STactic::Cases {
                scrut,
                eq_hyp,
                arms,
                ..
            } => {
                ensure_terminal("cases")?;
                let (k_scrut, scrut_ty) = self.elab_tm_infer(scrut)?;
                let (goal_abs, _) = abstract_term_in_fm(goal, &k_scrut, 0);

                let build_handler = |binders: Vec<(String, Ty)>,
                                     pat_tm: KTm,
                                     body: &[STactic]|
                 -> Result<KProof, SurfaceError> {
                    let mut branch_env = self.clone();
                    for (b_name, b_ty) in &binders {
                        branch_env = branch_env.with_term_binder(b_name.clone(), b_ty.clone());
                    }
                    let k = binders.len();
                    let scrut_k = ktm_ren(&k_scrut, &|i| i + k);
                    let eq_fm = KFm::Eq(scrut_ty.clone(), scrut_k, pat_tm.clone());
                    let goal_abs_k = kfm_ren(&goal_abs, &|i| if i == 0 { 0 } else { i + k });
                    let branch_goal = kfm_subst0(&pat_tm, &goal_abs_k);
                    let mut p_acc = if let Some(h_name) = eq_hyp {
                        let hyp_env = branch_env.with_hyp(h_name.clone(), eq_fm.clone());
                        let p_body = hyp_env.elab_tactic_seq(body, &branch_goal)?;
                        KProof::ImpI(eq_fm, Box::new(p_body))
                    } else {
                        let p_body = branch_env.elab_tactic_seq(body, &branch_goal)?;
                        let p_shifted = kproof_ren(&p_body, &|i| i, &|h| h + 1);
                        KProof::ImpI(eq_fm, Box::new(p_shifted))
                    };
                    for (_, b_ty) in binders.iter().rev() {
                        p_acc = KProof::ForallI(b_ty.clone(), Box::new(p_acc));
                    }
                    Ok(p_acc)
                };

                if arms.len() == 1 {
                    if let (SCasesPat::In(z), Ty::Mu(f_body)) = (&arms[0].pat, &scrut_ty) {
                        let pat = KTm::In((**f_body).clone(), Box::new(KTm::Var(0)));
                        let handler = build_handler(
                            vec![(z.clone(), unfold_mu(f_body))],
                            pat,
                            &arms[0].body,
                        )?;
                        return Ok(prove_cases_mu(&k_scrut, &goal_abs, handler));
                    }
                }

                if scrut_ty == ty_two() {
                    let mut ff_arm = None;
                    let mut tt_arm = None;
                    let mut inl_arm = None;
                    let mut inr_arm = None;
                    for arm in arms {
                        match &arm.pat {
                            SCasesPat::Ff => {
                                if ff_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `ff` branch in `cases`",
                                    ));
                                }
                                ff_arm = Some(arm);
                            }
                            SCasesPat::Tt => {
                                if tt_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `tt` branch in `cases`",
                                    ));
                                }
                                tt_arm = Some(arm);
                            }
                            SCasesPat::Inl(x) => {
                                if inl_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `inl` branch in `cases`",
                                    ));
                                }
                                inl_arm = Some((x.clone(), arm));
                            }
                            SCasesPat::Inr(y) => {
                                if inr_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `inr` branch in `cases`",
                                    ));
                                }
                                inr_arm = Some((y.clone(), arm));
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    arm.span,
                                    "invalid constructor pattern for sort `Two` (expected `ff`/`tt` or `inl`/`inr`)",
                                ))
                            }
                        }
                    }
                    if let (Some(fa), Some(ta)) = (ff_arm, tt_arm) {
                        if inl_arm.is_some() || inr_arm.is_some() {
                            return Err(SurfaceError::new(
                                sp,
                                "cannot mix `ff`/`tt` and `inl`/`inr` patterns on `Two`",
                            ));
                        }
                        let ff_h = build_handler(Vec::new(), ktm_ff(), &fa.body)?;
                        let tt_h = build_handler(Vec::new(), ktm_tt(), &ta.body)?;
                        return prove_cases_two(&self.ctx, &k_scrut, goal, &goal_abs, ff_h, tt_h)
                            .map_err(|e| SurfaceError::new(sp, e));
                    } else if let (Some((lx, la)), Some((ry, ra))) = (inl_arm, inr_arm) {
                        if ff_arm.is_some() || tt_arm.is_some() {
                            return Err(SurfaceError::new(
                                sp,
                                "cannot mix `ff`/`tt` and `inl`/`inr` patterns on `Two`",
                            ));
                        }
                        let lh = build_handler(
                            vec![(lx, Ty::One)],
                            KTm::Inl(Ty::One, Ty::One, Box::new(KTm::Var(0))),
                            &la.body,
                        )?;
                        let rh = build_handler(
                            vec![(ry, Ty::One)],
                            KTm::Inr(Ty::One, Ty::One, Box::new(KTm::Var(0))),
                            &ra.body,
                        )?;
                        return Ok(prove_cases_sum(
                            &k_scrut, &Ty::One, &Ty::One, goal, &goal_abs, lh, rh,
                        ));
                    } else {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on `Two` requires both `ff` and `tt` (or `inl` and `inr`) arms",
                        ));
                    }
                }

                if let Ty::Sum(a, b) = &scrut_ty {
                    let mut l_arm = None;
                    let mut r_arm = None;
                    for arm in arms {
                        match &arm.pat {
                            SCasesPat::Inl(x) => {
                                if l_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `inl` branch in `cases`",
                                    ));
                                }
                                l_arm = Some((x.clone(), arm));
                            }
                            SCasesPat::Inr(y) => {
                                if r_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `inr` branch in `cases`",
                                    ));
                                }
                                r_arm = Some((y.clone(), arm));
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    arm.span,
                                    format!("expected `inl`/`inr` pattern for sort `{}`", scrut_ty),
                                ))
                            }
                        }
                    }
                    let (Some((lx, la)), Some((ry, ra))) = (l_arm, r_arm) else {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on sum sort requires both `inl` and `inr` branches",
                        ));
                    };
                    let lh = build_handler(
                        vec![(lx, (**a).clone())],
                        KTm::Inl((**a).clone(), (**b).clone(), Box::new(KTm::Var(0))),
                        &la.body,
                    )?;
                    let rh = build_handler(
                        vec![(ry, (**b).clone())],
                        KTm::Inr((**a).clone(), (**b).clone(), Box::new(KTm::Var(0))),
                        &ra.body,
                    )?;
                    return Ok(prove_cases_sum(&k_scrut, a, b, goal, &goal_abs, lh, rh));
                }

                if let Ty::Prod(a, b) = &scrut_ty {
                    if arms.len() != 1 {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on product sort expects a single `(x, y)` branch",
                        ));
                    }
                    let (x, y) = match &arms[0].pat {
                        SCasesPat::Pair(x, y) => (x.clone(), y.clone()),
                        _ => {
                            return Err(SurfaceError::new(
                                arms[0].span,
                                format!("expected `(x, y)` pair pattern for sort `{}`", scrut_ty),
                            ))
                        }
                    };
                    let pat = KTm::Pair(Box::new(KTm::Var(1)), Box::new(KTm::Var(0)));
                    let ph = build_handler(
                        vec![(x, (**a).clone()), (y, (**b).clone())],
                        pat,
                        &arms[0].body,
                    )?;
                    return Ok(prove_cases_prod(&k_scrut, &goal_abs, ph));
                }

                if scrut_ty == ty_n1() {
                    let mut z_arm = None;
                    let mut s_arm = None;
                    for arm in arms {
                        match &arm.pat {
                            SCasesPat::Zero => {
                                if z_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `zero` branch in `cases`",
                                    ));
                                }
                                z_arm = Some(arm);
                            }
                            SCasesPat::Succ(k) => {
                                if s_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `succ` branch in `cases`",
                                    ));
                                }
                                s_arm = Some((k.clone(), arm));
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    arm.span,
                                    "expected `zero` and `succ` patterns for sort `N1`",
                                ))
                            }
                        }
                    }
                    let (Some(za), Some((k_var, sa))) = (z_arm, s_arm) else {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on `N1` requires both `zero` and `succ` branches",
                        ));
                    };
                    let zh = build_handler(Vec::new(), ktm_nat(0), &za.body)?;
                    let sh = build_handler(
                        vec![(k_var, ty_n1())],
                        ktm_succ(KTm::Var(0)),
                        &sa.body,
                    )?;
                    return prove_cases_n1(&self.ctx, &k_scrut, goal, &goal_abs, zh, sh)
                        .map_err(|e| SurfaceError::new(sp, e));
                }

                if scrut_ty == ty_pure_tree() {
                    let mut l_arm = None;
                    let mut n_arm = None;
                    for arm in arms {
                        match &arm.pat {
                            SCasesPat::Leaf => {
                                if l_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `leaf` branch in `cases`",
                                    ));
                                }
                                l_arm = Some(arm);
                            }
                            SCasesPat::Node(l, r) => {
                                if n_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `node` branch in `cases`",
                                    ));
                                }
                                n_arm = Some((l.clone(), r.clone(), arm));
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    arm.span,
                                    "expected `leaf` and `node` patterns for sort `PureTree`",
                                ))
                            }
                        }
                    }
                    let (Some(la), Some((lv, rv, na))) = (l_arm, n_arm) else {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on `PureTree` requires both `leaf` and `node` branches",
                        ));
                    };
                    let f_pt = Ty::sum(Ty::One, Ty::prod(Ty::Var(0), Ty::Var(0)));
                    let pt = ty_pure_tree();
                    let prod_pt = Ty::prod(pt.clone(), pt.clone());
                    let leaf_pat = KTm::In(
                        f_pt.clone(),
                        Box::new(KTm::Inl(Ty::One, prod_pt.clone(), Box::new(KTm::Unit))),
                    );
                    let node_pat = KTm::In(
                        f_pt,
                        Box::new(KTm::Inr(
                            Ty::One,
                            prod_pt,
                            Box::new(KTm::Pair(Box::new(KTm::Var(1)), Box::new(KTm::Var(0)))),
                        )),
                    );
                    let lh = build_handler(Vec::new(), leaf_pat, &la.body)?;
                    let nh =
                        build_handler(vec![(lv, pt.clone()), (rv, pt)], node_pat, &na.body)?;
                    return prove_cases_pure_tree(&self.ctx, &k_scrut, goal, &goal_abs, lh, nh)
                        .map_err(|e| SurfaceError::new(sp, e));
                }

                if let Some(elem_ty) = match_list_elem(&scrut_ty) {
                    let mut n_arm = None;
                    let mut c_arm = None;
                    for arm in arms {
                        match &arm.pat {
                            SCasesPat::Nil => {
                                if n_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `nil` branch in `cases`",
                                    ));
                                }
                                n_arm = Some(arm);
                            }
                            SCasesPat::Cons(h, t) => {
                                if c_arm.is_some() {
                                    return Err(SurfaceError::new(
                                        arm.span,
                                        "duplicate `cons` branch in `cases`",
                                    ));
                                }
                                c_arm = Some((h.clone(), t.clone(), arm));
                            }
                            _ => {
                                return Err(SurfaceError::new(
                                    arm.span,
                                    format!(
                                        "expected `nil` and `cons` patterns for sort `{}`",
                                        scrut_ty
                                    ),
                                ))
                            }
                        }
                    }
                    let (Some(na), Some((hv, tv, ca))) = (n_arm, c_arm) else {
                        return Err(SurfaceError::new(
                            sp,
                            "`cases` on `List` requires both `nil` and `cons` branches",
                        ));
                    };
                    let nh = build_handler(Vec::new(), ktm_nil(&elem_ty), &na.body)?;
                    let cons_pat = ktm_cons(&elem_ty, KTm::Var(1), KTm::Var(0));
                    let ch = build_handler(
                        vec![(hv, elem_ty.clone()), (tv, scrut_ty.clone())],
                        cons_pat,
                        &ca.body,
                    )?;
                    return prove_cases_list(&self.ctx, &elem_ty, &k_scrut, goal, &goal_abs, nh, ch)
                        .map_err(|e| SurfaceError::new(sp, e));
                }

                Err(SurfaceError::new(
                    sp,
                    format!(
                        "`cases`: unsupported scrutinee sort `{}` (or mismatched patterns)",
                        scrut_ty
                    ),
                ))
            }
        }
    }
}

#[derive(Debug, Clone)]
struct ExportedModule {
    module_name: String,
    type_defs: HashMap<String, TypeDef>,
    term_defs: HashMap<String, TermDef>,
    thms: HashMap<String, ThmSig>,
    rec_def_synthesized: HashMap<String, Vec<String>>,
}

#[derive(Debug, Clone, Default)]
struct LinkEnv {
    type_defs: HashMap<String, TypeDef>,
    term_defs: HashMap<String, TermDef>,
    thms: HashMap<String, ThmSig>,
    rec_def_synthesized: HashMap<String, Vec<String>>,
    ambiguous_types: HashSet<String>,
    ambiguous_terms: HashSet<String>,
    ambiguous_thms: HashSet<String>,
    unqual_type_owners: HashMap<String, usize>,
    unqual_term_owners: HashMap<String, usize>,
    unqual_thm_owners: HashMap<String, usize>,
}

impl LinkEnv {
    fn import_module(&mut self, imp: &SImport, dep_id: usize, dep: &ExportedModule) {
        let prefixes: Vec<String> = if let Some(alias) = &imp.alias {
            vec![alias.clone()]
        } else {
            let last_seg = imp.path.last().cloned().unwrap_or_default();
            let joined = imp.path.join(".");
            let mut ps = Vec::new();
            for cand in [last_seg, joined, dep.module_name.clone()] {
                if !cand.is_empty() && !ps.contains(&cand) {
                    ps.push(cand);
                }
            }
            ps
        };

        for (k, v) in &dep.type_defs {
            for p in &prefixes {
                self.type_defs.insert(format!("{}.{}", p, k), v.clone());
            }
            if imp.alias.is_none() {
                match self.unqual_type_owners.get(k).copied() {
                    Some(prev_id) if prev_id != dep_id => {
                        self.type_defs.remove(k);
                        self.ambiguous_types.insert(k.clone());
                    }
                    _ => {
                        if !self.ambiguous_types.contains(k) {
                            self.unqual_type_owners.insert(k.clone(), dep_id);
                            self.type_defs.insert(k.clone(), v.clone());
                        }
                    }
                }
            }
        }

        for (k, v) in &dep.term_defs {
            for p in &prefixes {
                self.term_defs.insert(format!("{}.{}", p, k), v.clone());
                if let Some(syn) = dep.rec_def_synthesized.get(k) {
                    self.rec_def_synthesized.insert(
                        format!("{}.{}", p, k),
                        syn.iter().map(|s| format!("{}.{}", p, s)).collect(),
                    );
                }
            }
            if imp.alias.is_none() {
                match self.unqual_term_owners.get(k).copied() {
                    Some(prev_id) if prev_id != dep_id => {
                        self.term_defs.remove(k);
                        self.rec_def_synthesized.remove(k);
                        self.ambiguous_terms.insert(k.clone());
                    }
                    _ => {
                        if !self.ambiguous_terms.contains(k) {
                            self.unqual_term_owners.insert(k.clone(), dep_id);
                            self.term_defs.insert(k.clone(), v.clone());
                            if let Some(syn) = dep.rec_def_synthesized.get(k) {
                                self.rec_def_synthesized.insert(k.clone(), syn.clone());
                            }
                        }
                    }
                }
            }
        }

        for (k, v) in &dep.thms {
            for p in &prefixes {
                self.thms.insert(format!("{}.{}", p, k), v.clone());
            }
            if imp.alias.is_none() {
                match self.unqual_thm_owners.get(k).copied() {
                    Some(prev_id) if prev_id != dep_id => {
                        self.thms.remove(k);
                        self.ambiguous_thms.insert(k.clone());
                    }
                    _ => {
                        if !self.ambiguous_thms.contains(k) {
                            self.unqual_thm_owners.insert(k.clone(), dep_id);
                            self.thms.insert(k.clone(), v.clone());
                        }
                    }
                }
            }
        }
    }
}

fn format_holes_error(holes: &[GoalHole]) -> SurfaceError {
    let sp = holes[0].span;
    let joined: Vec<&str> = holes.iter().map(|h| h.formatted.as_str()).collect();
    SurfaceError::new(sp, joined.join("\n\n"))
}

fn infer_kproof_footprint(entry_fps: &[Footprint], p: &KProof) -> Footprint {
    match p {
        KProof::Ax(ax) => axiom_footprint(ax),
        KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) => Footprint::mu_ipv(),
        KProof::Lemma(id, _) if is_bootstrap_sentinel(*id) => Footprint::mu_ipv(),
        KProof::Lemma(id, _) => entry_fps[*id],
        KProof::Lem(_) => Footprint::mu_pv(),
        KProof::BotE(_, a)
        | KProof::AndE1(a)
        | KProof::AndE2(a)
        | KProof::OrI1(a, _)
        | KProof::OrI2(_, a)
        | KProof::ImpI(_, a)
        | KProof::ForallI(_, a)
        | KProof::ForallE(a, _)
        | KProof::ExistsI(_, _, _, a)
        | KProof::EqSym(a) => infer_kproof_footprint(entry_fps, a),
        KProof::AndI(a, b)
        | KProof::ImpE(a, b)
        | KProof::ExistsE(_, a, b)
        | KProof::EqE(_, a, b)
        | KProof::EqTrans(a, b)
        | KProof::SumCases {
            left_branch: a,
            right_branch: b,
            ..
        } => infer_kproof_footprint(entry_fps, a).join(infer_kproof_footprint(entry_fps, b)),
        KProof::OrE(d, l, r) => infer_kproof_footprint(entry_fps, d)
            .join(infer_kproof_footprint(entry_fps, l))
            .join(infer_kproof_footprint(entry_fps, r)),
    }
}

fn elaborate_single_parsed_module(
    smod: &SModule,
    mut link: LinkEnv,
    is_root: bool,
    entries: &mut Vec<KThmEntry>,
    entry_fps: &mut Vec<Footprint>,
    entry_spans: &mut HashMap<String, Span>,
    holes_out: &mut Vec<GoalHole>,
    tactic_states_out: Option<&mut Vec<TacticStateSnapshot>>,
) -> Result<ExportedModule, SurfaceError> {
    let mut local_types: HashMap<String, TypeDef> = HashMap::new();
    let mut local_terms: HashMap<String, TermDef> = HashMap::new();
    let mut local_thms: HashMap<String, ThmSig> = HashMap::new();
    let mut rec_def_synthesized: HashMap<String, Vec<String>> = HashMap::new();
    let mut rec_def_owners: HashMap<String, (String, Span)> = HashMap::new();
    let tactic_states_cell = RefCell::new(Vec::new());

    for decl in &smod.decls {
        match decl {
            SDecl::TypeDef {
                span,
                name,
                params,
                body,
            } => {
                if local_types.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate type definition `{}`", name),
                    ));
                }
                let scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: params.clone(),
                    ctx: Vec::new(),
                    var_names: Vec::new(),
                };
                let kty = scope.elab_ty(body)?;
                if !wf_ty(params.len(), &kty) {
                    return Err(SurfaceError::new(
                        *span,
                        format!(
                            "type `{}` has free type variables beyond declared parameters",
                            name
                        ),
                    ));
                }
                let tdef = TypeDef {
                    arity: params.len(),
                    kty,
                };
                link.ambiguous_types.remove(name);
                link.type_defs.insert(name.clone(), tdef.clone());
                local_types.insert(name.clone(), tdef);
            }
            SDecl::TermDef {
                span,
                name,
                params,
                ret,
                body,
            } => {
                if local_terms.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate definition `{}`", name),
                    ));
                }
                let base_scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: Vec::new(),
                    ctx: Vec::new(),
                    var_names: Vec::new(),
                };
                let mut ctx = Vec::with_capacity(params.len());
                let mut var_names = Vec::with_capacity(params.len());
                for (p_name, p_sty) in params {
                    ctx.push(base_scope.elab_closed_ty(p_sty)?);
                    var_names.push(p_name.clone());
                }
                let ret_ty = base_scope.elab_closed_ty(ret)?;
                let mut body_scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: Vec::new(),
                    ctx: ctx.clone(),
                    var_names,
                };
                let kbody = body_scope.elab_tm_check(body, &ret_ty)?;
                if infer_ktype(&ctx, &kbody).as_ref() != Some(&ret_ty) {
                    return Err(SurfaceError::new(
                        *span,
                        "kernel type check failed on `def` body",
                    ));
                }
                let tdef = TermDef {
                    params: ctx,
                    ret: ret_ty,
                    body: kbody,
                };
                link.ambiguous_terms.remove(name);
                link.term_defs.insert(name.clone(), tdef.clone());
                local_terms.insert(name.clone(), tdef);
            }
            SDecl::RecDef {
                span,
                name,
                params,
                ret,
                bound,
                body,
            } => {
                if local_terms.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate definition `{}`", name),
                    ));
                }
                let base_scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: Vec::new(),
                    ctx: Vec::new(),
                    var_names: Vec::new(),
                };
                let mut ctx = Vec::with_capacity(params.len());
                let mut var_names = Vec::with_capacity(params.len());
                let mut params_ty = Vec::with_capacity(params.len());
                for (p_name, p_sty) in params {
                    let p_ty = base_scope.elab_closed_ty(p_sty)?;
                    ctx.push(p_ty.clone());
                    var_names.push(p_name.clone());
                    params_ty.push((p_name.clone(), p_ty));
                }
                let ret_ty = base_scope.elab_closed_ty(ret)?;
                let scrut_name = match body {
                    SRecBody::N1Match { scrut, .. }
                    | SRecBody::ListMatch { scrut, .. }
                    | SRecBody::TreeMatch { scrut, .. }
                    | SRecBody::FunctorStep { scrut, .. } => scrut.as_str(),
                };
                let u_idx = params
                    .iter()
                    .position(|(pn, _)| pn == scrut_name)
                    .ok_or_else(|| {
                        SurfaceError::new(
                            *span,
                            format!(
                                "rec def `{}` scrutinee `{}` is not a declared parameter",
                                name, scrut_name
                            ),
                        )
                    })?;
                let scrut_ty = ctx[u_idx].clone();
                let f_body = match &scrut_ty {
                    Ty::Mu(f) => (**f).clone(),
                    other => {
                        return Err(SurfaceError::new(
                            *span,
                            format!(
                                "rec def `{}` scrutinee `{}` must have inductive `mu` sort, got `{}`",
                                name, scrut_name, other
                            ),
                        ))
                    }
                };
                let mut body_scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: Vec::new(),
                    ctx: ctx.clone(),
                    var_names,
                };
                let (k_bound, remark_4_6_auto) = if let Some(b_stm) = bound {
                    (body_scope.elab_tm_infer(b_stm)?.0, false)
                } else {
                    if !is_mu_free(&ret_ty) {
                        return Err(SurfaceError::new(
                            *span,
                            format!(
                                "rec def `{}` returns non-mu-free sort `{}`; specify `bounded_by <bound>`",
                                name, ret_ty
                            ),
                        ));
                    }
                    (mu_free_bound_term(&ret_ty), true)
                };

                let replace_param_two = |repl: &KTm, tm: &KTm| -> KTm {
                    crate::kernel::terms::ktm_subst(tm, &|i| {
                        if i == u_idx {
                            repl.clone()
                        } else if i > u_idx {
                            KTm::Var(i + 1)
                        } else {
                            KTm::Var(i)
                        }
                    })
                };

                let (step_ktm, kind) = match body {
                    SRecBody::N1Match {
                        zero_body,
                        k_var,
                        rec_var,
                        succ_body,
                        ..
                    } => {
                        if scrut_ty != ty_n1() {
                            return Err(SurfaceError::new(
                                *span,
                                format!(
                                    "rec def `{}`: `zero`/`succ` match expects sort `N1`, got `{}`",
                                    name, scrut_ty
                                ),
                            ));
                        }
                        let zero_ktm = body_scope.elab_tm_check(zero_body, &ret_ty)?;
                        body_scope.push_var(k_var.clone(), ty_n1());
                        body_scope.push_var(rec_var.clone(), ret_ty.clone());
                        let succ_raw = body_scope.elab_tm_check(succ_body, &ret_ty);
                        body_scope.pop_var();
                        body_scope.pop_var();
                        let succ_raw = succ_raw?;
                        if ktm_uses_var(1, &succ_raw) {
                            return Err(SurfaceError::new(
                                succ_body.span(),
                                format!(
                                    "rec def `{}`: `succ` branch cannot reference predecessor `{}` directly in pure iteration (`KTm::Iter`); use `{}` or accumulator pairing",
                                    name, k_var, rec_var
                                ),
                            ));
                        }
                        if ktm_uses_var(u_idx + 2, &succ_raw) {
                            return Err(SurfaceError::new(
                                succ_body.span(),
                                format!(
                                    "rec def `{}`: `succ` branch cannot reference outer scrutinee `{}` directly",
                                    name, scrut_name
                                ),
                            ));
                        }
                        let succ_in_ret = ktm_drop_unused_var(1, &succ_raw);
                        let step = KTm::Case(
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&ktm_shift(&zero_ktm))),
                            Box::new(succ_raw),
                        );
                        let kbody_preview = KTm::Iter {
                            f_body: f_body.clone(),
                            target_ty: ret_ty.clone(),
                            scrut: Box::new(KTm::Var(u_idx)),
                            step: Box::new(step.clone()),
                            bound: Box::new(k_bound.clone()),
                        };
                        let succ_rhs_in_ctor = ktm_subst0(&kbody_preview, &succ_in_ret);
                        (
                            step,
                            RecDefKind::N1 {
                                zero_rhs: zero_ktm,
                                k_var: k_var.clone(),
                                succ_rhs_in_ctor,
                            },
                        )
                    }
                    SRecBody::ListMatch {
                        nil_body,
                        h_var,
                        t_var,
                        rec_var,
                        cons_body,
                        ..
                    } => {
                        let elem_ty = match_list_elem(&scrut_ty).ok_or_else(|| {
                            SurfaceError::new(
                                *span,
                                format!(
                                    "rec def `{}`: `nil`/`cons` match expects `List` sort, got `{}`",
                                    name, scrut_ty
                                ),
                            )
                        })?;
                        let nil_ktm = body_scope.elab_tm_check(nil_body, &ret_ty)?;
                        body_scope.push_var(h_var.clone(), elem_ty.clone());
                        body_scope.push_var(t_var.clone(), scrut_ty.clone());
                        body_scope.push_var(rec_var.clone(), ret_ty.clone());
                        let cons_raw = body_scope.elab_tm_check(cons_body, &ret_ty);
                        body_scope.pop_var();
                        body_scope.pop_var();
                        body_scope.pop_var();
                        let cons_raw = cons_raw?;
                        if ktm_uses_var(1, &cons_raw) {
                            return Err(SurfaceError::new(
                                cons_body.span(),
                                format!(
                                    "rec def `{}`: `cons` branch cannot reference tail `{}` directly in pure iteration (`KTm::Iter`); use `{}`",
                                    name, t_var, rec_var
                                ),
                            ));
                        }
                        if ktm_uses_var(u_idx + 3, &cons_raw) {
                            return Err(SurfaceError::new(
                                cons_body.span(),
                                format!(
                                    "rec def `{}`: `cons` branch cannot reference outer scrutinee `{}` directly",
                                    name, scrut_name
                                ),
                            ));
                        }
                        let cons_no_t = ktm_drop_unused_var(1, &cons_raw);
                        let cons_in_pair = ktm_subst(&cons_no_t, &|i| {
                            if i == 0 {
                                KTm::Snd(Box::new(KTm::Var(0)))
                            } else if i == 1 {
                                KTm::Fst(Box::new(KTm::Var(0)))
                            } else {
                                KTm::Var(i)
                            }
                        });
                        let step = KTm::Case(
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&ktm_shift(&nil_ktm))),
                            Box::new(cons_in_pair),
                        );
                        let kbody_preview = KTm::Iter {
                            f_body: f_body.clone(),
                            target_ty: ret_ty.clone(),
                            scrut: Box::new(KTm::Var(u_idx)),
                            step: Box::new(step.clone()),
                            bound: Box::new(k_bound.clone()),
                        };
                        let rec_t = replace_param_two(&KTm::Var(u_idx + 1), &kbody_preview);
                        let cons_rhs_in_ctor = ktm_subst(&cons_no_t, &|i| {
                            if i == 0 {
                                rec_t.clone()
                            } else if i == 1 {
                                KTm::Var(u_idx)
                            } else {
                                let orig = i - 2;
                                if orig > u_idx {
                                    KTm::Var(orig + 1)
                                } else {
                                    KTm::Var(orig)
                                }
                            }
                        });
                        (
                            step,
                            RecDefKind::List {
                                elem_ty,
                                nil_rhs: nil_ktm,
                                h_var: h_var.clone(),
                                t_var: t_var.clone(),
                                cons_rhs_in_ctor,
                            },
                        )
                    }
                    SRecBody::TreeMatch {
                        leaf_body,
                        l_var,
                        r_var,
                        rec_l_var,
                        rec_r_var,
                        node_body,
                        ..
                    } => {
                        if scrut_ty != ty_pure_tree() {
                            return Err(SurfaceError::new(
                                *span,
                                format!(
                                    "rec def `{}`: `leaf`/`node` match expects `PureTree` sort, got `{}`",
                                    name, scrut_ty
                                ),
                            ));
                        }
                        let leaf_ktm = body_scope.elab_tm_check(leaf_body, &ret_ty)?;
                        body_scope.push_var(l_var.clone(), scrut_ty.clone());
                        body_scope.push_var(r_var.clone(), scrut_ty.clone());
                        body_scope.push_var(rec_l_var.clone(), ret_ty.clone());
                        body_scope.push_var(rec_r_var.clone(), ret_ty.clone());
                        let node_raw = body_scope.elab_tm_check(node_body, &ret_ty);
                        body_scope.pop_var();
                        body_scope.pop_var();
                        body_scope.pop_var();
                        body_scope.pop_var();
                        let node_raw = node_raw?;
                        if ktm_uses_var(2, &node_raw) || ktm_uses_var(3, &node_raw) {
                            return Err(SurfaceError::new(
                                node_body.span(),
                                format!(
                                    "rec def `{}`: `node` branch cannot reference subtrees `{}`/`{}` directly in pure iteration (`KTm::Iter`); use `{}`/`{}`",
                                    name, l_var, r_var, rec_l_var, rec_r_var
                                ),
                            ));
                        }
                        if ktm_uses_var(u_idx + 4, &node_raw) {
                            return Err(SurfaceError::new(
                                node_body.span(),
                                format!(
                                    "rec def `{}`: `node` branch cannot reference outer scrutinee `{}` directly",
                                    name, scrut_name
                                ),
                            ));
                        }
                        let node_no_lr =
                            ktm_drop_unused_var(2, &ktm_drop_unused_var(3, &node_raw));
                        let node_in_pair = ktm_subst(&node_no_lr, &|i| {
                            if i == 0 {
                                KTm::Snd(Box::new(KTm::Var(0)))
                            } else if i == 1 {
                                KTm::Fst(Box::new(KTm::Var(0)))
                            } else {
                                KTm::Var(i)
                            }
                        });
                        let step = KTm::Case(
                            Box::new(KTm::Var(0)),
                            Box::new(ktm_shift(&ktm_shift(&leaf_ktm))),
                            Box::new(node_in_pair),
                        );
                        let kbody_preview = KTm::Iter {
                            f_body: f_body.clone(),
                            target_ty: ret_ty.clone(),
                            scrut: Box::new(KTm::Var(u_idx)),
                            step: Box::new(step.clone()),
                            bound: Box::new(k_bound.clone()),
                        };
                        let rec_l = replace_param_two(&KTm::Var(u_idx), &kbody_preview);
                        let rec_r = replace_param_two(&KTm::Var(u_idx + 1), &kbody_preview);
                        let node_rhs_in_ctor = ktm_subst(&node_no_lr, &|i| {
                            if i == 0 {
                                rec_r.clone()
                            } else if i == 1 {
                                rec_l.clone()
                            } else {
                                let orig = i - 2;
                                if orig > u_idx {
                                    KTm::Var(orig + 1)
                                } else {
                                    KTm::Var(orig)
                                }
                            }
                        });
                        (
                            step,
                            RecDefKind::Tree {
                                leaf_rhs: leaf_ktm,
                                l_var: l_var.clone(),
                                r_var: r_var.clone(),
                                node_rhs_in_ctor,
                            },
                        )
                    }
                    SRecBody::FunctorStep {
                        z_var, step_body, ..
                    } => {
                        body_scope.push_var(z_var.clone(), ty_subst0(&ret_ty, &f_body));
                        let step_ktm = body_scope.elab_tm_check(step_body, &ret_ty);
                        body_scope.pop_var();
                        let step_ktm = step_ktm?;
                        if ktm_uses_var(u_idx + 1, &step_ktm) {
                            return Err(SurfaceError::new(
                                step_body.span(),
                                format!(
                                    "rec def `{}`: step body cannot reference outer scrutinee `{}` directly",
                                    name, scrut_name
                                ),
                            ));
                        }
                        (step_ktm, RecDefKind::FunctorStep { z_var: z_var.clone() })
                    }
                };

                let spec = RecDefSpec {
                    name: name.clone(),
                    is_root,
                    module_name: smod.name.clone(),
                    base_lemma_id: entries.len(),
                    params: params_ty,
                    ctx: ctx.clone(),
                    ret_ty: ret_ty.clone(),
                    u_idx,
                    f_body,
                    step: step_ktm,
                    bound: k_bound,
                    remark_4_6_auto,
                    kind,
                };
                let compiled = compile_rec_def(&spec).map_err(|e| SurfaceError::new(*span, e))?;
                if infer_ktype(&ctx, &compiled.body).as_ref() != Some(&ret_ty) {
                    return Err(SurfaceError::new(
                        *span,
                        "kernel type check failed on `rec def` body",
                    ));
                }
                let tdef = TermDef {
                    params: ctx,
                    ret: ret_ty,
                    body: compiled.body,
                };
                link.ambiguous_terms.remove(name);
                link.term_defs.insert(name.clone(), tdef.clone());
                local_terms.insert(name.clone(), tdef);

                let mut synth_names = Vec::new();
                for (thm_short, entry) in compiled.generated_thms {
                    if local_thms.contains_key(&thm_short) {
                        return Err(SurfaceError::new(
                            *span,
                            format!("generated theorem `{}` conflicts with existing declaration", thm_short),
                        ));
                    }
                    synth_names.push(thm_short.clone());
                    rec_def_owners.insert(thm_short.clone(), (name.clone(), *span));
                    let thm_ctx = entry.ctx.clone();
                    let thm_goal = entry.goal.clone();
                    let thm_name_full = entry.name.clone();
                    let sig = if !holes_out.is_empty() {
                        ThmSig {
                            id: entries.len(),
                            ctx: thm_ctx,
                            goal: thm_goal,
                            exported_footprint: Footprint::mu_ipv(),
                            exported_theory: STheoryBudget::ipv(),
                        }
                    } else {
                        let actual_fp = infer_kproof_footprint(entry_fps, &entry.proof);
                        let exported_fp = entry.max_footprint.unwrap_or(actual_fp);
                        if !actual_fp.le(exported_fp) {
                            return Err(SurfaceError::new(
                                *span,
                                format!(
                                    "generated theorem `{}` requires footprint {}, exceeds budget {}",
                                    thm_short,
                                    pretty_footprint(actual_fp),
                                    pretty_footprint(exported_fp)
                                ),
                            ));
                        }
                        let thm_id = entries.len();
                        entries.push(entry);
                        entry_fps.push(exported_fp);
                        if is_root {
                            entry_spans.insert(thm_name_full, *span);
                        }
                        ThmSig {
                            id: thm_id,
                            ctx: thm_ctx,
                            goal: thm_goal,
                            exported_footprint: exported_fp,
                            exported_theory: STheoryBudget::Exact(exported_fp),
                        }
                    };
                    link.ambiguous_thms.remove(&thm_short);
                    link.thms.insert(thm_short.clone(), sig.clone());
                    local_thms.insert(thm_short, sig);
                }
                rec_def_synthesized.insert(name.clone(), synth_names);
            }
            SDecl::Theorem {
                span,
                name,
                params,
                goal,
                max_footprint,
                proof,
            } => {
                if local_thms.contains_key(name) {
                    if let Some((fn_name, fn_span)) = rec_def_owners.get(name) {
                        if let Some(existing_sig) = local_thms.get(name) {
                            let abbrevs = build_pretty_abbrevs(&link.term_defs);
                            let pnames: Vec<String> = (0..existing_sig.ctx.len())
                                .map(|i| format!("x{}", i))
                                .collect();
                            let sig_str =
                                pretty_kfm_with_abbrevs(&pnames, &existing_sig.goal, &abbrevs);
                            return Err(SurfaceError::new(
                                *span,
                                format!(
                                    "duplicate theorem `{}`: already auto-synthesized by `rec def {}` (line {}) as `{}`; remove this declaration or rename it, and use `{}` directly in proofs",
                                    name, fn_name, fn_span.line, sig_str, name
                                ),
                            ));
                        }
                    }
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate theorem `{}`", name),
                    ));
                }
                let base_scope = TermScope {
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ty_vars: Vec::new(),
                    ctx: Vec::new(),
                    var_names: Vec::new(),
                };
                let mut ctx = Vec::with_capacity(params.len());
                let mut var_names = Vec::with_capacity(params.len());
                for (p_name, p_sty) in params {
                    ctx.push(base_scope.elab_closed_ty(p_sty)?);
                    var_names.push(p_name.clone());
                }
                let used_fp = Cell::new(Footprint::mu_ipv());
                let used_theory = Cell::new(STheoryBudget::ipv());
                let thm_holes = RefCell::new(Vec::new());
                let abbrevs = build_pretty_abbrevs(&link.term_defs);
                let ts_opt = if tactic_states_out.is_some() {
                    Some(&tactic_states_cell)
                } else {
                    None
                };
                let proof_env = ProofEnv {
                    module_name: &smod.name,
                    theorem_name: name,
                    type_defs: &link.type_defs,
                    term_defs: &link.term_defs,
                    thms: &link.thms,
                    ambiguous_types: &link.ambiguous_types,
                    ambiguous_terms: &link.ambiguous_terms,
                    ambiguous_thms: &link.ambiguous_thms,
                    abbrevs: &abbrevs,
                    max_footprint: *max_footprint,
                    used_fp: &used_fp,
                    used_theory: &used_theory,
                    holes: &thm_holes,
                    tactic_states: ts_opt,
                    ctx: ctx.clone(),
                    var_names,
                    hyp_names: Vec::new(),
                    hyp_fms: Vec::new(),
                };
                let kgoal = proof_env.elab_fm(goal)?;
                proof_env.check_closed_kfm(goal.span(), &kgoal)?;
                let (_, kproof) = proof_env.elab_proof(proof, Some(&kgoal))?;
                let recorded = thm_holes.into_inner();
                let had_new_holes = !recorded.is_empty();
                holes_out.extend(recorded);

                let sig = if had_new_holes || !holes_out.is_empty() {
                    ThmSig {
                        id: entries.len(),
                        ctx,
                        goal: kgoal,
                        exported_footprint: max_footprint
                            .and_then(|b| b.exact_footprint())
                            .unwrap_or_else(|| used_fp.get()),
                        exported_theory: max_footprint.unwrap_or_else(|| used_theory.get()),
                    }
                } else {
                    let thm_id = entries.len();
                    let entry_name = if is_root {
                        name.clone()
                    } else {
                        format!("{}.{}", smod.name, name)
                    };
                    let actual_fp = infer_kproof_footprint(entry_fps, &kproof);
                    let required_theory = STheoryBudget::Exact(actual_fp).join(used_theory.get());
                    let (k_max_fp, exported_fp, exported_theory) = match *max_footprint {
                        None => {
                            let k_max = match required_theory {
                                STheoryBudget::Exact(_) => None,
                                STheoryBudget::IS2 | STheoryBudget::S2 => Some(Footprint {
                                    mode: required_theory.mode(),
                                    tier: actual_fp.tier,
                                }),
                            };
                            (k_max, k_max.unwrap_or(actual_fp), required_theory)
                        }
                        Some(budget) => {
                            if !required_theory.le(budget) {
                                return Err(SurfaceError::new(
                                    *span,
                                    format!(
                                        "footprint budget exceeded: proof requires {}, budget allows {}",
                                        required_theory, budget
                                    ),
                                ));
                            }
                            let k_max = match budget {
                                STheoryBudget::Exact(fp) => Some(fp),
                                STheoryBudget::IS2 | STheoryBudget::S2 => Some(Footprint {
                                    mode: budget.mode(),
                                    tier: actual_fp.tier,
                                }),
                            };
                            (k_max, k_max.unwrap_or(actual_fp), budget)
                        }
                    };
                    let entry = KThmEntry {
                        name: entry_name.clone(),
                        ctx: ctx.clone(),
                        goal: kgoal.clone(),
                        max_footprint: k_max_fp,
                        proof: kproof,
                    };
                    if !actual_fp.le(exported_fp) {
                        return Err(SurfaceError::new(
                            *span,
                            format!(
                                "footprint budget exceeded: proof requires {}, budget allows {}",
                                pretty_footprint(actual_fp),
                                pretty_footprint(exported_fp)
                            ),
                        ));
                    }
                    entries.push(entry);
                    entry_fps.push(exported_fp);
                    if is_root {
                        entry_spans.insert(entry_name, *span);
                    }
                    ThmSig {
                        id: thm_id,
                        ctx,
                        goal: kgoal,
                        exported_footprint: exported_fp,
                        exported_theory,
                    }
                };
                link.ambiguous_thms.remove(name);
                link.thms.insert(name.clone(), sig.clone());
                local_thms.insert(name.clone(), sig);
            }
        }
    }

    if let Some(out) = tactic_states_out {
        out.extend(tactic_states_cell.into_inner());
    }
    let _ = (f_n1(), f_list(&Ty::One));
    Ok(ExportedModule {
        module_name: smod.name.clone(),
        type_defs: local_types,
        term_defs: local_terms,
        thms: local_thms,
        rec_def_synthesized,
    })
}

/// Default bundled standard library directory (`prover/stdlib/`).
pub fn default_stdlib_dir() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib");
    if manifest_dir.is_dir() {
        return manifest_dir;
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let sibling = dir.join("stdlib");
            if sibling.is_dir() {
                return sibling;
            }
        }
    }
    manifest_dir
}

struct CachedDep {
    dep_id: usize,
    exported: ExportedModule,
}

fn load_and_link_recursive(
    key: &str,
    src: &str,
    is_root: bool,
    resolve: &mut dyn FnMut(&str, &[String]) -> Result<(String, String), String>,
    visiting: &mut Vec<String>,
    cache: &mut HashMap<String, CachedDep>,
    next_dep_id: &mut usize,
    entries: &mut Vec<KThmEntry>,
    entry_fps: &mut Vec<Footprint>,
    entry_spans: &mut HashMap<String, Span>,
    holes_out: &mut Vec<GoalHole>,
    allow_holes: bool,
) -> Result<(String, ExportedModule, usize), String> {
    if !is_root {
        if let Some(existing) = cache.get(key) {
            return Ok((String::new(), existing.exported.clone(), existing.dep_id));
        }
    }
    if let Some(pos) = visiting.iter().position(|k| k == key) {
        let mut cycle: Vec<String> = visiting[pos..].to_vec();
        cycle.push(key.to_string());
        return Err(format!("cyclic import: {}", cycle.join(" -> ")));
    }
    visiting.push(key.to_string());

    let smod = parse_surface_module(src).map_err(|e| format!("{}: {}", key, e))?;
    let mut link = LinkEnv::default();
    let mut root_start_idx = entries.len();

    for imp in &smod.imports {
        let (dep_key, dep_src) = resolve(key, &imp.path).map_err(|e| {
            format!("{}:{}:{}: {}", key, imp.span.line, imp.span.col, e)
        })?;
        let (_, dep_exp, dep_id) = load_and_link_recursive(
            &dep_key,
            &dep_src,
            false,
            resolve,
            visiting,
            cache,
            next_dep_id,
            entries,
            entry_fps,
            entry_spans,
            holes_out,
            allow_holes,
        )?;
        link.import_module(imp, dep_id, &dep_exp);
        root_start_idx = entries.len();
    }

    let before_holes = holes_out.len();
    let exported = elaborate_single_parsed_module(
        &smod,
        link,
        is_root,
        entries,
        entry_fps,
        entry_spans,
        holes_out,
        None,
    )
    .map_err(|e| format!("{}: {}", key, e))?;

    if !allow_holes && holes_out.len() > before_holes {
        visiting.pop();
        return Err(format_holes_error(&holes_out[before_holes..]).to_string());
    }

    visiting.pop();
    let dep_id = if !is_root {
        let id = *next_dep_id;
        *next_dep_id += 1;
        cache.insert(
            key.to_string(),
            CachedDep {
                dep_id: id,
                exported: exported.clone(),
            },
        );
        id
    } else {
        usize::MAX
    };

    Ok((smod.name, exported, if is_root { root_start_idx } else { dep_id }))
}

/// Return bundled `.polly` source for a standard library module stem
/// (`bool`, `tally`, `list`, `tree`, `delta0`, `prop`, `dyadic`).
pub fn embedded_stdlib_source(stem: &str) -> Option<&'static str> {
    match stem {
        "bool" => Some(include_str!("../../stdlib/bool.polly")),
        "tally" => Some(include_str!("../../stdlib/tally.polly")),
        "list" => Some(include_str!("../../stdlib/list.polly")),
        "tree" => Some(include_str!("../../stdlib/tree.polly")),
        "delta0" => Some(include_str!("../../stdlib/delta0.polly")),
        "prop" => Some(include_str!("../../stdlib/prop.polly")),
        "dyadic" => Some(include_str!("../../stdlib/dyadic.polly")),
        _ => None,
    }
}

fn resolve_polly_import(
    importer_key: &str,
    path_segs: &[String],
    search_dirs: &[PathBuf],
) -> Result<(String, String), String> {
    if path_segs.is_empty() {
        return Err("empty import path".to_string());
    }
    let mut candidates: Vec<PathBuf> = Vec::new();
    let importer_path = Path::new(importer_key);
    if importer_path.exists() {
        if let Some(dir) = importer_path.parent() {
            let mut p = dir.to_path_buf();
            for s in path_segs {
                p.push(s);
            }
            p.set_extension("polly");
            candidates.push(p);
        }
    }
    let is_std = matches!(path_segs.first().map(String::as_str), Some("std" | "stdlib"));
    for dir in search_dirs {
        let mut p = dir.clone();
        for s in path_segs {
            p.push(s);
        }
        p.set_extension("polly");
        candidates.push(p);
        if is_std && path_segs.len() > 1 {
            let mut p2 = dir.clone();
            for s in &path_segs[1..] {
                p2.push(s);
            }
            p2.set_extension("polly");
            candidates.push(p2);
        }
    }
    let std_dir = default_stdlib_dir();
    if is_std && path_segs.len() > 1 {
        let mut p = std_dir.clone();
        for s in &path_segs[1..] {
            p.push(s);
        }
        p.set_extension("polly");
        candidates.push(p);
    }
    let mut p_fallback = std_dir;
    for s in path_segs {
        p_fallback.push(s);
    }
    p_fallback.set_extension("polly");
    candidates.push(p_fallback);

    for cand in &candidates {
        if cand.is_file() {
            let canon = fs::canonicalize(cand).unwrap_or_else(|_| cand.clone());
            let src = fs::read_to_string(&canon)
                .map_err(|e| format!("failed to read `{}`: {}", canon.display(), e))?;
            return Ok((canon.to_string_lossy().into_owned(), src));
        }
    }
    let embedded_stem = if is_std && path_segs.len() == 2 {
        Some(path_segs[1].as_str())
    } else if path_segs.len() == 1 {
        Some(path_segs[0].as_str())
    } else {
        None
    };
    if let Some(stem) = embedded_stem {
        if let Some(src) = embedded_stdlib_source(stem) {
            return Ok((format!("<embedded:std/{}.polly>", stem), src.to_string()));
        }
    }
    let searched: Vec<String> = candidates
        .iter()
        .map(|p| p.display().to_string())
        .collect();
    Err(format!(
        "cannot find module `{}` (tried: {})",
        path_segs.join("."),
        searched.join(", ")
    ))
}

/// Elaborate a multi-file `.polly` program using a custom import resolver.
pub fn elaborate_polly_with_resolver(
    root_key: &str,
    root_src: &str,
    resolve: &mut dyn FnMut(&str, &[String]) -> Result<(String, String), String>,
) -> Result<LoadedProgram, String> {
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let (root_module, _, root_start_idx) = load_and_link_recursive(
        root_key,
        root_src,
        true,
        resolve,
        &mut visiting,
        &mut cache,
        &mut next_dep_id,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        false,
    )?;
    let boot_count = finalize_bootstrap_module(&mut entries, Some(&mut entry_fps));
    let checked = run_check_module_with_stack(&entries)
        .map_err(|e| format!("kernel module check failed: {}", e))?;
    Ok(LoadedProgram {
        root_module,
        entries,
        checked,
        root_start_idx: root_start_idx + boot_count,
    })
}

/// Load a `.polly` module string, resolving `import`s via `search_dirs` or embedded stdlib, and check it.
pub fn load_and_elaborate_polly_str(
    root_key: &str,
    root_src: &str,
    search_dirs: &[PathBuf],
) -> Result<LoadedProgram, String> {
    let mut resolver = |importer_key: &str, segs: &[String]| {
        resolve_polly_import(importer_key, segs, search_dirs)
    };
    elaborate_polly_with_resolver(root_key, root_src, &mut resolver)
}

/// Load a `.polly` file from disk, resolving all transitive `import`s and checking the linked program.
pub fn load_and_elaborate_polly_file(
    path: &Path,
    search_dirs: &[PathBuf],
) -> Result<LoadedProgram, String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("read `{}`: {}", path.display(), e))?;
    let root_src = fs::read_to_string(&canon)
        .map_err(|e| format!("read `{}`: {}", canon.display(), e))?;
    let root_key = canon.to_string_lossy().into_owned();
    load_and_elaborate_polly_str(&root_key, &root_src, search_dirs)
}

/// Elaborate a `.polly` surface AST into Layer 1 `KThmEntry`s and verify via `kernel::check_module`.
pub fn elaborate_module(
    smod: &SModule,
) -> Result<(String, Vec<KThmEntry>, Vec<CheckedThm>), SurfaceError> {
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();

    let mut link = LinkEnv::default();
    if !smod.imports.is_empty() {
        let mut resolver = |importer_key: &str, segs: &[String]| {
            resolve_polly_import(importer_key, segs, &[])
        };
        for imp in &smod.imports {
            let (dep_key, dep_src) = resolver("<memory>", &imp.path)
                .map_err(|e| SurfaceError::new(imp.span, e))?;
            let (_, dep_exp, dep_id) = load_and_link_recursive(
                &dep_key,
                &dep_src,
                false,
                &mut resolver,
                &mut visiting,
                &mut cache,
                &mut next_dep_id,
                &mut entries,
                &mut entry_fps,
                &mut entry_spans,
                &mut holes,
                false,
            )
            .map_err(|e| SurfaceError::new(imp.span, e))?;
            link.import_module(imp, dep_id, &dep_exp);
        }
    }

    elaborate_single_parsed_module(
        smod,
        link,
        true,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        None,
    )?;
    if !holes.is_empty() {
        return Err(format_holes_error(&holes));
    }

    finalize_bootstrap_module(&mut entries, Some(&mut entry_fps));
    let checked = run_check_module_with_stack(&entries).map_err(|e| {
        let sp = e
            .theorem
            .as_deref()
            .and_then(|n| entry_spans.get(n))
            .copied()
            .unwrap_or_else(Span::zero);
        SurfaceError::new(sp, format!("kernel module check failed: {}", e))
    })?;
    Ok((smod.name.clone(), entries, checked))
}

fn run_check_module_with_stack(
    entries: &[KThmEntry],
) -> Result<Vec<CheckedThm>, crate::kernel::KernelError> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::thread::scope(|s| {
            let handle = std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || check_module(entries))
                .expect("spawn kernel check thread with 64MB stack");
            handle.join().expect("kernel check thread panicked")
        })
    }
    #[cfg(target_arch = "wasm32")]
    {
        check_module(entries)
    }
}

/// Parse and elaborate a complete `.polly` module string.
pub fn parse_and_elaborate_polly(
    input: &str,
) -> Result<(String, Vec<KThmEntry>, Vec<CheckedThm>), SurfaceError> {
    let smod = parse_surface_module(input)?;
    elaborate_module(&smod)
}

/// Collect all `?` / `?label` goal holes from a `.polly` module string (resolving `std.*` imports).
pub fn collect_goal_holes(input: &str) -> Result<Vec<GoalHole>, SurfaceError> {
    let smod = parse_surface_module(input)?;
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();

    let mut link = LinkEnv::default();
    if !smod.imports.is_empty() {
        let mut resolver = |importer_key: &str, segs: &[String]| {
            resolve_polly_import(importer_key, segs, &[])
        };
        for imp in &smod.imports {
            let (dep_key, dep_src) = resolver("<memory>", &imp.path)
                .map_err(|e| SurfaceError::new(imp.span, e))?;
            let (_, dep_exp, dep_id) = load_and_link_recursive(
                &dep_key,
                &dep_src,
                false,
                &mut resolver,
                &mut visiting,
                &mut cache,
                &mut next_dep_id,
                &mut entries,
                &mut entry_fps,
                &mut entry_spans,
                &mut holes,
                true,
            )
            .map_err(|e| SurfaceError::new(imp.span, e))?;
            link.import_module(imp, dep_id, &dep_exp);
        }
    }

    elaborate_single_parsed_module(
        &smod,
        link,
        true,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        None,
    )?;
    if holes.is_empty() {
        finalize_bootstrap_module(&mut entries, Some(&mut entry_fps));
        run_check_module_with_stack(&entries).map_err(|e| {
            let sp = e
                .theorem
                .as_deref()
                .and_then(|n| entry_spans.get(n))
                .copied()
                .unwrap_or_else(Span::zero);
            SurfaceError::new(sp, format!("kernel module check failed: {}", e))
        })?;
    }
    Ok(holes)
}

/// Collect all `?` / `?label` goal holes from a `.polly` file and any transitive imports.
pub fn collect_goal_holes_file(
    path: &Path,
    search_dirs: &[PathBuf],
) -> Result<Vec<GoalHole>, String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("read `{}`: {}", path.display(), e))?;
    let root_src = fs::read_to_string(&canon)
        .map_err(|e| format!("read `{}`: {}", canon.display(), e))?;
    let root_key = canon.to_string_lossy().into_owned();
    let mut resolver = |importer_key: &str, segs: &[String]| {
        resolve_polly_import(importer_key, segs, search_dirs)
    };
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let _ = load_and_link_recursive(
        &root_key,
        &root_src,
        true,
        &mut resolver,
        &mut visiting,
        &mut cache,
        &mut next_dep_id,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        true,
    )?;
    if holes.is_empty() {
        finalize_bootstrap_module(&mut entries, Some(&mut entry_fps));
        run_check_module_with_stack(&entries)
            .map_err(|e| format!("kernel module check failed: {}", e))?;
    }
    Ok(holes)
}

/// Parse and elaborate a single surface expression (`polly eval --expr` / `polly bounds --expr`).
pub fn parse_and_elaborate_expr(ctx: &[Ty], input: &str) -> Result<(KTm, Ty), SurfaceError> {
    let stm = parse_surface_term(input)?;
    let empty_types = HashMap::new();
    let empty_defs = HashMap::new();
    let empty_amb = HashSet::new();
    let var_names: Vec<String> = (0..ctx.len()).map(|i| format!("x_{}", i)).collect();
    let mut scope = TermScope {
        type_defs: &empty_types,
        term_defs: &empty_defs,
        ambiguous_types: &empty_amb,
        ambiguous_terms: &empty_amb,
        ty_vars: Vec::new(),
        ctx: ctx.to_vec(),
        var_names,
    };
    scope.elab_tm_infer(&stm)
}

#[derive(Debug, Clone)]
pub struct InspectedTypeDef {
    pub name: String,
    pub span: Span,
    pub params: Vec<String>,
    pub body_pretty: String,
}

#[derive(Debug, Clone)]
pub struct InspectedDef {
    pub name: String,
    pub span: Span,
    pub is_rec_def: bool,
    pub params: Vec<(String, Ty)>,
    pub ret_ty: Ty,
    pub body: KTm,
    pub size_poly: String,
    pub cost_poly: String,
    pub synthesized_theorems: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct InspectedThm {
    pub name: String,
    pub span: Span,
    pub params: Vec<(String, Ty)>,
    pub goal: KFm,
    pub goal_pretty: String,
    pub declared_budget: Option<Footprint>,
    pub declared_theory: Option<STheoryBudget>,
    pub actual_footprint: Option<Footprint>,
    pub exported_footprint: Footprint,
    pub exported_theory: STheoryBudget,
    pub has_holes: bool,
    pub is_delta0_goal: bool,
    pub extractable_pi2: bool,
    pub extractable_kpt: bool,
    pub footprint_hint: Option<String>,
}

#[derive(Debug, Clone)]
pub struct InspectDiagnostic {
    pub span: Span,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct InspectReport {
    pub module_name: Option<String>,
    pub imports: Vec<String>,
    pub type_defs: Vec<InspectedTypeDef>,
    pub defs: Vec<InspectedDef>,
    pub theorems: Vec<InspectedThm>,
    pub holes: Vec<GoalHole>,
    pub errors: Vec<InspectDiagnostic>,
    pub warnings: Vec<InspectDiagnostic>,
    pub tactic_states: Vec<TacticStateSnapshot>,
    pub imported_defs: Vec<ImportedDefInfo>,
    pub imported_theorems: Vec<ImportedThmInfo>,
}

fn classify_thm_extractability(goal: &KFm, fp: Footprint, has_holes: bool) -> (bool, bool) {
    if has_holes {
        return (false, false);
    }
    let mut cur = goal;
    while let KFm::Forall(_, body) = cur {
        cur = body;
    }
    let mut inner = cur;
    let mut ex_count = 0usize;
    while let KFm::Exists(_, body) = inner {
        ex_count += 1;
        inner = body;
    }
    let pi2 = ex_count >= 1
        && matches!(fp.tier, IndTier::Delta0 | IndTier::Si2(0) | IndTier::Si2(1))
        && crate::kernel::is_delta0(inner);
    let kpt = fp.tier == IndTier::Delta0
        && match cur {
            KFm::Exists(_, body) => match body.as_ref() {
                KFm::Forall(_, matrix) => crate::kernel::is_delta0(matrix),
                _ => false,
            },
            _ => false,
        };
    (pi2, kpt)
}

fn inspect_polly_str_inner(
    root_key: &str,
    root_src: &str,
    search_dirs: &[PathBuf],
) -> InspectReport {
    let smod = match parse_surface_module(root_src) {
        Ok(m) => m,
        Err(se) => {
            return InspectReport {
                module_name: None,
                imports: Vec::new(),
                type_defs: Vec::new(),
                defs: Vec::new(),
                theorems: Vec::new(),
                holes: Vec::new(),
                errors: vec![InspectDiagnostic {
                    span: se.span,
                    message: se.message,
                }],
                warnings: Vec::new(),
                tactic_states: Vec::new(),
                imported_defs: Vec::new(),
                imported_theorems: Vec::new(),
            };
        }
    };

    let imports: Vec<String> = smod.imports.iter().map(|imp| imp.path.join(".")).collect();
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();
    let mut link = LinkEnv::default();
    let mut errors = Vec::new();
    let mut dep_hole_notices = Vec::new();

    let mut resolver =
        |importer_key: &str, segs: &[String]| resolve_polly_import(importer_key, segs, search_dirs);

    for imp in &smod.imports {
        match resolver(root_key, &imp.path) {
            Ok((dep_key, dep_src)) => {
                let before_dep_holes = holes.len();
                match load_and_link_recursive(
                    &dep_key,
                    &dep_src,
                    false,
                    &mut resolver,
                    &mut visiting,
                    &mut cache,
                    &mut next_dep_id,
                    &mut entries,
                    &mut entry_fps,
                    &mut entry_spans,
                    &mut holes,
                    true,
                ) {
                    Ok((_, dep_exp, dep_id)) => {
                        if holes.len() > before_dep_holes {
                            dep_hole_notices.push(InspectDiagnostic {
                                span: imp.span,
                                message: format!(
                                    "imported module `{}` contains open goal holes",
                                    imp.path.join(".")
                                ),
                            });
                        }
                        link.import_module(imp, dep_id, &dep_exp);
                    }
                    Err(msg) => errors.push(InspectDiagnostic {
                        span: imp.span,
                        message: msg,
                    }),
                }
            }
            Err(msg) => errors.push(InspectDiagnostic {
                span: imp.span,
                message: msg,
            }),
        }
    }

    if !errors.is_empty() {
        errors.extend(dep_hole_notices);
        return InspectReport {
            module_name: Some(smod.name),
            imports,
            type_defs: Vec::new(),
            defs: Vec::new(),
            theorems: Vec::new(),
            holes: Vec::new(),
            errors,
            warnings: Vec::new(),
            tactic_states: Vec::new(),
            imported_defs: Vec::new(),
            imported_theorems: Vec::new(),
        };
    }

    let imp_abbrevs = build_pretty_abbrevs(&link.term_defs);
    let mut imported_defs: Vec<ImportedDefInfo> = Vec::new();
    let mut imp_def_names: Vec<String> = link.term_defs.keys().cloned().collect();
    imp_def_names.sort();
    for name in imp_def_names {
        let tdef = &link.term_defs[&name];
        let pnames: Vec<String> = (0..tdef.params.len()).map(|i| format!("x{}", i)).collect();
        let sp = format_mpoly_named(&size_poly(&tdef.body), &pnames);
        let cp = format_mpoly_named(&cost_poly(&tdef.body), &pnames);
        let syn = link
            .rec_def_synthesized
            .get(&name)
            .cloned()
            .unwrap_or_default();
        imported_defs.push(ImportedDefInfo {
            name,
            params: tdef.params.clone(),
            ret_ty: tdef.ret.clone(),
            size_poly: sp,
            cost_poly: cp,
            synthesized_theorems: syn,
        });
    }
    let mut imported_theorems: Vec<ImportedThmInfo> = Vec::new();
    let mut imp_thm_names: Vec<String> = link.thms.keys().cloned().collect();
    imp_thm_names.sort();
    for name in imp_thm_names {
        let tsig = &link.thms[&name];
        let pnames: Vec<String> = (0..tsig.ctx.len()).map(|i| format!("x{}", i)).collect();
        imported_theorems.push(ImportedThmInfo {
            name,
            ctx: tsig.ctx.clone(),
            goal_pretty: pretty_kfm_with_abbrevs(&pnames, &tsig.goal, &imp_abbrevs),
            exported_theory: tsig.exported_theory,
        });
    }
    let mut all_term_defs_for_pretty = link.term_defs.clone();

    let root_holes_start = holes.len();
    let root_entries_start = entries.len();
    let mut tactic_states: Vec<TacticStateSnapshot> = Vec::new();
    let exported = match elaborate_single_parsed_module(
        &smod,
        link,
        true,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        Some(&mut tactic_states),
    ) {
        Ok(exp) => exp,
        Err(se) => {
            let root_holes = holes[root_holes_start..].to_vec();
            errors.push(InspectDiagnostic {
                span: se.span,
                message: se.message,
            });
            errors.extend(dep_hole_notices);
            return InspectReport {
                module_name: Some(smod.name),
                imports,
                type_defs: Vec::new(),
                defs: Vec::new(),
                theorems: Vec::new(),
                holes: root_holes,
                errors,
                warnings: Vec::new(),
                tactic_states,
                imported_defs,
                imported_theorems,
            };
        }
    };

    for (k, v) in &exported.term_defs {
        all_term_defs_for_pretty.insert(k.clone(), v.clone());
    }
    let mod_abbrevs = build_pretty_abbrevs(&all_term_defs_for_pretty);

    let root_holes = holes[root_holes_start..].to_vec();
    let mut checked_owned: Vec<CheckedThm> = Vec::new();
    let mut checked_by_name: HashMap<String, usize> = HashMap::new();
    if holes.is_empty() {
        let boot_count = finalize_bootstrap_module(&mut entries, Some(&mut entry_fps));
        match run_check_module_with_stack(&entries) {
            Ok(chk) => {
                checked_owned = chk;
                let root_begin = (root_entries_start + boot_count).min(checked_owned.len());
                for (i, c) in checked_owned.iter().enumerate().skip(root_begin) {
                    checked_by_name.insert(c.name.clone(), i);
                }
            }
            Err(ke) => {
                let sp = ke
                    .theorem
                    .as_deref()
                    .and_then(|n| entry_spans.get(n))
                    .copied()
                    .unwrap_or_else(Span::zero);
                errors.push(InspectDiagnostic {
                    span: sp,
                    message: format!("kernel module check failed: {}", ke),
                });
            }
        }
    } else {
        errors.extend(dep_hole_notices);
    }

    let mut type_defs = Vec::new();
    let mut defs = Vec::new();
    let mut theorems = Vec::new();
    let mut warnings = Vec::new();

    for decl in &smod.decls {
        match decl {
            SDecl::TypeDef {
                span,
                name,
                params,
                ..
            } => {
                if let Some(tdef) = exported.type_defs.get(name) {
                    type_defs.push(InspectedTypeDef {
                        name: name.clone(),
                        span: *span,
                        params: params.clone(),
                        body_pretty: pretty_ty(&tdef.kty),
                    });
                }
            }
            SDecl::TermDef {
                span,
                name,
                params,
                ..
            } => {
                if let Some(tdef) = exported.term_defs.get(name) {
                    let param_names: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
                    let typed_params: Vec<(String, Ty)> = param_names
                        .iter()
                        .cloned()
                        .zip(tdef.params.iter().cloned())
                        .collect();
                    let sp = format_mpoly_named(&size_poly(&tdef.body), &param_names);
                    let cp = format_mpoly_named(&cost_poly(&tdef.body), &param_names);
                    defs.push(InspectedDef {
                        name: name.clone(),
                        span: *span,
                        is_rec_def: false,
                        params: typed_params,
                        ret_ty: tdef.ret.clone(),
                        body: tdef.body.clone(),
                        size_poly: sp,
                        cost_poly: cp,
                        synthesized_theorems: Vec::new(),
                    });
                }
            }
            SDecl::RecDef {
                span,
                name,
                params,
                ..
            } => {
                if let Some(tdef) = exported.term_defs.get(name) {
                    let param_names: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
                    let typed_params: Vec<(String, Ty)> = param_names
                        .iter()
                        .cloned()
                        .zip(tdef.params.iter().cloned())
                        .collect();
                    let sp = format_mpoly_named(&size_poly(&tdef.body), &param_names);
                    let cp = format_mpoly_named(&cost_poly(&tdef.body), &param_names);
                    let synthesized_theorems = exported
                        .rec_def_synthesized
                        .get(name)
                        .cloned()
                        .unwrap_or_default();
                    defs.push(InspectedDef {
                        name: name.clone(),
                        span: *span,
                        is_rec_def: true,
                        params: typed_params,
                        ret_ty: tdef.ret.clone(),
                        body: tdef.body.clone(),
                        size_poly: sp,
                        cost_poly: cp,
                        synthesized_theorems,
                    });
                }
            }
            SDecl::Theorem {
                span,
                name,
                params,
                max_footprint,
                ..
            } => {
                if let Some(tsig) = exported.thms.get(name) {
                    let param_names: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
                    let typed_params: Vec<(String, Ty)> = param_names
                        .iter()
                        .cloned()
                        .zip(tsig.ctx.iter().cloned())
                        .collect();
                    let has_holes = root_holes.iter().any(|h| h.theorem_name == *name);
                    let chk_ref = checked_by_name.get(name).map(|&idx| &checked_owned[idx]);
                    let actual_fp = chk_ref.map(|c| c.actual_footprint);
                    let exported_fp = chk_ref
                        .map(|c| c.exported_footprint)
                        .unwrap_or(tsig.exported_footprint);
                    let effective_fp = actual_fp.unwrap_or(exported_fp);
                    let is_d0 = crate::kernel::is_delta0(&tsig.goal);
                    let (ext_pi2, ext_kpt) =
                        classify_thm_extractability(&tsig.goal, effective_fp, has_holes);
                    let footprint_hint = if !has_holes {
                        if let (Some(decl_th), Some(act_fp)) = (*max_footprint, actual_fp) {
                            let act_th = STheoryBudget::Exact(act_fp);
                            let looser = match decl_th {
                                STheoryBudget::Exact(dfp) => act_fp.le(dfp) && act_fp != dfp,
                                STheoryBudget::S2 => act_fp.mode == Mode::Intuitionistic,
                                STheoryBudget::IS2 => false,
                            };
                            if looser {
                                let hint = format!(
                                    "theorem `{}` declares budget [{}], but its proof only uses [{}]",
                                    name,
                                    decl_th.theory_name(),
                                    act_th.theory_name()
                                );
                                warnings.push(InspectDiagnostic {
                                    span: *span,
                                    message: hint.clone(),
                                });
                                Some(hint)
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    theorems.push(InspectedThm {
                        name: name.clone(),
                        span: *span,
                        params: typed_params,
                        goal: tsig.goal.clone(),
                        goal_pretty: pretty_kfm_with_abbrevs(&param_names, &tsig.goal, &mod_abbrevs),
                        declared_budget: max_footprint.and_then(|b| b.exact_footprint()),
                        declared_theory: *max_footprint,
                        actual_footprint: actual_fp,
                        exported_footprint: exported_fp,
                        exported_theory: tsig.exported_theory,
                        has_holes,
                        is_delta0_goal: is_d0,
                        extractable_pi2: ext_pi2,
                        extractable_kpt: ext_kpt,
                        footprint_hint,
                    });
                }
            }
        }
    }

    InspectReport {
        module_name: Some(smod.name),
        imports,
        type_defs,
        defs,
        theorems,
        holes: root_holes,
        errors,
        warnings,
        tactic_states,
        imported_defs,
        imported_theorems,
    }
}

/// Inspect a `.polly` module string for declarations, bounds, footprints, goal holes, and errors.
pub fn inspect_polly_str(
    root_key: &str,
    root_src: &str,
    search_dirs: &[PathBuf],
) -> InspectReport {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let key = root_key.to_string();
        let src = root_src.to_string();
        let dirs = search_dirs.to_vec();
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .name("polly-inspect".to_string())
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || inspect_polly_str_inner(&key, &src, &dirs))
                .expect("spawn inspect thread")
                .join()
                .expect("inspect thread panicked")
        })
    }
    #[cfg(target_arch = "wasm32")]
    {
        inspect_polly_str_inner(root_key, root_src, search_dirs)
    }
}

/// Inspect a `.polly` file on disk.
pub fn inspect_polly_file(path: &Path, search_dirs: &[PathBuf]) -> Result<InspectReport, String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("read `{}`: {}", path.display(), e))?;
    let root_src = fs::read_to_string(&canon)
        .map_err(|e| format!("read `{}`: {}", canon.display(), e))?;
    let root_key = canon.to_string_lossy().into_owned();
    Ok(inspect_polly_str(&root_key, &root_src, search_dirs))
}

fn parse_and_elaborate_expr_in_str_inner(
    root_key: &str,
    root_src: &str,
    search_dirs: &[PathBuf],
    ctx: &[Ty],
    expr_src: &str,
) -> Result<(KTm, Ty), String> {
    let mut smod = parse_surface_module(root_src).map_err(|e| e.to_string())?;
    smod.decls.retain(|d| !matches!(d, SDecl::Theorem { .. }));
    let mut visiting = Vec::new();
    let mut cache = HashMap::new();
    let mut next_dep_id = 0usize;
    let mut entries = Vec::new();
    let mut entry_fps = Vec::new();
    let mut entry_spans = HashMap::new();
    let mut holes = Vec::new();
    let mut link = LinkEnv::default();

    let mut resolver =
        |importer_key: &str, segs: &[String]| resolve_polly_import(importer_key, segs, search_dirs);
    for imp in &smod.imports {
        let (dep_key, dep_src) = resolver(root_key, &imp.path)
            .map_err(|e| format!("{}:{}:{}: {}", root_key, imp.span.line, imp.span.col, e))?;
        let (_, dep_exp, dep_id) = load_and_link_recursive(
            &dep_key,
            &dep_src,
            false,
            &mut resolver,
            &mut visiting,
            &mut cache,
            &mut next_dep_id,
            &mut entries,
            &mut entry_fps,
            &mut entry_spans,
            &mut holes,
            true,
        )?;
        link.import_module(imp, dep_id, &dep_exp);
    }

    let exported = elaborate_single_parsed_module(
        &smod,
        link.clone(),
        true,
        &mut entries,
        &mut entry_fps,
        &mut entry_spans,
        &mut holes,
        None,
    )
    .map_err(|e| e.to_string())?;

    for (k, v) in exported.type_defs {
        link.ambiguous_types.remove(&k);
        link.type_defs.insert(k, v);
    }
    for (k, v) in exported.term_defs {
        link.ambiguous_terms.remove(&k);
        link.term_defs.insert(k, v);
    }

    let stm = parse_surface_term(expr_src).map_err(|e| e.to_string())?;
    let var_names: Vec<String> = (0..ctx.len()).map(|i| format!("x_{}", i)).collect();
    let mut scope = TermScope {
        type_defs: &link.type_defs,
        term_defs: &link.term_defs,
        ambiguous_types: &link.ambiguous_types,
        ambiguous_terms: &link.ambiguous_terms,
        ty_vars: Vec::new(),
        ctx: ctx.to_vec(),
        var_names,
    };
    scope.elab_tm_infer(&stm).map_err(|e| e.to_string())
}

/// Elaborate a surface expression in the scope of a `.polly` module string.
pub fn parse_and_elaborate_expr_in_str(
    root_key: &str,
    root_src: &str,
    search_dirs: &[PathBuf],
    ctx: &[Ty],
    expr_src: &str,
) -> Result<(KTm, Ty), String> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let key = root_key.to_string();
        let src = root_src.to_string();
        let dirs = search_dirs.to_vec();
        let ctx_owned = ctx.to_vec();
        let expr = expr_src.to_string();
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .name("polly-expr-in-mod".to_string())
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(s, || {
                    parse_and_elaborate_expr_in_str_inner(&key, &src, &dirs, &ctx_owned, &expr)
                })
                .expect("spawn module expr thread")
                .join()
                .expect("module expr thread panicked")
        })
    }
    #[cfg(target_arch = "wasm32")]
    {
        parse_and_elaborate_expr_in_str_inner(root_key, root_src, search_dirs, ctx, expr_src)
    }
}

/// Elaborate a surface expression in the scope of a `.polly` file on disk.
pub fn parse_and_elaborate_expr_in_file(
    path: &Path,
    search_dirs: &[PathBuf],
    ctx: &[Ty],
    expr_src: &str,
) -> Result<(KTm, Ty), String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("read `{}`: {}", path.display(), e))?;
    let root_src = fs::read_to_string(&canon)
        .map_err(|e| format!("read `{}`: {}", canon.display(), e))?;
    let root_key = canon.to_string_lossy().into_owned();
    parse_and_elaborate_expr_in_str(&root_key, &root_src, search_dirs, ctx, expr_src)
}
