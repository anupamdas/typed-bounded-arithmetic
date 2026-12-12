//! Bidirectional type/term/formula/tactic elaborator from `.mupv` AST down to
//! verified Layer 1 `KThmEntry` certificates (`prover::kernel::check_module`).

use std::collections::HashMap;

use crate::kernel::formulas::kfm_inst_args;
use crate::kernel::terms::list_ktm_subst as kernel_list_ktm_subst;
use crate::kernel::types::up_ren;
use crate::kernel::{
    check_kaxiom, check_kfm, check_module, def_ktm, emp_ktm, f_list, f_n1, ind_hyp_ante,
    infer_ktype, is_closed, kfm_bexists_prec, kfm_bexists_strict_sub, kfm_bexists_sub,
    kfm_bforall_prec, kfm_bforall_strict_sub, kfm_bforall_sub, kfm_eq_erased, kfm_iff,
    kfm_not, kfm_prec, kfm_ren, kfm_shift, kfm_strict_sub, kfm_subst0, ktm_cons, ktm_eq_erased,
    ktm_ff, ktm_nat, ktm_nil, ktm_shift, ktm_subst, ktm_subst0, ktm_succ, ktm_tt, ty_inst,
    ty_list, ty_n1, ty_pure_tree, ty_rose, ty_subst0, ty_two, ty_w2, unfold_mu, wf_ty, CheckedThm,
    Ctx, Footprint, KAxiom, KFm, KProof, KThmEntry, KTm, Mode, Ty,
};
use crate::surface::ast::*;
use crate::surface::lexer::{Span, SurfaceError};
use crate::surface::parser::{parse_surface_module, parse_surface_term};
use crate::tactics::{
    abstract_term_in_fm, build_rw_step, prove_cong, prove_list_ind, prove_n1_ind, prove_sub_ind,
    prove_sub_refl, reduce_term_eq, select_general_ind_axiom,
};

#[derive(Debug, Clone)]
struct TypeDef {
    params: Vec<String>,
    body: STy,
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
}

#[derive(Debug, Clone)]
struct TermScope<'a> {
    type_defs: &'a HashMap<String, TypeDef>,
    term_defs: &'a HashMap<String, TermDef>,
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
                let tdef = self.type_defs.get(name).ok_or_else(|| {
                    SurfaceError::new(*sp, format!("unbound type or constructor `{}`", name))
                })?;
                if tdef.params.len() != args.len() {
                    return Err(SurfaceError::new(
                        *sp,
                        format!(
                            "type `{}` expects {} parameter(s), got {}",
                            name,
                            tdef.params.len(),
                            args.len()
                        ),
                    ));
                }
                let elab_args: Result<Vec<Ty>, SurfaceError> =
                    args.iter().map(|a| self.elab_ty_with(tvs, a)).collect();
                let elab_args = elab_args?;
                // Elaborate `tdef.body` in `[params[0], ..., params[k-1]]` and instantiate.
                let mut inner_tvs = tdef.params.clone();
                let raw_body = self.elab_ty_with(&mut inner_tvs, &tdef.body)?;
                Ok(ty_inst(&elab_args, &raw_body))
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
                Err(SurfaceError::new(
                    *sp,
                    format!("unbound term variable or definition `{}`", name),
                ))
            }
            STm::Call(sp, name, args) => {
                let d = self.term_defs.get(name).ok_or_else(|| {
                    SurfaceError::new(*sp, format!("unknown function definition `{}`", name))
                })?;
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
                for (arg_tm, param_ty) in args.iter().zip(d.params.iter()) {
                    elab_args.push(self.elab_tm_check(arg_tm, param_ty)?);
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
            STm::Ann(_, inner, sty) => {
                let target = self.elab_closed_ty(sty)?;
                let k = self.elab_tm_check(inner, &target)?;
                Ok((k, target))
            }
        }
    }

    fn elab_tm_check(&mut self, stm: &STm, expected: &Ty) -> Result<KTm, SurfaceError> {
        match stm {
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

#[derive(Debug, Clone)]
struct ProofEnv<'a> {
    type_defs: &'a HashMap<String, TypeDef>,
    term_defs: &'a HashMap<String, TermDef>,
    thms: &'a HashMap<String, ThmSig>,
    max_footprint: Option<Footprint>,
    ctx: Ctx,
    var_names: Vec<String>,
    hyp_names: Vec<String>,
    hyp_fms: Vec<KFm>,
}

impl<'a> ProofEnv<'a> {
    fn term_scope(&self) -> TermScope<'a> {
        TermScope {
            type_defs: self.type_defs,
            term_defs: self.term_defs,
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

    fn elab_proof(
        &self,
        sprf: &SProof,
        expected: Option<&KFm>,
    ) -> Result<(KFm, KProof), SurfaceError> {
        match sprf {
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
                if args.is_empty() {
                    if let Some((idx, fm)) = self.lookup_hyp(name) {
                        if let Some(exp) = expected {
                            if !kfm_eq_erased(fm, exp) {
                                return Err(SurfaceError::new(
                                    *sp,
                                    format!("hypothesis `{}` does not match goal", name),
                                ));
                            }
                        }
                        return Ok((fm.clone(), KProof::Hyp(idx)));
                    }
                }
                let thm = self.thms.get(name).ok_or_else(|| {
                    SurfaceError::new(*sp, format!("unbound hypothesis or lemma `{}`", name))
                })?;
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
                let (fm, _) = check_kaxiom(&self.ctx, &ax)
                    .map_err(|e| SurfaceError::new(*sp, e.message))?;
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
                    crate::format::print_kfm(goal)
                ),
            ));
        };

        let sp = first.span();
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
                let (eq_fm, p_eq) = self.elab_proof(sprf, None)?;
                let (sig, s, t) = match eq_fm {
                    KFm::Eq(sig, s, t) => (sig, s, t),
                    _ => {
                        return Err(SurfaceError::new(
                            sprf.span(),
                            "`rw` expects a proof of an equality `s = t`",
                        ))
                    }
                };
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
            STactic::Simp(_) => match goal {
                KFm::Eq(sig, lhs, rhs) => {
                    let (lhs_nf, p_l) =
                        reduce_term_eq(&self.ctx, lhs, 64).map_err(|e| SurfaceError::new(sp, e))?;
                    let (rhs_nf, p_r) =
                        reduce_term_eq(&self.ctx, rhs, 64).map_err(|e| SurfaceError::new(sp, e))?;
                    let next_goal = KFm::Eq(sig.clone(), lhs_nf.clone(), rhs_nf.clone());
                    let p_mid = self.elab_tactic_seq(rest, &next_goal)?;
                    let mut acc = if !ktm_eq_erased(lhs, &lhs_nf) {
                        KProof::EqTrans(Box::new(p_l), Box::new(p_mid))
                    } else {
                        p_mid
                    };
                    if !ktm_eq_erased(rhs, &rhs_nf) {
                        acc = KProof::EqTrans(Box::new(acc), Box::new(KProof::EqSym(Box::new(p_r))));
                    }
                    Ok(acc)
                }
                _ => Err(SurfaceError::new(
                    sp,
                    "`simp` expects an equality goal `lhs = rhs`",
                )),
            },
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
                        let (lhs_nf, p_l) = reduce_term_eq(&self.ctx, lhs, 64)
                            .map_err(|e| SurfaceError::new(sp, e))?;
                        let (rhs_nf, p_r) = reduce_term_eq(&self.ctx, rhs, 64)
                            .map_err(|e| SurfaceError::new(sp, e))?;
                        if !ktm_eq_erased(&lhs_nf, &rhs_nf) {
                            return Err(SurfaceError::new(
                                sp,
                                format!(
                                    "simp_eq: normal forms differ (`{}` vs `{}`)",
                                    crate::format::print_ktm(&lhs_nf),
                                    crate::format::print_ktm(&rhs_nf)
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
                let (orig_fm, orig_prf) = self.elab_proof(sprf, None)?;
                let try_peel = |mut cur_fm: KFm, mut cur_prf: KProof| -> Option<(KProof, Vec<KFm>)> {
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
                        let _ = &mut cur_prf;
                        None
                    }
                };
                let (mut cur_prf, sub_goals) = if let Some(res) =
                    try_peel(orig_fm.clone(), orig_prf.clone())
                {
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

                let env_l = self.with_term_binder(l_var.clone(), sig.clone());
                let goal_l = kfm_subst0(
                    &KTm::Inl(sig.clone(), tau.clone(), Box::new(KTm::Var(0))),
                    &motive_lifted,
                );
                let pl = env_l.elab_tactic_seq(l_tacs, &goal_l)?;

                let env_r = self.with_term_binder(r_var.clone(), tau.clone());
                let goal_r =
                    kfm_subst0(&KTm::Inr(sig, tau, Box::new(KTm::Var(0))), &motive_lifted);
                let pr = env_r.elab_tactic_seq(r_tacs, &goal_r)?;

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
                let p_lem = KProof::Lem(kphi.clone());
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
                let base_goal = kfm_subst0(&crate::kernel::ktm_zero_n1(), &phi);
                let p_base = self.elab_tactic_seq(zero_tacs, &base_goal)?;

                let env_k = self.with_term_binder(k_var.clone(), n1);
                let env_ih = env_k.with_hyp(ih_hyp.clone(), phi.clone());
                let phi_lifted = kfm_ren(&phi, &|i| up_ren(&|j| j + 1, i));
                let succ_goal = kfm_subst0(&ktm_succ(KTm::Var(0)), &phi_lifted);
                let p_step = env_ih.elab_tactic_seq(succ_tacs, &succ_goal)?;

                prove_n1_ind(
                    &self.ctx,
                    &u,
                    &phi,
                    p_base,
                    p_step,
                    self.max_footprint,
                )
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

                prove_list_ind(
                    &self.ctx,
                    &elem_ty,
                    &u,
                    &phi,
                    p_nil,
                    p_cons,
                    self.max_footprint,
                )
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
                let (ind_mode, ind_ax) = select_general_ind_axiom(
                    &tau,
                    &u,
                    &phi,
                    *hint,
                    self.max_footprint,
                )
                .map_err(|e| SurfaceError::new(sp, e))?;

                let env_x = self.with_term_binder(x_var.clone(), tau.clone());
                let bnd_fm = KFm::Sub(tau.clone(), tau.clone(), KTm::Var(0), ktm_shift(&u));
                let ih_fm = ind_hyp_ante(ind_mode, &tau, &phi);
                let env_bnd = env_x.with_hyp(bnd_hyp.clone(), bnd_fm);
                let env_ih = env_bnd.with_hyp(ih_hyp.clone(), ih_fm);
                let p_body = env_ih.elab_tactic_seq(body, &phi)?;

                prove_sub_ind(&self.ctx, &u, &phi, ind_mode, ind_ax, p_body)
                    .map_err(|e| SurfaceError::new(sp, e))
            }
        }
    }
}

/// Elaborate a `.mupv` surface AST into Layer 1 `KThmEntry`s and verify via `kernel::check_module`.
pub fn elaborate_module(
    smod: &SModule,
) -> Result<(String, Vec<KThmEntry>, Vec<CheckedThm>), SurfaceError> {
    let mut type_defs: HashMap<String, TypeDef> = HashMap::new();
    let mut term_defs: HashMap<String, TermDef> = HashMap::new();
    let mut thms: HashMap<String, ThmSig> = HashMap::new();
    let mut entries: Vec<KThmEntry> = Vec::new();

    for decl in &smod.decls {
        match decl {
            SDecl::TypeDef {
                span,
                name,
                params,
                body,
            } => {
                if type_defs.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate type definition `{}`", name),
                    ));
                }
                let scope = TermScope {
                    type_defs: &type_defs,
                    term_defs: &term_defs,
                    ty_vars: params.clone(),
                    ctx: Vec::new(),
                    var_names: Vec::new(),
                };
                let kty = scope.elab_ty(body)?;
                if !wf_ty(params.len(), &kty) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("type `{}` has free type variables beyond declared parameters", name),
                    ));
                }
                type_defs.insert(
                    name.clone(),
                    TypeDef {
                        params: params.clone(),
                        body: body.clone(),
                    },
                );
            }
            SDecl::TermDef {
                span,
                name,
                params,
                ret,
                body,
            } => {
                if term_defs.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate definition `{}`", name),
                    ));
                }
                let base_scope = TermScope {
                    type_defs: &type_defs,
                    term_defs: &term_defs,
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
                    type_defs: &type_defs,
                    term_defs: &term_defs,
                    ty_vars: Vec::new(),
                    ctx: ctx.clone(),
                    var_names,
                };
                let kbody = body_scope.elab_tm_check(body, &ret_ty)?;
                if infer_ktype(&ctx, &kbody).as_ref() != Some(&ret_ty) {
                    return Err(SurfaceError::new(*span, "kernel type check failed on `def` body"));
                }
                term_defs.insert(
                    name.clone(),
                    TermDef {
                        params: ctx,
                        ret: ret_ty,
                        body: kbody,
                    },
                );
            }
            SDecl::Theorem {
                span,
                name,
                params,
                goal,
                max_footprint,
                proof,
            } => {
                if thms.contains_key(name) {
                    return Err(SurfaceError::new(
                        *span,
                        format!("duplicate theorem `{}`", name),
                    ));
                }
                let base_scope = TermScope {
                    type_defs: &type_defs,
                    term_defs: &term_defs,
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
                let proof_env = ProofEnv {
                    type_defs: &type_defs,
                    term_defs: &term_defs,
                    thms: &thms,
                    max_footprint: *max_footprint,
                    ctx: ctx.clone(),
                    var_names,
                    hyp_names: Vec::new(),
                    hyp_fms: Vec::new(),
                };
                let kgoal = proof_env.elab_fm(goal)?;
                proof_env.check_closed_kfm(goal.span(), &kgoal)?;
                let (_, kproof) = proof_env.elab_proof(proof, Some(&kgoal))?;

                let thm_id = entries.len();
                let entry = KThmEntry {
                    name: name.clone(),
                    ctx: ctx.clone(),
                    goal: kgoal.clone(),
                    max_footprint: *max_footprint,
                    proof: kproof,
                };
                // Immediately validate via Layer 1 kernel check on prefix
                entries.push(entry);
                let partial_checked = run_check_module_with_stack(&entries)
                    .map_err(|e| SurfaceError::new(*span, format!("kernel rejected theorem: {}", e)))?;
                let last_chk = partial_checked.last().unwrap();
                thms.insert(
                    name.clone(),
                    ThmSig {
                        id: thm_id,
                        ctx,
                        goal: kgoal,
                    },
                );
                let _ = (last_chk, f_n1(), f_list(&Ty::One));
            }
        }
    }

    let checked = run_check_module_with_stack(&entries)
        .map_err(|e| SurfaceError::new(Span::zero(), format!("kernel module check failed: {}", e)))?;
    Ok((smod.name.clone(), entries, checked))
}

fn run_check_module_with_stack(
    entries: &[KThmEntry],
) -> Result<Vec<CheckedThm>, crate::kernel::KernelError> {
    std::thread::scope(|s| {
        let handle = std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(s, || check_module(entries))
            .expect("spawn kernel check thread with 16MB stack");
        handle.join().expect("kernel check thread panicked")
    })
}

/// Parse and elaborate a complete `.mupv` module string.
pub fn parse_and_elaborate_mupv(
    input: &str,
) -> Result<(String, Vec<KThmEntry>, Vec<CheckedThm>), SurfaceError> {
    let smod = parse_surface_module(input)?;
    elaborate_module(&smod)
}

/// Parse and elaborate a single surface expression (`mupv eval --expr` / `mupv bounds --expr`).
pub fn parse_and_elaborate_expr(ctx: &[Ty], input: &str) -> Result<(KTm, Ty), SurfaceError> {
    let stm = parse_surface_term(input)?;
    let empty_types = HashMap::new();
    let empty_defs = HashMap::new();
    let var_names: Vec<String> = (0..ctx.len()).map(|i| format!("x_{}", i)).collect();
    let mut scope = TermScope {
        type_defs: &empty_types,
        term_defs: &empty_defs,
        ty_vars: Vec::new(),
        ctx: ctx.to_vec(),
        var_names,
    };
    scope.elab_tm_infer(&stm)
}
