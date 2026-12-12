//! Annotated kernel terms (`ktm`) and deterministic type inference matching `KernelChecker.v`.

use crate::kernel::types::{
    inhab_ty, is_closed, is_inhabited, ty_inst, ty_list, ty_n1, ty_shift, ty_subst, ty_subst0,
    ty_two, unfold_mu, up_ren, wf_ty, Ty,
};

/// Fully annotated kernel term matching `KernelChecker.ktm`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KTm {
    Var(usize),
    Absurd(Ty, Box<KTm>),
    Unit,
    Pair(Box<KTm>, Box<KTm>),
    Fst(Box<KTm>),
    Snd(Box<KTm>),
    Inl(Ty, Ty, Box<KTm>),
    Inr(Ty, Ty, Box<KTm>),
    Case(Box<KTm>, Box<KTm>, Box<KTm>),
    In(Ty, Box<KTm>),
    Out(Box<KTm>),
    Map {
        func_ty: Ty,
        alphas: Vec<Ty>,
        arg: Box<KTm>,
        branches: Vec<KTm>,
    },
    Norm(Box<KTm>),
    Add(Box<KTm>, Box<KTm>),
    Mul(Box<KTm>, Box<KTm>),
    Iter {
        f_body: Ty,
        target_ty: Ty,
        scrut: Box<KTm>,
        step: Box<KTm>,
        bound: Box<KTm>,
    },
}

/// Apply renaming `xi` to all free term variables in `tm`.
///
/// Sort annotations (`alphas`, `func_ty`, `target_ty`, etc.) represent closed or
/// functor-bound types and do not contain term variables.
pub fn ktm_ren(tm: &KTm, xi: &dyn Fn(usize) -> usize) -> KTm {
    match tm {
        KTm::Var(x) => KTm::Var(xi(*x)),
        KTm::Absurd(s, r) => KTm::Absurd(s.clone(), Box::new(ktm_ren(r, xi))),
        KTm::Unit => KTm::Unit,
        KTm::Pair(a, b) => KTm::Pair(Box::new(ktm_ren(a, xi)), Box::new(ktm_ren(b, xi))),
        KTm::Fst(r) => KTm::Fst(Box::new(ktm_ren(r, xi))),
        KTm::Snd(r) => KTm::Snd(Box::new(ktm_ren(r, xi))),
        KTm::Inl(s, t, r) => KTm::Inl(s.clone(), t.clone(), Box::new(ktm_ren(r, xi))),
        KTm::Inr(s, t, r) => KTm::Inr(s.clone(), t.clone(), Box::new(ktm_ren(r, xi))),
        KTm::Case(r, u, v) => {
            let lifted = |i| up_ren(xi, i);
            KTm::Case(
                Box::new(ktm_ren(r, xi)),
                Box::new(ktm_ren(u, &lifted)),
                Box::new(ktm_ren(v, &lifted)),
            )
        }
        KTm::In(f, r) => KTm::In(f.clone(), Box::new(ktm_ren(r, xi))),
        KTm::Out(r) => KTm::Out(Box::new(ktm_ren(r, xi))),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let lifted = |i| up_ren(xi, i);
            KTm::Map {
                func_ty: func_ty.clone(),
                alphas: alphas.clone(),
                arg: Box::new(ktm_ren(arg, xi)),
                branches: branches.iter().map(|b| ktm_ren(b, &lifted)).collect(),
            }
        }
        KTm::Norm(r) => KTm::Norm(Box::new(ktm_ren(r, xi))),
        KTm::Add(a, b) => KTm::Add(Box::new(ktm_ren(a, xi)), Box::new(ktm_ren(b, xi))),
        KTm::Mul(a, b) => KTm::Mul(Box::new(ktm_ren(a, xi)), Box::new(ktm_ren(b, xi))),
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let lifted = |i| up_ren(xi, i);
            KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(ktm_ren(scrut, xi)),
                step: Box::new(ktm_ren(step, &lifted)),
                bound: Box::new(ktm_ren(bound, xi)),
            }
        }
    }
}

/// Shift all free term variables up by `1`.
pub fn ktm_shift(tm: &KTm) -> KTm {
    ktm_ren(tm, &|i| i + 1)
}

/// Lift a term substitution under one term binder.
pub fn up_ktm(sigma: &dyn Fn(usize) -> KTm, i: usize) -> KTm {
    if i == 0 {
        KTm::Var(0)
    } else {
        ktm_shift(&sigma(i - 1))
    }
}

/// Capture-avoiding parallel term substitution.
pub fn ktm_subst(tm: &KTm, sigma: &dyn Fn(usize) -> KTm) -> KTm {
    match tm {
        KTm::Var(x) => sigma(*x),
        KTm::Absurd(s, r) => KTm::Absurd(s.clone(), Box::new(ktm_subst(r, sigma))),
        KTm::Unit => KTm::Unit,
        KTm::Pair(a, b) => KTm::Pair(Box::new(ktm_subst(a, sigma)), Box::new(ktm_subst(b, sigma))),
        KTm::Fst(r) => KTm::Fst(Box::new(ktm_subst(r, sigma))),
        KTm::Snd(r) => KTm::Snd(Box::new(ktm_subst(r, sigma))),
        KTm::Inl(s, t, r) => KTm::Inl(s.clone(), t.clone(), Box::new(ktm_subst(r, sigma))),
        KTm::Inr(s, t, r) => KTm::Inr(s.clone(), t.clone(), Box::new(ktm_subst(r, sigma))),
        KTm::Case(r, u, v) => {
            let lifted = |i| up_ktm(sigma, i);
            KTm::Case(
                Box::new(ktm_subst(r, sigma)),
                Box::new(ktm_subst(u, &lifted)),
                Box::new(ktm_subst(v, &lifted)),
            )
        }
        KTm::In(f, r) => KTm::In(f.clone(), Box::new(ktm_subst(r, sigma))),
        KTm::Out(r) => KTm::Out(Box::new(ktm_subst(r, sigma))),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let lifted = |i| up_ktm(sigma, i);
            KTm::Map {
                func_ty: func_ty.clone(),
                alphas: alphas.clone(),
                arg: Box::new(ktm_subst(arg, sigma)),
                branches: branches.iter().map(|b| ktm_subst(b, &lifted)).collect(),
            }
        }
        KTm::Norm(r) => KTm::Norm(Box::new(ktm_subst(r, sigma))),
        KTm::Add(a, b) => KTm::Add(Box::new(ktm_subst(a, sigma)), Box::new(ktm_subst(b, sigma))),
        KTm::Mul(a, b) => KTm::Mul(Box::new(ktm_subst(a, sigma)), Box::new(ktm_subst(b, sigma))),
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let lifted = |i| up_ktm(sigma, i);
            KTm::Iter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(ktm_subst(scrut, sigma)),
                step: Box::new(ktm_subst(step, &lifted)),
                bound: Box::new(ktm_subst(bound, sigma)),
            }
        }
    }
}

/// Substitute `arg` for `Var(0)` in `body`, decrementing remaining variables.
pub fn ktm_subst0(arg: &KTm, body: &KTm) -> KTm {
    let sub = |i| {
        if i == 0 {
            arg.clone()
        } else {
            KTm::Var(i - 1)
        }
    };
    ktm_subst(body, &sub)
}

/// Parallel substitution induced by a vector of lemma arguments `args`.
pub fn list_ktm_subst(args: &[KTm], i: usize) -> KTm {
    if i < args.len() {
        args[i].clone()
    } else {
        KTm::Var(i - args.len())
    }
}

/// Whether free variable `v` occurs in `tm` (`uses_var` in `Formulas.v`).
pub fn uses_var(v: usize, tm: &KTm) -> bool {
    match tm {
        KTm::Var(x) => *x == v,
        KTm::Absurd(_, r)
        | KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r)
        | KTm::Norm(r) => uses_var(v, r),
        KTm::Unit => false,
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => uses_var(v, a) || uses_var(v, b),
        KTm::Case(r, u, v_br) => uses_var(v, r) || uses_var(v + 1, u) || uses_var(v + 1, v_br),
        KTm::Map { arg, branches, .. } => {
            uses_var(v, arg) || branches.iter().any(|b| uses_var(v + 1, b))
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => uses_var(v, scrut) || uses_var(v + 1, step) || uses_var(v, bound),
    }
}

/// Syntactic equality modulo erasure to Rocq `tm` (`tm_eqb (erase_ktm a) (erase_ktm b)`).
///
/// The only distinction between `ktm` and `tm` is that `KTm::Map` carries `alphas`.
pub fn ktm_eq_erased(a: &KTm, b: &KTm) -> bool {
    match (a, b) {
        (KTm::Var(x), KTm::Var(y)) => x == y,
        (KTm::Absurd(s1, r1), KTm::Absurd(s2, r2)) => s1 == s2 && ktm_eq_erased(r1, r2),
        (KTm::Unit, KTm::Unit) => true,
        (KTm::Pair(a1, b1), KTm::Pair(a2, b2)) => ktm_eq_erased(a1, a2) && ktm_eq_erased(b1, b2),
        (KTm::Fst(r1), KTm::Fst(r2))
        | (KTm::Snd(r1), KTm::Snd(r2))
        | (KTm::Out(r1), KTm::Out(r2))
        | (KTm::Norm(r1), KTm::Norm(r2)) => ktm_eq_erased(r1, r2),
        (KTm::Inl(s1, t1, r1), KTm::Inl(s2, t2, r2))
        | (KTm::Inr(s1, t1, r1), KTm::Inr(s2, t2, r2)) => {
            s1 == s2 && t1 == t2 && ktm_eq_erased(r1, r2)
        }
        (KTm::Case(r1, u1, v1), KTm::Case(r2, u2, v2)) => {
            ktm_eq_erased(r1, r2) && ktm_eq_erased(u1, u2) && ktm_eq_erased(v1, v2)
        }
        (KTm::In(f1, r1), KTm::In(f2, r2)) => f1 == f2 && ktm_eq_erased(r1, r2),
        (
            KTm::Map {
                func_ty: f1,
                arg: v1,
                branches: bs1,
                ..
            },
            KTm::Map {
                func_ty: f2,
                arg: v2,
                branches: bs2,
                ..
            },
        ) => {
            f1 == f2
                && ktm_eq_erased(v1, v2)
                && bs1.len() == bs2.len()
                && bs1.iter().zip(bs2.iter()).all(|(x, y)| ktm_eq_erased(x, y))
        }
        (KTm::Add(a1, b1), KTm::Add(a2, b2)) | (KTm::Mul(a1, b1), KTm::Mul(a2, b2)) => {
            ktm_eq_erased(a1, a2) && ktm_eq_erased(b1, b2)
        }
        (
            KTm::Iter {
                f_body: f1,
                target_ty: s1,
                scrut: u1,
                step: t1,
                bound: b1,
            },
            KTm::Iter {
                f_body: f2,
                target_ty: s2,
                scrut: u2,
                step: t2,
                bound: b2,
            },
        ) => {
            f1 == f2
                && s1 == s2
                && ktm_eq_erased(u1, u2)
                && ktm_eq_erased(t1, t2)
                && ktm_eq_erased(b1, b2)
        }
        _ => false,
    }
}

/// Deterministic type synthesis for `branches` under `alphas`, matching `infer_kbranches`.
pub fn infer_kbranches(ctx: &[Ty], alphas: &[Ty], bs: &[KTm]) -> Option<Vec<Ty>> {
    if alphas.len() != bs.len() {
        return None;
    }
    let mut betas = Vec::with_capacity(alphas.len());
    for (alpha, branch) in alphas.iter().zip(bs.iter()) {
        let mut ext = Vec::with_capacity(ctx.len() + 1);
        ext.push(alpha.clone());
        ext.extend_from_slice(ctx);
        let beta = infer_ktype(&ext, branch)?;
        betas.push(beta);
    }
    Some(betas)
}

/// Deterministic type synthesis matching `KernelChecker.infer_ktype`.
///
/// Assumes callers check `wf_ctx(ctx)` at theorem boundaries (`check_kfm` / `check_entry`).
pub fn infer_ktype(ctx: &[Ty], tm: &KTm) -> Option<Ty> {
    match tm {
        KTm::Var(x) => ctx.get(*x).cloned(),
        KTm::Absurd(s, r) => {
            if !is_closed(s) {
                return None;
            }
            match infer_ktype(ctx, r)? {
                Ty::Zero => Some(s.clone()),
                _ => None,
            }
        }
        KTm::Unit => Some(Ty::One),
        KTm::Pair(s1, t1) => {
            let sig = infer_ktype(ctx, s1)?;
            let tau = infer_ktype(ctx, t1)?;
            Some(Ty::prod(sig, tau))
        }
        KTm::Fst(r) => match infer_ktype(ctx, r)? {
            Ty::Prod(sig, _) => Some(*sig),
            _ => None,
        },
        KTm::Snd(r) => match infer_ktype(ctx, r)? {
            Ty::Prod(_, tau) => Some(*tau),
            _ => None,
        },
        KTm::Inl(sig, tau, s0) => {
            if !is_closed(tau) {
                return None;
            }
            let sig2 = infer_ktype(ctx, s0)?;
            if *sig == sig2 {
                Some(Ty::sum(sig.clone(), tau.clone()))
            } else {
                None
            }
        }
        KTm::Inr(sig, tau, t0) => {
            if !is_closed(sig) {
                return None;
            }
            let tau2 = infer_ktype(ctx, t0)?;
            if *tau == tau2 {
                Some(Ty::sum(sig.clone(), tau.clone()))
            } else {
                None
            }
        }
        KTm::Case(r, u, v) => match infer_ktype(ctx, r)? {
            Ty::Sum(sig, tau) => {
                let mut ctx_l = Vec::with_capacity(ctx.len() + 1);
                ctx_l.push(*sig);
                ctx_l.extend_from_slice(ctx);
                let mut ctx_r = Vec::with_capacity(ctx.len() + 1);
                ctx_r.push(*tau);
                ctx_r.extend_from_slice(ctx);
                let rho1 = infer_ktype(&ctx_l, u)?;
                let rho2 = infer_ktype(&ctx_r, v)?;
                if rho1 == rho2 {
                    Some(rho1)
                } else {
                    None
                }
            }
            _ => None,
        },
        KTm::In(f_body, t0) => {
            let mu_ty = Ty::mu(f_body.clone());
            if !is_closed(&mu_ty) {
                return None;
            }
            let s0 = infer_ktype(ctx, t0)?;
            if s0 == unfold_mu(f_body) {
                Some(mu_ty)
            } else {
                None
            }
        }
        KTm::Out(u) => match infer_ktype(ctx, u)? {
            Ty::Mu(f_body) => Some(unfold_mu(&f_body)),
            _ => None,
        },
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            if !(wf_ty(alphas.len(), func_ty) && alphas.iter().all(is_closed)) {
                return None;
            }
            let v_ty = infer_ktype(ctx, arg)?;
            let betas = infer_kbranches(ctx, alphas, branches)?;
            if v_ty == ty_inst(alphas, func_ty) {
                Some(ty_inst(&betas, func_ty))
            } else {
                None
            }
        }
        KTm::Norm(t0) => {
            let _ = infer_ktype(ctx, t0)?;
            Some(ty_n1())
        }
        KTm::Add(m, n) | KTm::Mul(m, n) => {
            let sm = infer_ktype(ctx, m)?;
            let sn = infer_ktype(ctx, n)?;
            let n1 = ty_n1();
            if sm == n1 && sn == n1 {
                Some(n1)
            } else {
                None
            }
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            if !is_closed(target_ty) {
                return None;
            }
            match infer_ktype(ctx, scrut)? {
                Ty::Mu(f2) if *f2 == *f_body => {
                    let mut step_ctx = Vec::with_capacity(ctx.len() + 1);
                    step_ctx.push(ty_subst0(target_ty, f_body));
                    step_ctx.extend_from_slice(ctx);
                    let sig2 = infer_ktype(&step_ctx, step)?;
                    let _ = infer_ktype(ctx, bound)?;
                    if sig2 == *target_ty {
                        Some(target_ty.clone())
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
    }
}

/// Candidate step result `iter_step_cand` from `ProofSystems.v:1031` using `KTm::Map`.
pub fn iter_step_cand(f_body: &Ty, sigma: &Ty, v: &KTm, t: &KTm, b: &KTm) -> KTm {
    let lifted_t = ktm_ren(t, &|i| up_ren(&|j| j + 1, i));
    let iter_branch = KTm::Iter {
        f_body: f_body.clone(),
        target_ty: sigma.clone(),
        scrut: Box::new(KTm::Var(0)),
        step: Box::new(lifted_t),
        bound: Box::new(ktm_shift(b)),
    };
    let mu_f = Ty::mu(f_body.clone());
    let mapped = KTm::Map {
        func_ty: f_body.clone(),
        alphas: vec![mu_f],
        arg: Box::new(v.clone()),
        branches: vec![iter_branch],
    };
    ktm_subst0(&mapped, t)
}

fn sigma_lookup(sigma_env: &[Ty], i: usize) -> Ty {
    if i < sigma_env.len() {
        sigma_env[i].clone()
    } else {
        Ty::Var(i - sigma_env.len())
    }
}

fn def_ktm_open(sigma_env: &[Ty], w_env: &[KTm], inh_env: &[bool], ty: &Ty) -> KTm {
    match ty {
        Ty::Zero | Ty::One => KTm::Unit,
        Ty::Var(i) => w_env.get(*i).cloned().unwrap_or(KTm::Unit),
        Ty::Sum(s1, s2) => {
            let t1 = ty_subst(s1, &|i| sigma_lookup(sigma_env, i));
            let t2 = ty_subst(s2, &|i| sigma_lookup(sigma_env, i));
            if inhab_ty(inh_env, s1) {
                KTm::Inl(t1, t2, Box::new(def_ktm_open(sigma_env, w_env, inh_env, s1)))
            } else {
                KTm::Inr(t1, t2, Box::new(def_ktm_open(sigma_env, w_env, inh_env, s2)))
            }
        }
        Ty::Prod(s1, s2) => KTm::Pair(
            Box::new(def_ktm_open(sigma_env, w_env, inh_env, s1)),
            Box::new(def_ktm_open(sigma_env, w_env, inh_env, s2)),
        ),
        Ty::Mu(body) => {
            let lifted_sigma = |i| {
                if i == 0 {
                    Ty::Var(0)
                } else {
                    ty_shift(&sigma_lookup(sigma_env, i - 1))
                }
            };
            let f_inst = ty_subst(body, &lifted_sigma);
            let mut next_sigma = Vec::with_capacity(sigma_env.len() + 1);
            next_sigma.push(Ty::mu(f_inst.clone()));
            next_sigma.extend_from_slice(sigma_env);

            let mut next_w = Vec::with_capacity(w_env.len() + 1);
            next_w.push(KTm::Unit);
            next_w.extend_from_slice(w_env);

            let mut next_inh = Vec::with_capacity(inh_env.len() + 1);
            next_inh.push(false);
            next_inh.extend_from_slice(inh_env);

            KTm::In(
                f_inst,
                Box::new(def_ktm_open(&next_sigma, &next_w, &next_inh, body)),
            )
        }
    }
}

/// Canonical inhabitant term `|- def_ktm(s) : s` for inhabited closed sorts (Lemma 2.4(b)).
pub fn def_ktm(s: &Ty) -> Option<KTm> {
    if is_closed(s) && is_inhabited(s) {
        Some(def_ktm_open(&[], &[], &[], s))
    } else {
        None
    }
}

fn emp_ktm_open(sigma_env: &[Ty], d_env: &[KTm], inh_env: &[bool], ty: &Ty) -> KTm {
    match ty {
        Ty::Zero | Ty::One => KTm::Var(0),
        Ty::Var(i) => d_env.get(*i).cloned().unwrap_or(KTm::Var(0)),
        Ty::Sum(s1, s2) => KTm::Case(
            Box::new(KTm::Var(0)),
            Box::new(emp_ktm_open(sigma_env, d_env, inh_env, s1)),
            Box::new(emp_ktm_open(sigma_env, d_env, inh_env, s2)),
        ),
        Ty::Prod(s1, s2) => {
            if !inhab_ty(inh_env, s1) {
                ktm_subst0(
                    &KTm::Fst(Box::new(KTm::Var(0))),
                    &emp_ktm_open(sigma_env, d_env, inh_env, s1),
                )
            } else {
                ktm_subst0(
                    &KTm::Snd(Box::new(KTm::Var(0))),
                    &emp_ktm_open(sigma_env, d_env, inh_env, s2),
                )
            }
        }
        Ty::Mu(body) => {
            let lifted_sigma = |i| {
                if i == 0 {
                    Ty::Var(0)
                } else {
                    ty_shift(&sigma_lookup(sigma_env, i - 1))
                }
            };
            let f_inst = ty_subst(body, &lifted_sigma);

            let mut next_sigma = Vec::with_capacity(sigma_env.len() + 1);
            next_sigma.push(Ty::Zero);
            next_sigma.extend_from_slice(sigma_env);

            let mut next_d = Vec::with_capacity(d_env.len() + 1);
            next_d.push(KTm::Var(0));
            next_d.extend_from_slice(d_env);

            let mut next_inh = Vec::with_capacity(inh_env.len() + 1);
            next_inh.push(false);
            next_inh.extend_from_slice(inh_env);

            let step = emp_ktm_open(&next_sigma, &next_d, &next_inh, body);
            KTm::Iter {
                f_body: f_inst,
                target_ty: Ty::Zero,
                scrut: Box::new(KTm::Var(0)),
                step: Box::new(step),
                bound: Box::new(KTm::Unit),
            }
        }
    }
}

/// Canonical emptiness destructor `x : s |- emp_ktm(s) : 0` (Lemma 2.4(c)).
pub fn emp_ktm(s: &Ty) -> Option<KTm> {
    if is_closed(s) && !is_inhabited(s) {
        Some(emp_ktm_open(&[], &[], &[], s))
    } else {
        None
    }
}

/// Boolean false `ff : 2`.
pub fn ktm_ff() -> KTm {
    KTm::Inl(Ty::One, Ty::One, Box::new(KTm::Unit))
}

/// Boolean true `tt : 2`.
pub fn ktm_tt() -> KTm {
    KTm::Inr(Ty::One, Ty::One, Box::new(KTm::Unit))
}

/// Tally zero `0 : N1`.
pub fn ktm_zero_n1() -> KTm {
    KTm::In(
        crate::kernel::types::f_n1(),
        Box::new(KTm::Inl(Ty::One, ty_n1(), Box::new(KTm::Unit))),
    )
}

/// Tally successor `S(t) : N1`.
pub fn ktm_succ(t: KTm) -> KTm {
    KTm::In(
        crate::kernel::types::f_n1(),
        Box::new(KTm::Inr(Ty::One, ty_n1(), Box::new(t))),
    )
}

/// Tally numeral `nat(n) : N1`.
pub fn ktm_nat(n: usize) -> KTm {
    let mut acc = ktm_zero_n1();
    for _ in 0..n {
        acc = ktm_succ(acc);
    }
    acc
}

/// Empty list `nil_alpha : List(alpha)`.
pub fn ktm_nil(alpha: &Ty) -> KTm {
    let list_a = ty_list(alpha);
    let alpha_closed_inst = ty_subst0(&list_a, &ty_shift(alpha));
    KTm::In(
        crate::kernel::types::f_list(alpha),
        Box::new(KTm::Inl(
            Ty::One,
            Ty::prod(alpha_closed_inst, list_a),
            Box::new(KTm::Unit),
        )),
    )
}

/// List cons `cons_alpha(h, t) : List(alpha)`.
pub fn ktm_cons(alpha: &Ty, head: KTm, tail: KTm) -> KTm {
    let list_a = ty_list(alpha);
    let alpha_closed_inst = ty_subst0(&list_a, &ty_shift(alpha));
    KTm::In(
        crate::kernel::types::f_list(alpha),
        Box::new(KTm::Inr(
            Ty::One,
            Ty::prod(alpha_closed_inst, list_a),
            Box::new(KTm::Pair(Box::new(head), Box::new(tail))),
        )),
    )
}

/// Dyadic binary word helper from MSB-first or explicit bits (`&[bool]`).
pub fn ktm_w2_bits(bits: &[bool]) -> KTm {
    let two = ty_two();
    let mut acc = ktm_nil(&two);
    for &b in bits.iter().rev() {
        acc = ktm_cons(&two, if b { ktm_tt() } else { ktm_ff() }, acc);
    }
    acc
}
