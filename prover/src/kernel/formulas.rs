//! Bounded-arithmetic formulas (`kfm`), syntactic checking, abbreviations, and
//! polynomial-hierarchy classifiers matching `Formulas.v`, `ProofSystems.v`, and `KernelChecker.v`.

use crate::kernel::footprint::Mode;
use crate::kernel::terms::{
    infer_ktype, ktm_eq_erased, ktm_ren, ktm_shift, ktm_subst, list_ktm_subst, up_ktm, uses_var,
    KTm,
};
use crate::kernel::types::{is_closed, ty_n1, unfold_mu, up_ren, Ty};

/// Kernel formula matching `KernelChecker.kfm`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KFm {
    Bot,
    Top,
    Eq(Ty, KTm, KTm),
    Sub(Ty, Ty, KTm, KTm),
    And(Box<KFm>, Box<KFm>),
    Or(Box<KFm>, Box<KFm>),
    Imp(Box<KFm>, Box<KFm>),
    Forall(Ty, Box<KFm>),
    Exists(Ty, Box<KFm>),
}

/// Negation `phi -> bot`.
pub fn kfm_not(phi: KFm) -> KFm {
    KFm::Imp(Box::new(phi), Box::new(KFm::Bot))
}

/// Bi-implication `(phi -> psi) /\ (psi -> phi)`.
pub fn kfm_iff(phi: KFm, psi: KFm) -> KFm {
    KFm::And(
        Box::new(KFm::Imp(Box::new(phi.clone()), Box::new(psi.clone()))),
        Box::new(KFm::Imp(Box::new(psi), Box::new(phi))),
    )
}

/// Sort-equality guard `[phi]_{sigma = tau}` (`FmGuardEq` in `Formulas.v`).
pub fn kfm_guard_eq(sigma: &Ty, tau: &Ty, phi: KFm) -> KFm {
    if sigma == tau {
        phi
    } else {
        KFm::Bot
    }
}

/// Strict substructure `s <_{sigma, tau} t` (`FmStrictSub` in `Formulas.v`).
pub fn kfm_strict_sub(sigma: &Ty, tau: &Ty, s: KTm, t: KTm) -> KFm {
    if sigma == tau {
        KFm::And(
            Box::new(KFm::Sub(sigma.clone(), sigma.clone(), s.clone(), t.clone())),
            Box::new(kfm_not(KFm::Eq(sigma.clone(), s, t))),
        )
    } else {
        KFm::Sub(sigma.clone(), tau.clone(), s, t)
    }
}

/// Substructure-bounded universal quantifier `forall x:sigma <=_{sigma,tau} t. phi`.
/// `t` is typed in the outer context and is shifted inside `phi`.
pub fn kfm_bforall_sub(sigma: &Ty, tau: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Forall(
        sigma.clone(),
        Box::new(KFm::Imp(
            Box::new(KFm::Sub(
                sigma.clone(),
                tau.clone(),
                KTm::Var(0),
                ktm_shift(t),
            )),
            Box::new(phi),
        )),
    )
}

/// Substructure-bounded existential quantifier `exists x:sigma <=_{sigma,tau} t. phi`.
pub fn kfm_bexists_sub(sigma: &Ty, tau: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Exists(
        sigma.clone(),
        Box::new(KFm::And(
            Box::new(KFm::Sub(
                sigma.clone(),
                tau.clone(),
                KTm::Var(0),
                ktm_shift(t),
            )),
            Box::new(phi),
        )),
    )
}

/// Strict substructure-bounded universal quantifier `forall x:sigma <_{sigma,tau} t. phi`.
pub fn kfm_bforall_strict_sub(sigma: &Ty, tau: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Forall(
        sigma.clone(),
        Box::new(KFm::Imp(
            Box::new(kfm_strict_sub(sigma, tau, KTm::Var(0), ktm_shift(t))),
            Box::new(phi),
        )),
    )
}

/// Strict substructure-bounded existential quantifier `exists x:sigma <_{sigma,tau} t. phi`.
pub fn kfm_bexists_strict_sub(sigma: &Ty, tau: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Exists(
        sigma.clone(),
        Box::new(KFm::And(
            Box::new(kfm_strict_sub(sigma, tau, KTm::Var(0), ktm_shift(t))),
            Box::new(phi),
        )),
    )
}

/// Size-dominance preorder `|s| <=_{N1,N1} |t|` (`FmPrec` in `Formulas.v`).
pub fn kfm_prec(s: KTm, t: KTm) -> KFm {
    let n1 = ty_n1();
    KFm::Sub(
        n1.clone(),
        n1,
        KTm::Norm(Box::new(s)),
        KTm::Norm(Box::new(t)),
    )
}

/// Size-bounded universal quantifier `forall x:sigma <=_norm t. phi`.
pub fn kfm_bforall_prec(sigma: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Forall(
        sigma.clone(),
        Box::new(KFm::Imp(
            Box::new(kfm_prec(KTm::Var(0), ktm_shift(t))),
            Box::new(phi),
        )),
    )
}

/// Size-bounded existential quantifier `exists x:sigma <=_norm t. phi`.
pub fn kfm_bexists_prec(sigma: &Ty, t: &KTm, phi: KFm) -> KFm {
    KFm::Exists(
        sigma.clone(),
        Box::new(KFm::And(
            Box::new(kfm_prec(KTm::Var(0), ktm_shift(t))),
            Box::new(phi),
        )),
    )
}

/// Apply variable renaming `xi` to free term variables in `fm`.
pub fn kfm_ren(fm: &KFm, xi: &dyn Fn(usize) -> usize) -> KFm {
    match fm {
        KFm::Bot => KFm::Bot,
        KFm::Top => KFm::Top,
        KFm::Eq(s, a, b) => KFm::Eq(s.clone(), ktm_ren(a, xi), ktm_ren(b, xi)),
        KFm::Sub(s, t, a, b) => KFm::Sub(s.clone(), t.clone(), ktm_ren(a, xi), ktm_ren(b, xi)),
        KFm::And(a, b) => KFm::And(Box::new(kfm_ren(a, xi)), Box::new(kfm_ren(b, xi))),
        KFm::Or(a, b) => KFm::Or(Box::new(kfm_ren(a, xi)), Box::new(kfm_ren(b, xi))),
        KFm::Imp(a, b) => KFm::Imp(Box::new(kfm_ren(a, xi)), Box::new(kfm_ren(b, xi))),
        KFm::Forall(s, a) => {
            let lifted = |i| up_ren(xi, i);
            KFm::Forall(s.clone(), Box::new(kfm_ren(a, &lifted)))
        }
        KFm::Exists(s, a) => {
            let lifted = |i| up_ren(xi, i);
            KFm::Exists(s.clone(), Box::new(kfm_ren(a, &lifted)))
        }
    }
}

/// Shift all free term variables up by `1`.
pub fn kfm_shift(fm: &KFm) -> KFm {
    kfm_ren(fm, &|i| i + 1)
}

/// Parallel substitution of term variables in `fm`.
pub fn kfm_subst(fm: &KFm, sigma: &dyn Fn(usize) -> KTm) -> KFm {
    match fm {
        KFm::Bot => KFm::Bot,
        KFm::Top => KFm::Top,
        KFm::Eq(s, a, b) => KFm::Eq(s.clone(), ktm_subst(a, sigma), ktm_subst(b, sigma)),
        KFm::Sub(s, t, a, b) => {
            KFm::Sub(s.clone(), t.clone(), ktm_subst(a, sigma), ktm_subst(b, sigma))
        }
        KFm::And(a, b) => KFm::And(Box::new(kfm_subst(a, sigma)), Box::new(kfm_subst(b, sigma))),
        KFm::Or(a, b) => KFm::Or(Box::new(kfm_subst(a, sigma)), Box::new(kfm_subst(b, sigma))),
        KFm::Imp(a, b) => KFm::Imp(Box::new(kfm_subst(a, sigma)), Box::new(kfm_subst(b, sigma))),
        KFm::Forall(s, a) => {
            let lifted = |i| up_ktm(sigma, i);
            KFm::Forall(s.clone(), Box::new(kfm_subst(a, &lifted)))
        }
        KFm::Exists(s, a) => {
            let lifted = |i| up_ktm(sigma, i);
            KFm::Exists(s.clone(), Box::new(kfm_subst(a, &lifted)))
        }
    }
}

/// Substitute `arg` for `Var(0)` in `body`.
pub fn kfm_subst0(arg: &KTm, body: &KFm) -> KFm {
    let sub = |i| {
        if i == 0 {
            arg.clone()
        } else {
            KTm::Var(i - 1)
        }
    };
    kfm_subst(body, &sub)
}

/// Instantiate free variables with positional lemma arguments `args`.
pub fn kfm_inst_args(args: &[KTm], body: &KFm) -> KFm {
    kfm_subst(body, &|i| list_ktm_subst(args, i))
}

/// Structural formula equality modulo term erasure (`fm_eqb (erase_kfm a) (erase_kfm b)`).
pub fn kfm_eq_erased(a: &KFm, b: &KFm) -> bool {
    match (a, b) {
        (KFm::Bot, KFm::Bot) | (KFm::Top, KFm::Top) => true,
        (KFm::Eq(s1, a1, b1), KFm::Eq(s2, a2, b2)) => {
            s1 == s2 && ktm_eq_erased(a1, a2) && ktm_eq_erased(b1, b2)
        }
        (KFm::Sub(s1, t1, a1, b1), KFm::Sub(s2, t2, a2, b2)) => {
            s1 == s2 && t1 == t2 && ktm_eq_erased(a1, a2) && ktm_eq_erased(b1, b2)
        }
        (KFm::And(a1, b1), KFm::And(a2, b2))
        | (KFm::Or(a1, b1), KFm::Or(a2, b2))
        | (KFm::Imp(a1, b1), KFm::Imp(a2, b2)) => kfm_eq_erased(a1, a2) && kfm_eq_erased(b1, b2),
        (KFm::Forall(s1, a1), KFm::Forall(s2, a2)) | (KFm::Exists(s1, a1), KFm::Exists(s2, a2)) => {
            s1 == s2 && kfm_eq_erased(a1, a2)
        }
        _ => false,
    }
}

/// Well-formedness check for kernel formulas matching `KernelChecker.check_kfm`.
pub fn check_kfm(ctx: &[Ty], fm: &KFm) -> bool {
    match fm {
        KFm::Bot | KFm::Top => true,
        KFm::Eq(sig, s, t) => {
            infer_ktype(ctx, s).as_ref() == Some(sig) && infer_ktype(ctx, t).as_ref() == Some(sig)
        }
        KFm::Sub(sig, tau, s, t) => {
            infer_ktype(ctx, s).as_ref() == Some(sig) && infer_ktype(ctx, t).as_ref() == Some(tau)
        }
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => check_kfm(ctx, a) && check_kfm(ctx, b),
        KFm::Forall(sig, a) | KFm::Exists(sig, a) => {
            if !is_closed(sig) {
                return false;
            }
            let mut ext = Vec::with_capacity(ctx.len() + 1);
            ext.push(sig.clone());
            ext.extend_from_slice(ctx);
            check_kfm(&ext, a)
        }
    }
}

/// Induction-hypothesis antecedent `ind_hyp_ante` (`ProofSystems.v:1038`).
pub fn ind_hyp_ante(mode: Mode, tau: &Ty, phi: &KFm) -> KFm {
    let shifted_phi = kfm_ren(phi, &|i| up_ren(&|j| j + 1, i));
    match (mode, tau) {
        (Mode::Intuitionistic, Ty::Mu(f_body)) => kfm_bforall_sub(
            tau,
            &unfold_mu(f_body),
            &KTm::Out(Box::new(KTm::Var(0))),
            shifted_phi,
        ),
        _ => kfm_bforall_strict_sub(tau, tau, &KTm::Var(0), shifted_phi),
    }
}

/// Induction schema `SubInd_fm` (`ProofSystems.v:1046`).
pub fn sub_ind_fm(mode: Mode, tau: &Ty, rho: &Ty, u: &KTm, phi: &KFm) -> KFm {
    let hyp = KFm::Imp(Box::new(ind_hyp_ante(mode, tau, phi)), Box::new(phi.clone()));
    KFm::Imp(
        Box::new(kfm_bforall_sub(tau, rho, u, hyp)),
        Box::new(kfm_bforall_sub(tau, rho, u, phi.clone())),
    )
}

/// Linear-time checker for `Delta^sub_0` (`is_Delta0_b` in `Formulas.v:1105`).
pub fn is_delta0(fm: &KFm) -> bool {
    match fm {
        KFm::Bot | KFm::Top | KFm::Eq(_, _, _) | KFm::Sub(_, _, _, _) => true,
        KFm::And(a, b) | KFm::Or(a, b) | KFm::Imp(a, b) => is_delta0(a) && is_delta0(b),
        KFm::Forall(sig, body) => match body.as_ref() {
            KFm::Imp(guard, psi) => match guard.as_ref() {
                KFm::Sub(sig1, _, lhs, u) if matches!(lhs, KTm::Var(0)) => {
                    sig == sig1 && !uses_var(0, u) && is_delta0(psi)
                }
                KFm::And(sub_g, neq_g) => match (sub_g.as_ref(), neq_g.as_ref()) {
                    (
                        KFm::Sub(sig1, sig2, lhs1, u1),
                        KFm::Imp(eq_f, bot_f),
                    ) if matches!(lhs1, KTm::Var(0))
                        && matches!(bot_f.as_ref(), KFm::Bot) =>
                    {
                        if let KFm::Eq(sig3, lhs2, u2) = eq_f.as_ref() {
                            matches!(lhs2, KTm::Var(0))
                                && sig == sig1
                                && sig == sig2
                                && sig == sig3
                                && ktm_eq_erased(u1, u2)
                                && !uses_var(0, u1)
                                && is_delta0(psi)
                        } else {
                            false
                        }
                    }
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        },
        KFm::Exists(sig, body) => match body.as_ref() {
            KFm::And(guard, psi) => match guard.as_ref() {
                KFm::Sub(sig1, _, lhs, u) if matches!(lhs, KTm::Var(0)) => {
                    sig == sig1 && !uses_var(0, u) && is_delta0(psi)
                }
                KFm::And(sub_g, neq_g) => match (sub_g.as_ref(), neq_g.as_ref()) {
                    (
                        KFm::Sub(sig1, sig2, lhs1, u1),
                        KFm::Imp(eq_f, bot_f),
                    ) if matches!(lhs1, KTm::Var(0))
                        && matches!(bot_f.as_ref(), KFm::Bot) =>
                    {
                        if let KFm::Eq(sig3, lhs2, u2) = eq_f.as_ref() {
                            matches!(lhs2, KTm::Var(0))
                                && sig == sig1
                                && sig == sig2
                                && sig == sig3
                                && ktm_eq_erased(u1, u2)
                                && !uses_var(0, u1)
                                && is_delta0(psi)
                        } else {
                            false
                        }
                    }
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        },
    }
}

fn match_bforall_sub<'a>(sig: &Ty, body: &'a KFm) -> Option<&'a KFm> {
    if let KFm::Imp(guard, psi) = body {
        if let KFm::Sub(sig1, _, lhs, u) = guard.as_ref() {
            if matches!(lhs, KTm::Var(0)) && sig == sig1 && !uses_var(0, u) {
                return Some(psi);
            }
        }
    }
    None
}

fn match_bexists_sub<'a>(sig: &Ty, body: &'a KFm) -> Option<&'a KFm> {
    if let KFm::And(guard, psi) = body {
        if let KFm::Sub(sig1, _, lhs, u) = guard.as_ref() {
            if matches!(lhs, KTm::Var(0)) && sig == sig1 && !uses_var(0, u) {
                return Some(psi);
            }
        }
    }
    None
}

fn match_bforall_prec(body: &KFm) -> Option<&KFm> {
    if let KFm::Imp(guard, psi) = body {
        if let KFm::Sub(n1a, n1b, lhs, rhs) = guard.as_ref() {
            let n1 = ty_n1();
            if let (KTm::Norm(v0), KTm::Norm(u)) = (lhs, rhs) {
                if matches!(v0.as_ref(), KTm::Var(0))
                    && *n1a == n1
                    && *n1b == n1
                    && !uses_var(0, u)
                {
                    return Some(psi);
                }
            }
        }
    }
    None
}

fn match_bexists_prec(body: &KFm) -> Option<&KFm> {
    if let KFm::And(guard, psi) = body {
        if let KFm::Sub(n1a, n1b, lhs, rhs) = guard.as_ref() {
            let n1 = ty_n1();
            if let (KTm::Norm(v0), KTm::Norm(u)) = (lhs, rhs) {
                if matches!(v0.as_ref(), KTm::Var(0))
                    && *n1a == n1
                    && *n1b == n1
                    && !uses_var(0, u)
                {
                    return Some(psi);
                }
            }
        }
    }
    None
}

/// Checks `Sigma^prec_i` matching `KernelChecker.is_SigmaPrec_b`.
pub fn is_sigma_prec(i: usize, fm: &KFm) -> bool {
    if i == 0 {
        return is_delta0(fm);
    }
    if is_sigma_prec(i - 1, fm) || is_pi_prec(i - 1, fm) {
        return true;
    }
    match fm {
        KFm::And(a, b) | KFm::Or(a, b) => is_sigma_prec(i, a) && is_sigma_prec(i, b),
        KFm::Imp(a, b) => is_pi_prec(i, a) && is_sigma_prec(i, b),
        KFm::Forall(sig, body) => match_bforall_sub(sig, body)
            .map(|psi| is_sigma_prec(i, psi))
            .unwrap_or(false),
        KFm::Exists(sig, body) => match_bexists_sub(sig, body)
            .or_else(|| match_bexists_prec(body))
            .map(|psi| is_sigma_prec(i, psi))
            .unwrap_or(false),
        _ => false,
    }
}

/// Checks `Pi^prec_i` matching `KernelChecker.is_PiPrec_b`.
pub fn is_pi_prec(i: usize, fm: &KFm) -> bool {
    if i == 0 {
        return is_delta0(fm);
    }
    if is_sigma_prec(i - 1, fm) || is_pi_prec(i - 1, fm) {
        return true;
    }
    match fm {
        KFm::And(a, b) | KFm::Or(a, b) => is_pi_prec(i, a) && is_pi_prec(i, b),
        KFm::Imp(a, b) => is_sigma_prec(i, a) && is_pi_prec(i, b),
        KFm::Forall(sig, body) => match_bforall_sub(sig, body)
            .or_else(|| match_bforall_prec(body))
            .map(|psi| is_pi_prec(i, psi))
            .unwrap_or(false),
        KFm::Exists(sig, body) => match_bexists_sub(sig, body)
            .map(|psi| is_pi_prec(i, psi))
            .unwrap_or(false),
        _ => false,
    }
}

/// Checks positive prenex `Sigma^{prec,+}_i` matching `KernelChecker.is_SigmaPrecPos_b`.
pub fn is_sigma_prec_pos(i: usize, fm: &KFm) -> bool {
    if i == 0 {
        return is_delta0(fm);
    }
    if is_sigma_prec_pos(i - 1, fm) || is_pi_prec_pos(i - 1, fm) {
        return true;
    }
    match fm {
        KFm::And(a, b) | KFm::Or(a, b) => is_sigma_prec_pos(i, a) && is_sigma_prec_pos(i, b),
        KFm::Forall(sig, body) => match_bforall_sub(sig, body)
            .map(|psi| is_sigma_prec_pos(i, psi))
            .unwrap_or(false),
        KFm::Exists(sig, body) => match_bexists_sub(sig, body)
            .or_else(|| match_bexists_prec(body))
            .map(|psi| is_sigma_prec_pos(i, psi))
            .unwrap_or(false),
        _ => false,
    }
}

/// Checks positive prenex `Pi^{prec,+}_i` matching `KernelChecker.is_PiPrecPos_b`.
pub fn is_pi_prec_pos(i: usize, fm: &KFm) -> bool {
    if i == 0 {
        return is_delta0(fm);
    }
    if is_sigma_prec_pos(i - 1, fm) || is_pi_prec_pos(i - 1, fm) {
        return true;
    }
    match fm {
        KFm::And(a, b) | KFm::Or(a, b) => is_pi_prec_pos(i, a) && is_pi_prec_pos(i, b),
        KFm::Forall(sig, body) => match_bforall_sub(sig, body)
            .or_else(|| match_bforall_prec(body))
            .map(|psi| is_pi_prec_pos(i, psi))
            .unwrap_or(false),
        KFm::Exists(sig, body) => match_bexists_sub(sig, body)
            .map(|psi| is_pi_prec_pos(i, psi))
            .unwrap_or(false),
        _ => false,
    }
}
