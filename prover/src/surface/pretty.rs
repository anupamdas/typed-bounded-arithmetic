//! Surface-syntax pretty-printer for Layer 1 `Ty`, `KTm`, `KFm`, and `Footprint` values.

use crate::kernel::footprint::{norm_tier, Footprint, IndTier, Mode};
use crate::kernel::formulas::{kfm_prec, kfm_strict_sub, KFm};
use crate::kernel::terms::{ktm_ff, ktm_tt, uses_var, KTm};
use crate::kernel::types::{
    f_list, f_n1, ty_list, ty_n1, ty_pure_tree, ty_rose, ty_subst0, ty_two, ty_w2, Ty,
};

/// Format a kernel `Footprint` using surface theory names (`IPV`, `PV`, `IS12`, `S12`, ...).
pub fn pretty_footprint(fp: Footprint) -> String {
    match (fp.mode, norm_tier(fp.tier)) {
        (Mode::Intuitionistic, IndTier::Delta0) => "IPV".to_string(),
        (Mode::Classical, IndTier::Delta0) => "PV".to_string(),
        (Mode::Intuitionistic, IndTier::Si2(i)) => format!("IS{}2", i),
        (Mode::Classical, IndTier::Si2(i)) => format!("S{}2", i),
    }
}

fn match_list_elem(ty: &Ty) -> Option<Ty> {
    if let Ty::Mu(body) = ty {
        if let Ty::Sum(one, prod) = body.as_ref() {
            if matches!(one.as_ref(), Ty::One) {
                if let Ty::Prod(elem_shifted, v0) = prod.as_ref() {
                    if matches!(v0.as_ref(), Ty::Var(0)) {
                        let cand = ty_subst0(&Ty::One, elem_shifted);
                        if *ty == ty_list(&cand) {
                            return Some(cand);
                        }
                    }
                }
            }
        }
    }
    None
}

fn match_rose_elem(ty: &Ty) -> Option<Ty> {
    if let Ty::Mu(body) = ty {
        if let Ty::Prod(elem_shifted, lst) = body.as_ref() {
            if *lst.as_ref() == ty_list(&Ty::Var(0)) {
                let cand = ty_subst0(&Ty::One, elem_shifted);
                if *ty == ty_rose(&cand) {
                    return Some(cand);
                }
            }
        }
    }
    None
}

/// Format a kernel type in readable `.polly` surface syntax.
pub fn pretty_ty(ty: &Ty) -> String {
    fn go(ty: &Ty, ty_binders: &mut Vec<String>) -> String {
        if *ty == ty_two() {
            return "Two".to_string();
        }
        if *ty == ty_n1() {
            return "N1".to_string();
        }
        if *ty == ty_w2() {
            return "W2".to_string();
        }
        if *ty == ty_pure_tree() {
            return "PureTree".to_string();
        }
        if let Some(elem) = match_list_elem(ty) {
            return format!("List({})", go(&elem, ty_binders));
        }
        if let Some(elem) = match_rose_elem(ty) {
            return format!("Rose({})", go(&elem, ty_binders));
        }
        match ty {
            Ty::Zero => "Zero".to_string(),
            Ty::One => "One".to_string(),
            Ty::Var(i) => ty_binders
                .get(*i)
                .cloned()
                .unwrap_or_else(|| format!("X{}", i)),
            Ty::Sum(a, b) => format!("({} + {})", go(a, ty_binders), go(b, ty_binders)),
            Ty::Prod(a, b) => format!("({} * {})", go(a, ty_binders), go(b, ty_binders)),
            Ty::Mu(body) => {
                let name = if ty_binders.is_empty() {
                    "X".to_string()
                } else {
                    format!("X{}", ty_binders.len())
                };
                ty_binders.insert(0, name.clone());
                let res = go(body, ty_binders);
                ty_binders.remove(0);
                format!("mu {}. {}", name, res)
            }
        }
    }
    let mut binders = Vec::new();
    go(ty, &mut binders)
}

fn fresh_binder(used: &[String], base: &str) -> String {
    if !used.iter().any(|u| u == base) {
        return base.to_string();
    }
    let mut idx = 0usize;
    loop {
        let cand = format!("{}{}", base, idx);
        if !used.iter().any(|u| u == &cand) {
            return cand;
        }
        idx += 1;
    }
}

fn match_n1_literal(tm: &KTm) -> Option<usize> {
    let fn1 = f_n1();
    let n1 = ty_n1();
    let mut cur = tm;
    let mut acc = 0usize;
    while let KTm::In(f, inner) = cur {
        if *f != fn1 {
            return None;
        }
        match inner.as_ref() {
            KTm::Inl(o, n, u)
                if matches!(o, Ty::One)
                    && *n == n1
                    && matches!(u.as_ref(), KTm::Unit) =>
            {
                return Some(acc);
            }
            KTm::Inr(o, n, next) if matches!(o, Ty::One) && *n == n1 => {
                acc += 1;
                cur = next;
            }
            _ => return None,
        }
    }
    None
}

fn match_list_nil_elem(tm: &KTm) -> Option<Ty> {
    if let KTm::In(f, inner) = tm {
        if let KTm::Inl(o, p, u) = inner.as_ref() {
            if matches!(o, Ty::One) && matches!(u.as_ref(), KTm::Unit) {
                if let Ty::Prod(elem, lst) = p {
                    if **lst == ty_list(elem) && *f == f_list(elem) {
                        return Some((**elem).clone());
                    }
                }
            }
        }
    }
    None
}

fn match_list_cons(tm: &KTm) -> Option<(&KTm, &KTm)> {
    if let KTm::In(f, inner) = tm {
        if let KTm::Inr(o, p, payload) = inner.as_ref() {
            if matches!(o, Ty::One) {
                if let (Ty::Prod(elem, lst), KTm::Pair(h, t)) = (p, payload.as_ref()) {
                    if **lst == ty_list(elem) && *f == f_list(elem) {
                        return Some((h.as_ref(), t.as_ref()));
                    }
                }
            }
        }
    }
    None
}

fn unshift_ktm_outside0(tm: &KTm) -> Option<KTm> {
    if uses_var(0, tm) {
        None
    } else {
        Some(crate::kernel::terms::ktm_ren(tm, &|i| i.saturating_sub(1)))
    }
}

/// Format a kernel term in readable `.polly` surface syntax (`var_names[0]` = `Var(0)`).
pub fn pretty_ktm(var_names: &[String], tm: &KTm) -> String {
    if let Some(n) = match_n1_literal(tm) {
        return n.to_string();
    }
    if *tm == ktm_ff() {
        return "ff".to_string();
    }
    if *tm == ktm_tt() {
        return "tt".to_string();
    }
    if let Some(elem) = match_list_nil_elem(tm) {
        return format!("nil[{}]", pretty_ty(&elem));
    }
    if let Some((h, t)) = match_list_cons(tm) {
        return format!("cons({}, {})", pretty_ktm(var_names, h), pretty_ktm(var_names, t));
    }
    if let KTm::In(f, inner) = tm {
        if *f == f_n1() {
            if let KTm::Inr(o, n, rest) = inner.as_ref() {
                if matches!(o, Ty::One) && *n == ty_n1() {
                    return format!("succ({})", pretty_ktm(var_names, rest));
                }
            }
        }
    }

    match tm {
        KTm::Var(i) => var_names
            .get(*i)
            .cloned()
            .unwrap_or_else(|| format!("_{}", i)),
        KTm::Absurd(ty, sub) => format!("absurd[{}]({})", pretty_ty(ty), pretty_ktm(var_names, sub)),
        KTm::Unit => "()".to_string(),
        KTm::Pair(a, b) => format!(
            "({}, {})",
            pretty_ktm(var_names, a),
            pretty_ktm(var_names, b)
        ),
        KTm::Fst(r) => format!("fst({})", pretty_ktm(var_names, r)),
        KTm::Snd(r) => format!("snd({})", pretty_ktm(var_names, r)),
        KTm::Inl(a, b, r) => format!(
            "inl[{}, {}]({})",
            pretty_ty(a),
            pretty_ty(b),
            pretty_ktm(var_names, r)
        ),
        KTm::Inr(a, b, r) => format!(
            "inr[{}, {}]({})",
            pretty_ty(a),
            pretty_ty(b),
            pretty_ktm(var_names, r)
        ),
        KTm::Case(r, u, v) => {
            let lv = fresh_binder(var_names, "l");
            let rv = fresh_binder(var_names, "r");
            let mut lnames = Vec::with_capacity(var_names.len() + 1);
            lnames.push(lv.clone());
            lnames.extend_from_slice(var_names);
            let mut rnames = Vec::with_capacity(var_names.len() + 1);
            rnames.push(rv.clone());
            rnames.extend_from_slice(var_names);
            format!(
                "case {} {{ inl {} => {} | inr {} => {} }}",
                pretty_ktm(var_names, r),
                lv,
                pretty_ktm(&lnames, u),
                rv,
                pretty_ktm(&rnames, v)
            )
        }
        KTm::In(f, r) => format!("in[{}]({})", pretty_ty(f), pretty_ktm(var_names, r)),
        KTm::Out(r) => format!("out({})", pretty_ktm(var_names, r)),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let mut pnames = Vec::with_capacity(alphas.len());
            for (idx, al) in alphas.iter().enumerate() {
                pnames.push(format!("A{}: {}", idx, pretty_ty(al)));
            }
            let mut bstrs = Vec::with_capacity(branches.len());
            for (idx, b) in branches.iter().enumerate() {
                let bvar = fresh_binder(var_names, &format!("x{}", idx));
                let mut bnames = Vec::with_capacity(var_names.len() + 1);
                bnames.push(bvar.clone());
                bnames.extend_from_slice(var_names);
                bstrs.push(format!("{} => {}", bvar, pretty_ktm(&bnames, b)));
            }
            if bstrs.is_empty() {
                format!(
                    "map[{} => {}]({})",
                    pnames.join(", "),
                    pretty_ty(func_ty),
                    pretty_ktm(var_names, arg)
                )
            } else {
                format!(
                    "map[{} => {}]({}, {})",
                    pnames.join(", "),
                    pretty_ty(func_ty),
                    pretty_ktm(var_names, arg),
                    bstrs.join(", ")
                )
            }
        }
        KTm::Norm(r) => format!("|{}|", pretty_ktm(var_names, r)),
        KTm::Add(a, b) => format!(
            "({} + {})",
            pretty_ktm(var_names, a),
            pretty_ktm(var_names, b)
        ),
        KTm::Mul(a, b) => format!(
            "({} * {})",
            pretty_ktm(var_names, a),
            pretty_ktm(var_names, b)
        ),
        KTm::Iter {
            target_ty,
            scrut,
            step,
            bound,
            ..
        } => {
            let zvar = fresh_binder(var_names, "z");
            let mut znames = Vec::with_capacity(var_names.len() + 1);
            znames.push(zvar.clone());
            znames.extend_from_slice(var_names);
            format!(
                "iter[{}]({}, {} => {}, {})",
                pretty_ty(target_ty),
                pretty_ktm(var_names, scrut),
                zvar,
                pretty_ktm(&znames, step),
                pretty_ktm(var_names, bound)
            )
        }
    }
}

/// Format a kernel formula in readable `.polly` surface syntax (`var_names[0]` = `Var(0)`).
pub fn pretty_kfm(var_names: &[String], fm: &KFm) -> String {
    match fm {
        KFm::Bot => "bot".to_string(),
        KFm::Top => "top".to_string(),
        KFm::Eq(_, a, b) => format!(
            "{} = {}",
            pretty_ktm(var_names, a),
            pretty_ktm(var_names, b)
        ),
        KFm::Sub(s, t, a, b) => {
            let n1 = ty_n1();
            if *s == n1 && *t == n1 {
                if let (KTm::Norm(ax), KTm::Norm(bx)) = (a, b) {
                    return format!(
                        "{} <=_norm {}",
                        pretty_ktm(var_names, ax),
                        pretty_ktm(var_names, bx)
                    );
                }
            }
            format!(
                "{} <= {}",
                pretty_ktm(var_names, a),
                pretty_ktm(var_names, b)
            )
        }
        KFm::And(lhs, rhs) => {
            if let (
                KFm::Sub(s1, t1, a1, b1),
                KFm::Imp(eq_p, bot_p),
            ) = (lhs.as_ref(), rhs.as_ref())
            {
                if s1 == t1 && matches!(bot_p.as_ref(), KFm::Bot) {
                    if let KFm::Eq(es, a2, b2) = eq_p.as_ref() {
                        if es == s1 && a1 == a2 && b1 == b2 {
                            return format!(
                                "{} < {}",
                                pretty_ktm(var_names, a1),
                                pretty_ktm(var_names, b1)
                            );
                        }
                    }
                }
            }
            if let (KFm::Imp(a1, b1), KFm::Imp(b2, a2)) = (lhs.as_ref(), rhs.as_ref()) {
                if a1 == a2 && b1 == b2 {
                    return format!(
                        "({} <-> {})",
                        pretty_kfm(var_names, a1),
                        pretty_kfm(var_names, b1)
                    );
                }
            }
            format!(
                "({} /\\ {})",
                pretty_kfm(var_names, lhs),
                pretty_kfm(var_names, rhs)
            )
        }
        KFm::Or(a, b) => format!(
            "({} \\/ {})",
            pretty_kfm(var_names, a),
            pretty_kfm(var_names, b)
        ),
        KFm::Imp(a, b) => {
            if matches!(b.as_ref(), KFm::Bot) {
                if let KFm::Eq(_, x, y) = a.as_ref() {
                    return format!(
                        "{} != {}",
                        pretty_ktm(var_names, x),
                        pretty_ktm(var_names, y)
                    );
                }
                return format!("~({})", pretty_kfm(var_names, a));
            }
            format!(
                "({} -> {})",
                pretty_kfm(var_names, a),
                pretty_kfm(var_names, b)
            )
        }
        KFm::Forall(sig, body) => {
            let v = fresh_binder(var_names, "x");
            let mut inner_names = Vec::with_capacity(var_names.len() + 1);
            inner_names.push(v.clone());
            inner_names.extend_from_slice(var_names);

            if let KFm::Imp(guard, rest) = body.as_ref() {
                if let Some((kind_str, u_out)) = detect_bound_guard(sig, guard, &KTm::Var(0)) {
                    return format!(
                        "forall ({} : {} {} {}), {}",
                        v,
                        pretty_ty(sig),
                        kind_str,
                        pretty_ktm(var_names, &u_out),
                        pretty_kfm(&inner_names, rest)
                    );
                }
            }
            format!(
                "forall ({} : {}), {}",
                v,
                pretty_ty(sig),
                pretty_kfm(&inner_names, body)
            )
        }
        KFm::Exists(sig, body) => {
            let v = fresh_binder(var_names, "x");
            let mut inner_names = Vec::with_capacity(var_names.len() + 1);
            inner_names.push(v.clone());
            inner_names.extend_from_slice(var_names);

            if let KFm::And(guard, rest) = body.as_ref() {
                if let Some((kind_str, u_out)) = detect_bound_guard(sig, guard, &KTm::Var(0)) {
                    return format!(
                        "exists ({} : {} {} {}), {}",
                        v,
                        pretty_ty(sig),
                        kind_str,
                        pretty_ktm(var_names, &u_out),
                        pretty_kfm(&inner_names, rest)
                    );
                }
            }
            format!(
                "exists ({} : {}), {}",
                v,
                pretty_ty(sig),
                pretty_kfm(&inner_names, body)
            )
        }
    }
}

fn detect_bound_guard(sig: &Ty, guard: &KFm, var0: &KTm) -> Option<(&'static str, KTm)> {
    match guard {
        KFm::Sub(s, t, a, b) => {
            let n1 = ty_n1();
            if *s == n1 && *t == n1 {
                if let (KTm::Norm(ax), KTm::Norm(bx)) = (a, b) {
                    if ax.as_ref() == var0 {
                        if let Some(u) = unshift_ktm_outside0(bx) {
                            let expected = kfm_prec(var0.clone(), crate::kernel::terms::ktm_shift(&u));
                            if *guard == expected {
                                return Some(("<=_norm", u));
                            }
                        }
                    }
                }
            }
            if s == sig && a == var0 {
                if let Some(u) = unshift_ktm_outside0(b) {
                    return Some(("<=", u));
                }
            }
            None
        }
        KFm::And(lhs, rhs) => {
            if let (KFm::Sub(s, _t, a, b), KFm::Imp(eqp, botp)) = (lhs.as_ref(), rhs.as_ref()) {
                if s == sig && a == var0 && matches!(botp.as_ref(), KFm::Bot) {
                    if let KFm::Eq(_, ea, eb) = eqp.as_ref() {
                        if ea == a && eb == b {
                            if let Some(u) = unshift_ktm_outside0(b) {
                                let expected = kfm_strict_sub(
                                    sig,
                                    sig,
                                    var0.clone(),
                                    crate::kernel::terms::ktm_shift(&u),
                                );
                                if *guard == expected {
                                    return Some(("<", u));
                                }
                            }
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}
