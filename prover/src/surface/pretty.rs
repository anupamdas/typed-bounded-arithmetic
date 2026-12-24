//! Surface-syntax pretty-printer for Layer 1 `Ty`, `KTm`, `KFm`, and `Footprint` values.

use crate::kernel::footprint::{norm_tier, Footprint, IndTier, Mode};
use crate::kernel::formulas::{kfm_prec, kfm_strict_sub, KFm};
use crate::kernel::terms::{ktm_eq_erased, ktm_ff, ktm_ren, ktm_tt, uses_var, KTm};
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

fn match_pure_tree_leaf(tm: &KTm) -> bool {
    let pt = ty_pure_tree();
    let f_pt = match &pt {
        Ty::Mu(body) => body.as_ref(),
        _ => return false,
    };
    if let KTm::In(f, inner) = tm {
        if f == f_pt {
            if let KTm::Inl(o, prod, u) = inner.as_ref() {
                if matches!(o, Ty::One) && matches!(u.as_ref(), KTm::Unit) {
                    if let Ty::Prod(p1, p2) = prod {
                        return **p1 == pt && **p2 == pt;
                    }
                }
            }
        }
    }
    false
}

fn match_pure_tree_node(tm: &KTm) -> Option<(&KTm, &KTm)> {
    let pt = ty_pure_tree();
    let f_pt = match &pt {
        Ty::Mu(body) => body.as_ref(),
        _ => return None,
    };
    if let KTm::In(f, inner) = tm {
        if f == f_pt {
            if let KTm::Inr(o, prod, payload) = inner.as_ref() {
                if matches!(o, Ty::One) {
                    if let (Ty::Prod(p1, p2), KTm::Pair(l, r)) = (prod, payload.as_ref()) {
                        if **p1 == pt && **p2 == pt {
                            return Some((l.as_ref(), r.as_ref()));
                        }
                    }
                }
            }
        }
    }
    None
}

/// Abbreviation entry mapping an elaborated user `def`/`rec def` body back to its surface call name.
#[derive(Debug, Clone)]
pub struct PrettyAbbrev {
    pub name: String,
    pub arity: usize,
    pub body: KTm,
}

/// Count AST nodes in a kernel term (used to prioritize larger definitions during reverse-folding).
pub fn ktm_node_count(tm: &KTm) -> usize {
    match tm {
        KTm::Var(_) | KTm::Unit => 1,
        KTm::Absurd(_, r)
        | KTm::Fst(r)
        | KTm::Snd(r)
        | KTm::Inl(_, _, r)
        | KTm::Inr(_, _, r)
        | KTm::In(_, r)
        | KTm::Out(r)
        | KTm::Norm(r) => 1usize.saturating_add(ktm_node_count(r)),
        KTm::Pair(a, b) | KTm::Add(a, b) | KTm::Mul(a, b) => 1usize
            .saturating_add(ktm_node_count(a))
            .saturating_add(ktm_node_count(b)),
        KTm::Case(r, u, v) => 1usize
            .saturating_add(ktm_node_count(r))
            .saturating_add(ktm_node_count(u))
            .saturating_add(ktm_node_count(v)),
        KTm::Map { arg, branches, .. } => {
            let mut c = 1usize.saturating_add(ktm_node_count(arg));
            for b in branches {
                c = c.saturating_add(ktm_node_count(b));
            }
            c
        }
        KTm::Iter {
            scrut, step, bound, ..
        } => 1usize
            .saturating_add(ktm_node_count(scrut))
            .saturating_add(ktm_node_count(step))
            .saturating_add(ktm_node_count(bound)),
    }
}

/// Skip trivial primitive aliases so literals/constructors keep their canonical surface names.
pub fn is_trivial_abbrev_body(tm: &KTm) -> bool {
    if matches!(tm, KTm::Var(_) | KTm::Unit)
        || *tm == ktm_ff()
        || *tm == ktm_tt()
        || match_n1_literal(tm).is_some()
        || match_list_nil_elem(tm).is_some()
        || match_pure_tree_leaf(tm)
    {
        return true;
    }
    if let Some((h, t)) = match_list_cons(tm) {
        if matches!(h, KTm::Var(_)) && matches!(t, KTm::Var(_)) {
            return true;
        }
    }
    if let Some((l, r)) = match_pure_tree_node(tm) {
        if matches!(l, KTm::Var(_)) && matches!(r, KTm::Var(_)) {
            return true;
        }
    }
    false
}

fn match_abbrev_at(
    pat: &KTm,
    tm: &KTm,
    depth: usize,
    arity: usize,
    slots: &mut [Option<KTm>],
) -> bool {
    if let KTm::Var(v) = pat {
        if *v < depth {
            return matches!(tm, KTm::Var(tv) if *tv == *v);
        }
        let slot_idx = *v - depth;
        if slot_idx < arity {
            if (0..depth).any(|b| uses_var(b, tm)) {
                return false;
            }
            let unshifted = if depth == 0 {
                tm.clone()
            } else {
                ktm_ren(tm, &|i| i.saturating_sub(depth))
            };
            if let Some(existing) = &slots[slot_idx] {
                return ktm_eq_erased(existing, &unshifted);
            }
            slots[slot_idx] = Some(unshifted);
            return true;
        }
        // Free var beyond arity (should not happen for closed TermDef bodies).
        return false;
    }

    match (pat, tm) {
        (KTm::Unit, KTm::Unit) => true,
        (KTm::Absurd(s1, r1), KTm::Absurd(s2, r2)) => {
            s1 == s2 && match_abbrev_at(r1, r2, depth, arity, slots)
        }
        (KTm::Pair(a1, b1), KTm::Pair(a2, b2))
        | (KTm::Add(a1, b1), KTm::Add(a2, b2))
        | (KTm::Mul(a1, b1), KTm::Mul(a2, b2)) => {
            match_abbrev_at(a1, a2, depth, arity, slots)
                && match_abbrev_at(b1, b2, depth, arity, slots)
        }
        (KTm::Fst(r1), KTm::Fst(r2))
        | (KTm::Snd(r1), KTm::Snd(r2))
        | (KTm::Out(r1), KTm::Out(r2))
        | (KTm::Norm(r1), KTm::Norm(r2)) => match_abbrev_at(r1, r2, depth, arity, slots),
        (KTm::Inl(s1, t1, r1), KTm::Inl(s2, t2, r2))
        | (KTm::Inr(s1, t1, r1), KTm::Inr(s2, t2, r2)) => {
            s1 == s2 && t1 == t2 && match_abbrev_at(r1, r2, depth, arity, slots)
        }
        (KTm::In(f1, r1), KTm::In(f2, r2)) => {
            f1 == f2 && match_abbrev_at(r1, r2, depth, arity, slots)
        }
        (KTm::Case(r1, u1, v1), KTm::Case(r2, u2, v2)) => {
            match_abbrev_at(r1, r2, depth, arity, slots)
                && match_abbrev_at(u1, u2, depth + 1, arity, slots)
                && match_abbrev_at(v1, v2, depth + 1, arity, slots)
        }
        (
            KTm::Map {
                func_ty: f1,
                alphas: a1,
                arg: ar1,
                branches: b1,
            },
            KTm::Map {
                func_ty: f2,
                alphas: a2,
                arg: ar2,
                branches: b2,
            },
        ) => {
            f1 == f2
                && a1 == a2
                && b1.len() == b2.len()
                && match_abbrev_at(ar1, ar2, depth, arity, slots)
                && b1
                    .iter()
                    .zip(b2.iter())
                    .all(|(x, y)| match_abbrev_at(x, y, depth + 1, arity, slots))
        }
        (
            KTm::Iter {
                f_body: f1,
                target_ty: t1,
                scrut: s1,
                step: st1,
                bound: b1,
            },
            KTm::Iter {
                f_body: f2,
                target_ty: t2,
                scrut: s2,
                step: st2,
                bound: b2,
            },
        ) => {
            f1 == f2
                && t1 == t2
                && match_abbrev_at(s1, s2, depth, arity, slots)
                && match_abbrev_at(st1, st2, depth + 1, arity, slots)
                && match_abbrev_at(b1, b2, depth, arity, slots)
        }
        _ => false,
    }
}

fn try_fold_abbrev(tm: &KTm, abbrev: &PrettyAbbrev) -> Option<Vec<KTm>> {
    let mut slots: Vec<Option<KTm>> = vec![None; abbrev.arity];
    if match_abbrev_at(&abbrev.body, tm, 0, abbrev.arity, &mut slots) {
        let mut out = Vec::with_capacity(abbrev.arity);
        for slot in slots {
            out.push(slot?);
        }
        Some(out)
    } else {
        None
    }
}

/// Format a kernel term in readable `.polly` surface syntax (`var_names[0]` = `Var(0)`).
pub fn pretty_ktm(var_names: &[String], tm: &KTm) -> String {
    pretty_ktm_with_abbrevs(var_names, tm, &[])
}

/// Format a kernel term, reverse-folding expanded `def`/`rec def` bodies using `abbrevs`
/// (which should be sorted by descending `ktm_node_count`).
pub fn pretty_ktm_with_abbrevs(
    var_names: &[String],
    tm: &KTm,
    abbrevs: &[PrettyAbbrev],
) -> String {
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
    if match_pure_tree_leaf(tm) {
        return "leaf".to_string();
    }
    if let Some((l, r)) = match_pure_tree_node(tm) {
        return format!(
            "node({}, {})",
            pretty_ktm_with_abbrevs(var_names, l, abbrevs),
            pretty_ktm_with_abbrevs(var_names, r, abbrevs)
        );
    }
    if let Some((h, t)) = match_list_cons(tm) {
        return format!(
            "cons({}, {})",
            pretty_ktm_with_abbrevs(var_names, h, abbrevs),
            pretty_ktm_with_abbrevs(var_names, t, abbrevs)
        );
    }
    if let KTm::In(f, inner) = tm {
        if *f == f_n1() {
            if let KTm::Inr(o, n, rest) = inner.as_ref() {
                if matches!(o, Ty::One) && *n == ty_n1() {
                    return format!("succ({})", pretty_ktm_with_abbrevs(var_names, rest, abbrevs));
                }
            }
        }
    }

    for abbrev in abbrevs {
        if let Some(args) = try_fold_abbrev(tm, abbrev) {
            if abbrev.arity == 0 {
                return abbrev.name.clone();
            }
            let rendered: Vec<String> = args
                .iter()
                .map(|a| pretty_ktm_with_abbrevs(var_names, a, abbrevs))
                .collect();
            return format!("{}({})", abbrev.name, rendered.join(", "));
        }
    }

    match tm {
        KTm::Var(i) => var_names
            .get(*i)
            .cloned()
            .unwrap_or_else(|| format!("_{}", i)),
        KTm::Absurd(ty, sub) => format!(
            "absurd[{}]({})",
            pretty_ty(ty),
            pretty_ktm_with_abbrevs(var_names, sub, abbrevs)
        ),
        KTm::Unit => "()".to_string(),
        KTm::Pair(a, b) => format!(
            "({}, {})",
            pretty_ktm_with_abbrevs(var_names, a, abbrevs),
            pretty_ktm_with_abbrevs(var_names, b, abbrevs)
        ),
        KTm::Fst(r) => format!("fst({})", pretty_ktm_with_abbrevs(var_names, r, abbrevs)),
        KTm::Snd(r) => format!("snd({})", pretty_ktm_with_abbrevs(var_names, r, abbrevs)),
        KTm::Inl(a, b, r) => format!(
            "inl[{}, {}]({})",
            pretty_ty(a),
            pretty_ty(b),
            pretty_ktm_with_abbrevs(var_names, r, abbrevs)
        ),
        KTm::Inr(a, b, r) => format!(
            "inr[{}, {}]({})",
            pretty_ty(a),
            pretty_ty(b),
            pretty_ktm_with_abbrevs(var_names, r, abbrevs)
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
                pretty_ktm_with_abbrevs(var_names, r, abbrevs),
                lv,
                pretty_ktm_with_abbrevs(&lnames, u, abbrevs),
                rv,
                pretty_ktm_with_abbrevs(&rnames, v, abbrevs)
            )
        }
        KTm::In(f, r) => format!(
            "in[{}]({})",
            pretty_ty(f),
            pretty_ktm_with_abbrevs(var_names, r, abbrevs)
        ),
        KTm::Out(r) => format!("out({})", pretty_ktm_with_abbrevs(var_names, r, abbrevs)),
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
                bstrs.push(format!(
                    "{} => {}",
                    bvar,
                    pretty_ktm_with_abbrevs(&bnames, b, abbrevs)
                ));
            }
            if bstrs.is_empty() {
                format!(
                    "map[{} => {}]({})",
                    pnames.join(", "),
                    pretty_ty(func_ty),
                    pretty_ktm_with_abbrevs(var_names, arg, abbrevs)
                )
            } else {
                format!(
                    "map[{} => {}]({}, {})",
                    pnames.join(", "),
                    pretty_ty(func_ty),
                    pretty_ktm_with_abbrevs(var_names, arg, abbrevs),
                    bstrs.join(", ")
                )
            }
        }
        KTm::Norm(r) => format!("|{}|", pretty_ktm_with_abbrevs(var_names, r, abbrevs)),
        KTm::Add(a, b) => format!(
            "({} + {})",
            pretty_ktm_with_abbrevs(var_names, a, abbrevs),
            pretty_ktm_with_abbrevs(var_names, b, abbrevs)
        ),
        KTm::Mul(a, b) => format!(
            "({} * {})",
            pretty_ktm_with_abbrevs(var_names, a, abbrevs),
            pretty_ktm_with_abbrevs(var_names, b, abbrevs)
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
                pretty_ktm_with_abbrevs(var_names, scrut, abbrevs),
                zvar,
                pretty_ktm_with_abbrevs(&znames, step, abbrevs),
                pretty_ktm_with_abbrevs(var_names, bound, abbrevs)
            )
        }
    }
}

/// Format a kernel formula in readable `.polly` surface syntax (`var_names[0]` = `Var(0)`).
pub fn pretty_kfm(var_names: &[String], fm: &KFm) -> String {
    pretty_kfm_with_abbrevs(var_names, fm, &[])
}

/// Format a kernel formula, reverse-folding expanded `def`/`rec def` bodies using `abbrevs`.
pub fn pretty_kfm_with_abbrevs(
    var_names: &[String],
    fm: &KFm,
    abbrevs: &[PrettyAbbrev],
) -> String {
    match fm {
        KFm::Bot => "bot".to_string(),
        KFm::Top => "top".to_string(),
        KFm::Eq(_, a, b) => format!(
            "{} = {}",
            pretty_ktm_with_abbrevs(var_names, a, abbrevs),
            pretty_ktm_with_abbrevs(var_names, b, abbrevs)
        ),
        KFm::Sub(s, t, a, b) => {
            let n1 = ty_n1();
            if *s == n1 && *t == n1 {
                if let (KTm::Norm(ax), KTm::Norm(bx)) = (a, b) {
                    return format!(
                        "{} <=_norm {}",
                        pretty_ktm_with_abbrevs(var_names, ax, abbrevs),
                        pretty_ktm_with_abbrevs(var_names, bx, abbrevs)
                    );
                }
            }
            format!(
                "{} <= {}",
                pretty_ktm_with_abbrevs(var_names, a, abbrevs),
                pretty_ktm_with_abbrevs(var_names, b, abbrevs)
            )
        }
        KFm::And(lhs, rhs) => {
            if let (KFm::Sub(s1, t1, a1, b1), KFm::Imp(eq_p, bot_p)) = (lhs.as_ref(), rhs.as_ref()) {
                if s1 == t1 && matches!(bot_p.as_ref(), KFm::Bot) {
                    if let KFm::Eq(es, a2, b2) = eq_p.as_ref() {
                        if es == s1 && a1 == a2 && b1 == b2 {
                            return format!(
                                "{} < {}",
                                pretty_ktm_with_abbrevs(var_names, a1, abbrevs),
                                pretty_ktm_with_abbrevs(var_names, b1, abbrevs)
                            );
                        }
                    }
                }
            }
            if let (KFm::Imp(a1, b1), KFm::Imp(b2, a2)) = (lhs.as_ref(), rhs.as_ref()) {
                if a1 == a2 && b1 == b2 {
                    return format!(
                        "({} <-> {})",
                        pretty_kfm_with_abbrevs(var_names, a1, abbrevs),
                        pretty_kfm_with_abbrevs(var_names, b1, abbrevs)
                    );
                }
            }
            format!(
                "({} /\\ {})",
                pretty_kfm_with_abbrevs(var_names, lhs, abbrevs),
                pretty_kfm_with_abbrevs(var_names, rhs, abbrevs)
            )
        }
        KFm::Or(a, b) => format!(
            "({} \\/ {})",
            pretty_kfm_with_abbrevs(var_names, a, abbrevs),
            pretty_kfm_with_abbrevs(var_names, b, abbrevs)
        ),
        KFm::Imp(a, b) => {
            if matches!(b.as_ref(), KFm::Bot) {
                if let KFm::Eq(_, x, y) = a.as_ref() {
                    return format!(
                        "{} != {}",
                        pretty_ktm_with_abbrevs(var_names, x, abbrevs),
                        pretty_ktm_with_abbrevs(var_names, y, abbrevs)
                    );
                }
                return format!("~({})", pretty_kfm_with_abbrevs(var_names, a, abbrevs));
            }
            format!(
                "({} -> {})",
                pretty_kfm_with_abbrevs(var_names, a, abbrevs),
                pretty_kfm_with_abbrevs(var_names, b, abbrevs)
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
                        pretty_ktm_with_abbrevs(var_names, &u_out, abbrevs),
                        pretty_kfm_with_abbrevs(&inner_names, rest, abbrevs)
                    );
                }
            }
            format!(
                "forall ({} : {}), {}",
                v,
                pretty_ty(sig),
                pretty_kfm_with_abbrevs(&inner_names, body, abbrevs)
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
                        pretty_ktm_with_abbrevs(var_names, &u_out, abbrevs),
                        pretty_kfm_with_abbrevs(&inner_names, rest, abbrevs)
                    );
                }
            }
            format!(
                "exists ({} : {}), {}",
                v,
                pretty_ty(sig),
                pretty_kfm_with_abbrevs(&inner_names, body, abbrevs)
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
