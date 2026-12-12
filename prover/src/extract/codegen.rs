//! Layer 4: Self-contained code generation for extracted `\Pi_2` witness programs and
//! constant-round KPT Student-Teacher protocols targeting Rust, Python 3, and higher-order IR.

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::kernel::types::Ty;
use crate::semantics::Val;

use super::dialectica::{KptExtractionResult, KptTree, Pi2ExtractionResult};
use super::hterm::{free_vars_htm, print_htm, BoolOp, HTm, HTy, VarId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetLang {
    Rust,
    Python,
    Ir,
}

#[derive(Debug, Clone)]
pub enum ExtractedArtifact {
    Witness(Pi2ExtractionResult),
    Kpt(KptExtractionResult),
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("_{}", out)
    } else {
        out
    }
}

fn var_ident(v: &VarId) -> String {
    format!("v{}_{}", v.id, sanitize_ident(&v.hint))
}

fn format_ty_comment(ty: &Ty) -> String {
    format!("{}", ty)
}

// =========================================================================
// IR Target
// =========================================================================

fn format_kpt_tree_ir(tree: &KptTree, indent: usize, out: &mut String) {
    let pad = "  ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}return {}", pad, print_htm(tm));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}if ({}) {{", pad, print_htm(cond));
            format_kpt_tree_ir(then_tree, indent + 1, out);
            let _ = writeln!(out, "{}}} else {{", pad);
            format_kpt_tree_ir(else_tree, indent + 1, out);
            let _ = writeln!(out, "{}}}", pad);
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
            let tag = if *is_base { "case_val" } else { "case" };
            let _ = writeln!(out, "{}{} ({}) {{", pad, tag, print_htm(scrut));
            let _ = writeln!(out, "{}  inl {} =>", pad, var_ident(l_var));
            format_kpt_tree_ir(l_tree, indent + 2, out);
            let _ = writeln!(out, "{}  inr {} =>", pad, var_ident(r_var));
            format_kpt_tree_ir(r_tree, indent + 2, out);
            let _ = writeln!(out, "{}}}", pad);
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let _ = writeln!(
                out,
                "{}// Round {}\n{}let {} = teacher_oracle({});",
                pad,
                round,
                pad,
                var_ident(reply_var),
                print_htm(candidate)
            );
            format_kpt_tree_ir(cont, indent, out);
        }
    }
}

pub fn emit_ir(module_name: &str, artifacts: &[ExtractedArtifact], skipped: &[(String, String)]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "// Extracted Higher-Order Polynomial IR for module `{}`", module_name);
    for (name, reason) in skipped {
        let _ = writeln!(out, "// skipped `{}`: {}", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let ps: Vec<String> = w
                    .params
                    .iter()
                    .map(|(v, ty)| format!("{}: {}", var_ident(v), format_ty_comment(ty)))
                    .collect();
                let _ = writeln!(
                    out,
                    "// Pi_2 Witness Extractor [footprint={}, neg_trans={}]",
                    w.footprint, w.used_neg_trans
                );
                let _ = writeln!(
                    out,
                    "fn {}({}) -> {} {{",
                    w.theorem_name,
                    ps.join(", "),
                    w.return_ty
                );
                let _ = writeln!(out, "  {}", print_htm(&w.body));
                let _ = writeln!(out, "}}");
            }
            ExtractedArtifact::Kpt(k) => {
                let ps: Vec<String> = k
                    .params
                    .iter()
                    .map(|(v, ty)| format!("{}: {}", var_ident(v), format_ty_comment(ty)))
                    .collect();
                let _ = writeln!(
                    out,
                    "// KPT Student-Teacher Protocol [footprint={}, max_rounds={}]",
                    k.footprint, k.max_rounds
                );
                let _ = writeln!(
                    out,
                    "protocol {}_kpt({}, teacher: {} -> {}) -> {} {{",
                    k.theorem_name, ps.join(", "), k.y_ty, k.z_ty, k.y_ty
                );
                format_kpt_tree_ir(&k.tree, 1, &mut out);
                let _ = writeln!(out, "}}");
            }
        }
    }
    out
}

// =========================================================================
// Rust Target (standalone zero-dependency rustc-2021 program)
// =========================================================================

const RUST_PRELUDE: &str = r#"// Auto-generated by `mupv extract --target rust` (standalone, std-only)
#![allow(dead_code, unused_variables, unused_parens, non_snake_case, unused_imports, unused_mut)]

use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Unit,
    Pair(Box<Val>, Box<Val>),
    Inl(Box<Val>),
    Inr(Box<Val>),
    Fold(Box<Val>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Zero,
    One,
    Var(usize),
    Sum(Box<Ty>, Box<Ty>),
    Prod(Box<Ty>, Box<Ty>),
    Mu(Box<Ty>),
}

pub fn ty_n1() -> Ty {
    Ty::Mu(Box::new(Ty::Sum(Box::new(Ty::One), Box::new(Ty::Var(0)))))
}

pub fn ty_two() -> Ty {
    Ty::Sum(Box::new(Ty::One), Box::new(Ty::One))
}

pub fn nat_to_tally(mut n: usize) -> Val {
    let mut cur = Val::Fold(Box::new(Val::Inl(Box::new(Val::Unit))));
    while n > 0 {
        cur = Val::Fold(Box::new(Val::Inr(Box::new(cur))));
        n -= 1;
    }
    cur
}

pub fn tally_to_nat(v: &Val) -> Option<usize> {
    let mut cur = v;
    let mut n = 0usize;
    loop {
        match cur {
            Val::Fold(inner) => match inner.as_ref() {
                Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => return Some(n),
                Val::Inr(next) => {
                    n += 1;
                    cur = next;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

pub fn bool_to_two(b: bool) -> Val {
    if b {
        Val::Inr(Box::new(Val::Unit))
    } else {
        Val::Inl(Box::new(Val::Unit))
    }
}

pub fn two_to_bool(v: &Val) -> Option<bool> {
    match v {
        Val::Inl(u) if matches!(u.as_ref(), Val::Unit) => Some(false),
        Val::Inr(u) if matches!(u.as_ref(), Val::Unit) => Some(true),
        _ => None,
    }
}

pub fn val_size(v: &Val) -> usize {
    match v {
        Val::Unit => 1,
        Val::Pair(a, b) => 1 + val_size(a) + val_size(b),
        Val::Inl(a) | Val::Inr(a) | Val::Fold(a) => 1 + val_size(a),
    }
}

fn ty_shift(ty: &Ty) -> Ty {
    fn ren(t: &Ty, d: usize) -> Ty {
        match t {
            Ty::Zero => Ty::Zero,
            Ty::One => Ty::One,
            Ty::Var(i) => Ty::Var(if *i < d { *i } else { *i + 1 }),
            Ty::Sum(a, b) => Ty::Sum(Box::new(ren(a, d)), Box::new(ren(b, d))),
            Ty::Prod(a, b) => Ty::Prod(Box::new(ren(a, d)), Box::new(ren(b, d))),
            Ty::Mu(b) => Ty::Mu(Box::new(ren(b, d + 1))),
        }
    }
    ren(ty, 0)
}

fn ty_subst(ty: &Ty, sigma: &dyn Fn(usize) -> Ty) -> Ty {
    match ty {
        Ty::Zero => Ty::Zero,
        Ty::One => Ty::One,
        Ty::Var(i) => sigma(*i),
        Ty::Sum(a, b) => Ty::Sum(Box::new(ty_subst(a, sigma)), Box::new(ty_subst(b, sigma))),
        Ty::Prod(a, b) => Ty::Prod(Box::new(ty_subst(a, sigma)), Box::new(ty_subst(b, sigma))),
        Ty::Mu(b) => {
            let lifted = |i| {
                if i == 0 {
                    Ty::Var(0)
                } else {
                    ty_shift(&sigma(i - 1))
                }
            };
            Ty::Mu(Box::new(ty_subst(b, &lifted)))
        }
    }
}

fn ty_subst0(arg: &Ty, body: &Ty) -> Ty {
    ty_subst(body, &|i| if i == 0 { arg.clone() } else { Ty::Var(i - 1) })
}

fn unfold_mu(f_body: &Ty) -> Ty {
    ty_subst0(&Ty::Mu(Box::new(f_body.clone())), f_body)
}

fn is_inhabited_depth(ty: &Ty, env_inhab: &[bool]) -> bool {
    match ty {
        Ty::Zero => false,
        Ty::One => true,
        Ty::Var(i) => env_inhab.get(*i).copied().unwrap_or(false),
        Ty::Prod(a, b) => is_inhabited_depth(a, env_inhab) && is_inhabited_depth(b, env_inhab),
        Ty::Sum(a, b) => is_inhabited_depth(a, env_inhab) || is_inhabited_depth(b, env_inhab),
        Ty::Mu(body) => {
            let mut ext0 = vec![false];
            ext0.extend_from_slice(env_inhab);
            is_inhabited_depth(body, &ext0)
        }
    }
}

fn default_val(ty: &Ty) -> Val {
    match ty {
        Ty::Zero | Ty::One | Ty::Var(_) => Val::Unit,
        Ty::Prod(a, b) => Val::Pair(Box::new(default_val(a)), Box::new(default_val(b))),
        Ty::Sum(a, b) => {
            if is_inhabited_depth(a, &[]) {
                Val::Inl(Box::new(default_val(a)))
            } else {
                Val::Inr(Box::new(default_val(b)))
            }
        }
        Ty::Mu(body) => Val::Fold(Box::new(default_val(&unfold_mu(body)))),
    }
}

fn sem_sub(a: &Val, sig: &Ty, b: &Val, tau: &Ty) -> bool {
    if sig == tau && a == b {
        return true;
    }
    match (b, tau) {
        (Val::Pair(b1, b2), Ty::Prod(t1, t2)) => sem_sub(a, sig, b1, t1) || sem_sub(a, sig, b2, t2),
        (Val::Inl(b1), Ty::Sum(t1, _)) => sem_sub(a, sig, b1, t1),
        (Val::Inr(b2), Ty::Sum(_, t2)) => sem_sub(a, sig, b2, t2),
        (Val::Fold(z), Ty::Mu(body)) => sem_sub(a, sig, z, &unfold_mu(body)),
        _ => false,
    }
}

fn enum_subs_bottom_up(b: &Val, sub_ty: &Ty, sup_ty: &Ty) -> Vec<Val> {
    fn go(b: &Val, sub_ty: &Ty, sup_ty: &Ty, out: &mut Vec<Val>) {
        match (b, sup_ty) {
            (Val::Pair(y1, y2), Ty::Prod(t1, t2)) => {
                go(y1, sub_ty, t1, out);
                go(y2, sub_ty, t2, out);
            }
            (Val::Inl(y1), Ty::Sum(t1, _)) => go(y1, sub_ty, t1, out),
            (Val::Inr(y2), Ty::Sum(_, t2)) => go(y2, sub_ty, t2, out),
            (Val::Fold(z), Ty::Mu(body)) => go(z, sub_ty, &unfold_mu(body), out),
            _ => {}
        }
        if sub_ty == sup_ty && !out.contains(b) {
            out.push(b.clone());
        }
    }
    let mut out = Vec::new();
    go(b, sub_ty, sup_ty, &mut out);
    out
}

fn eval_map(br: &dyn Fn(usize, &Val) -> Val, v: &Val, func_ty: &Ty) -> Val {
    match func_ty {
        Ty::Zero | Ty::One => v.clone(),
        Ty::Var(i) => br(*i, v),
        Ty::Prod(g1, g2) => match v {
            Val::Pair(v1, v2) => Val::Pair(Box::new(eval_map(br, v1, g1)), Box::new(eval_map(br, v2, g2))),
            _ => Val::Unit,
        },
        Ty::Sum(g1, g2) => match v {
            Val::Inl(v1) => Val::Inl(Box::new(eval_map(br, v1, g1))),
            Val::Inr(v2) => Val::Inr(Box::new(eval_map(br, v2, g2))),
            _ => Val::Unit,
        },
        Ty::Mu(h_body) => match v {
            Val::Fold(inner) => {
                let lifted = |i: usize, x: &Val| -> Val {
                    if i == 0 {
                        eval_map(br, x, func_ty)
                    } else {
                        br(i - 1, x)
                    }
                };
                Val::Fold(Box::new(eval_map(&lifted, inner, h_body)))
            }
            _ => Val::Unit,
        },
    }
}

fn eval_iter(
    f_body: &Ty,
    fuel: usize,
    d0: &Val,
    step: &dyn Fn(&Val) -> Val,
    u: &Val,
) -> Val {
    if fuel == 0 {
        return d0.clone();
    }
    match u {
        Val::Fold(z) => {
            let lifted = |i: usize, x: &Val| -> Val {
                if i == 0 {
                    eval_iter(f_body, fuel - 1, d0, step, x)
                } else {
                    x.clone()
                }
            };
            let mapped = eval_map(&lifted, z, f_body);
            step(&mapped)
        }
        _ => d0.clone(),
    }
}

fn list_lookup<W: Clone>(list: &[(Val, W)], key: &Val, default: &W) -> W {
    for (k, w) in list {
        if k == key {
            return w.clone();
        }
    }
    default.clone()
}
"#;

fn emit_rust_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "Ty::Zero".to_string(),
        Ty::One => "Ty::One".to_string(),
        Ty::Var(i) => format!("Ty::Var({})", i),
        Ty::Sum(a, b) => format!(
            "Ty::Sum(Box::new({}), Box::new({}))",
            emit_rust_ty(a),
            emit_rust_ty(b)
        ),
        Ty::Prod(a, b) => format!(
            "Ty::Prod(Box::new({}), Box::new({}))",
            emit_rust_ty(a),
            emit_rust_ty(b)
        ),
        Ty::Mu(b) => format!("Ty::Mu(Box::new({}))", emit_rust_ty(b)),
    }
}

fn emit_rust_val(val: &Val) -> String {
    match val {
        Val::Unit => "Val::Unit".to_string(),
        Val::Pair(a, b) => format!(
            "Val::Pair(Box::new({}), Box::new({}))",
            emit_rust_val(a),
            emit_rust_val(b)
        ),
        Val::Inl(a) => format!("Val::Inl(Box::new({}))", emit_rust_val(a)),
        Val::Inr(b) => format!("Val::Inr(Box::new({}))", emit_rust_val(b)),
        Val::Fold(v) => format!("Val::Fold(Box::new({}))", emit_rust_val(v)),
    }
}

fn emit_rust_hty(ty: &HTy) -> String {
    match ty {
        HTy::Unit => "()".to_string(),
        HTy::Bool => "bool".to_string(),
        HTy::Base(_) => "Val".to_string(),
        HTy::Pair(a, b) => format!("({}, {})", emit_rust_hty(a), emit_rust_hty(b)),
        HTy::Sum(a, b) => format!("Result<{}, {}>", emit_rust_hty(a), emit_rust_hty(b)),
        HTy::List(a) => format!("Vec<{}>", emit_rust_hty(a)),
        HTy::Arr(a, b) => format!("Rc<dyn Fn({}) -> {}>", emit_rust_hty(a), emit_rust_hty(b)),
    }
}

fn emit_rust_htm(tm: &HTm, scope: &HashSet<VarId>) -> String {
    match tm {
        HTm::HUnit => "()".to_string(),
        HTm::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        HTm::Var(v, _) => format!("{}.clone()", var_ident(v)),
        HTm::Lam(v, dom, body) => {
            let cod = super::hterm::infer_hty(body);
            let mut next_scope = scope.clone();
            next_scope.insert(v.clone());
            let mut fvs = HashSet::new();
            free_vars_htm(tm, &HashSet::new(), &mut fvs);
            let mut caps = Vec::new();
            for fv in &fvs {
                if scope.contains(fv) {
                    let vn = var_ident(fv);
                    caps.push(format!("let {} = {}.clone();", vn, vn));
                }
            }
            let body_s = emit_rust_htm(body, &next_scope);
            let lam_ty = format!("Rc<dyn Fn({}) -> {}>", emit_rust_hty(dom), emit_rust_hty(&cod));
            format!(
                "{{ {} let _f: {} = Rc::new(move |{}: {}| -> {} {{ {} }}); _f }}",
                caps.join(" "),
                lam_ty,
                var_ident(v),
                emit_rust_hty(dom),
                emit_rust_hty(&cod),
                body_s
            )
        }
        HTm::App(f, a) => {
            format!("({})({})", emit_rust_htm(f, scope), emit_rust_htm(a, scope))
        }
        HTm::Let(v, ty, rhs, body) => {
            let rhs_s = emit_rust_htm(rhs, scope);
            let mut next_scope = scope.clone();
            next_scope.insert(v.clone());
            let body_s = emit_rust_htm(body, &next_scope);
            format!(
                "{{ let {}: {} = {}; {} }}",
                var_ident(v),
                emit_rust_hty(ty),
                rhs_s,
                body_s
            )
        }
        HTm::HPair(a, b) => format!("({}, {})", emit_rust_htm(a, scope), emit_rust_htm(b, scope)),
        HTm::HFst(p) => format!("({}).0", emit_rust_htm(p, scope)),
        HTm::HSnd(p) => format!("({}).1", emit_rust_htm(p, scope)),
        HTm::HInl(a, b, v) => format!(
            "Ok::<{}, {}>({})",
            emit_rust_hty(a),
            emit_rust_hty(b),
            emit_rust_htm(v, scope)
        ),
        HTm::HInr(a, b, v) => format!(
            "Err::<{}, {}>({})",
            emit_rust_hty(a),
            emit_rust_hty(b),
            emit_rust_htm(v, scope)
        ),
        HTm::HCase(s, lv, _, l, rv, _, r) => {
            let s_s = emit_rust_htm(s, scope);
            let mut sl = scope.clone();
            sl.insert(lv.clone());
            let mut sr = scope.clone();
            sr.insert(rv.clone());
            format!(
                "match {} {{ Ok({}) => {{ {} }}, Err({}) => {{ {} }} }}",
                s_s,
                var_ident(lv),
                emit_rust_htm(l, &sl),
                var_ident(rv),
                emit_rust_htm(r, &sr)
            )
        }
        HTm::HNil(elem) => format!("Vec::<{}>::new()", emit_rust_hty(elem)),
        HTm::If(c, t, e) => format!(
            "(if {} {{ {} }} else {{ {} }})",
            emit_rust_htm(c, scope),
            emit_rust_htm(t, scope),
            emit_rust_htm(e, scope)
        ),
        HTm::BoolBin(op, a, b) => {
            let as_ = emit_rust_htm(a, scope);
            let bs = emit_rust_htm(b, scope);
            match op {
                BoolOp::And => format!("({} && {})", as_, bs),
                BoolOp::Or => format!("({} || {})", as_, bs),
                BoolOp::Imp => format!("((!({})) || ({}))", as_, bs),
            }
        }
        HTm::BoolNot(a) => format!("(!({}))", emit_rust_htm(a, scope)),
        HTm::Absurd(_, _) => "panic!(\"unreachable ex-falso branch\")".to_string(),
        HTm::FUnit => "Val::Unit".to_string(),
        HTm::FConstVal(_, val) => emit_rust_val(val),
        HTm::FPair(a, b) => format!(
            "Val::Pair(Box::new({}), Box::new({}))",
            emit_rust_htm(a, scope),
            emit_rust_htm(b, scope)
        ),
        HTm::FFst(p) => format!(
            "match {} {{ Val::Pair(a, _) => *a, _ => Val::Unit }}",
            emit_rust_htm(p, scope)
        ),
        HTm::FSnd(p) => format!(
            "match {} {{ Val::Pair(_, b) => *b, _ => Val::Unit }}",
            emit_rust_htm(p, scope)
        ),
        HTm::FInl(_, _, a) => format!("Val::Inl(Box::new({}))", emit_rust_htm(a, scope)),
        HTm::FInr(_, _, b) => format!("Val::Inr(Box::new({}))", emit_rust_htm(b, scope)),
        HTm::FCase(s, lv, _, l, rv, _, r) => {
            let s_s = emit_rust_htm(s, scope);
            let mut sl = scope.clone();
            sl.insert(lv.clone());
            let mut sr = scope.clone();
            sr.insert(rv.clone());
            format!(
                "match {} {{ Val::Inl(_x) => {{ let {} = *_x; {} }}, Val::Inr(_x) => {{ let {} = *_x; {} }}, _ => panic!(\"expected Inl/Inr\") }}",
                s_s,
                var_ident(lv),
                emit_rust_htm(l, &sl),
                var_ident(rv),
                emit_rust_htm(r, &sr)
            )
        }
        HTm::FIn(_, a) => format!("Val::Fold(Box::new({}))", emit_rust_htm(a, scope)),
        HTm::FOut(a) => format!(
            "match {} {{ Val::Fold(z) => *z, _ => Val::Unit }}",
            emit_rust_htm(a, scope)
        ),
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let arg_s = emit_rust_htm(arg, scope);
            let mut fvs = HashSet::new();
            for (_, _, b) in branches {
                free_vars_htm(b, &HashSet::new(), &mut fvs);
            }
            let mut caps = Vec::new();
            for fv in &fvs {
                if scope.contains(fv) {
                    let vn = var_ident(fv);
                    caps.push(format!("let {} = {}.clone();", vn, vn));
                }
            }
            let mut arms = Vec::new();
            for (idx, (bv, _, b)) in branches.iter().enumerate() {
                let mut sb = scope.clone();
                sb.insert(bv.clone());
                arms.push(format!(
                    "{} => {{ let {} = _m_v.clone(); {} }}",
                    idx,
                    var_ident(bv),
                    emit_rust_htm(b, &sb)
                ));
            }
            format!(
                "{{ let _arg = {}; {} let _ft = {}; eval_map(&|_m_i: usize, _m_v: &Val| -> Val {{ match _m_i {{ {} _ => Val::Unit }} }}, &_arg, &_ft) }}",
                arg_s,
                caps.join(" "),
                emit_rust_ty(func_ty),
                arms.join(" ")
            )
        }
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step,
            bound,
            ..
        } => {
            let scr_s = emit_rust_htm(scrut, scope);
            let bnd_s = emit_rust_htm(bound, scope);
            let mut next = scope.clone();
            next.insert(step_var.clone());
            let mut fvs = HashSet::new();
            free_vars_htm(step, &HashSet::new(), &mut fvs);
            let mut caps = Vec::new();
            for fv in &fvs {
                if scope.contains(fv) {
                    let vn = var_ident(fv);
                    caps.push(format!("let {} = {}.clone();", vn, vn));
                }
            }
            let step_s = emit_rust_htm(step, &next);
            format!(
                "{{ let _scr = {}; let _fuel = val_size(&{}); let _d0 = default_val(&{}); let _fb = {}; {} eval_iter(&_fb, _fuel, &_d0, &|_it_z: &Val| -> Val {{ let {} = _it_z.clone(); {} }}, &_scr) }}",
                scr_s,
                bnd_s,
                emit_rust_ty(target_ty),
                emit_rust_ty(f_body),
                caps.join(" "),
                var_ident(step_var),
                step_s
            )
        }
        HTm::FAdd(a, b) => format!(
            "nat_to_tally(tally_to_nat(&{}).unwrap_or(0) + tally_to_nat(&{}).unwrap_or(0))",
            emit_rust_htm(a, scope),
            emit_rust_htm(b, scope)
        ),
        HTm::FMul(a, b) => format!(
            "nat_to_tally(tally_to_nat(&{}).unwrap_or(0) * tally_to_nat(&{}).unwrap_or(0))",
            emit_rust_htm(a, scope),
            emit_rust_htm(b, scope)
        ),
        HTm::FNorm(r) => format!("nat_to_tally(val_size(&{}))", emit_rust_htm(r, scope)),
        HTm::TermEq(_, a, b) => format!(
            "(({}) == ({}))",
            emit_rust_htm(a, scope),
            emit_rust_htm(b, scope)
        ),
        HTm::TermSub(sig, tau, a, b) => format!(
            "sem_sub(&{}, &{}, &{}, &{})",
            emit_rust_htm(a, scope),
            emit_rust_ty(sig),
            emit_rust_htm(b, scope),
            emit_rust_ty(tau)
        ),
        HTm::EnumSubsBottomUp(elem_ty, bound_ty, b) => format!(
            "enum_subs_bottom_up(&{}, &{}, &{})",
            emit_rust_htm(b, scope),
            emit_rust_ty(elem_ty),
            emit_rust_ty(bound_ty)
        ),
        HTm::ListLookup {
            list, key, default, ..
        } => format!(
            "list_lookup(&{}, &{}, &{})",
            emit_rust_htm(list, scope),
            emit_rust_htm(key, scope),
            emit_rust_htm(default, scope)
        ),
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let mut next = scope.clone();
            next.insert(var.clone());
            format!(
                "{{ let _bnd = {}; let mut _ok = true; for {} in enum_subs_bottom_up(&_bnd, &{}, &{}) {{ if !({}) {{ _ok = false; break; }} }} _ok }}",
                emit_rust_htm(bound, scope),
                var_ident(var),
                emit_rust_ty(elem_ty),
                emit_rust_ty(bound_ty),
                emit_rust_htm(pred, &next)
            )
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let mut next = scope.clone();
            next.insert(var.clone());
            format!(
                "{{ let _bnd = {}; let mut _found: Result<(), Val> = Ok(()); for {} in enum_subs_bottom_up(&_bnd, &{}, &{}) {{ if {} {{ _found = Err({}); break; }} }} _found }}",
                emit_rust_htm(bound, scope),
                var_ident(var),
                emit_rust_ty(elem_ty),
                emit_rust_ty(bound_ty),
                emit_rust_htm(pred, &next),
                var_ident(var)
            )
        }
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            val_ty,
            bound,
            var,
            body,
        } => {
            let mut next = scope.clone();
            next.insert(var.clone());
            let wty_s = emit_rust_hty(val_ty);
            format!(
                "{{ let _bnd = {}; let mut _tab: Vec<(Val, {})> = Vec::new(); for {} in enum_subs_bottom_up(&_bnd, &{}, &{}) {{ let _w: {} = {}; _tab.push(({}, _w)); }} _tab }}",
                emit_rust_htm(bound, scope),
                wty_s,
                var_ident(var),
                emit_rust_ty(elem_ty),
                emit_rust_ty(bound_ty),
                wty_s,
                emit_rust_htm(body, &next),
                var_ident(var)
            )
        }
        HTm::BoundedIndDP {
            elem_ty,
            bound_ty,
            wit_ty,
            bound,
            x_var,
            lookup_var,
            step_wit,
            cand_var,
            reify_wit,
            check_valid,
        } => {
            let mut ng = super::hterm::NameGen::new();
            let def_s = super::hterm::def_hterm(&mut ng, wit_ty)
                .map(|d| emit_rust_htm(&d, scope))
                .unwrap_or_else(|| "panic!(\"empty dp witness\")".to_string());
            let wty_s = emit_rust_hty(wit_ty);
            let mut s_step = scope.clone();
            s_step.insert(x_var.clone());
            s_step.insert(lookup_var.clone());
            let step_s = emit_rust_htm(step_wit, &s_step);

            let mut s_chk = scope.clone();
            s_chk.insert(x_var.clone());
            s_chk.insert(cand_var.clone());
            let chk_s = emit_rust_htm(check_valid, &s_chk);
            let reify_s = emit_rust_htm(reify_wit, &s_chk);

            let xn = var_ident(x_var);
            let ln = var_ident(lookup_var);
            let cn = var_ident(cand_var);
            format!(
                "{{ let _bnd = {}; let _def_w: {} = {}; let mut _dp_tbl: Vec<(Val, {})> = Vec::new(); let mut _dp_fail: Result<(), Val> = Ok(()); for {} in enum_subs_bottom_up(&_bnd, &{}, &{}) {{ let {}: Rc<dyn Fn(Val) -> {}> = {{ let _snap = _dp_tbl.clone(); let _df = _def_w.clone(); Rc::new(move |_k: Val| -> {} {{ list_lookup(&_snap, &_k, &_df) }}) }}; let {}: {} = {}; if !({}) {{ _dp_fail = Err({}.clone()); break; }} let _clean: {} = {}; _dp_tbl.push(({}, _clean)); }} (_dp_tbl, _dp_fail) }}",
                emit_rust_htm(bound, scope),
                wty_s,
                def_s,
                wty_s,
                xn,
                emit_rust_ty(elem_ty),
                emit_rust_ty(bound_ty),
                ln,
                wty_s,
                wty_s,
                cn,
                wty_s,
                step_s,
                chk_s,
                xn,
                wty_s,
                reify_s,
                xn
            )
        }
    }
}

fn emit_rust_kpt_tree(tree: &KptTree, scope: &HashSet<VarId>, indent: usize, out: &mut String) {
    let pad = "    ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}{}", pad, emit_rust_htm(tm, scope));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}if {} {{", pad, emit_rust_htm(cond, scope));
            emit_rust_kpt_tree(then_tree, scope, indent + 1, out);
            let _ = writeln!(out, "{}}} else {{", pad);
            emit_rust_kpt_tree(else_tree, scope, indent + 1, out);
            let _ = writeln!(out, "{}}}", pad);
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
            let mut sl = scope.clone();
            sl.insert(l_var.clone());
            let mut sr = scope.clone();
            sr.insert(r_var.clone());
            if *is_base {
                let _ = writeln!(out, "{}match {} {{", pad, emit_rust_htm(scrut, scope));
                let _ = writeln!(out, "{}    Val::Inl(_box_l) => {{", pad);
                let _ = writeln!(out, "{}        let {} = *_box_l;", pad, var_ident(l_var));
                emit_rust_kpt_tree(l_tree, &sl, indent + 2, out);
                let _ = writeln!(out, "{}    }}", pad);
                let _ = writeln!(out, "{}    Val::Inr(_box_r) => {{", pad);
                let _ = writeln!(out, "{}        let {} = *_box_r;", pad, var_ident(r_var));
                emit_rust_kpt_tree(r_tree, &sr, indent + 2, out);
                let _ = writeln!(out, "{}    }}", pad);
                let _ = writeln!(out, "{}    _ => panic!(\"expected Inl/Inr\"),", pad);
                let _ = writeln!(out, "{}}}", pad);
            } else {
                let _ = writeln!(out, "{}match {} {{", pad, emit_rust_htm(scrut, scope));
                let _ = writeln!(out, "{}    Ok({}) => {{", pad, var_ident(l_var));
                emit_rust_kpt_tree(l_tree, &sl, indent + 2, out);
                let _ = writeln!(out, "{}    }}", pad);
                let _ = writeln!(out, "{}    Err({}) => {{", pad, var_ident(r_var));
                emit_rust_kpt_tree(r_tree, &sr, indent + 2, out);
                let _ = writeln!(out, "{}    }}", pad);
                let _ = writeln!(out, "{}}}", pad);
            }
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let mut next = scope.clone();
            next.insert(reply_var.clone());
            let _ = writeln!(
                out,
                "{}// Round {} student candidate -> query Teacher",
                pad, round
            );
            let _ = writeln!(
                out,
                "{}let _cand_{} = {};",
                pad,
                round,
                emit_rust_htm(candidate, scope)
            );
            let _ = writeln!(
                out,
                "{}let {}: Val = teacher(&_cand_{});",
                pad,
                var_ident(reply_var),
                round
            );
            emit_rust_kpt_tree(cont, &next, indent, out);
        }
    }
}

pub fn emit_rust(module_name: &str, artifacts: &[ExtractedArtifact], skipped: &[(String, String)]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "// Module `{}`", module_name);
    out.push_str(RUST_PRELUDE);
    for (name, reason) in skipped {
        let _ = writeln!(out, "// skipped `{}`: {}", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let mut scope = HashSet::new();
                let mut ps = Vec::new();
                for (v, ty) in &w.params {
                    scope.insert(v.clone());
                    ps.push(format!("{}: Val /* {} */", var_ident(v), format_ty_comment(ty)));
                }
                let _ = writeln!(
                    out,
                    "/// Extracted Pi_2 witness from `{}` (footprint={}, neg_trans={})",
                    w.theorem_name, w.footprint, w.used_neg_trans
                );
                let _ = writeln!(
                    out,
                    "pub fn extract_{}({}) -> {} {{",
                    sanitize_ident(&w.theorem_name),
                    ps.join(", "),
                    emit_rust_hty(&w.return_ty)
                );
                let _ = writeln!(out, "    {}", emit_rust_htm(&w.body, &scope));
                let _ = writeln!(out, "}}");
            }
            ExtractedArtifact::Kpt(k) => {
                let mut scope = HashSet::new();
                let mut ps = Vec::new();
                for (v, ty) in &k.params {
                    scope.insert(v.clone());
                    ps.push(format!("{}: Val /* {} */", var_ident(v), format_ty_comment(ty)));
                }
                ps.push("teacher: &F".to_string());
                let sn = sanitize_ident(&k.theorem_name);
                let _ = writeln!(
                    out,
                    "pub const {}_MAX_ROUNDS: usize = {};",
                    sn.to_ascii_uppercase(),
                    k.max_rounds
                );
                let _ = writeln!(
                    out,
                    "/// Extracted KPT Student-Teacher protocol from `{}` (footprint={}, max_rounds={})",
                    k.theorem_name, k.footprint, k.max_rounds
                );
                let _ = writeln!(
                    out,
                    "pub fn extract_{}_kpt<F: Fn(&Val) -> Val>({}) -> Val {{",
                    sn,
                    ps.join(", ")
                );
                emit_rust_kpt_tree(&k.tree, &scope, 1, &mut out);
                let _ = writeln!(out, "}}");
            }
        }
    }
    out
}

// =========================================================================
// Python 3 Target (self-contained, stdlib-only)
// =========================================================================

const PYTHON_PRELUDE: &str = r#"# Auto-generated by `mupv extract --target python` (standalone, Python 3 stdlib only)

def nat_to_tally(n):
    cur = ("fold", ("inl", ("unit",)))
    for _ in range(n):
        cur = ("fold", ("inr", cur))
    return cur

def tally_to_nat(v):
    cur = v
    n = 0
    while True:
        if cur[0] == "fold":
            inner = cur[1]
            if inner[0] == "inl" and inner[1] == ("unit",):
                return n
            if inner[0] == "inr":
                n += 1
                cur = inner[1]
                continue
        return None

def bool_to_two(b):
    return ("inr", ("unit",)) if b else ("inl", ("unit",))

def two_to_bool(v):
    if v == ("inl", ("unit",)):
        return False
    if v == ("inr", ("unit",)):
        return True
    return None

def val_size(v):
    tag = v[0]
    if tag == "unit":
        return 1
    if tag == "pair":
        return 1 + val_size(v[1]) + val_size(v[2])
    return 1 + val_size(v[1])

def _ty_shift(ty):
    def ren(t, d):
        k = t[0]
        if k in ("zero", "one"):
            return t
        if k == "var":
            return ("var", t[1] if t[1] < d else t[1] + 1)
        if k in ("sum", "prod"):
            return (k, ren(t[1], d), ren(t[2], d))
        if k == "mu":
            return ("mu", ren(t[1], d + 1))
        return t
    return ren(ty, 0)

def _ty_subst(ty, sigma):
    k = ty[0]
    if k in ("zero", "one"):
        return ty
    if k == "var":
        return sigma(ty[1])
    if k in ("sum", "prod"):
        return (k, _ty_subst(ty[1], sigma), _ty_subst(ty[2], sigma))
    if k == "mu":
        return ("mu", _ty_subst(ty[1], lambda i: ("var", 0) if i == 0 else _ty_shift(sigma(i - 1))))
    return ty

def _unfold_mu(f_body):
    return _ty_subst(f_body, lambda i: ("mu", f_body) if i == 0 else ("var", i - 1))

def _is_inhabited(ty, env=()):
    k = ty[0]
    if k == "zero":
        return False
    if k == "one":
        return True
    if k == "var":
        return env[ty[1]] if ty[1] < len(env) else False
    if k == "prod":
        return _is_inhabited(ty[1], env) and _is_inhabited(ty[2], env)
    if k == "sum":
        return _is_inhabited(ty[1], env) or _is_inhabited(ty[2], env)
    if k == "mu":
        return _is_inhabited(ty[1], (False,) + env)
    return False

def _default_val(ty):
    k = ty[0]
    if k in ("zero", "one", "var"):
        return ("unit",)
    if k == "prod":
        return ("pair", _default_val(ty[1]), _default_val(ty[2]))
    if k == "sum":
        return ("inl", _default_val(ty[1])) if _is_inhabited(ty[1]) else ("inr", _default_val(ty[2]))
    if k == "mu":
        return ("fold", _default_val(_unfold_mu(ty[1])))
    return ("unit",)

def _sem_sub(a, sig, b, tau):
    if sig == tau and a == b:
        return True
    if b[0] == "pair" and tau[0] == "prod":
        return _sem_sub(a, sig, b[1], tau[1]) or _sem_sub(a, sig, b[2], tau[2])
    if b[0] == "inl" and tau[0] == "sum":
        return _sem_sub(a, sig, b[1], tau[1])
    if b[0] == "inr" and tau[0] == "sum":
        return _sem_sub(a, sig, b[1], tau[2])
    if b[0] == "fold" and tau[0] == "mu":
        return _sem_sub(a, sig, b[1], _unfold_mu(tau[1]))
    return False

def _enum_subs_bottom_up(b, sub_ty, sup_ty):
    out = []
    def go(cur, cty):
        if cur[0] == "pair" and cty[0] == "prod":
            go(cur[1], cty[1])
            go(cur[2], cty[2])
        elif cur[0] == "inl" and cty[0] == "sum":
            go(cur[1], cty[1])
        elif cur[0] == "inr" and cty[0] == "sum":
            go(cur[1], cty[2])
        elif cur[0] == "fold" and cty[0] == "mu":
            go(cur[1], _unfold_mu(cty[1]))
        if sub_ty == cty and cur not in out:
            out.append(cur)
    go(b, sup_ty)
    return out

def _eval_map(br, v, func_ty):
    k = func_ty[0]
    if k in ("zero", "one"):
        return v
    if k == "var":
        return br(func_ty[1], v)
    if k == "prod" and v[0] == "pair":
        return ("pair", _eval_map(br, v[1], func_ty[1]), _eval_map(br, v[2], func_ty[2]))
    if k == "sum":
        if v[0] == "inl":
            return ("inl", _eval_map(br, v[1], func_ty[1]))
        if v[0] == "inr":
            return ("inr", _eval_map(br, v[1], func_ty[2]))
    if k == "mu" and v[0] == "fold":
        return ("fold", _eval_map(lambda i, x: _eval_map(br, x, func_ty) if i == 0 else br(i - 1, x), v[1], func_ty[1]))
    return ("unit",)

def _eval_iter(f_body, fuel, d0, step_fn, u):
    if fuel == 0 or u[0] != "fold":
        return d0
    mapped = _eval_map(lambda i, x: _eval_iter(f_body, fuel - 1, d0, step_fn, x) if i == 0 else x, u[1], f_body)
    return step_fn(mapped)

def _list_lookup(tbl, key, default_val):
    for k, w in tbl:
        if k == key:
            return w
    return default_val

def _bforall_sub(bound_v, elem_ty, bound_ty, pred_fn):
    return all(pred_fn(x) for x in _enum_subs_bottom_up(bound_v, elem_ty, bound_ty))

def _bfind_sub(bound_v, elem_ty, bound_ty, pred_fn):
    for x in _enum_subs_bottom_up(bound_v, elem_ty, bound_ty):
        if pred_fn(x):
            return ("hinr", x)
    return ("hinl", None)

def _btabulate_sub(bound_v, elem_ty, bound_ty, body_fn):
    return [(x, body_fn(x)) for x in _enum_subs_bottom_up(bound_v, elem_ty, bound_ty)]

def _bounded_ind_dp(bound_v, elem_ty, bound_ty, default_w, step_fn, reify_fn, check_fn):
    table = []
    for x in _enum_subs_bottom_up(bound_v, elem_ty, bound_ty):
        snap = list(table)
        lookup = (lambda k, _s=snap, _d=default_w: _list_lookup(_s, k, _d))
        cand = step_fn(x, lookup)
        if not check_fn(x, cand):
            return (table, ("hinr", x))
        table.append((x, reify_fn(x, cand)))
    return (table, ("hinl", None))

def _absurd():
    raise RuntimeError("unreachable ex-falso branch")
"#;

fn emit_py_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "(\"zero\",)".to_string(),
        Ty::One => "(\"one\",)".to_string(),
        Ty::Var(i) => format!("(\"var\", {})", i),
        Ty::Sum(a, b) => format!("(\"sum\", {}, {})", emit_py_ty(a), emit_py_ty(b)),
        Ty::Prod(a, b) => format!("(\"prod\", {}, {})", emit_py_ty(a), emit_py_ty(b)),
        Ty::Mu(b) => format!("(\"mu\", {})", emit_py_ty(b)),
    }
}

fn emit_py_val(val: &Val) -> String {
    match val {
        Val::Unit => "(\"unit\",)".to_string(),
        Val::Pair(a, b) => format!("(\"pair\", {}, {})", emit_py_val(a), emit_py_val(b)),
        Val::Inl(a) => format!("(\"inl\", {})", emit_py_val(a)),
        Val::Inr(b) => format!("(\"inr\", {})", emit_py_val(b)),
        Val::Fold(v) => format!("(\"fold\", {})", emit_py_val(v)),
    }
}

fn emit_py_htm(tm: &HTm) -> String {
    match tm {
        HTm::HUnit => "None".to_string(),
        HTm::BoolLit(b) => if *b { "True" } else { "False" }.to_string(),
        HTm::Var(v, _) => var_ident(v),
        HTm::Lam(v, _, body) => format!("(lambda {}: {})", var_ident(v), emit_py_htm(body)),
        HTm::App(f, a) => format!("({})({})", emit_py_htm(f), emit_py_htm(a)),
        HTm::Let(v, _, rhs, body) => {
            format!("(lambda {}: {})({})", var_ident(v), emit_py_htm(body), emit_py_htm(rhs))
        }
        HTm::HPair(a, b) => format!("({}, {})", emit_py_htm(a), emit_py_htm(b)),
        HTm::HFst(p) => format!("({})[0]", emit_py_htm(p)),
        HTm::HSnd(p) => format!("({})[1]", emit_py_htm(p)),
        HTm::HInl(_, _, a) => format!("(\"hinl\", {})", emit_py_htm(a)),
        HTm::HInr(_, _, b) => format!("(\"hinr\", {})", emit_py_htm(b)),
        HTm::HCase(s, lv, _, l, rv, _, r) => {
            let ls = format!("(lambda {}: {})(_sv[1])", var_ident(lv), emit_py_htm(l));
            let rs = format!("(lambda {}: {})(_sv[1])", var_ident(rv), emit_py_htm(r));
            format!(
                "(lambda _sv: {} if _sv[0] == \"hinl\" else {})({})",
                ls,
                rs,
                emit_py_htm(s)
            )
        }
        HTm::HNil(_) => "[]".to_string(),
        HTm::If(c, t, e) => format!(
            "({} if {} else {})",
            emit_py_htm(t),
            emit_py_htm(c),
            emit_py_htm(e)
        ),
        HTm::BoolBin(op, a, b) => {
            let as_ = emit_py_htm(a);
            let bs = emit_py_htm(b);
            match op {
                BoolOp::And => format!("({} and {})", as_, bs),
                BoolOp::Or => format!("({} or {})", as_, bs),
                BoolOp::Imp => format!("((not ({})) or ({}))", as_, bs),
            }
        }
        HTm::BoolNot(a) => format!("(not ({}))", emit_py_htm(a)),
        HTm::Absurd(_, _) => "_absurd()".to_string(),
        HTm::FUnit => "(\"unit\",)".to_string(),
        HTm::FConstVal(_, val) => emit_py_val(val),
        HTm::FPair(a, b) => format!("(\"pair\", {}, {})", emit_py_htm(a), emit_py_htm(b)),
        HTm::FFst(p) => format!("({})[1]", emit_py_htm(p)),
        HTm::FSnd(p) => format!("({})[2]", emit_py_htm(p)),
        HTm::FInl(_, _, a) => format!("(\"inl\", {})", emit_py_htm(a)),
        HTm::FInr(_, _, b) => format!("(\"inr\", {})", emit_py_htm(b)),
        HTm::FCase(s, lv, _, l, rv, _, r) => {
            let ls = format!("(lambda {}: {})(_fv[1])", var_ident(lv), emit_py_htm(l));
            let rs = format!("(lambda {}: {})(_fv[1])", var_ident(rv), emit_py_htm(r));
            format!(
                "(lambda _fv: {} if _fv[0] == \"inl\" else {})({})",
                ls,
                rs,
                emit_py_htm(s)
            )
        }
        HTm::FIn(_, a) => format!("(\"fold\", {})", emit_py_htm(a)),
        HTm::FOut(a) => format!("({})[1]", emit_py_htm(a)),
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let mut br_expr = "(\"unit\",)".to_string();
            for (idx, (bv, _, body)) in branches.iter().enumerate().rev() {
                br_expr = format!(
                    "((lambda {}: {})(_mv) if _mi == {} else {})",
                    var_ident(bv),
                    emit_py_htm(body),
                    idx,
                    br_expr
                );
            }
            format!(
                "_eval_map(lambda _mi, _mv: {}, {}, {})",
                br_expr,
                emit_py_htm(arg),
                emit_py_ty(func_ty)
            )
        }
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step,
            bound,
            ..
        } => format!(
            "_eval_iter({}, val_size({}), _default_val({}), lambda {}: {}, {})",
            emit_py_ty(f_body),
            emit_py_htm(bound),
            emit_py_ty(target_ty),
            var_ident(step_var),
            emit_py_htm(step),
            emit_py_htm(scrut)
        ),
        HTm::FAdd(a, b) => format!(
            "nat_to_tally((tally_to_nat({}) or 0) + (tally_to_nat({}) or 0))",
            emit_py_htm(a),
            emit_py_htm(b)
        ),
        HTm::FMul(a, b) => format!(
            "nat_to_tally((tally_to_nat({}) or 0) * (tally_to_nat({}) or 0))",
            emit_py_htm(a),
            emit_py_htm(b)
        ),
        HTm::FNorm(r) => format!("nat_to_tally(val_size({}))", emit_py_htm(r)),
        HTm::TermEq(_, a, b) => format!("(({}) == ({}))", emit_py_htm(a), emit_py_htm(b)),
        HTm::TermSub(sig, tau, a, b) => format!(
            "_sem_sub({}, {}, {}, {})",
            emit_py_htm(a),
            emit_py_ty(sig),
            emit_py_htm(b),
            emit_py_ty(tau)
        ),
        HTm::EnumSubsBottomUp(elem_ty, bound_ty, b) => format!(
            "_enum_subs_bottom_up({}, {}, {})",
            emit_py_htm(b),
            emit_py_ty(elem_ty),
            emit_py_ty(bound_ty)
        ),
        HTm::ListLookup {
            list, key, default, ..
        } => format!(
            "_list_lookup({}, {}, {})",
            emit_py_htm(list),
            emit_py_htm(key),
            emit_py_htm(default)
        ),
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "_bforall_sub({}, {}, {}, lambda {}: {})",
            emit_py_htm(bound),
            emit_py_ty(elem_ty),
            emit_py_ty(bound_ty),
            var_ident(var),
            emit_py_htm(pred)
        ),
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "_bfind_sub({}, {}, {}, lambda {}: {})",
            emit_py_htm(bound),
            emit_py_ty(elem_ty),
            emit_py_ty(bound_ty),
            var_ident(var),
            emit_py_htm(pred)
        ),
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            body,
            ..
        } => format!(
            "_btabulate_sub({}, {}, {}, lambda {}: {})",
            emit_py_htm(bound),
            emit_py_ty(elem_ty),
            emit_py_ty(bound_ty),
            var_ident(var),
            emit_py_htm(body)
        ),
        HTm::BoundedIndDP {
            elem_ty,
            bound_ty,
            wit_ty,
            bound,
            x_var,
            lookup_var,
            step_wit,
            cand_var,
            reify_wit,
            check_valid,
        } => {
            let mut ng = super::hterm::NameGen::new();
            let def_s = super::hterm::def_hterm(&mut ng, wit_ty)
                .map(|d| emit_py_htm(&d))
                .unwrap_or_else(|| "None".to_string());
            let xn = var_ident(x_var);
            let ln = var_ident(lookup_var);
            let cn = var_ident(cand_var);
            format!(
                "_bounded_ind_dp({}, {}, {}, {}, lambda {}, {}: {}, lambda {}, {}: {}, lambda {}, {}: {})",
                emit_py_htm(bound),
                emit_py_ty(elem_ty),
                emit_py_ty(bound_ty),
                def_s,
                xn,
                ln,
                emit_py_htm(step_wit),
                xn,
                cn,
                emit_py_htm(reify_wit),
                xn,
                cn,
                emit_py_htm(check_valid)
            )
        }
    }
}

fn emit_py_kpt_tree(tree: &KptTree, indent: usize, out: &mut String) {
    let pad = "    ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}return {}", pad, emit_py_htm(tm));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}if {}:", pad, emit_py_htm(cond));
            emit_py_kpt_tree(then_tree, indent + 1, out);
            let _ = writeln!(out, "{}else:", pad);
            emit_py_kpt_tree(else_tree, indent + 1, out);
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
            let tag = if *is_base { "inl" } else { "hinl" };
            let _ = writeln!(out, "{}_sv = {}", pad, emit_py_htm(scrut));
            let _ = writeln!(out, "{}if _sv[0] == \"{}\":", pad, tag);
            let _ = writeln!(out, "{}    {} = _sv[1]", pad, var_ident(l_var));
            emit_py_kpt_tree(l_tree, indent + 1, out);
            let _ = writeln!(out, "{}else:", pad);
            let _ = writeln!(out, "{}    {} = _sv[1]", pad, var_ident(r_var));
            emit_py_kpt_tree(r_tree, indent + 1, out);
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let _ = writeln!(
                out,
                "{}# Round {} student candidate -> query Teacher",
                pad, round
            );
            let _ = writeln!(out, "{}_cand_{} = {}", pad, round, emit_py_htm(candidate));
            let _ = writeln!(
                out,
                "{}{} = teacher(_cand_{})",
                pad,
                var_ident(reply_var),
                round
            );
            emit_py_kpt_tree(cont, indent, out);
        }
    }
}

pub fn emit_python(module_name: &str, artifacts: &[ExtractedArtifact], skipped: &[(String, String)]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Module `{}`", module_name);
    out.push_str(PYTHON_PRELUDE);
    for (name, reason) in skipped {
        let _ = writeln!(out, "# skipped `{}`: {}", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let ps: Vec<String> = w.params.iter().map(|(v, _)| var_ident(v)).collect();
                let _ = writeln!(
                    out,
                    "# Pi_2 witness from `{}` (footprint={}, neg_trans={})",
                    w.theorem_name, w.footprint, w.used_neg_trans
                );
                let _ = writeln!(
                    out,
                    "def extract_{}({}):",
                    sanitize_ident(&w.theorem_name),
                    ps.join(", ")
                );
                let _ = writeln!(out, "    return {}", emit_py_htm(&w.body));
            }
            ExtractedArtifact::Kpt(k) => {
                let mut ps: Vec<String> = k.params.iter().map(|(v, _)| var_ident(v)).collect();
                ps.push("teacher".to_string());
                let sn = sanitize_ident(&k.theorem_name);
                let _ = writeln!(
                    out,
                    "{}_MAX_ROUNDS = {}",
                    sn.to_ascii_uppercase(),
                    k.max_rounds
                );
                let _ = writeln!(
                    out,
                    "# KPT Student-Teacher protocol from `{}` (footprint={}, max_rounds={})",
                    k.theorem_name, k.footprint, k.max_rounds
                );
                let _ = writeln!(out, "def extract_{}_kpt({}):", sn, ps.join(", "));
                emit_py_kpt_tree(&k.tree, 1, &mut out);
            }
        }
    }
    out
}

pub fn emit_target(
    lang: TargetLang,
    module_name: &str,
    artifacts: &[ExtractedArtifact],
    skipped: &[(String, String)],
) -> String {
    match lang {
        TargetLang::Rust => emit_rust(module_name, artifacts, skipped),
        TargetLang::Python => emit_python(module_name, artifacts, skipped),
        TargetLang::Ir => emit_ir(module_name, artifacts, skipped),
    }
}
