//! Layer 4: Self-contained code generation for extracted `\Pi_2` witness programs and
//! constant-round KPT Student-Teacher protocols targeting Rust, Python 3, OCaml,
//! Common Lisp, Haskell, and higher-order IR.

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
    OCaml,
    Lisp,
    Haskell,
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

const RUST_PRELUDE: &str = r#"// Auto-generated by `polly extract --target rust` (standalone, std-only)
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

fn default_val_open(ty: &Ty, env_inhab: &[bool]) -> Val {
    match ty {
        Ty::Zero | Ty::One | Ty::Var(_) => Val::Unit,
        Ty::Prod(a, b) => Val::Pair(
            Box::new(default_val_open(a, env_inhab)),
            Box::new(default_val_open(b, env_inhab)),
        ),
        Ty::Sum(a, b) => {
            if is_inhabited_depth(a, env_inhab) {
                Val::Inl(Box::new(default_val_open(a, env_inhab)))
            } else {
                Val::Inr(Box::new(default_val_open(b, env_inhab)))
            }
        }
        Ty::Mu(body) => {
            let mut ext0 = vec![false];
            ext0.extend_from_slice(env_inhab);
            Val::Fold(Box::new(default_val_open(body, &ext0)))
        }
    }
}

fn default_val(ty: &Ty) -> Val {
    if is_inhabited_depth(ty, &[]) {
        default_val_open(ty, &[])
    } else {
        Val::Unit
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
        Ty::Zero | Ty::One => Val::Unit,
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
    b_limit: usize,
    d0: &Val,
    step: &dyn Fn(&Val) -> Val,
    u: &Val,
) -> Val {
    match u {
        Val::Fold(z) => {
            let lifted = |i: usize, x: &Val| -> Val {
                if i == 0 {
                    eval_iter(f_body, b_limit, d0, step, x)
                } else {
                    x.clone()
                }
            };
            let mapped = eval_map(&lifted, z, f_body);
            let r = step(&mapped);
            if val_size(&r) <= b_limit {
                r
            } else {
                d0.clone()
            }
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
                "{{ let _scr = {}; let _b_limit = val_size(&{}); let _d0 = default_val(&{}); let _fb = {}; {} eval_iter(&_fb, _b_limit, &_d0, &|_it_z: &Val| -> Val {{ let {} = _it_z.clone(); {} }}, &_scr) }}",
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

const PYTHON_PRELUDE: &str = r#"# Auto-generated by `polly extract --target python` (standalone, Python 3 stdlib only)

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

def _f_fst(p):
    return p[1] if p[0] == "pair" else ("unit",)

def _f_snd(p):
    return p[2] if p[0] == "pair" else ("unit",)

def _f_out(a):
    return a[1] if a[0] == "fold" else ("unit",)

def _default_val_open(ty, env=()):
    k = ty[0]
    if k in ("zero", "one", "var"):
        return ("unit",)
    if k == "prod":
        return ("pair", _default_val_open(ty[1], env), _default_val_open(ty[2], env))
    if k == "sum":
        return ("inl", _default_val_open(ty[1], env)) if _is_inhabited(ty[1], env) else ("inr", _default_val_open(ty[2], env))
    if k == "mu":
        return ("fold", _default_val_open(ty[1], (False,) + env))
    return ("unit",)

def _default_val(ty):
    return _default_val_open(ty, ()) if _is_inhabited(ty, ()) else ("unit",)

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
        return ("unit",)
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

def _eval_iter(f_body, b_limit, d0, step_fn, u):
    if u[0] != "fold":
        return d0
    mapped = _eval_map(lambda i, x: _eval_iter(f_body, b_limit, d0, step_fn, x) if i == 0 else x, u[1], f_body)
    r = step_fn(mapped)
    return r if val_size(r) <= b_limit else d0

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
        HTm::FFst(p) => format!("_f_fst({})", emit_py_htm(p)),
        HTm::FSnd(p) => format!("_f_snd({})", emit_py_htm(p)),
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
        HTm::FOut(a) => format!("_f_out({})", emit_py_htm(a)),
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

// =========================================================================
// OCaml Target (self-contained, Stdlib-only)
// =========================================================================

const OCAML_PRELUDE: &str = r#"(* Auto-generated by `polly extract --target ocaml` (standalone, Stdlib-only) *)
[@@@ocaml.warning "-26-27-32-33-34-39"]

type polly_val =
  | VUnit
  | VPair of polly_val * polly_val
  | VInl of polly_val
  | VInr of polly_val
  | VFold of polly_val

type polly_ty =
  | TyZero
  | TyOne
  | TyVar of int
  | TySum of polly_ty * polly_ty
  | TyProd of polly_ty * polly_ty
  | TyMu of polly_ty

type ('a, 'b) hsum =
  | HInl of 'a
  | HInr of 'b

let ty_n1 : polly_ty = TyMu (TySum (TyOne, TyVar 0))
let ty_two : polly_ty = TySum (TyOne, TyOne)

let rec val_eq (a : polly_val) (b : polly_val) : bool =
  match (a, b) with
  | (VUnit, VUnit) -> true
  | (VPair (a1, a2), VPair (b1, b2)) -> val_eq a1 b1 && val_eq a2 b2
  | (VInl a1, VInl b1) -> val_eq a1 b1
  | (VInr a1, VInr b1) -> val_eq a1 b1
  | (VFold a1, VFold b1) -> val_eq a1 b1
  | _ -> false

let rec ty_eq (a : polly_ty) (b : polly_ty) : bool =
  match (a, b) with
  | (TyZero, TyZero) -> true
  | (TyOne, TyOne) -> true
  | (TyVar i, TyVar j) -> i = j
  | (TySum (a1, a2), TySum (b1, b2)) -> ty_eq a1 b1 && ty_eq a2 b2
  | (TyProd (a1, a2), TyProd (b1, b2)) -> ty_eq a1 b1 && ty_eq a2 b2
  | (TyMu a1, TyMu b1) -> ty_eq a1 b1
  | _ -> false

let nat_to_tally (n : int) : polly_val =
  let rec loop k acc =
    if k <= 0 then acc else loop (k - 1) (VFold (VInr acc))
  in
  loop n (VFold (VInl VUnit))

let tally_to_nat (v : polly_val) : int option =
  let rec loop cur n =
    match cur with
    | VFold (VInl VUnit) -> Some n
    | VFold (VInr next) -> loop next (n + 1)
    | _ -> None
  in
  loop v 0

let bool_to_two (b : bool) : polly_val =
  if b then VInr VUnit else VInl VUnit

let two_to_bool (v : polly_val) : bool option =
  match v with
  | VInl VUnit -> Some false
  | VInr VUnit -> Some true
  | _ -> None

let _from_some_zero (o : int option) : int =
  match o with
  | Some n -> n
  | None -> 0

let rec val_size (v : polly_val) : int =
  match v with
  | VUnit -> 1
  | VPair (a, b) -> 1 + val_size a + val_size b
  | VInl a | VInr a | VFold a -> 1 + val_size a

let _ty_shift (ty : polly_ty) : polly_ty =
  let rec ren (t : polly_ty) (d : int) : polly_ty =
    match t with
    | TyZero -> TyZero
    | TyOne -> TyOne
    | TyVar i -> TyVar (if i < d then i else i + 1)
    | TySum (a, b) -> TySum (ren a d, ren b d)
    | TyProd (a, b) -> TyProd (ren a d, ren b d)
    | TyMu b -> TyMu (ren b (d + 1))
  in
  ren ty 0

let rec _ty_subst (ty : polly_ty) (sigma : int -> polly_ty) : polly_ty =
  match ty with
  | TyZero -> TyZero
  | TyOne -> TyOne
  | TyVar i -> sigma i
  | TySum (a, b) -> TySum (_ty_subst a sigma, _ty_subst b sigma)
  | TyProd (a, b) -> TyProd (_ty_subst a sigma, _ty_subst b sigma)
  | TyMu b ->
      TyMu
        (_ty_subst b (fun i ->
             if i = 0 then TyVar 0 else _ty_shift (sigma (i - 1))))

let _unfold_mu (f_body : polly_ty) : polly_ty =
  _ty_subst f_body (fun i -> if i = 0 then TyMu f_body else TyVar (i - 1))

let rec _is_inhabited_depth (ty : polly_ty) (env_inhab : bool list) : bool =
  match ty with
  | TyZero -> false
  | TyOne -> true
  | TyVar i -> (
      match List.nth_opt env_inhab i with
      | Some b -> b
      | None -> false)
  | TyProd (a, b) -> _is_inhabited_depth a env_inhab && _is_inhabited_depth b env_inhab
  | TySum (a, b) -> _is_inhabited_depth a env_inhab || _is_inhabited_depth b env_inhab
  | TyMu body -> _is_inhabited_depth body (false :: env_inhab)

let rec _default_val_open (ty : polly_ty) (env_inhab : bool list) : polly_val =
  match ty with
  | TyZero | TyOne | TyVar _ -> VUnit
  | TyProd (a, b) -> VPair (_default_val_open a env_inhab, _default_val_open b env_inhab)
  | TySum (a, b) ->
      if _is_inhabited_depth a env_inhab then VInl (_default_val_open a env_inhab)
      else VInr (_default_val_open b env_inhab)
  | TyMu body -> VFold (_default_val_open body (false :: env_inhab))

let _default_val (ty : polly_ty) : polly_val =
  if _is_inhabited_depth ty [] then _default_val_open ty [] else VUnit

let rec _sem_sub (a : polly_val) (sig_ty : polly_ty) (b : polly_val) (tau : polly_ty) : bool =
  if ty_eq sig_ty tau && val_eq a b then true
  else
    match (b, tau) with
    | (VPair (b1, b2), TyProd (t1, t2)) ->
        _sem_sub a sig_ty b1 t1 || _sem_sub a sig_ty b2 t2
    | (VInl b1, TySum (t1, _)) -> _sem_sub a sig_ty b1 t1
    | (VInr b2, TySum (_, t2)) -> _sem_sub a sig_ty b2 t2
    | (VFold z, TyMu body) -> _sem_sub a sig_ty z (_unfold_mu body)
    | _ -> false

let _enum_subs_bottom_up (b : polly_val) (sub_ty : polly_ty) (sup_ty : polly_ty) : polly_val list =
  let rev_out = ref [] in
  let push_unique (v : polly_val) : unit =
    if not (List.exists (fun existing -> val_eq existing v) !rev_out) then
      rev_out := v :: !rev_out
  in
  let rec go (cur : polly_val) (cty : polly_ty) : unit =
    (match (cur, cty) with
     | (VPair (y1, y2), TyProd (t1, t2)) ->
         go y1 t1;
         go y2 t2
     | (VInl y1, TySum (t1, _)) -> go y1 t1
     | (VInr y2, TySum (_, t2)) -> go y2 t2
     | (VFold z, TyMu body) -> go z (_unfold_mu body)
     | _ -> ());
    if ty_eq sub_ty cty then push_unique cur
  in
  go b sup_ty;
  List.rev !rev_out

let rec _eval_map (br : int -> polly_val -> polly_val) (v : polly_val) (func_ty : polly_ty) : polly_val =
  match func_ty with
  | TyZero | TyOne -> VUnit
  | TyVar i -> br i v
  | TyProd (g1, g2) -> (
      match v with
      | VPair (v1, v2) -> VPair (_eval_map br v1 g1, _eval_map br v2 g2)
      | _ -> VUnit)
  | TySum (g1, g2) -> (
      match v with
      | VInl v1 -> VInl (_eval_map br v1 g1)
      | VInr v2 -> VInr (_eval_map br v2 g2)
      | _ -> VUnit)
  | TyMu h_body -> (
      match v with
      | VFold inner ->
          let lifted (i : int) (x : polly_val) : polly_val =
            if i = 0 then _eval_map br x func_ty else br (i - 1) x
          in
          VFold (_eval_map lifted inner h_body)
      | _ -> VUnit)

let rec _eval_iter
    (f_body : polly_ty)
    (b_limit : int)
    (d0 : polly_val)
    (step : polly_val -> polly_val)
    (u : polly_val) : polly_val =
  match u with
  | VFold z ->
      let lifted (i : int) (x : polly_val) : polly_val =
        if i = 0 then _eval_iter f_body b_limit d0 step x else x
      in
      let mapped = _eval_map lifted z f_body in
      let r = step mapped in
      if val_size r <= b_limit then r else d0
  | _ -> d0

let rec _list_lookup (tbl : (polly_val * 'w) list) (key : polly_val) (default : 'w) : 'w =
  match tbl with
  | [] -> default
  | (k, w) :: rest -> if val_eq k key then w else _list_lookup rest key default

let _bforall_sub
    (bound_v : polly_val)
    (elem_ty : polly_ty)
    (bound_ty : polly_ty)
    (pred_fn : polly_val -> bool) : bool =
  List.for_all pred_fn (_enum_subs_bottom_up bound_v elem_ty bound_ty)

let _bfind_sub
    (bound_v : polly_val)
    (elem_ty : polly_ty)
    (bound_ty : polly_ty)
    (pred_fn : polly_val -> bool) : (unit, polly_val) hsum =
  let rec loop = function
    | [] -> HInl ()
    | x :: xs -> if pred_fn x then HInr x else loop xs
  in
  loop (_enum_subs_bottom_up bound_v elem_ty bound_ty)

let _btabulate_sub
    (bound_v : polly_val)
    (elem_ty : polly_ty)
    (bound_ty : polly_ty)
    (body_fn : polly_val -> 'w) : (polly_val * 'w) list =
  List.map (fun x -> (x, body_fn x)) (_enum_subs_bottom_up bound_v elem_ty bound_ty)

let _bounded_ind_dp
    (bound_v : polly_val)
    (elem_ty : polly_ty)
    (bound_ty : polly_ty)
    (default_w : 'w)
    (step_fn : polly_val -> (polly_val -> 'w) -> 'c)
    (reify_fn : polly_val -> 'c -> 'w)
    (check_fn : polly_val -> 'c -> bool) : ((polly_val * 'w) list * (unit, polly_val) hsum) =
  let subs = _enum_subs_bottom_up bound_v elem_ty bound_ty in
  let rev_table = ref [] in
  let rec loop = function
    | [] -> (List.rev !rev_table, HInl ())
    | x :: xs ->
        let snap = List.rev !rev_table in
        let lookup (k : polly_val) : 'w = _list_lookup snap k default_w in
        let cand = step_fn x lookup in
        if check_fn x cand then begin
          rev_table := (x, reify_fn x cand) :: !rev_table;
          loop xs
        end else
          (List.rev !rev_table, HInr x)
  in
  loop subs
"#;

fn emit_ocaml_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "TyZero".to_string(),
        Ty::One => "TyOne".to_string(),
        Ty::Var(i) => format!("(TyVar {})", i),
        Ty::Sum(a, b) => format!("(TySum ({}, {}))", emit_ocaml_ty(a), emit_ocaml_ty(b)),
        Ty::Prod(a, b) => format!("(TyProd ({}, {}))", emit_ocaml_ty(a), emit_ocaml_ty(b)),
        Ty::Mu(b) => format!("(TyMu {})", emit_ocaml_ty(b)),
    }
}

fn emit_ocaml_val(val: &Val) -> String {
    match val {
        Val::Unit => "VUnit".to_string(),
        Val::Pair(a, b) => format!("(VPair ({}, {}))", emit_ocaml_val(a), emit_ocaml_val(b)),
        Val::Inl(a) => format!("(VInl {})", emit_ocaml_val(a)),
        Val::Inr(b) => format!("(VInr {})", emit_ocaml_val(b)),
        Val::Fold(v) => format!("(VFold {})", emit_ocaml_val(v)),
    }
}

fn emit_ocaml_hty(ty: &HTy) -> String {
    match ty {
        HTy::Unit => "unit".to_string(),
        HTy::Bool => "bool".to_string(),
        HTy::Base(_) => "polly_val".to_string(),
        HTy::Pair(a, b) => format!("(({}) * ({}))", emit_ocaml_hty(a), emit_ocaml_hty(b)),
        HTy::Sum(a, b) => format!("(({}, {}) hsum)", emit_ocaml_hty(a), emit_ocaml_hty(b)),
        HTy::List(a) => format!("(({}) list)", emit_ocaml_hty(a)),
        HTy::Arr(a, b) => format!("(({}) -> ({}))", emit_ocaml_hty(a), emit_ocaml_hty(b)),
    }
}

fn emit_ocaml_htm(tm: &HTm) -> String {
    match tm {
        HTm::HUnit => "()".to_string(),
        HTm::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
        HTm::Var(v, _) => var_ident(v),
        HTm::Lam(v, dom, body) => format!(
            "(fun ({} : {}) -> ({}))",
            var_ident(v),
            emit_ocaml_hty(dom),
            emit_ocaml_htm(body)
        ),
        HTm::App(f, a) => format!("(({}) ({}))", emit_ocaml_htm(f), emit_ocaml_htm(a)),
        HTm::Let(v, ty, rhs, body) => format!(
            "(let ({} : {}) = ({}) in ({}))",
            var_ident(v),
            emit_ocaml_hty(ty),
            emit_ocaml_htm(rhs),
            emit_ocaml_htm(body)
        ),
        HTm::HPair(a, b) => format!("(({}, {}))", emit_ocaml_htm(a), emit_ocaml_htm(b)),
        HTm::HFst(p) => format!("(fst ({}))", emit_ocaml_htm(p)),
        HTm::HSnd(p) => format!("(snd ({}))", emit_ocaml_htm(p)),
        HTm::HInl(a, b, v) => format!(
            "((HInl ({})) : (({}, {}) hsum))",
            emit_ocaml_htm(v),
            emit_ocaml_hty(a),
            emit_ocaml_hty(b)
        ),
        HTm::HInr(a, b, v) => format!(
            "((HInr ({})) : (({}, {}) hsum))",
            emit_ocaml_htm(v),
            emit_ocaml_hty(a),
            emit_ocaml_hty(b)
        ),
        HTm::HCase(s, lv, tl, l, rv, tr, r) => format!(
            "(match ({}) with | HInl ({} : {}) -> ({}) | HInr ({} : {}) -> ({}))",
            emit_ocaml_htm(s),
            var_ident(lv),
            emit_ocaml_hty(tl),
            emit_ocaml_htm(l),
            var_ident(rv),
            emit_ocaml_hty(tr),
            emit_ocaml_htm(r)
        ),
        HTm::HNil(elem) => format!("(([] : ({}) list))", emit_ocaml_hty(elem)),
        HTm::If(c, t, e) => format!(
            "(if ({}) then ({}) else ({}))",
            emit_ocaml_htm(c),
            emit_ocaml_htm(t),
            emit_ocaml_htm(e)
        ),
        HTm::BoolBin(op, a, b) => {
            let as_ = emit_ocaml_htm(a);
            let bs = emit_ocaml_htm(b);
            match op {
                BoolOp::And => format!("(({}) && ({}))", as_, bs),
                BoolOp::Or => format!("(({}) || ({}))", as_, bs),
                BoolOp::Imp => format!("((not ({})) || ({}))", as_, bs),
            }
        }
        HTm::BoolNot(a) => format!("(not ({}))", emit_ocaml_htm(a)),
        HTm::Absurd(ty, _) => {
            format!(
                "((failwith \"unreachable ex-falso branch\") : ({}))",
                emit_ocaml_hty(ty)
            )
        }
        HTm::FUnit => "VUnit".to_string(),
        HTm::FConstVal(_, val) => emit_ocaml_val(val),
        HTm::FPair(a, b) => format!("(VPair ({}, {}))", emit_ocaml_htm(a), emit_ocaml_htm(b)),
        HTm::FFst(p) => format!(
            "(match ({}) with | VPair (_a, _) -> _a | _ -> VUnit)",
            emit_ocaml_htm(p)
        ),
        HTm::FSnd(p) => format!(
            "(match ({}) with | VPair (_, _b) -> _b | _ -> VUnit)",
            emit_ocaml_htm(p)
        ),
        HTm::FInl(_, _, a) => format!("(VInl ({}))", emit_ocaml_htm(a)),
        HTm::FInr(_, _, b) => format!("(VInr ({}))", emit_ocaml_htm(b)),
        HTm::FCase(s, lv, _, l, rv, _, r) => format!(
            "(match ({}) with | VInl {} -> ({}) | VInr {} -> ({}) | _ -> failwith \"expected VInl/VInr\")",
            emit_ocaml_htm(s),
            var_ident(lv),
            emit_ocaml_htm(l),
            var_ident(rv),
            emit_ocaml_htm(r)
        ),
        HTm::FIn(_, a) => format!("(VFold ({}))", emit_ocaml_htm(a)),
        HTm::FOut(a) => format!(
            "(match ({}) with | VFold _z -> _z | _ -> VUnit)",
            emit_ocaml_htm(a)
        ),
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let mut arms = Vec::new();
            for (idx, (bv, _, body)) in branches.iter().enumerate() {
                arms.push(format!(
                    "| {} -> (let ({} : polly_val) = _m_v in ({}))",
                    idx,
                    var_ident(bv),
                    emit_ocaml_htm(body)
                ));
            }
            format!(
                "(_eval_map (fun (_m_i : int) (_m_v : polly_val) -> (match _m_i with {} | _ -> VUnit)) ({}) {})",
                arms.join(" "),
                emit_ocaml_htm(arg),
                emit_ocaml_ty(func_ty)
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
            "(_eval_iter {} (val_size ({})) (_default_val {}) (fun ({} : polly_val) -> ({})) ({}))",
            emit_ocaml_ty(f_body),
            emit_ocaml_htm(bound),
            emit_ocaml_ty(target_ty),
            var_ident(step_var),
            emit_ocaml_htm(step),
            emit_ocaml_htm(scrut)
        ),
        HTm::FAdd(a, b) => format!(
            "(nat_to_tally (_from_some_zero (tally_to_nat ({})) + _from_some_zero (tally_to_nat ({}))))",
            emit_ocaml_htm(a),
            emit_ocaml_htm(b)
        ),
        HTm::FMul(a, b) => format!(
            "(nat_to_tally (_from_some_zero (tally_to_nat ({})) * _from_some_zero (tally_to_nat ({}))))",
            emit_ocaml_htm(a),
            emit_ocaml_htm(b)
        ),
        HTm::FNorm(r) => format!("(nat_to_tally (val_size ({})))", emit_ocaml_htm(r)),
        HTm::TermEq(_, a, b) => {
            format!("(val_eq ({}) ({}))", emit_ocaml_htm(a), emit_ocaml_htm(b))
        }
        HTm::TermSub(sig, tau, a, b) => format!(
            "(_sem_sub ({}) {} ({}) {})",
            emit_ocaml_htm(a),
            emit_ocaml_ty(sig),
            emit_ocaml_htm(b),
            emit_ocaml_ty(tau)
        ),
        HTm::EnumSubsBottomUp(elem_ty, bound_ty, b) => format!(
            "(_enum_subs_bottom_up ({}) {} {})",
            emit_ocaml_htm(b),
            emit_ocaml_ty(elem_ty),
            emit_ocaml_ty(bound_ty)
        ),
        HTm::ListLookup {
            list, key, default, ..
        } => format!(
            "(_list_lookup ({}) ({}) ({}))",
            emit_ocaml_htm(list),
            emit_ocaml_htm(key),
            emit_ocaml_htm(default)
        ),
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "(_bforall_sub ({}) {} {} (fun ({} : polly_val) -> ({})))",
            emit_ocaml_htm(bound),
            emit_ocaml_ty(elem_ty),
            emit_ocaml_ty(bound_ty),
            var_ident(var),
            emit_ocaml_htm(pred)
        ),
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "(_bfind_sub ({}) {} {} (fun ({} : polly_val) -> ({})))",
            emit_ocaml_htm(bound),
            emit_ocaml_ty(elem_ty),
            emit_ocaml_ty(bound_ty),
            var_ident(var),
            emit_ocaml_htm(pred)
        ),
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            body,
            ..
        } => format!(
            "(_btabulate_sub ({}) {} {} (fun ({} : polly_val) -> ({})))",
            emit_ocaml_htm(bound),
            emit_ocaml_ty(elem_ty),
            emit_ocaml_ty(bound_ty),
            var_ident(var),
            emit_ocaml_htm(body)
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
            let wty_s = emit_ocaml_hty(wit_ty);
            let cty = super::hterm::infer_hty(step_wit);
            let cty_s = emit_ocaml_hty(&cty);
            let def_s = super::hterm::def_hterm(&mut ng, wit_ty)
                .map(|d| emit_ocaml_htm(&d))
                .unwrap_or_else(|| {
                    format!("((failwith \"empty dp witness\") : ({}))", wty_s)
                });
            let xn = var_ident(x_var);
            let ln = var_ident(lookup_var);
            let cn = var_ident(cand_var);
            format!(
                "(_bounded_ind_dp ({}) {} {} (({}) : ({})) (fun ({} : polly_val) ({} : (polly_val -> ({}))) -> ({})) (fun ({} : polly_val) ({} : ({})) -> ({})) (fun ({} : polly_val) ({} : ({})) -> ({})))",
                emit_ocaml_htm(bound),
                emit_ocaml_ty(elem_ty),
                emit_ocaml_ty(bound_ty),
                def_s,
                wty_s,
                xn,
                ln,
                wty_s,
                emit_ocaml_htm(step_wit),
                xn,
                cn,
                cty_s,
                emit_ocaml_htm(reify_wit),
                xn,
                cn,
                cty_s,
                emit_ocaml_htm(check_valid)
            )
        }
    }
}

fn emit_ocaml_kpt_tree(tree: &KptTree, indent: usize, out: &mut String) {
    let pad = "  ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}({})", pad, emit_ocaml_htm(tm));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}if ({}) then begin", pad, emit_ocaml_htm(cond));
            emit_ocaml_kpt_tree(then_tree, indent + 1, out);
            let _ = writeln!(out, "{}end else begin", pad);
            emit_ocaml_kpt_tree(else_tree, indent + 1, out);
            let _ = writeln!(out, "{}end", pad);
        }
        KptTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree,
            r_var,
            r_ty,
            r_tree,
        } => {
            let _ = writeln!(out, "{}begin match ({}) with", pad, emit_ocaml_htm(scrut));
            if *is_base {
                let _ = writeln!(out, "{}| VInl {} -> begin", pad, var_ident(l_var));
                emit_ocaml_kpt_tree(l_tree, indent + 2, out);
                let _ = writeln!(out, "{}  end", pad);
                let _ = writeln!(out, "{}| VInr {} -> begin", pad, var_ident(r_var));
                emit_ocaml_kpt_tree(r_tree, indent + 2, out);
                let _ = writeln!(out, "{}  end", pad);
                let _ = writeln!(out, "{}| _ -> failwith \"expected VInl/VInr\"", pad);
            } else {
                let _ = writeln!(
                    out,
                    "{}| HInl ({} : {}) -> begin",
                    pad,
                    var_ident(l_var),
                    emit_ocaml_hty(l_ty)
                );
                emit_ocaml_kpt_tree(l_tree, indent + 2, out);
                let _ = writeln!(out, "{}  end", pad);
                let _ = writeln!(
                    out,
                    "{}| HInr ({} : {}) -> begin",
                    pad,
                    var_ident(r_var),
                    emit_ocaml_hty(r_ty)
                );
                emit_ocaml_kpt_tree(r_tree, indent + 2, out);
                let _ = writeln!(out, "{}  end", pad);
            }
            let _ = writeln!(out, "{}end", pad);
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let _ = writeln!(
                out,
                "{}(* Round {} student candidate -> query Teacher *)",
                pad, round
            );
            let _ = writeln!(
                out,
                "{}let _cand_{} : polly_val = ({}) in",
                pad,
                round,
                emit_ocaml_htm(candidate)
            );
            let _ = writeln!(
                out,
                "{}let {} : polly_val = teacher _cand_{} in",
                pad,
                var_ident(reply_var),
                round
            );
            emit_ocaml_kpt_tree(cont, indent, out);
        }
    }
}

pub fn emit_ocaml(
    module_name: &str,
    artifacts: &[ExtractedArtifact],
    skipped: &[(String, String)],
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "(* Module `{}` *)", module_name);
    out.push_str(OCAML_PRELUDE);
    for (name, reason) in skipped {
        let _ = writeln!(out, "(* skipped `{}`: {} *)", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let sn = sanitize_ident(&w.theorem_name).to_ascii_lowercase();
                let mut ps: Vec<String> = w
                    .params
                    .iter()
                    .map(|(v, ty)| {
                        format!(
                            "({} : polly_val (* {} *))",
                            var_ident(v),
                            format_ty_comment(ty)
                        )
                    })
                    .collect();
                if ps.is_empty() {
                    ps.push("()".to_string());
                }
                let _ = writeln!(
                    out,
                    "(* Extracted Pi_2 witness from `{}` (footprint={}, neg_trans={}) *)",
                    w.theorem_name, w.footprint, w.used_neg_trans
                );
                let _ = writeln!(
                    out,
                    "let extract_{} {} : {} =",
                    sn,
                    ps.join(" "),
                    emit_ocaml_hty(&w.return_ty)
                );
                let _ = writeln!(out, "  {}", emit_ocaml_htm(&w.body));
            }
            ExtractedArtifact::Kpt(k) => {
                let sn = sanitize_ident(&k.theorem_name).to_ascii_lowercase();
                let mut ps: Vec<String> = k
                    .params
                    .iter()
                    .map(|(v, ty)| {
                        format!(
                            "({} : polly_val (* {} *))",
                            var_ident(v),
                            format_ty_comment(ty)
                        )
                    })
                    .collect();
                ps.push("(teacher : polly_val -> polly_val)".to_string());
                let _ = writeln!(out, "let {}_max_rounds : int = {}", sn, k.max_rounds);
                let _ = writeln!(
                    out,
                    "(* Extracted KPT Student-Teacher protocol from `{}` (footprint={}, max_rounds={}) *)",
                    k.theorem_name, k.footprint, k.max_rounds
                );
                let _ = writeln!(out, "let extract_{}_kpt {} : polly_val =", sn, ps.join(" "));
                emit_ocaml_kpt_tree(&k.tree, 1, &mut out);
            }
        }
    }
    out
}

// =========================================================================
// Common Lisp / LISP Target (self-contained ANSI Common Lisp)
// =========================================================================

fn lisp_ident(raw: &str) -> String {
    sanitize_ident(raw).to_ascii_lowercase().replace('_', "-")
}

fn lisp_var_ident(v: &VarId) -> String {
    format!("v{}-{}", v.id, lisp_ident(&v.hint))
}

const LISP_PRELUDE: &str = r#";;;; Auto-generated by `polly extract --target lisp` (standalone ANSI Common Lisp)

(defun val-size (v)
  (let ((tag (first v)))
    (cond
      ((eq tag :unit) 1)
      ((eq tag :pair) (+ 1 (val-size (second v)) (val-size (third v))))
      (t (+ 1 (val-size (second v)))))))

(defun nat-to-tally (n)
  (let ((cur (list :fold (list :inl '(:unit)))))
    (dotimes (_ n cur)
      (declare (ignorable _))
      (setf cur (list :fold (list :inr cur))))))

(defun tally-to-nat (v)
  (let ((cur v)
        (n 0))
    (loop
      (if (and (consp cur) (eq (first cur) :fold))
          (let ((inner (second cur)))
            (cond
              ((and (consp inner) (eq (first inner) :inl) (equal (second inner) '(:unit)))
               (return n))
              ((and (consp inner) (eq (first inner) :inr))
               (incf n)
               (setf cur (second inner)))
              (t (return nil))))
          (return nil)))))

(defun bool-to-two (b)
  (if b (list :inr '(:unit)) (list :inl '(:unit))))

(defun two-to-bool (v)
  (cond
    ((equal v (list :inl '(:unit))) nil)
    ((equal v (list :inr '(:unit))) t)
    (t nil)))

(defun _f-fst (p)
  (if (and (consp p) (eq (first p) :pair)) (second p) '(:unit)))

(defun _f-snd (p)
  (if (and (consp p) (eq (first p) :pair)) (third p) '(:unit)))

(defun _f-out (a)
  (if (and (consp a) (eq (first a) :fold)) (second a) '(:unit)))

(defun _ty-shift (ty)
  (labels ((ren (t0 d)
             (let ((k (first t0)))
               (cond
                 ((or (eq k :zero) (eq k :one)) t0)
                 ((eq k :var)
                  (let ((idx (second t0)))
                    (list :var (if (< idx d) idx (1+ idx)))))
                 ((or (eq k :sum) (eq k :prod))
                  (list k (ren (second t0) d) (ren (third t0) d)))
                 ((eq k :mu)
                  (list :mu (ren (second t0) (1+ d))))
                 (t t0)))))
    (ren ty 0)))

(defun _ty-subst (ty sigma)
  (let ((k (first ty)))
    (cond
      ((or (eq k :zero) (eq k :one)) ty)
      ((eq k :var) (funcall sigma (second ty)))
      ((or (eq k :sum) (eq k :prod))
       (list k (_ty-subst (second ty) sigma) (_ty-subst (third ty) sigma)))
      ((eq k :mu)
       (list :mu
             (_ty-subst (second ty)
                        (lambda (i)
                          (if (= i 0)
                              (list :var 0)
                              (_ty-shift (funcall sigma (1- i))))))))
      (t ty))))

(defun _unfold-mu (f-body)
  (_ty-subst f-body
             (lambda (i)
               (if (= i 0) (list :mu f-body) (list :var (1- i))))))

(defun _is-inhabited (ty &optional env)
  (let ((k (first ty)))
    (cond
      ((eq k :zero) nil)
      ((eq k :one) t)
      ((eq k :var)
       (let ((idx (second ty)))
         (if (< idx (length env)) (nth idx env) nil)))
      ((eq k :prod)
       (and (_is-inhabited (second ty) env)
            (_is-inhabited (third ty) env)))
      ((eq k :sum)
       (or (_is-inhabited (second ty) env)
           (_is-inhabited (third ty) env)))
      ((eq k :mu)
       (_is-inhabited (second ty) (cons nil env)))
      (t nil))))

(defun _default-val-open (ty &optional env)
  (let ((k (first ty)))
    (cond
      ((or (eq k :zero) (eq k :one) (eq k :var)) '(:unit))
      ((eq k :prod)
       (list :pair (_default-val-open (second ty) env) (_default-val-open (third ty) env)))
      ((eq k :sum)
       (if (_is-inhabited (second ty) env)
           (list :inl (_default-val-open (second ty) env))
           (list :inr (_default-val-open (third ty) env))))
      ((eq k :mu)
       (list :fold (_default-val-open (second ty) (cons nil env))))
      (t '(:unit)))))

(defun _default-val (ty)
  (if (_is-inhabited ty nil) (_default-val-open ty nil) '(:unit)))

(defun _sem-sub (a sig b tau)
  (cond
    ((and (equal sig tau) (equal a b)) t)
    ((and (consp b) (eq (first b) :pair) (eq (first tau) :prod))
     (or (_sem-sub a sig (second b) (second tau))
         (_sem-sub a sig (third b) (third tau))))
    ((and (consp b) (eq (first b) :inl) (eq (first tau) :sum))
     (_sem-sub a sig (second b) (second tau)))
    ((and (consp b) (eq (first b) :inr) (eq (first tau) :sum))
     (_sem-sub a sig (second b) (third tau)))
    ((and (consp b) (eq (first b) :fold) (eq (first tau) :mu))
     (_sem-sub a sig (second b) (_unfold-mu (second tau))))
    (t nil)))

(defun _enum-subs-bottom-up (b sub-ty sup-ty)
  (let ((rev-out nil))
    (labels ((push-unique (v)
               (unless (member v rev-out :test #'equal)
                 (push v rev-out)))
             (go-sub (cur cty)
               (cond
                 ((and (consp cur) (eq (first cur) :pair) (eq (first cty) :prod))
                  (go-sub (second cur) (second cty))
                  (go-sub (third cur) (third cty)))
                 ((and (consp cur) (eq (first cur) :inl) (eq (first cty) :sum))
                  (go-sub (second cur) (second cty)))
                 ((and (consp cur) (eq (first cur) :inr) (eq (first cty) :sum))
                  (go-sub (second cur) (third cty)))
                 ((and (consp cur) (eq (first cur) :fold) (eq (first cty) :mu))
                  (go-sub (second cur) (_unfold-mu (second cty)))))
               (when (equal sub-ty cty)
                 (push-unique cur))))
      (go-sub b sup-ty)
      (nreverse rev-out))))

(defun _eval-map (br v func-ty)
  (let ((k (first func-ty)))
    (cond
      ((or (eq k :zero) (eq k :one)) '(:unit))
      ((eq k :var) (funcall br (second func-ty) v))
      ((and (eq k :prod) (consp v) (eq (first v) :pair))
       (list :pair
             (_eval-map br (second v) (second func-ty))
             (_eval-map br (third v) (third func-ty))))
      ((and (eq k :sum) (consp v))
       (cond
         ((eq (first v) :inl) (list :inl (_eval-map br (second v) (second func-ty))))
         ((eq (first v) :inr) (list :inr (_eval-map br (second v) (third func-ty))))
         (t '(:unit))))
      ((and (eq k :mu) (consp v) (eq (first v) :fold))
       (list :fold
             (_eval-map
              (lambda (i x)
                (declare (ignorable i x))
                (if (= i 0)
                    (_eval-map br x func-ty)
                    (funcall br (1- i) x)))
              (second v)
              (second func-ty))))
      (t '(:unit)))))

(defun _eval-iter (f-body b-limit d0 step-fn u)
  (if (not (and (consp u) (eq (first u) :fold)))
      d0
      (let* ((mapped
              (_eval-map
               (lambda (i x)
                 (declare (ignorable i x))
                 (if (= i 0)
                     (_eval-iter f-body b-limit d0 step-fn x)
                     x))
               (second u)
               f-body))
             (r (funcall step-fn mapped)))
        (if (<= (val-size r) b-limit) r d0))))

(defun _list-lookup (tbl key default-val)
  (dolist (entry tbl default-val)
    (when (equal (car entry) key)
      (return (cdr entry)))))

(defun _bforall-sub (bound-v elem-ty bound-ty pred-fn)
  (every (lambda (x) (funcall pred-fn x))
         (_enum-subs-bottom-up bound-v elem-ty bound-ty)))

(defun _bfind-sub (bound-v elem-ty bound-ty pred-fn)
  (dolist (x (_enum-subs-bottom-up bound-v elem-ty bound-ty) (cons :hinl nil))
    (when (funcall pred-fn x)
      (return (cons :hinr x)))))

(defun _btabulate-sub (bound-v elem-ty bound-ty body-fn)
  (mapcar (lambda (x) (cons x (funcall body-fn x)))
          (_enum-subs-bottom-up bound-v elem-ty bound-ty)))

(defun _bounded-ind-dp (bound-v elem-ty bound-ty default-w step-fn reify-fn check-fn)
  (let ((rev-table nil))
    (dolist (x (_enum-subs-bottom-up bound-v elem-ty bound-ty)
             (cons (nreverse rev-table) (cons :hinl nil)))
      (let* ((snap (reverse rev-table))
             (lookup (lambda (k)
                       (declare (ignorable k))
                       (_list-lookup snap k default-w)))
             (cand (funcall step-fn x lookup)))
        (unless (funcall check-fn x cand)
          (return (cons (nreverse rev-table) (cons :hinr x))))
        (push (cons x (funcall reify-fn x cand)) rev-table)))))

(defun _absurd ()
  (error "unreachable ex-falso branch"))
"#;

fn emit_lisp_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "'(:zero)".to_string(),
        Ty::One => "'(:one)".to_string(),
        Ty::Var(i) => format!("(list :var {})", i),
        Ty::Sum(a, b) => format!("(list :sum {} {})", emit_lisp_ty(a), emit_lisp_ty(b)),
        Ty::Prod(a, b) => format!("(list :prod {} {})", emit_lisp_ty(a), emit_lisp_ty(b)),
        Ty::Mu(b) => format!("(list :mu {})", emit_lisp_ty(b)),
    }
}

fn emit_lisp_val(val: &Val) -> String {
    match val {
        Val::Unit => "'(:unit)".to_string(),
        Val::Pair(a, b) => format!("(list :pair {} {})", emit_lisp_val(a), emit_lisp_val(b)),
        Val::Inl(a) => format!("(list :inl {})", emit_lisp_val(a)),
        Val::Inr(b) => format!("(list :inr {})", emit_lisp_val(b)),
        Val::Fold(v) => format!("(list :fold {})", emit_lisp_val(v)),
    }
}

fn emit_lisp_htm(tm: &HTm) -> String {
    match tm {
        HTm::HUnit => "nil".to_string(),
        HTm::BoolLit(b) => if *b { "t" } else { "nil" }.to_string(),
        HTm::Var(v, _) => lisp_var_ident(v),
        HTm::Lam(v, _, body) => {
            let vn = lisp_var_ident(v);
            format!(
                "(lambda ({}) (declare (ignorable {})) {})",
                vn,
                vn,
                emit_lisp_htm(body)
            )
        }
        HTm::App(f, a) => format!("(funcall {} {})", emit_lisp_htm(f), emit_lisp_htm(a)),
        HTm::Let(v, _, rhs, body) => {
            let vn = lisp_var_ident(v);
            format!(
                "(let (({} {})) (declare (ignorable {})) {})",
                vn,
                emit_lisp_htm(rhs),
                vn,
                emit_lisp_htm(body)
            )
        }
        HTm::HPair(a, b) => format!("(cons {} {})", emit_lisp_htm(a), emit_lisp_htm(b)),
        HTm::HFst(p) => format!("(car {})", emit_lisp_htm(p)),
        HTm::HSnd(p) => format!("(cdr {})", emit_lisp_htm(p)),
        HTm::HInl(_, _, a) => format!("(cons :hinl {})", emit_lisp_htm(a)),
        HTm::HInr(_, _, b) => format!("(cons :hinr {})", emit_lisp_htm(b)),
        HTm::HCase(s, lv, _, l, rv, _, r) => {
            let lvn = lisp_var_ident(lv);
            let rvn = lisp_var_ident(rv);
            format!(
                "(let ((_sv {})) (if (eq (car _sv) :hinl) (let (({} (cdr _sv))) (declare (ignorable {})) {}) (let (({} (cdr _sv))) (declare (ignorable {})) {})))",
                emit_lisp_htm(s),
                lvn,
                lvn,
                emit_lisp_htm(l),
                rvn,
                rvn,
                emit_lisp_htm(r)
            )
        }
        HTm::HNil(_) => "nil".to_string(),
        HTm::If(c, t, e) => format!(
            "(if {} {} {})",
            emit_lisp_htm(c),
            emit_lisp_htm(t),
            emit_lisp_htm(e)
        ),
        HTm::BoolBin(op, a, b) => {
            let as_ = emit_lisp_htm(a);
            let bs = emit_lisp_htm(b);
            match op {
                BoolOp::And => format!("(if (and {} {}) t nil)", as_, bs),
                BoolOp::Or => format!("(if (or {} {}) t nil)", as_, bs),
                BoolOp::Imp => format!("(if (or (not {}) {}) t nil)", as_, bs),
            }
        }
        HTm::BoolNot(a) => format!("(not {})", emit_lisp_htm(a)),
        HTm::Absurd(_, _) => "(_absurd)".to_string(),
        HTm::FUnit => "'(:unit)".to_string(),
        HTm::FConstVal(_, val) => emit_lisp_val(val),
        HTm::FPair(a, b) => format!("(list :pair {} {})", emit_lisp_htm(a), emit_lisp_htm(b)),
        HTm::FFst(p) => format!("(_f-fst {})", emit_lisp_htm(p)),
        HTm::FSnd(p) => format!("(_f-snd {})", emit_lisp_htm(p)),
        HTm::FInl(_, _, a) => format!("(list :inl {})", emit_lisp_htm(a)),
        HTm::FInr(_, _, b) => format!("(list :inr {})", emit_lisp_htm(b)),
        HTm::FCase(s, lv, _, l, rv, _, r) => {
            let lvn = lisp_var_ident(lv);
            let rvn = lisp_var_ident(rv);
            format!(
                "(let ((_fv {})) (if (eq (first _fv) :inl) (let (({} (second _fv))) (declare (ignorable {})) {}) (let (({} (second _fv))) (declare (ignorable {})) {})))",
                emit_lisp_htm(s),
                lvn,
                lvn,
                emit_lisp_htm(l),
                rvn,
                rvn,
                emit_lisp_htm(r)
            )
        }
        HTm::FIn(_, a) => format!("(list :fold {})", emit_lisp_htm(a)),
        HTm::FOut(a) => format!("(_f-out {})", emit_lisp_htm(a)),
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let mut clauses = String::new();
            for (idx, (bv, _, body)) in branches.iter().enumerate() {
                let bvn = lisp_var_ident(bv);
                let _ = write!(
                    clauses,
                    " ((= _mi {}) (let (({} _mv)) (declare (ignorable {})) {}))",
                    idx,
                    bvn,
                    bvn,
                    emit_lisp_htm(body)
                );
            }
            format!(
                "(_eval-map (lambda (_mi _mv) (declare (ignorable _mi _mv)) (cond{} (t '(:unit)))) {} {})",
                clauses,
                emit_lisp_htm(arg),
                emit_lisp_ty(func_ty)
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
            let svn = lisp_var_ident(step_var);
            format!(
                "(_eval-iter {} (val-size {}) (_default-val {}) (lambda ({}) (declare (ignorable {})) {}) {})",
                emit_lisp_ty(f_body),
                emit_lisp_htm(bound),
                emit_lisp_ty(target_ty),
                svn,
                svn,
                emit_lisp_htm(step),
                emit_lisp_htm(scrut)
            )
        }
        HTm::FAdd(a, b) => format!(
            "(nat-to-tally (+ (or (tally-to-nat {}) 0) (or (tally-to-nat {}) 0)))",
            emit_lisp_htm(a),
            emit_lisp_htm(b)
        ),
        HTm::FMul(a, b) => format!(
            "(nat-to-tally (* (or (tally-to-nat {}) 0) (or (tally-to-nat {}) 0)))",
            emit_lisp_htm(a),
            emit_lisp_htm(b)
        ),
        HTm::FNorm(r) => format!("(nat-to-tally (val-size {}))", emit_lisp_htm(r)),
        HTm::TermEq(_, a, b) => format!("(equal {} {})", emit_lisp_htm(a), emit_lisp_htm(b)),
        HTm::TermSub(sig, tau, a, b) => format!(
            "(_sem-sub {} {} {} {})",
            emit_lisp_htm(a),
            emit_lisp_ty(sig),
            emit_lisp_htm(b),
            emit_lisp_ty(tau)
        ),
        HTm::EnumSubsBottomUp(elem_ty, bound_ty, b) => format!(
            "(_enum-subs-bottom-up {} {} {})",
            emit_lisp_htm(b),
            emit_lisp_ty(elem_ty),
            emit_lisp_ty(bound_ty)
        ),
        HTm::ListLookup {
            list, key, default, ..
        } => format!(
            "(_list-lookup {} {} {})",
            emit_lisp_htm(list),
            emit_lisp_htm(key),
            emit_lisp_htm(default)
        ),
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let vn = lisp_var_ident(var);
            format!(
                "(_bforall-sub {} {} {} (lambda ({}) (declare (ignorable {})) {}))",
                emit_lisp_htm(bound),
                emit_lisp_ty(elem_ty),
                emit_lisp_ty(bound_ty),
                vn,
                vn,
                emit_lisp_htm(pred)
            )
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let vn = lisp_var_ident(var);
            format!(
                "(_bfind-sub {} {} {} (lambda ({}) (declare (ignorable {})) {}))",
                emit_lisp_htm(bound),
                emit_lisp_ty(elem_ty),
                emit_lisp_ty(bound_ty),
                vn,
                vn,
                emit_lisp_htm(pred)
            )
        }
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            body,
            ..
        } => {
            let vn = lisp_var_ident(var);
            format!(
                "(_btabulate-sub {} {} {} (lambda ({}) (declare (ignorable {})) {}))",
                emit_lisp_htm(bound),
                emit_lisp_ty(elem_ty),
                emit_lisp_ty(bound_ty),
                vn,
                vn,
                emit_lisp_htm(body)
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
                .map(|d| emit_lisp_htm(&d))
                .unwrap_or_else(|| "nil".to_string());
            let xn = lisp_var_ident(x_var);
            let ln = lisp_var_ident(lookup_var);
            let cn = lisp_var_ident(cand_var);
            format!(
                "(_bounded-ind-dp {} {} {} {} (lambda ({} {}) (declare (ignorable {} {})) {}) (lambda ({} {}) (declare (ignorable {} {})) {}) (lambda ({} {}) (declare (ignorable {} {})) {}))",
                emit_lisp_htm(bound),
                emit_lisp_ty(elem_ty),
                emit_lisp_ty(bound_ty),
                def_s,
                xn,
                ln,
                xn,
                ln,
                emit_lisp_htm(step_wit),
                xn,
                cn,
                xn,
                cn,
                emit_lisp_htm(reify_wit),
                xn,
                cn,
                xn,
                cn,
                emit_lisp_htm(check_valid)
            )
        }
    }
}

fn emit_lisp_kpt_tree(tree: &KptTree, indent: usize, out: &mut String) {
    let pad = "  ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}{}", pad, emit_lisp_htm(tm));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}(if {}", pad, emit_lisp_htm(cond));
            emit_lisp_kpt_tree(then_tree, indent + 2, out);
            emit_lisp_kpt_tree(else_tree, indent + 2, out);
            let _ = writeln!(out, "{})", pad);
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
            let lvn = lisp_var_ident(l_var);
            let rvn = lisp_var_ident(r_var);
            let _ = writeln!(out, "{}(let ((_sv {}))", pad, emit_lisp_htm(scrut));
            if *is_base {
                let _ = writeln!(out, "{}  (if (eq (first _sv) :inl)", pad);
                let _ = writeln!(out, "{}      (let (({} (second _sv)))", pad, lvn);
                let _ = writeln!(out, "{}        (declare (ignorable {}))", pad, lvn);
                emit_lisp_kpt_tree(l_tree, indent + 4, out);
                let _ = writeln!(out, "{}      )", pad);
                let _ = writeln!(out, "{}      (let (({} (second _sv)))", pad, rvn);
                let _ = writeln!(out, "{}        (declare (ignorable {}))", pad, rvn);
                emit_lisp_kpt_tree(r_tree, indent + 4, out);
                let _ = writeln!(out, "{}      ))", pad);
            } else {
                let _ = writeln!(out, "{}  (if (eq (car _sv) :hinl)", pad);
                let _ = writeln!(out, "{}      (let (({} (cdr _sv)))", pad, lvn);
                let _ = writeln!(out, "{}        (declare (ignorable {}))", pad, lvn);
                emit_lisp_kpt_tree(l_tree, indent + 4, out);
                let _ = writeln!(out, "{}      )", pad);
                let _ = writeln!(out, "{}      (let (({} (cdr _sv)))", pad, rvn);
                let _ = writeln!(out, "{}        (declare (ignorable {}))", pad, rvn);
                emit_lisp_kpt_tree(r_tree, indent + 4, out);
                let _ = writeln!(out, "{}      ))", pad);
            }
            let _ = writeln!(out, "{})", pad);
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let rvn = lisp_var_ident(reply_var);
            let _ = writeln!(
                out,
                "{};; Round {} student candidate -> query Teacher",
                pad, round
            );
            let _ = writeln!(
                out,
                "{}(let* ((_cand-{} {})",
                pad,
                round,
                emit_lisp_htm(candidate)
            );
            let _ = writeln!(
                out,
                "{}       ({} (funcall teacher _cand-{})))",
                pad, rvn, round
            );
            let _ = writeln!(
                out,
                "{}  (declare (ignorable _cand-{} {}))",
                pad, round, rvn
            );
            emit_lisp_kpt_tree(cont, indent + 1, out);
            let _ = writeln!(out, "{})", pad);
        }
    }
}

pub fn emit_lisp(
    module_name: &str,
    artifacts: &[ExtractedArtifact],
    skipped: &[(String, String)],
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, ";;;; Module `{}`", module_name);
    out.push_str(LISP_PRELUDE);
    for (name, reason) in skipped {
        let _ = writeln!(out, ";;;; skipped `{}`: {}", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let ps: Vec<String> = w.params.iter().map(|(v, _)| lisp_var_ident(v)).collect();
                let sn = lisp_ident(&w.theorem_name);
                let _ = writeln!(
                    out,
                    ";;; Pi_2 witness from `{}` (footprint={}, neg_trans={})",
                    w.theorem_name, w.footprint, w.used_neg_trans
                );
                let _ = writeln!(out, "(defun extract-{} ({})", sn, ps.join(" "));
                if !ps.is_empty() {
                    let _ = writeln!(out, "  (declare (ignorable {}))", ps.join(" "));
                }
                let _ = writeln!(out, "  {})", emit_lisp_htm(&w.body));
            }
            ExtractedArtifact::Kpt(k) => {
                let mut ps: Vec<String> = k.params.iter().map(|(v, _)| lisp_var_ident(v)).collect();
                ps.push("teacher".to_string());
                let sn = lisp_ident(&k.theorem_name);
                let _ = writeln!(out, "(defparameter *{}-max-rounds* {})", sn, k.max_rounds);
                let _ = writeln!(
                    out,
                    ";;; KPT Student-Teacher protocol from `{}` (footprint={}, max_rounds={})",
                    k.theorem_name, k.footprint, k.max_rounds
                );
                let _ = writeln!(out, "(defun extract-{}-kpt ({})", sn, ps.join(" "));
                let _ = writeln!(out, "  (declare (ignorable {}))", ps.join(" "));
                emit_lisp_kpt_tree(&k.tree, 1, &mut out);
                let _ = writeln!(out, ")");
            }
        }
    }
    out
}

// =========================================================================
// Haskell Target (self-contained Haskell 2010, Prelude-only)
// =========================================================================

const HASKELL_PRELUDE: &str = r#"{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Wno-unused-binds -Wno-unused-matches -Wno-unused-imports -Wno-missing-signatures -Wno-name-shadowing -Wno-type-defaults #-}
-- Auto-generated by `polly extract --target haskell` (standalone, Haskell 2010 Prelude-only)
module PollyExtract where

data Val
  = VUnit
  | VPair Val Val
  | VInl Val
  | VInr Val
  | VFold Val
  deriving (Eq, Show)

data Ty
  = TyZero
  | TyOne
  | TyVar Int
  | TySum Ty Ty
  | TyProd Ty Ty
  | TyMu Ty
  deriving (Eq, Show)

newtype PollyIdentity a = PollyIdentity { runPollyIdentity :: a }

instance Functor PollyIdentity where
  fmap f (PollyIdentity x) = PollyIdentity (f x)

instance Applicative PollyIdentity where
  pure = PollyIdentity
  PollyIdentity f <*> PollyIdentity x = PollyIdentity (f x)

instance Monad PollyIdentity where
  PollyIdentity x >>= k = k x

tyN1 :: Ty
tyN1 = TyMu (TySum TyOne (TyVar 0))

tyTwo :: Ty
tyTwo = TySum TyOne TyOne

natToTally :: Int -> Val
natToTally n
  | n <= 0    = VFold (VInl VUnit)
  | otherwise = VFold (VInr (natToTally (n - 1)))

tallyToNat :: Val -> Maybe Int
tallyToNat = go 0
  where
    go :: Int -> Val -> Maybe Int
    go acc (VFold (VInl VUnit)) = Just acc
    go acc (VFold (VInr nxt))   = go (acc + 1) nxt
    go _ _                      = Nothing

boolToTwo :: Bool -> Val
boolToTwo True  = VInr VUnit
boolToTwo False = VInl VUnit

twoToBool :: Val -> Maybe Bool
twoToBool (VInl VUnit) = Just False
twoToBool (VInr VUnit) = Just True
twoToBool _            = Nothing

fromMaybeZero :: Maybe Int -> Int
fromMaybeZero (Just n) = n
fromMaybeZero Nothing  = 0

valSize :: Val -> Int
valSize VUnit       = 1
valSize (VPair a b) = 1 + valSize a + valSize b
valSize (VInl a)    = 1 + valSize a
valSize (VInr a)    = 1 + valSize a
valSize (VFold a)   = 1 + valSize a

valFst :: Val -> Val
valFst (VPair a _) = a
valFst _           = VUnit

valSnd :: Val -> Val
valSnd (VPair _ b) = b
valSnd _           = VUnit

valOut :: Val -> Val
valOut (VFold z) = z
valOut _         = VUnit

tyShift :: Ty -> Ty
tyShift ty = ren ty 0
  where
    ren :: Ty -> Int -> Ty
    ren TyZero _        = TyZero
    ren TyOne _         = TyOne
    ren (TyVar i) d     = TyVar (if i < d then i else i + 1)
    ren (TySum a b) d   = TySum (ren a d) (ren b d)
    ren (TyProd a b) d  = TyProd (ren a d) (ren b d)
    ren (TyMu b) d      = TyMu (ren b (d + 1))

tySubst :: Ty -> (Int -> Ty) -> Ty
tySubst ty sigma = case ty of
  TyZero     -> TyZero
  TyOne      -> TyOne
  TyVar i    -> sigma i
  TySum a b  -> TySum (tySubst a sigma) (tySubst b sigma)
  TyProd a b -> TyProd (tySubst a sigma) (tySubst b sigma)
  TyMu b     -> TyMu (tySubst b (\i -> if i == 0 then TyVar 0 else tyShift (sigma (i - 1))))

unfoldMu :: Ty -> Ty
unfoldMu fBody = tySubst fBody (\i -> if i == 0 then TyMu fBody else TyVar (i - 1))

isInhabitedDepth :: Ty -> [Bool] -> Bool
isInhabitedDepth ty env = case ty of
  TyZero     -> False
  TyOne      -> True
  TyVar i    -> if i < length env then env !! i else False
  TyProd a b -> isInhabitedDepth a env && isInhabitedDepth b env
  TySum a b  -> isInhabitedDepth a env || isInhabitedDepth b env
  TyMu body  -> isInhabitedDepth body (False : env)

defaultValOpen :: Ty -> [Bool] -> Val
defaultValOpen ty env = case ty of
  TyZero     -> VUnit
  TyOne      -> VUnit
  TyVar _    -> VUnit
  TyProd a b -> VPair (defaultValOpen a env) (defaultValOpen b env)
  TySum a b  -> if isInhabitedDepth a env then VInl (defaultValOpen a env) else VInr (defaultValOpen b env)
  TyMu body  -> VFold (defaultValOpen body (False : env))

defaultVal :: Ty -> Val
defaultVal ty = if isInhabitedDepth ty [] then defaultValOpen ty [] else VUnit

semSub :: Val -> Ty -> Val -> Ty -> Bool
semSub a sig b tau
  | sig == tau && a == b = True
  | otherwise = case (b, tau) of
      (VPair b1 b2, TyProd t1 t2) -> semSub a sig b1 t1 || semSub a sig b2 t2
      (VInl b1, TySum t1 _)       -> semSub a sig b1 t1
      (VInr b2, TySum _ t2)       -> semSub a sig b2 t2
      (VFold z, TyMu body)        -> semSub a sig z (unfoldMu body)
      _                           -> False

enumSubsBottomUp :: Val -> Ty -> Ty -> [Val]
enumSubsBottomUp b subTy supTy = reverse (go b supTy [])
  where
    pushUnique :: Val -> [Val] -> [Val]
    pushUnique v acc = if v `elem` acc then acc else v : acc
    go :: Val -> Ty -> [Val] -> [Val]
    go cur cty acc =
      let acc1 = case (cur, cty) of
            (VPair y1 y2, TyProd t1 t2) -> go y2 t2 (go y1 t1 acc)
            (VInl y1, TySum t1 _)       -> go y1 t1 acc
            (VInr y2, TySum _ t2)       -> go y2 t2 acc
            (VFold z, TyMu body)        -> go z (unfoldMu body) acc
            _                           -> acc
      in if subTy == cty then pushUnique cur acc1 else acc1

evalMap :: (Int -> Val -> Val) -> Val -> Ty -> Val
evalMap br v funcTy = case funcTy of
  TyZero       -> VUnit
  TyOne        -> VUnit
  TyVar i      -> br i v
  TyProd g1 g2 -> case v of
    VPair v1 v2 -> VPair (evalMap br v1 g1) (evalMap br v2 g2)
    _           -> VUnit
  TySum g1 g2  -> case v of
    VInl v1 -> VInl (evalMap br v1 g1)
    VInr v2 -> VInr (evalMap br v2 g2)
    _       -> VUnit
  TyMu hBody   -> case v of
    VFold inner ->
      let lifted i x = if i == 0 then evalMap br x funcTy else br (i - 1) x
      in VFold (evalMap lifted inner hBody)
    _ -> VUnit

evalIter :: Ty -> Int -> Val -> (Val -> Val) -> Val -> Val
evalIter fBody bLimit d0 step u = case u of
  VFold z ->
    let lifted i x = if i == 0 then evalIter fBody bLimit d0 step x else x
        mapped = evalMap lifted z fBody
        r = step mapped
    in if valSize r <= bLimit then r else d0
  _ -> d0

listLookup :: [(Val, w)] -> Val -> w -> w
listLookup [] _ d = d
listLookup ((k, w) : rest) key d
  | k == key  = w
  | otherwise = listLookup rest key d

bforallSub :: Val -> Ty -> Ty -> (Val -> Bool) -> Bool
bforallSub boundV elemTy boundTy predFn = all predFn (enumSubsBottomUp boundV elemTy boundTy)

bfindSub :: Val -> Ty -> Ty -> (Val -> Bool) -> Either () Val
bfindSub boundV elemTy boundTy predFn = go (enumSubsBottomUp boundV elemTy boundTy)
  where
    go [] = Left ()
    go (x : xs) = if predFn x then Right x else go xs

btabulateSub :: Val -> Ty -> Ty -> (Val -> w) -> [(Val, w)]
btabulateSub boundV elemTy boundTy bodyFn =
  map (\x -> (x, bodyFn x)) (enumSubsBottomUp boundV elemTy boundTy)

boundedIndDP ::
  forall w c.
  Val ->
  Ty ->
  Ty ->
  w ->
  (Val -> (Val -> w) -> c) ->
  (Val -> c -> w) ->
  (Val -> c -> Bool) ->
  ([(Val, w)], Either () Val)
boundedIndDP boundV elemTy boundTy defaultW stepFn reifyFn checkFn =
  go (enumSubsBottomUp boundV elemTy boundTy) []
  where
    go :: [Val] -> [(Val, w)] -> ([(Val, w)], Either () Val)
    go [] revTable = (reverse revTable, Left ())
    go (x : xs) revTable =
      let snap = reverse revTable
          lookupFn k = listLookup snap k defaultW
          cand = stepFn x lookupFn
      in if checkFn x cand
           then go xs ((x, reifyFn x cand) : revTable)
           else (reverse revTable, Right x)
"#;

fn emit_haskell_ty(ty: &Ty) -> String {
    match ty {
        Ty::Zero => "TyZero".to_string(),
        Ty::One => "TyOne".to_string(),
        Ty::Var(i) => format!("(TyVar ({}))", i),
        Ty::Sum(a, b) => format!("(TySum ({}) ({}))", emit_haskell_ty(a), emit_haskell_ty(b)),
        Ty::Prod(a, b) => format!("(TyProd ({}) ({}))", emit_haskell_ty(a), emit_haskell_ty(b)),
        Ty::Mu(b) => format!("(TyMu ({}))", emit_haskell_ty(b)),
    }
}

fn emit_haskell_val(val: &Val) -> String {
    match val {
        Val::Unit => "VUnit".to_string(),
        Val::Pair(a, b) => format!("(VPair ({}) ({}))", emit_haskell_val(a), emit_haskell_val(b)),
        Val::Inl(a) => format!("(VInl ({}))", emit_haskell_val(a)),
        Val::Inr(b) => format!("(VInr ({}))", emit_haskell_val(b)),
        Val::Fold(v) => format!("(VFold ({}))", emit_haskell_val(v)),
    }
}

fn emit_haskell_hty(ty: &HTy) -> String {
    match ty {
        HTy::Unit => "()".to_string(),
        HTy::Bool => "Bool".to_string(),
        HTy::Base(_) => "Val".to_string(),
        HTy::Pair(a, b) => format!("({}, {})", emit_haskell_hty(a), emit_haskell_hty(b)),
        HTy::Sum(a, b) => format!("(Either ({}) ({}))", emit_haskell_hty(a), emit_haskell_hty(b)),
        HTy::List(a) => format!("[{}]", emit_haskell_hty(a)),
        HTy::Arr(a, b) => format!("(({}) -> ({}))", emit_haskell_hty(a), emit_haskell_hty(b)),
    }
}

fn emit_haskell_htm(tm: &HTm) -> String {
    match tm {
        HTm::HUnit => "()".to_string(),
        HTm::BoolLit(b) => if *b { "True" } else { "False" }.to_string(),
        HTm::Var(v, _) => var_ident(v),
        HTm::Lam(v, dom, body) => format!(
            "(\\({} :: ({})) -> {})",
            var_ident(v),
            emit_haskell_hty(dom),
            emit_haskell_htm(body)
        ),
        HTm::App(f, a) => format!("(({}) ({}))", emit_haskell_htm(f), emit_haskell_htm(a)),
        HTm::Let(v, ty, rhs, body) => {
            let vn = var_ident(v);
            format!(
                "(let {{ {} :: ({}); {} = ({}) }} in ({}))",
                vn,
                emit_haskell_hty(ty),
                vn,
                emit_haskell_htm(rhs),
                emit_haskell_htm(body)
            )
        }
        HTm::HPair(a, b) => format!("(({}, {}))", emit_haskell_htm(a), emit_haskell_htm(b)),
        HTm::HFst(p) => format!("(fst ({}))", emit_haskell_htm(p)),
        HTm::HSnd(p) => format!("(snd ({}))", emit_haskell_htm(p)),
        HTm::HInl(a, b, v) => format!(
            "(Left ({}) :: Either ({}) ({}))",
            emit_haskell_htm(v),
            emit_haskell_hty(a),
            emit_haskell_hty(b)
        ),
        HTm::HInr(a, b, v) => format!(
            "(Right ({}) :: Either ({}) ({}))",
            emit_haskell_htm(v),
            emit_haskell_hty(a),
            emit_haskell_hty(b)
        ),
        HTm::HCase(s, lv, tl, l, rv, tr, r) => format!(
            "(case ({}) of {{ Left ({} :: {}) -> ({}); Right ({} :: {}) -> ({}) }})",
            emit_haskell_htm(s),
            var_ident(lv),
            emit_haskell_hty(tl),
            emit_haskell_htm(l),
            var_ident(rv),
            emit_haskell_hty(tr),
            emit_haskell_htm(r)
        ),
        HTm::HNil(elem) => format!("([] :: [{}])", emit_haskell_hty(elem)),
        HTm::If(c, t, e) => format!(
            "(if ({}) then ({}) else ({}))",
            emit_haskell_htm(c),
            emit_haskell_htm(t),
            emit_haskell_htm(e)
        ),
        HTm::BoolBin(op, a, b) => {
            let as_ = emit_haskell_htm(a);
            let bs = emit_haskell_htm(b);
            match op {
                BoolOp::And => format!("(({}) && ({}))", as_, bs),
                BoolOp::Or => format!("(({}) || ({}))", as_, bs),
                BoolOp::Imp => format!("((not ({})) || ({}))", as_, bs),
            }
        }
        HTm::BoolNot(a) => format!("(not ({}))", emit_haskell_htm(a)),
        HTm::Absurd(ty, _) => format!(
            "(error \"unreachable ex-falso branch\" :: ({}))",
            emit_haskell_hty(ty)
        ),
        HTm::FUnit => "VUnit".to_string(),
        HTm::FConstVal(_, val) => emit_haskell_val(val),
        HTm::FPair(a, b) => format!("(VPair ({}) ({}))", emit_haskell_htm(a), emit_haskell_htm(b)),
        HTm::FFst(p) => format!("(valFst ({}))", emit_haskell_htm(p)),
        HTm::FSnd(p) => format!("(valSnd ({}))", emit_haskell_htm(p)),
        HTm::FInl(_, _, a) => format!("(VInl ({}))", emit_haskell_htm(a)),
        HTm::FInr(_, _, b) => format!("(VInr ({}))", emit_haskell_htm(b)),
        HTm::FCase(s, lv, _, l, rv, _, r) => format!(
            "(case ({}) of {{ VInl {} -> ({}); VInr {} -> ({}); _ -> error \"expected VInl/VInr\" }})",
            emit_haskell_htm(s),
            var_ident(lv),
            emit_haskell_htm(l),
            var_ident(rv),
            emit_haskell_htm(r)
        ),
        HTm::FIn(_, a) => format!("(VFold ({}))", emit_haskell_htm(a)),
        HTm::FOut(a) => format!("(valOut ({}))", emit_haskell_htm(a)),
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let mut arms = Vec::new();
            for (idx, (bv, _, body)) in branches.iter().enumerate() {
                arms.push(format!(
                    "{} -> (let {{ {} :: Val; {} = _m_v }} in ({}))",
                    idx,
                    var_ident(bv),
                    var_ident(bv),
                    emit_haskell_htm(body)
                ));
            }
            arms.push("_ -> VUnit".to_string());
            format!(
                "(evalMap (\\(_m_i :: Int) (_m_v :: Val) -> case _m_i of {{ {} }}) ({}) ({}))",
                arms.join("; "),
                emit_haskell_htm(arg),
                emit_haskell_ty(func_ty)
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
            "(evalIter ({}) (valSize ({})) (defaultVal ({})) (\\({} :: Val) -> ({})) ({}))",
            emit_haskell_ty(f_body),
            emit_haskell_htm(bound),
            emit_haskell_ty(target_ty),
            var_ident(step_var),
            emit_haskell_htm(step),
            emit_haskell_htm(scrut)
        ),
        HTm::FAdd(a, b) => format!(
            "(natToTally (fromMaybeZero (tallyToNat ({})) + fromMaybeZero (tallyToNat ({}))))",
            emit_haskell_htm(a),
            emit_haskell_htm(b)
        ),
        HTm::FMul(a, b) => format!(
            "(natToTally (fromMaybeZero (tallyToNat ({})) * fromMaybeZero (tallyToNat ({}))))",
            emit_haskell_htm(a),
            emit_haskell_htm(b)
        ),
        HTm::FNorm(r) => format!("(natToTally (valSize ({})))", emit_haskell_htm(r)),
        HTm::TermEq(_, a, b) => format!("(({}) == ({}))", emit_haskell_htm(a), emit_haskell_htm(b)),
        HTm::TermSub(sig, tau, a, b) => format!(
            "(semSub ({}) ({}) ({}) ({}))",
            emit_haskell_htm(a),
            emit_haskell_ty(sig),
            emit_haskell_htm(b),
            emit_haskell_ty(tau)
        ),
        HTm::EnumSubsBottomUp(elem_ty, bound_ty, b) => format!(
            "(enumSubsBottomUp ({}) ({}) ({}))",
            emit_haskell_htm(b),
            emit_haskell_ty(elem_ty),
            emit_haskell_ty(bound_ty)
        ),
        HTm::ListLookup {
            list, key, default, ..
        } => format!(
            "(listLookup ({}) ({}) ({}))",
            emit_haskell_htm(list),
            emit_haskell_htm(key),
            emit_haskell_htm(default)
        ),
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "(bforallSub ({}) ({}) ({}) (\\({} :: Val) -> ({})))",
            emit_haskell_htm(bound),
            emit_haskell_ty(elem_ty),
            emit_haskell_ty(bound_ty),
            var_ident(var),
            emit_haskell_htm(pred)
        ),
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => format!(
            "(bfindSub ({}) ({}) ({}) (\\({} :: Val) -> ({})))",
            emit_haskell_htm(bound),
            emit_haskell_ty(elem_ty),
            emit_haskell_ty(bound_ty),
            var_ident(var),
            emit_haskell_htm(pred)
        ),
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            body,
            ..
        } => format!(
            "(btabulateSub ({}) ({}) ({}) (\\({} :: Val) -> ({})))",
            emit_haskell_htm(bound),
            emit_haskell_ty(elem_ty),
            emit_haskell_ty(bound_ty),
            var_ident(var),
            emit_haskell_htm(body)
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
            let wty_s = emit_haskell_hty(wit_ty);
            let cty = super::hterm::infer_hty(step_wit);
            let cty_s = emit_haskell_hty(&cty);
            let def_s = super::hterm::def_hterm(&mut ng, wit_ty)
                .map(|d| emit_haskell_htm(&d))
                .unwrap_or_else(|| format!("(error \"empty dp witness\" :: ({}))", wty_s));
            let xn = var_ident(x_var);
            let ln = var_ident(lookup_var);
            let cn = var_ident(cand_var);
            format!(
                "(boundedIndDP ({}) ({}) ({}) (({}) :: ({})) (\\({} :: Val) ({} :: (Val -> ({}))) -> ({})) (\\({} :: Val) ({} :: ({})) -> ({})) (\\({} :: Val) ({} :: ({})) -> ({})))",
                emit_haskell_htm(bound),
                emit_haskell_ty(elem_ty),
                emit_haskell_ty(bound_ty),
                def_s,
                wty_s,
                xn,
                ln,
                wty_s,
                emit_haskell_htm(step_wit),
                xn,
                cn,
                cty_s,
                emit_haskell_htm(reify_wit),
                xn,
                cn,
                cty_s,
                emit_haskell_htm(check_valid)
            )
        }
    }
}

fn emit_haskell_kpt_tree(tree: &KptTree, indent: usize, out: &mut String) {
    let pad = "  ".repeat(indent);
    match tree {
        KptTree::Return(tm) => {
            let _ = writeln!(out, "{}(return ({}))", pad, emit_haskell_htm(tm));
        }
        KptTree::Branch {
            cond,
            then_tree,
            else_tree,
        } => {
            let _ = writeln!(out, "{}if ({}) then", pad, emit_haskell_htm(cond));
            emit_haskell_kpt_tree(then_tree, indent + 1, out);
            let _ = writeln!(out, "{}else", pad);
            emit_haskell_kpt_tree(else_tree, indent + 1, out);
        }
        KptTree::SumCase {
            scrut,
            is_base,
            l_var,
            l_ty,
            l_tree,
            r_var,
            r_ty,
            r_tree,
        } => {
            if *is_base {
                let _ = writeln!(out, "{}(case ({}) of {{", pad, emit_haskell_htm(scrut));
                let _ = writeln!(out, "{}  VInl {} ->", pad, var_ident(l_var));
                emit_haskell_kpt_tree(l_tree, indent + 2, out);
                let _ = writeln!(out, "{}  ; VInr {} ->", pad, var_ident(r_var));
                emit_haskell_kpt_tree(r_tree, indent + 2, out);
                let _ = writeln!(out, "{}  ; _ -> error \"expected VInl/VInr\"", pad);
                let _ = writeln!(out, "{}}})", pad);
            } else {
                let _ = writeln!(out, "{}(case ({}) of {{", pad, emit_haskell_htm(scrut));
                let _ = writeln!(
                    out,
                    "{}  Left ({} :: {}) ->",
                    pad,
                    var_ident(l_var),
                    emit_haskell_hty(l_ty)
                );
                emit_haskell_kpt_tree(l_tree, indent + 2, out);
                let _ = writeln!(
                    out,
                    "{}  ; Right ({} :: {}) ->",
                    pad,
                    var_ident(r_var),
                    emit_haskell_hty(r_ty)
                );
                emit_haskell_kpt_tree(r_tree, indent + 2, out);
                let _ = writeln!(out, "{}}})", pad);
            }
        }
        KptTree::Query {
            round,
            candidate,
            reply_var,
            cont,
        } => {
            let _ = writeln!(
                out,
                "{}(do {{ -- Round {} student candidate -> query Teacher",
                pad, round
            );
            let _ = writeln!(
                out,
                "{}  let {{ _cand_{} :: Val; _cand_{} = ({}) }};",
                pad,
                round,
                round,
                emit_haskell_htm(candidate)
            );
            let _ = writeln!(
                out,
                "{}  {} <- teacher _cand_{};",
                pad,
                var_ident(reply_var),
                round
            );
            emit_haskell_kpt_tree(cont, indent + 1, out);
            let _ = writeln!(out, "{}}})", pad);
        }
    }
}

pub fn emit_haskell(
    module_name: &str,
    artifacts: &[ExtractedArtifact],
    skipped: &[(String, String)],
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "-- Module `{}`", module_name);
    out.push_str(HASKELL_PRELUDE);
    for (name, reason) in skipped {
        let _ = writeln!(out, "-- skipped `{}`: {}", name, reason);
    }
    for art in artifacts {
        out.push('\n');
        match art {
            ExtractedArtifact::Witness(w) => {
                let sn = sanitize_ident(&w.theorem_name).to_ascii_lowercase();
                let mut sig_tys: Vec<String> = w.params.iter().map(|_| "Val".to_string()).collect();
                sig_tys.push(emit_haskell_hty(&w.return_ty));
                let arg_names: Vec<String> = w.params.iter().map(|(v, _)| var_ident(v)).collect();
                let _ = writeln!(
                    out,
                    "-- Extracted Pi_2 witness from `{}` (footprint={}, neg_trans={})",
                    w.theorem_name, w.footprint, w.used_neg_trans
                );
                let _ = writeln!(out, "extract_{} :: {}", sn, sig_tys.join(" -> "));
                if arg_names.is_empty() {
                    let _ = writeln!(out, "extract_{} =", sn);
                } else {
                    let _ = writeln!(out, "extract_{} {} =", sn, arg_names.join(" "));
                }
                let _ = writeln!(out, "  {}", emit_haskell_htm(&w.body));
            }
            ExtractedArtifact::Kpt(k) => {
                let sn = sanitize_ident(&k.theorem_name).to_ascii_lowercase();
                let mr_ident = if sn.starts_with(|c: char| c.is_ascii_lowercase()) {
                    format!("{}_max_rounds", sn)
                } else {
                    format!("polly_{}_max_rounds", sn)
                };
                let _ = writeln!(out, "{} :: Int", mr_ident);
                let _ = writeln!(out, "{} = {}", mr_ident, k.max_rounds);

                let arg_names: Vec<String> = k.params.iter().map(|(v, _)| var_ident(v)).collect();
                let mut m_sig: Vec<String> = k.params.iter().map(|_| "Val".to_string()).collect();
                m_sig.push("(Val -> m Val)".to_string());
                m_sig.push("m Val".to_string());
                let _ = writeln!(
                    out,
                    "-- Extracted KPT Student-Teacher protocol from `{}` (footprint={}, max_rounds={})",
                    k.theorem_name, k.footprint, k.max_rounds
                );
                let _ = writeln!(
                    out,
                    "extract_{}_kptM :: forall m. Monad m => {}",
                    sn,
                    m_sig.join(" -> ")
                );
                if arg_names.is_empty() {
                    let _ = writeln!(out, "extract_{}_kptM teacher =", sn);
                } else {
                    let _ = writeln!(out, "extract_{}_kptM {} teacher =", sn, arg_names.join(" "));
                }
                emit_haskell_kpt_tree(&k.tree, 1, &mut out);

                let mut p_sig: Vec<String> = k.params.iter().map(|_| "Val".to_string()).collect();
                p_sig.push("(Val -> Val)".to_string());
                p_sig.push("Val".to_string());
                let _ = writeln!(out, "extract_{}_kpt :: {}", sn, p_sig.join(" -> "));
                if arg_names.is_empty() {
                    let _ = writeln!(
                        out,
                        "extract_{}_kpt teacher = runPollyIdentity (extract_{}_kptM (PollyIdentity . teacher))",
                        sn, sn
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "extract_{}_kpt {} teacher = runPollyIdentity (extract_{}_kptM {} (PollyIdentity . teacher))",
                        sn,
                        arg_names.join(" "),
                        sn,
                        arg_names.join(" ")
                    );
                }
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
        TargetLang::OCaml => emit_ocaml(module_name, artifacts, skipped),
        TargetLang::Lisp => emit_lisp(module_name, artifacts, skipped),
        TargetLang::Haskell => emit_haskell(module_name, artifacts, skipped),
        TargetLang::Ir => emit_ir(module_name, artifacts, skipped),
    }
}

