//! Higher-order polynomial-time functional IR (`HTy`, `HTm`, `HVal`) for Layer 4
//! `\neg\neg` + Gödel Dialectica program extraction and KPT unfolding.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::Arc;

use crate::kernel::terms::{emp_ktm, infer_ktype, KTm};
use crate::kernel::types::{is_closed, is_inhabited, ty_inst, ty_n1, unfold_mu, Ty};
use crate::semantics::eval::{
    default_val, eval_iter, eval_map, nat_to_tally, sem_sub, tally_to_nat, val_size, val_to_bool,
    Val,
};

/// Unique variable identifier replacing Layer 1 de Bruijn indices at the extraction boundary.
#[derive(Debug, Clone)]
pub struct VarId {
    pub id: u32,
    pub hint: String,
}

impl PartialEq for VarId {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for VarId {}

impl std::hash::Hash for VarId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl fmt::Display for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}_{}", sanitize_hint(&self.hint), self.id)
    }
}

fn sanitize_hint(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().unwrap().is_ascii_digit() {
        format!("v{}", out)
    } else {
        out
    }
}

/// Hygienic fresh variable allocator.
#[derive(Debug, Default, Clone)]
pub struct NameGen {
    next_id: u32,
}

impl NameGen {
    pub fn new() -> Self {
        Self { next_id: 0 }
    }

    pub fn fresh(&mut self, hint: &str) -> VarId {
        let id = self.next_id;
        self.next_id += 1;
        VarId {
            id,
            hint: hint.to_string(),
        }
    }
}

/// Higher-order Dialectica types over closed multi-sorted base types `Ty`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum HTy {
    Unit,
    Bool,
    Base(Ty),
    Pair(Arc<HTy>, Arc<HTy>),
    Sum(Arc<HTy>, Arc<HTy>),
    List(Arc<HTy>),
    Arr(Arc<HTy>, Arc<HTy>),
}

impl HTy {
    pub fn pair(a: HTy, b: HTy) -> HTy {
        HTy::Pair(Arc::new(a), Arc::new(b))
    }

    pub fn sum(a: HTy, b: HTy) -> HTy {
        HTy::Sum(Arc::new(a), Arc::new(b))
    }

    pub fn list(a: HTy) -> HTy {
        HTy::List(Arc::new(a))
    }

    pub fn arr(a: HTy, b: HTy) -> HTy {
        HTy::Arr(Arc::new(a), Arc::new(b))
    }
}

impl fmt::Display for HTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HTy::Unit => write!(f, "()"),
            HTy::Bool => write!(f, "bool"),
            HTy::Base(t) => write!(f, "{}", t),
            HTy::Pair(a, b) => write!(f, "({} * {})", a, b),
            HTy::Sum(a, b) => write!(f, "({} + {})", a, b),
            HTy::List(a) => write!(f, "List<{}>", a),
            HTy::Arr(a, b) => write!(f, "({} -> {})", a, b),
        }
    }
}

/// Boolean operators on `HTy::Bool`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BoolOp {
    And,
    Or,
    Imp,
}

/// Higher-order functional IR terms with bounded-arithmetic DP & quantifier primitives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HTm {
    HUnit,
    BoolLit(bool),
    Var(VarId, HTy),
    Lam(VarId, HTy, Box<HTm>),
    App(Box<HTm>, Box<HTm>),
    Let(VarId, HTy, Box<HTm>, Box<HTm>),
    HPair(Box<HTm>, Box<HTm>),
    HFst(Box<HTm>),
    HSnd(Box<HTm>),
    HInl(HTy, HTy, Box<HTm>),
    HInr(HTy, HTy, Box<HTm>),
    HCase(
        Box<HTm>,
        VarId,
        HTy,
        Box<HTm>,
        VarId,
        HTy,
        Box<HTm>,
    ),
    HNil(HTy),
    If(Box<HTm>, Box<HTm>, Box<HTm>),
    BoolBin(BoolOp, Box<HTm>, Box<HTm>),
    BoolNot(Box<HTm>),
    Absurd(HTy, Box<HTm>),

    // First-order Layer 1 base-sort constructs (`HTy::Base(sigma)`).
    FUnit,
    FConstVal(Ty, Val),
    FPair(Box<HTm>, Box<HTm>),
    FFst(Box<HTm>),
    FSnd(Box<HTm>),
    FInl(Ty, Ty, Box<HTm>),
    FInr(Ty, Ty, Box<HTm>),
    FCase(
        Box<HTm>,
        VarId,
        Ty,
        Box<HTm>,
        VarId,
        Ty,
        Box<HTm>,
    ),
    FIn(Ty, Box<HTm>),
    FOut(Box<HTm>),
    FMap {
        func_ty: Ty,
        alphas: Vec<Ty>,
        res_ty: Ty,
        arg: Box<HTm>,
        branches: Vec<(VarId, Ty, HTm)>,
    },
    FIter {
        f_body: Ty,
        target_ty: Ty,
        scrut: Box<HTm>,
        step_var: VarId,
        step_ty: Ty,
        step: Box<HTm>,
        bound: Box<HTm>,
    },
    FAdd(Box<HTm>, Box<HTm>),
    FMul(Box<HTm>, Box<HTm>),
    FNorm(Box<HTm>),

    // Bounded arithmetic predicates & polynomial DP / lookup primitives.
    TermEq(Ty, Box<HTm>, Box<HTm>),
    TermSub(Ty, Ty, Box<HTm>, Box<HTm>),
    EnumSubsBottomUp(Ty, Ty, Box<HTm>),
    ListLookup {
        key_ty: Ty,
        val_ty: HTy,
        list: Box<HTm>,
        key: Box<HTm>,
        default: Box<HTm>,
    },
    BoundedForallSub {
        elem_ty: Ty,
        bound_ty: Ty,
        bound: Box<HTm>,
        var: VarId,
        pred: Box<HTm>,
    },
    BoundedFindSub {
        elem_ty: Ty,
        bound_ty: Ty,
        bound: Box<HTm>,
        var: VarId,
        pred: Box<HTm>,
    },
    BoundedTabulateSub {
        elem_ty: Ty,
        bound_ty: Ty,
        val_ty: HTy,
        bound: Box<HTm>,
        var: VarId,
        body: Box<HTm>,
    },
    BoundedIndDP {
        elem_ty: Ty,
        bound_ty: Ty,
        wit_ty: HTy,
        bound: Box<HTm>,
        x_var: VarId,
        lookup_var: VarId,
        step_wit: Box<HTm>,
        cand_var: VarId,
        reify_wit: Box<HTm>,
        check_valid: Box<HTm>,
    },
}

/// Deterministic syntax-directed type inference for well-formed `HTm`.
pub fn infer_hty(tm: &HTm) -> HTy {
    match tm {
        HTm::HUnit => HTy::Unit,
        HTm::BoolLit(_)
        | HTm::BoolBin(_, _, _)
        | HTm::BoolNot(_)
        | HTm::TermEq(_, _, _)
        | HTm::TermSub(_, _, _, _)
        | HTm::BoundedForallSub { .. } => HTy::Bool,
        HTm::Var(_, ty) => ty.clone(),
        HTm::Lam(_, dom, body) => HTy::arr(dom.clone(), infer_hty(body)),
        HTm::App(f, _) => match infer_hty(f) {
            HTy::Arr(_, cod) => (*cod).clone(),
            other => other,
        },
        HTm::Let(_, _, _, body) => infer_hty(body),
        HTm::HPair(a, b) => HTy::pair(infer_hty(a), infer_hty(b)),
        HTm::HFst(p) => match infer_hty(p) {
            HTy::Pair(a, _) => (*a).clone(),
            other => other,
        },
        HTm::HSnd(p) => match infer_hty(p) {
            HTy::Pair(_, b) => (*b).clone(),
            other => other,
        },
        HTm::HInl(a, b, _) | HTm::HInr(a, b, _) => HTy::sum(a.clone(), b.clone()),
        HTm::HCase(_, _, _, l, _, _, _) => infer_hty(l),
        HTm::HNil(elem) => HTy::list(elem.clone()),
        HTm::If(_, t, _) => infer_hty(t),
        HTm::Absurd(ty, _) => ty.clone(),
        HTm::FUnit => HTy::Base(Ty::One),
        HTm::FConstVal(ty, _) => HTy::Base(ty.clone()),
        HTm::FPair(a, b) => match (infer_hty(a), infer_hty(b)) {
            (HTy::Base(ta), HTy::Base(tb)) => HTy::Base(Ty::prod(ta, tb)),
            _ => HTy::Base(Ty::One),
        },
        HTm::FFst(p) => match infer_hty(p) {
            HTy::Base(Ty::Prod(a, _)) => HTy::Base(*a),
            other => other,
        },
        HTm::FSnd(p) => match infer_hty(p) {
            HTy::Base(Ty::Prod(_, b)) => HTy::Base(*b),
            other => other,
        },
        HTm::FInl(a, b, _) | HTm::FInr(a, b, _) => HTy::Base(Ty::sum(a.clone(), b.clone())),
        HTm::FCase(_, _, _, l, _, _, _) => infer_hty(l),
        HTm::FIn(f_body, _) => HTy::Base(Ty::mu(f_body.clone())),
        HTm::FOut(x) => match infer_hty(x) {
            HTy::Base(Ty::Mu(f_body)) => HTy::Base(unfold_mu(&f_body)),
            other => other,
        },
        HTm::FMap { res_ty, .. } => HTy::Base(res_ty.clone()),
        HTm::FIter { target_ty, .. } => HTy::Base(target_ty.clone()),
        HTm::FAdd(_, _) | HTm::FMul(_, _) | HTm::FNorm(_) => HTy::Base(ty_n1()),
        HTm::EnumSubsBottomUp(elem_ty, _, _) => HTy::list(HTy::Base(elem_ty.clone())),
        HTm::ListLookup { val_ty, .. } => val_ty.clone(),
        HTm::BoundedFindSub { elem_ty, .. } => HTy::sum(HTy::Unit, HTy::Base(elem_ty.clone())),
        HTm::BoundedTabulateSub {
            elem_ty, val_ty, ..
        } => HTy::list(HTy::pair(HTy::Base(elem_ty.clone()), val_ty.clone())),
        HTm::BoundedIndDP {
            elem_ty, wit_ty, ..
        } => HTy::pair(
            HTy::list(HTy::pair(HTy::Base(elem_ty.clone()), wit_ty.clone())),
            HTy::sum(HTy::Unit, HTy::Base(elem_ty.clone())),
        ),
    }
}

/// Decides whether a higher-order Dialectica type is constructively inhabited.
pub fn is_hty_inhabited(ty: &HTy) -> bool {
    match ty {
        HTy::Unit | HTy::Bool | HTy::List(_) => true,
        HTy::Base(t) => is_closed(t) && is_inhabited(t),
        HTy::Pair(a, b) => is_hty_inhabited(a) && is_hty_inhabited(b),
        HTy::Sum(a, b) => is_hty_inhabited(a) || is_hty_inhabited(b),
        HTy::Arr(a, b) => !is_hty_inhabited(a) || is_hty_inhabited(b),
    }
}

/// Constructive default term of an inhabited higher-order type `ty`.
pub fn def_hterm(ng: &mut NameGen, ty: &HTy) -> Option<HTm> {
    match ty {
        HTy::Unit => Some(HTm::HUnit),
        HTy::Bool => Some(HTm::BoolLit(false)),
        HTy::List(elem) => Some(HTm::HNil((**elem).clone())),
        HTy::Base(t) => {
            if is_closed(t) && is_inhabited(t) {
                Some(HTm::FConstVal(t.clone(), default_val(t)))
            } else {
                None
            }
        }
        HTy::Pair(a, b) => {
            let da = def_hterm(ng, a)?;
            let db = def_hterm(ng, b)?;
            Some(HTm::HPair(Box::new(da), Box::new(db)))
        }
        HTy::Sum(a, b) => {
            if let Some(da) = def_hterm(ng, a) {
                Some(HTm::HInl((**a).clone(), (**b).clone(), Box::new(da)))
            } else {
                let db = def_hterm(ng, b)?;
                Some(HTm::HInr((**a).clone(), (**b).clone(), Box::new(db)))
            }
        }
        HTy::Arr(a, b) => {
            if let Some(db) = def_hterm(ng, b) {
                let v = ng.fresh("u");
                Some(HTm::Lam(v, (**a).clone(), Box::new(db)))
            } else if !is_hty_inhabited(a) {
                let v = ng.fresh("e");
                let ez = emp_hterm(ng, a, HTm::Var(v.clone(), (**a).clone()))?;
                Some(HTm::Lam(
                    v,
                    (**a).clone(),
                    Box::new(HTm::Absurd((**b).clone(), Box::new(ez))),
                ))
            } else {
                None
            }
        }
    }
}

/// Constructive emptiness destructor mapping `arg : ty` to `Base(Zero)` whenever `!is_hty_inhabited(ty)`.
pub fn emp_hterm(ng: &mut NameGen, ty: &HTy, arg: HTm) -> Option<HTm> {
    if is_hty_inhabited(ty) {
        return None;
    }
    match ty {
        HTy::Unit | HTy::Bool | HTy::List(_) => None,
        HTy::Base(t) => {
            let v = ng.fresh("emp");
            let k_emp = emp_ktm(t)?;
            let body = lift_ktm(ng, &[(v.clone(), t.clone())], &k_emp);
            Some(HTm::Let(v, HTy::Base(t.clone()), Box::new(arg), Box::new(body)))
        }
        HTy::Pair(a, b) => {
            if !is_hty_inhabited(a) {
                emp_hterm(ng, a, HTm::HFst(Box::new(arg)))
            } else {
                emp_hterm(ng, b, HTm::HSnd(Box::new(arg)))
            }
        }
        HTy::Sum(a, b) => {
            let v1 = ng.fresh("el");
            let v2 = ng.fresh("er");
            let e1 = emp_hterm(ng, a, HTm::Var(v1.clone(), (**a).clone()))?;
            let e2 = emp_hterm(ng, b, HTm::Var(v2.clone(), (**b).clone()))?;
            Some(HTm::HCase(
                Box::new(arg),
                v1,
                (**a).clone(),
                Box::new(e1),
                v2,
                (**b).clone(),
                Box::new(e2),
            ))
        }
        HTy::Arr(a, b) => {
            let da = def_hterm(ng, a)?;
            emp_hterm(ng, b, HTm::App(Box::new(arg), Box::new(da)))
        }
    }
}

/// Build an inhabitant of `target` in an environment (or via an uninhabited witness in `env` for `BotE`).
pub fn bot_elim_hterm(ng: &mut NameGen, env: &[(VarId, HTy)], target: &HTy) -> HTm {
    if let Some(d) = def_hterm(ng, target) {
        return d;
    }
    for (v, vty) in env {
        if let Some(ez) = emp_hterm(ng, vty, HTm::Var(v.clone(), vty.clone())) {
            return HTm::Absurd(target.clone(), Box::new(ez));
        }
    }
    // Unreachable ex-falso branch under inconsistent base hypotheses (`0 = 1`): placeholder trap.
    HTm::Absurd(target.clone(), Box::new(HTm::FUnit))
}

/// Lift a Layer 1 `KTm` (using `0 = head` de Bruijn variables) into `HTm` using `ctx_vars`.
pub fn lift_ktm(ng: &mut NameGen, ctx_vars: &[(VarId, Ty)], tm: &KTm) -> HTm {
    let cur_ctx: Vec<Ty> = ctx_vars.iter().map(|(_, t)| t.clone()).collect();
    match tm {
        KTm::Var(idx) => {
            let (v, ty) = &ctx_vars[*idx];
            HTm::Var(v.clone(), HTy::Base(ty.clone()))
        }
        KTm::Absurd(s, r) => {
            HTm::Absurd(HTy::Base(s.clone()), Box::new(lift_ktm(ng, ctx_vars, r)))
        }
        KTm::Unit => HTm::FUnit,
        KTm::Pair(a, b) => HTm::FPair(
            Box::new(lift_ktm(ng, ctx_vars, a)),
            Box::new(lift_ktm(ng, ctx_vars, b)),
        ),
        KTm::Fst(p) => HTm::FFst(Box::new(lift_ktm(ng, ctx_vars, p))),
        KTm::Snd(p) => HTm::FSnd(Box::new(lift_ktm(ng, ctx_vars, p))),
        KTm::Inl(a, b, r) => HTm::FInl(a.clone(), b.clone(), Box::new(lift_ktm(ng, ctx_vars, r))),
        KTm::Inr(a, b, r) => HTm::FInr(a.clone(), b.clone(), Box::new(lift_ktm(ng, ctx_vars, r))),
        KTm::Case(r, u, v) => {
            let r_ty = infer_ktype(&cur_ctx, r).expect("well-typed KTm::Case scrutinee");
            let (lty, rty) = match r_ty {
                Ty::Sum(a, b) => (*a, *b),
                other => panic!("KTm::Case expected sum sort, got {}", other),
            };
            let lv = ng.fresh("cl");
            let rv = ng.fresh("cr");
            let mut ext_l = Vec::with_capacity(ctx_vars.len() + 1);
            ext_l.push((lv.clone(), lty.clone()));
            ext_l.extend_from_slice(ctx_vars);
            let mut ext_r = Vec::with_capacity(ctx_vars.len() + 1);
            ext_r.push((rv.clone(), rty.clone()));
            ext_r.extend_from_slice(ctx_vars);
            HTm::FCase(
                Box::new(lift_ktm(ng, ctx_vars, r)),
                lv,
                lty,
                Box::new(lift_ktm(ng, &ext_l, u)),
                rv,
                rty,
                Box::new(lift_ktm(ng, &ext_r, v)),
            )
        }
        KTm::In(f, r) => HTm::FIn(f.clone(), Box::new(lift_ktm(ng, ctx_vars, r))),
        KTm::Out(r) => HTm::FOut(Box::new(lift_ktm(ng, ctx_vars, r))),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let mut h_branches = Vec::with_capacity(branches.len());
            let mut betas = Vec::with_capacity(branches.len());
            for (b_tm, alpha) in branches.iter().zip(alphas.iter()) {
                let bv = ng.fresh("m");
                let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
                ext.push((bv.clone(), alpha.clone()));
                ext.extend_from_slice(ctx_vars);
                let ext_tys: Vec<Ty> = ext.iter().map(|(_, t)| t.clone()).collect();
                let beta = infer_ktype(&ext_tys, b_tm).expect("well-typed KTm::Map branch");
                betas.push(beta);
                let h_body = lift_ktm(ng, &ext, b_tm);
                h_branches.push((bv, alpha.clone(), h_body));
            }
            let res_ty = ty_inst(&betas, func_ty);
            HTm::FMap {
                func_ty: func_ty.clone(),
                alphas: alphas.clone(),
                res_ty,
                arg: Box::new(lift_ktm(ng, ctx_vars, arg)),
                branches: h_branches,
            }
        }
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => {
            let step_ty = crate::kernel::types::ty_subst0(target_ty, f_body);
            let sv = ng.fresh("z");
            let mut ext = Vec::with_capacity(ctx_vars.len() + 1);
            ext.push((sv.clone(), step_ty.clone()));
            ext.extend_from_slice(ctx_vars);
            HTm::FIter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(lift_ktm(ng, ctx_vars, scrut)),
                step_var: sv,
                step_ty,
                step: Box::new(lift_ktm(ng, &ext, step)),
                bound: Box::new(lift_ktm(ng, ctx_vars, bound)),
            }
        }
        KTm::Add(a, b) => HTm::FAdd(
            Box::new(lift_ktm(ng, ctx_vars, a)),
            Box::new(lift_ktm(ng, ctx_vars, b)),
        ),
        KTm::Mul(a, b) => HTm::FMul(
            Box::new(lift_ktm(ng, ctx_vars, a)),
            Box::new(lift_ktm(ng, ctx_vars, b)),
        ),
        KTm::Norm(r) => HTm::FNorm(Box::new(lift_ktm(ng, ctx_vars, r))),
    }
}

/// Bottom-up enumeration of all substructures `y : sub_ty` with `y <= b : sup_ty`.
///
/// Every strict substructure `y < x` (and every `y <= out(x)`) appears strictly
/// before `x`, making forward DP induction over `enum_subs_bottom_up` exact.
pub fn enum_subs_bottom_up(b: &Val, sub_ty: &Ty, sup_ty: &Ty) -> Vec<Val> {
    let mut out = Vec::new();
    collect_subs_bottom_up(b, sub_ty, sup_ty, &mut out);
    out
}

fn collect_subs_bottom_up(b: &Val, sub_ty: &Ty, sup_ty: &Ty, out: &mut Vec<Val>) {
    match (b, sup_ty) {
        (Val::Pair(y1, y2), Ty::Prod(t1, t2)) => {
            collect_subs_bottom_up(y1, sub_ty, t1, out);
            collect_subs_bottom_up(y2, sub_ty, t2, out);
        }
        (Val::Inl(y1), Ty::Sum(t1, _)) => collect_subs_bottom_up(y1, sub_ty, t1, out),
        (Val::Inr(y2), Ty::Sum(_, t2)) => collect_subs_bottom_up(y2, sub_ty, t2, out),
        (Val::Fold(z), Ty::Mu(body)) => collect_subs_bottom_up(z, sub_ty, &unfold_mu(body), out),
        _ => {}
    }
    if sub_ty == sup_ty && !out.contains(b) {
        out.push(b.clone());
    }
}

/// Runtime values of the higher-order functional IR (`HTm`).
#[derive(Debug, Clone)]
pub enum HVal {
    Unit,
    Bool(bool),
    Base(Val),
    Pair(Box<HVal>, Box<HVal>),
    Inl(Box<HVal>),
    Inr(Box<HVal>),
    List(Vec<HVal>),
    Closure {
        param: VarId,
        body: Arc<HTm>,
        env: Arc<HashMap<VarId, HVal>>,
    },
    NativeLookup {
        table: Arc<Vec<(Val, HVal)>>,
        default: Arc<HVal>,
    },
}

impl HVal {
    pub fn as_base(&self) -> Option<&Val> {
        match self {
            HVal::Base(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            HVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

fn eval_apply(fun_v: HVal, arg_v: HVal) -> HVal {
    match fun_v {
        HVal::Closure {
            param,
            body,
            mut env,
        } => {
            Arc::make_mut(&mut env).insert(param, arg_v);
            eval_htm_arc(&env, &body)
        }
        HVal::NativeLookup { table, default } => {
            let key = arg_v.as_base().cloned().unwrap_or(Val::Unit);
            for (k, w) in table.iter() {
                if *k == key {
                    return w.clone();
                }
            }
            (*default).clone()
        }
        _ => panic!("eval_apply: expected Closure or NativeLookup"),
    }
}

/// Reference interpreter for extracted higher-order IR programs.
pub fn eval_htm(env: &HashMap<VarId, HVal>, tm: &HTm) -> HVal {
    let arc_env = Arc::new(env.clone());
    eval_htm_arc(&arc_env, tm)
}

fn eval_htm_arc(env: &Arc<HashMap<VarId, HVal>>, tm: &HTm) -> HVal {
    let mut local_env: Option<Arc<HashMap<VarId, HVal>>> = None;
    let mut cur_tm = tm;
    while let HTm::Let(v, _, rhs, body) = cur_tm {
        let env_ref = local_env.as_ref().unwrap_or(env);
        let rv = eval_htm_arc(env_ref, rhs);
        let next_arc = local_env.get_or_insert_with(|| Arc::clone(env));
        Arc::make_mut(next_arc).insert(v.clone(), rv);
        cur_tm = body;
    }
    let env = local_env.as_ref().unwrap_or(env);
    match cur_tm {
        HTm::HUnit => HVal::Unit,
        HTm::HNil(_) => HVal::List(Vec::new()),
        HTm::BoolLit(b) => HVal::Bool(*b),
        HTm::Var(v, _) => env
            .get(v)
            .cloned()
            .unwrap_or_else(|| panic!("eval_htm: unbound variable `{}`", v)),
        HTm::Lam(v, _, body) => HVal::Closure {
            param: v.clone(),
            body: Arc::new((**body).clone()),
            env: Arc::clone(env),
        },
        HTm::App(f, a) => {
            let fv = eval_htm_arc(env, f);
            let av = eval_htm_arc(env, a);
            eval_apply(fv, av)
        }
        HTm::Let(_, _, _, _) => unreachable!("handled iteratively above"),
        HTm::HPair(a, b) => HVal::Pair(
            Box::new(eval_htm_arc(env, a)),
            Box::new(eval_htm_arc(env, b)),
        ),
        HTm::HFst(p) => match eval_htm_arc(env, p) {
            HVal::Pair(a, _) => *a,
            other => panic!("eval_htm: expected Pair in HFst, got {:?}", other),
        },
        HTm::HSnd(p) => match eval_htm_arc(env, p) {
            HVal::Pair(_, b) => *b,
            other => panic!("eval_htm: expected Pair in HSnd, got {:?}", other),
        },
        HTm::HInl(_, _, a) => HVal::Inl(Box::new(eval_htm_arc(env, a))),
        HTm::HInr(_, _, b) => HVal::Inr(Box::new(eval_htm_arc(env, b))),
        HTm::HCase(s, lv, _, l, rv, _, r) => match eval_htm_arc(env, s) {
            HVal::Inl(a) => {
                let mut next = Arc::clone(env);
                Arc::make_mut(&mut next).insert(lv.clone(), *a);
                eval_htm_arc(&next, l)
            }
            HVal::Inr(b) => {
                let mut next = Arc::clone(env);
                Arc::make_mut(&mut next).insert(rv.clone(), *b);
                eval_htm_arc(&next, r)
            }
            other => panic!("eval_htm: expected Sum in HCase, got {:?}", other),
        },
        HTm::If(c, t, e) => {
            if eval_htm_arc(env, c).as_bool().expect("bool condition in If") {
                eval_htm_arc(env, t)
            } else {
                eval_htm_arc(env, e)
            }
        }
        HTm::BoolBin(op, a, b) => {
            let va = eval_htm_arc(env, a).as_bool().expect("bool lhs");
            match op {
                BoolOp::And => {
                    if !va {
                        HVal::Bool(false)
                    } else {
                        eval_htm_arc(env, b)
                    }
                }
                BoolOp::Or => {
                    if va {
                        HVal::Bool(true)
                    } else {
                        eval_htm_arc(env, b)
                    }
                }
                BoolOp::Imp => {
                    if !va {
                        HVal::Bool(true)
                    } else {
                        eval_htm_arc(env, b)
                    }
                }
            }
        }
        HTm::BoolNot(a) => HVal::Bool(!eval_htm_arc(env, a).as_bool().expect("bool in BoolNot")),
        HTm::Absurd(ty, _) => {
            let mut ng = NameGen::new();
            match def_hterm(&mut ng, ty) {
                Some(d) => eval_htm_arc(env, &d),
                None => HVal::Unit,
            }
        }

        // First-order base constructs
        HTm::FUnit => HVal::Base(Val::Unit),
        HTm::FConstVal(_, val) => HVal::Base(val.clone()),
        HTm::FPair(a, b) => {
            let va = eval_htm_arc(env, a).as_base().unwrap().clone();
            let vb = eval_htm_arc(env, b).as_base().unwrap().clone();
            HVal::Base(Val::Pair(Box::new(va), Box::new(vb)))
        }
        HTm::FFst(p) => match eval_htm_arc(env, p) {
            HVal::Base(Val::Pair(a, _)) => HVal::Base(*a),
            _ => HVal::Base(Val::Unit),
        },
        HTm::FSnd(p) => match eval_htm_arc(env, p) {
            HVal::Base(Val::Pair(_, b)) => HVal::Base(*b),
            _ => HVal::Base(Val::Unit),
        },
        HTm::FInl(_, _, a) => HVal::Base(Val::Inl(Box::new(
            eval_htm_arc(env, a).as_base().unwrap().clone(),
        ))),
        HTm::FInr(_, _, b) => HVal::Base(Val::Inr(Box::new(
            eval_htm_arc(env, b).as_base().unwrap().clone(),
        ))),
        HTm::FCase(s, lv, _, l, rv, _, r) => match eval_htm_arc(env, s) {
            HVal::Base(Val::Inl(a)) => {
                let mut next = Arc::clone(env);
                Arc::make_mut(&mut next).insert(lv.clone(), HVal::Base(*a));
                eval_htm_arc(&next, l)
            }
            HVal::Base(Val::Inr(b)) => {
                let mut next = Arc::clone(env);
                Arc::make_mut(&mut next).insert(rv.clone(), HVal::Base(*b));
                eval_htm_arc(&next, r)
            }
            _ => HVal::Base(Val::Unit),
        },
        HTm::FIn(_, r) => HVal::Base(Val::Fold(Box::new(
            eval_htm_arc(env, r).as_base().unwrap().clone(),
        ))),
        HTm::FOut(r) => match eval_htm_arc(env, r) {
            HVal::Base(Val::Fold(inner)) => HVal::Base(*inner),
            _ => HVal::Base(Val::Unit),
        },
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            let arg_v = eval_htm_arc(env, arg).as_base().unwrap().clone();
            let res = eval_map(
                &|i, v| match branches.get(i) {
                    Some((bv, _, body)) => {
                        let mut next = Arc::clone(env);
                        Arc::make_mut(&mut next).insert(bv.clone(), HVal::Base(v.clone()));
                        eval_htm_arc(&next, body).as_base().unwrap().clone()
                    }
                    None => Val::Unit,
                },
                &arg_v,
                func_ty,
            );
            HVal::Base(res)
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
            let u = eval_htm_arc(env, scrut).as_base().unwrap().clone();
            let b_val = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let b_limit = val_size(&b_val);
            let d0 = default_val(target_ty);
            let res = eval_iter(
                f_body,
                b_limit,
                &d0,
                &|z| {
                    let mut next = Arc::clone(env);
                    Arc::make_mut(&mut next).insert(step_var.clone(), HVal::Base(z.clone()));
                    eval_htm_arc(&next, step).as_base().unwrap().clone()
                },
                &u,
            );
            HVal::Base(res)
        }
        HTm::FAdd(a, b) => {
            let va = tally_to_nat(eval_htm_arc(env, a).as_base().unwrap()).unwrap_or(0);
            let vb = tally_to_nat(eval_htm_arc(env, b).as_base().unwrap()).unwrap_or(0);
            HVal::Base(nat_to_tally(va + vb))
        }
        HTm::FMul(a, b) => {
            let va = tally_to_nat(eval_htm_arc(env, a).as_base().unwrap()).unwrap_or(0);
            let vb = tally_to_nat(eval_htm_arc(env, b).as_base().unwrap()).unwrap_or(0);
            HVal::Base(nat_to_tally(va * vb))
        }
        HTm::FNorm(r) => {
            let v = eval_htm_arc(env, r).as_base().unwrap().clone();
            HVal::Base(nat_to_tally(val_size(&v)))
        }

        // Bounded primitives
        HTm::TermEq(_, a, b) => {
            let va = eval_htm_arc(env, a).as_base().unwrap().clone();
            let vb = eval_htm_arc(env, b).as_base().unwrap().clone();
            HVal::Bool(va == vb)
        }
        HTm::TermSub(sub_ty, sup_ty, a, b) => {
            let va = eval_htm_arc(env, a).as_base().unwrap().clone();
            let vb = eval_htm_arc(env, b).as_base().unwrap().clone();
            HVal::Bool(sem_sub(&va, sub_ty, &vb, sup_ty))
        }
        HTm::EnumSubsBottomUp(sub_ty, sup_ty, bound) => {
            let vb = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let subs = enum_subs_bottom_up(&vb, sub_ty, sup_ty);
            HVal::List(subs.into_iter().map(HVal::Base).collect())
        }
        HTm::ListLookup {
            list, key, default, ..
        } => {
            let k = eval_htm_arc(env, key).as_base().unwrap().clone();
            let entries = match eval_htm_arc(env, list) {
                HVal::List(xs) => xs,
                _ => Vec::new(),
            };
            for item in entries {
                if let HVal::Pair(ik, iv) = item {
                    if ik.as_base() == Some(&k) {
                        return *iv;
                    }
                }
            }
            eval_htm_arc(env, default)
        }
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let vb = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let subs = enum_subs_bottom_up(&vb, elem_ty, bound_ty);
            let mut next = Arc::clone(env);
            for x in subs {
                Arc::make_mut(&mut next).insert(var.clone(), HVal::Base(x));
                if !eval_htm_arc(&next, pred).as_bool().unwrap_or(false) {
                    return HVal::Bool(false);
                }
            }
            HVal::Bool(true)
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let vb = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let subs = enum_subs_bottom_up(&vb, elem_ty, bound_ty);
            let mut next = Arc::clone(env);
            for x in subs {
                Arc::make_mut(&mut next).insert(var.clone(), HVal::Base(x.clone()));
                if eval_htm_arc(&next, pred).as_bool().unwrap_or(false) {
                    return HVal::Inr(Box::new(HVal::Base(x)));
                }
            }
            HVal::Inl(Box::new(HVal::Unit))
        }
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            body,
            ..
        } => {
            let vb = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let subs = enum_subs_bottom_up(&vb, elem_ty, bound_ty);
            let mut next = Arc::clone(env);
            let mut out = Vec::with_capacity(subs.len());
            for x in subs {
                Arc::make_mut(&mut next).insert(var.clone(), HVal::Base(x.clone()));
                let w = eval_htm_arc(&next, body);
                out.push(HVal::Pair(Box::new(HVal::Base(x)), Box::new(w)));
            }
            HVal::List(out)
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
            let vb = eval_htm_arc(env, bound).as_base().unwrap().clone();
            let subs = enum_subs_bottom_up(&vb, elem_ty, bound_ty);
            let mut ng = NameGen::new();
            let default_w = Arc::new(match def_hterm(&mut ng, wit_ty) {
                Some(d) => eval_htm_arc(env, &d),
                None => HVal::Unit,
            });
            let mut table: Vec<(Val, HVal)> = Vec::with_capacity(subs.len());
            let mut step_env = Arc::clone(env);
            let mut chk_env = Arc::clone(env);
            for x in subs {
                let lookup_val = HVal::NativeLookup {
                    table: Arc::new(table.clone()),
                    default: Arc::clone(&default_w),
                };
                {
                    let sm = Arc::make_mut(&mut step_env);
                    sm.insert(x_var.clone(), HVal::Base(x.clone()));
                    sm.insert(lookup_var.clone(), lookup_val);
                }
                let raw_w = eval_htm_arc(&step_env, step_wit);

                {
                    let cm = Arc::make_mut(&mut chk_env);
                    cm.insert(x_var.clone(), HVal::Base(x.clone()));
                    cm.insert(cand_var.clone(), raw_w.clone());
                }
                let ok = eval_htm_arc(&chk_env, check_valid).as_bool().unwrap_or(false);
                if !ok {
                    let hlist: Vec<HVal> = table
                        .into_iter()
                        .map(|(k, w)| HVal::Pair(Box::new(HVal::Base(k)), Box::new(w)))
                        .collect();
                    return HVal::Pair(
                        Box::new(HVal::List(hlist)),
                        Box::new(HVal::Inr(Box::new(HVal::Base(x)))),
                    );
                }
                let clean_w = eval_htm_arc(&chk_env, reify_wit);
                table.push((x, clean_w));
            }
            let hlist: Vec<HVal> = table
                .into_iter()
                .map(|(k, w)| HVal::Pair(Box::new(HVal::Base(k)), Box::new(w)))
                .collect();
            HVal::Pair(
                Box::new(HVal::List(hlist)),
                Box::new(HVal::Inl(Box::new(HVal::Unit))),
            )
        }
    }
}

/// Convert `HVal::Base(val)` cleanly for oracle tests (bool/nat/unit formatting).
pub fn hval_to_val(hv: &HVal) -> Option<&Val> {
    hv.as_base()
}

pub fn val_bool_str(v: &Val) -> String {
    if let Some(b) = val_to_bool(v) {
        return b.to_string();
    }
    if let Some(n) = tally_to_nat(v) {
        return n.to_string();
    }
    format!("{}", v)
}

// =========================================================================
// Variable inspection, capture-avoiding substitution, beta-reduction & IR simp
// =========================================================================

pub fn free_vars_htm(tm: &HTm, bound: &HashSet<VarId>, out: &mut HashSet<VarId>) {
    match tm {
        HTm::HUnit | HTm::HNil(_) | HTm::BoolLit(_) | HTm::FUnit | HTm::FConstVal(_, _) => {}
        HTm::Var(v, _) => {
            if !bound.contains(v) {
                out.insert(v.clone());
            }
        }
        HTm::Lam(v, _, body) => {
            let mut b = bound.clone();
            b.insert(v.clone());
            free_vars_htm(body, &b, out);
        }
        HTm::App(f, a)
        | HTm::HPair(f, a)
        | HTm::FPair(f, a)
        | HTm::FAdd(f, a)
        | HTm::FMul(f, a)
        | HTm::BoolBin(_, f, a)
        | HTm::TermEq(_, f, a)
        | HTm::TermSub(_, _, f, a) => {
            free_vars_htm(f, bound, out);
            free_vars_htm(a, bound, out);
        }
        HTm::Let(v, _, rhs, body) => {
            free_vars_htm(rhs, bound, out);
            let mut b = bound.clone();
            b.insert(v.clone());
            free_vars_htm(body, &b, out);
        }
        HTm::HFst(x)
        | HTm::HSnd(x)
        | HTm::HInl(_, _, x)
        | HTm::HInr(_, _, x)
        | HTm::BoolNot(x)
        | HTm::Absurd(_, x)
        | HTm::FFst(x)
        | HTm::FSnd(x)
        | HTm::FInl(_, _, x)
        | HTm::FInr(_, _, x)
        | HTm::FIn(_, x)
        | HTm::FOut(x)
        | HTm::FNorm(x)
        | HTm::EnumSubsBottomUp(_, _, x) => free_vars_htm(x, bound, out),
        HTm::HCase(s, lv, _, l, rv, _, r) | HTm::FCase(s, lv, _, l, rv, _, r) => {
            free_vars_htm(s, bound, out);
            let mut bl = bound.clone();
            bl.insert(lv.clone());
            free_vars_htm(l, &bl, out);
            let mut br = bound.clone();
            br.insert(rv.clone());
            free_vars_htm(r, &br, out);
        }
        HTm::If(c, t, e) => {
            free_vars_htm(c, bound, out);
            free_vars_htm(t, bound, out);
            free_vars_htm(e, bound, out);
        }
        HTm::FMap { arg, branches, .. } => {
            free_vars_htm(arg, bound, out);
            for (bv, _, bbody) in branches {
                let mut b = bound.clone();
                b.insert(bv.clone());
                free_vars_htm(bbody, &b, out);
            }
        }
        HTm::FIter {
            scrut,
            step_var,
            step,
            bound: bd,
            ..
        } => {
            free_vars_htm(scrut, bound, out);
            let mut b = bound.clone();
            b.insert(step_var.clone());
            free_vars_htm(step, &b, out);
            free_vars_htm(bd, bound, out);
        }
        HTm::ListLookup {
            list, key, default, ..
        } => {
            free_vars_htm(list, bound, out);
            free_vars_htm(key, bound, out);
            free_vars_htm(default, bound, out);
        }
        HTm::BoundedForallSub {
            bound: bd,
            var,
            pred,
            ..
        }
        | HTm::BoundedFindSub {
            bound: bd,
            var,
            pred,
            ..
        } => {
            free_vars_htm(bd, bound, out);
            let mut b = bound.clone();
            b.insert(var.clone());
            free_vars_htm(pred, &b, out);
        }
        HTm::BoundedTabulateSub {
            bound: bd,
            var,
            body,
            ..
        } => {
            free_vars_htm(bd, bound, out);
            let mut b = bound.clone();
            b.insert(var.clone());
            free_vars_htm(body, &b, out);
        }
        HTm::BoundedIndDP {
            bound: bd,
            x_var,
            lookup_var,
            step_wit,
            cand_var,
            reify_wit,
            check_valid,
            ..
        } => {
            free_vars_htm(bd, bound, out);
            let mut b1 = bound.clone();
            b1.insert(x_var.clone());
            b1.insert(lookup_var.clone());
            free_vars_htm(step_wit, &b1, out);
            let mut b2 = bound.clone();
            b2.insert(x_var.clone());
            b2.insert(cand_var.clone());
            free_vars_htm(reify_wit, &b2, out);
            free_vars_htm(check_valid, &b2, out);
        }
    }
}

pub fn uses_var_htm(v: &VarId, tm: &HTm) -> bool {
    count_var_uses(v, tm) > 0
}

pub fn count_var_uses(v: &VarId, tm: &HTm) -> usize {
    match tm {
        HTm::HUnit | HTm::HNil(_) | HTm::BoolLit(_) | HTm::FUnit | HTm::FConstVal(_, _) => 0,
        HTm::Var(w, _) => usize::from(w == v),
        HTm::Lam(w, _, body) => {
            if w == v {
                0
            } else {
                count_var_uses(v, body)
            }
        }
        HTm::App(f, a)
        | HTm::HPair(f, a)
        | HTm::FPair(f, a)
        | HTm::FAdd(f, a)
        | HTm::FMul(f, a)
        | HTm::BoolBin(_, f, a)
        | HTm::TermEq(_, f, a)
        | HTm::TermSub(_, _, f, a) => count_var_uses(v, f) + count_var_uses(v, a),
        HTm::Let(w, _, rhs, body) => {
            count_var_uses(v, rhs) + if w == v { 0 } else { count_var_uses(v, body) }
        }
        HTm::HFst(x)
        | HTm::HSnd(x)
        | HTm::HInl(_, _, x)
        | HTm::HInr(_, _, x)
        | HTm::BoolNot(x)
        | HTm::Absurd(_, x)
        | HTm::FFst(x)
        | HTm::FSnd(x)
        | HTm::FInl(_, _, x)
        | HTm::FInr(_, _, x)
        | HTm::FIn(_, x)
        | HTm::FOut(x)
        | HTm::FNorm(x)
        | HTm::EnumSubsBottomUp(_, _, x) => count_var_uses(v, x),
        HTm::HCase(s, lv, _, l, rv, _, r) | HTm::FCase(s, lv, _, l, rv, _, r) => {
            count_var_uses(v, s)
                + if lv == v { 0 } else { count_var_uses(v, l) }
                + if rv == v { 0 } else { count_var_uses(v, r) }
        }
        HTm::If(c, t, e) => count_var_uses(v, c) + count_var_uses(v, t) + count_var_uses(v, e),
        HTm::FMap { arg, branches, .. } => {
            count_var_uses(v, arg)
                + branches
                    .iter()
                    .map(|(bv, _, b)| if bv == v { 0 } else { count_var_uses(v, b) })
                    .sum::<usize>()
        }
        HTm::FIter {
            scrut,
            step_var,
            step,
            bound,
            ..
        } => {
            count_var_uses(v, scrut)
                + count_var_uses(v, bound)
                + if step_var == v {
                    0
                } else {
                    count_var_uses(v, step)
                }
        }
        HTm::ListLookup {
            list, key, default, ..
        } => count_var_uses(v, list) + count_var_uses(v, key) + count_var_uses(v, default),
        HTm::BoundedForallSub {
            bound, var, pred, ..
        }
        | HTm::BoundedFindSub {
            bound, var, pred, ..
        } => count_var_uses(v, bound) + if var == v { 0 } else { count_var_uses(v, pred) },
        HTm::BoundedTabulateSub {
            bound, var, body, ..
        } => count_var_uses(v, bound) + if var == v { 0 } else { count_var_uses(v, body) },
        HTm::BoundedIndDP {
            bound,
            x_var,
            lookup_var,
            step_wit,
            cand_var,
            reify_wit,
            check_valid,
            ..
        } => {
            count_var_uses(v, bound)
                + if x_var == v || lookup_var == v {
                    0
                } else {
                    count_var_uses(v, step_wit)
                }
                + if x_var == v || cand_var == v {
                    0
                } else {
                    count_var_uses(v, reify_wit) + count_var_uses(v, check_valid)
                }
        }
    }
}

/// Alpha-freshen all binders in `tm` so substituting `repl` never captures free vars.
fn freshen_binders(ng: &mut NameGen, tm: &HTm, avoid: &HashSet<VarId>) -> HTm {
    subst_map_alpha(ng, tm, &HashMap::new(), avoid)
}

fn subst_map_alpha(
    ng: &mut NameGen,
    tm: &HTm,
    ren: &HashMap<VarId, VarId>,
    avoid: &HashSet<VarId>,
) -> HTm {
    let rebind = |ng: &mut NameGen, v: &VarId, ren: &HashMap<VarId, VarId>| -> (VarId, HashMap<VarId, VarId>) {
        if avoid.contains(v) || ren.values().any(|rv| rv == v) {
            let fv = ng.fresh(&v.hint);
            let mut next = ren.clone();
            next.insert(v.clone(), fv.clone());
            (fv, next)
        } else {
            let mut next = ren.clone();
            next.remove(v);
            (v.clone(), next)
        }
    };
    match tm {
        HTm::HUnit | HTm::HNil(_) | HTm::BoolLit(_) | HTm::FUnit | HTm::FConstVal(_, _) => tm.clone(),
        HTm::Var(v, ty) => HTm::Var(ren.get(v).cloned().unwrap_or_else(|| v.clone()), ty.clone()),
        HTm::Lam(v, ty, body) => {
            let (nv, next) = rebind(ng, v, ren);
            HTm::Lam(nv, ty.clone(), Box::new(subst_map_alpha(ng, body, &next, avoid)))
        }
        HTm::App(f, a) => HTm::App(
            Box::new(subst_map_alpha(ng, f, ren, avoid)),
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
        ),
        HTm::Let(v, ty, rhs, body) => {
            let r1 = subst_map_alpha(ng, rhs, ren, avoid);
            let (nv, next) = rebind(ng, v, ren);
            HTm::Let(nv, ty.clone(), Box::new(r1), Box::new(subst_map_alpha(ng, body, &next, avoid)))
        }
        HTm::HPair(a, b) => HTm::HPair(
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::HFst(x) => HTm::HFst(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::HSnd(x) => HTm::HSnd(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::HInl(a, b, x) => HTm::HInl(a.clone(), b.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::HInr(a, b, x) => HTm::HInr(a.clone(), b.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::HCase(s, lv, lt, l, rv, rt, r) => {
            let s1 = subst_map_alpha(ng, s, ren, avoid);
            let (nlv, r_l) = rebind(ng, lv, ren);
            let (nrv, r_r) = rebind(ng, rv, ren);
            HTm::HCase(
                Box::new(s1),
                nlv,
                lt.clone(),
                Box::new(subst_map_alpha(ng, l, &r_l, avoid)),
                nrv,
                rt.clone(),
                Box::new(subst_map_alpha(ng, r, &r_r, avoid)),
            )
        }
        HTm::If(c, t, e) => HTm::If(
            Box::new(subst_map_alpha(ng, c, ren, avoid)),
            Box::new(subst_map_alpha(ng, t, ren, avoid)),
            Box::new(subst_map_alpha(ng, e, ren, avoid)),
        ),
        HTm::BoolBin(op, a, b) => HTm::BoolBin(
            *op,
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::BoolNot(x) => HTm::BoolNot(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::Absurd(t, x) => HTm::Absurd(t.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FPair(a, b) => HTm::FPair(
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::FFst(x) => HTm::FFst(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FSnd(x) => HTm::FSnd(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FInl(a, b, x) => HTm::FInl(a.clone(), b.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FInr(a, b, x) => HTm::FInr(a.clone(), b.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FCase(s, lv, lt, l, rv, rt, r) => {
            let s1 = subst_map_alpha(ng, s, ren, avoid);
            let (nlv, r_l) = rebind(ng, lv, ren);
            let (nrv, r_r) = rebind(ng, rv, ren);
            HTm::FCase(
                Box::new(s1),
                nlv,
                lt.clone(),
                Box::new(subst_map_alpha(ng, l, &r_l, avoid)),
                nrv,
                rt.clone(),
                Box::new(subst_map_alpha(ng, r, &r_r, avoid)),
            )
        }
        HTm::FIn(f, x) => HTm::FIn(f.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FOut(x) => HTm::FOut(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::FMap {
            func_ty,
            alphas,
            res_ty,
            arg,
            branches,
        } => {
            let arg1 = subst_map_alpha(ng, arg, ren, avoid);
            let bs = branches
                .iter()
                .map(|(bv, bt, b)| {
                    let (nbv, nb_ren) = rebind(ng, bv, ren);
                    (nbv, bt.clone(), subst_map_alpha(ng, b, &nb_ren, avoid))
                })
                .collect();
            HTm::FMap {
                func_ty: func_ty.clone(),
                alphas: alphas.clone(),
                res_ty: res_ty.clone(),
                arg: Box::new(arg1),
                branches: bs,
            }
        }
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step_ty,
            step,
            bound,
        } => {
            let (nsv, next) = rebind(ng, step_var, ren);
            HTm::FIter {
                f_body: f_body.clone(),
                target_ty: target_ty.clone(),
                scrut: Box::new(subst_map_alpha(ng, scrut, ren, avoid)),
                step_var: nsv,
                step_ty: step_ty.clone(),
                step: Box::new(subst_map_alpha(ng, step, &next, avoid)),
                bound: Box::new(subst_map_alpha(ng, bound, ren, avoid)),
            }
        }
        HTm::FAdd(a, b) => HTm::FAdd(
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::FMul(a, b) => HTm::FMul(
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::FNorm(x) => HTm::FNorm(Box::new(subst_map_alpha(ng, x, ren, avoid))),
        HTm::TermEq(t, a, b) => HTm::TermEq(
            t.clone(),
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::TermSub(s, t, a, b) => HTm::TermSub(
            s.clone(),
            t.clone(),
            Box::new(subst_map_alpha(ng, a, ren, avoid)),
            Box::new(subst_map_alpha(ng, b, ren, avoid)),
        ),
        HTm::EnumSubsBottomUp(s, t, x) => {
            HTm::EnumSubsBottomUp(s.clone(), t.clone(), Box::new(subst_map_alpha(ng, x, ren, avoid)))
        }
        HTm::ListLookup {
            key_ty,
            val_ty,
            list,
            key,
            default,
        } => HTm::ListLookup {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            list: Box::new(subst_map_alpha(ng, list, ren, avoid)),
            key: Box::new(subst_map_alpha(ng, key, ren, avoid)),
            default: Box::new(subst_map_alpha(ng, default, ren, avoid)),
        },
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let (nv, next) = rebind(ng, var, ren);
            HTm::BoundedForallSub {
                elem_ty: elem_ty.clone(),
                bound_ty: bound_ty.clone(),
                bound: Box::new(subst_map_alpha(ng, bound, ren, avoid)),
                var: nv,
                pred: Box::new(subst_map_alpha(ng, pred, &next, avoid)),
            }
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => {
            let (nv, next) = rebind(ng, var, ren);
            HTm::BoundedFindSub {
                elem_ty: elem_ty.clone(),
                bound_ty: bound_ty.clone(),
                bound: Box::new(subst_map_alpha(ng, bound, ren, avoid)),
                var: nv,
                pred: Box::new(subst_map_alpha(ng, pred, &next, avoid)),
            }
        }
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            val_ty,
            bound,
            var,
            body,
        } => {
            let (nv, next) = rebind(ng, var, ren);
            HTm::BoundedTabulateSub {
                elem_ty: elem_ty.clone(),
                bound_ty: bound_ty.clone(),
                val_ty: val_ty.clone(),
                bound: Box::new(subst_map_alpha(ng, bound, ren, avoid)),
                var: nv,
                body: Box::new(subst_map_alpha(ng, body, &next, avoid)),
            }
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
            let (nx, rx) = rebind(ng, x_var, ren);
            let (nl, rl) = rebind(ng, lookup_var, &rx);
            let (nc, rc) = rebind(ng, cand_var, &rx);
            HTm::BoundedIndDP {
                elem_ty: elem_ty.clone(),
                bound_ty: bound_ty.clone(),
                wit_ty: wit_ty.clone(),
                bound: Box::new(subst_map_alpha(ng, bound, ren, avoid)),
                x_var: nx,
                lookup_var: nl,
                step_wit: Box::new(subst_map_alpha(ng, step_wit, &rl, avoid)),
                cand_var: nc,
                reify_wit: Box::new(subst_map_alpha(ng, reify_wit, &rc, avoid)),
                check_valid: Box::new(subst_map_alpha(ng, check_valid, &rc, avoid)),
            }
        }
    }
}

/// Capture-avoiding substitution `body[var := repl]`.
pub fn subst_htm(ng: &mut NameGen, body: &HTm, var: &VarId, repl: &HTm) -> HTm {
    let mut fvs = HashSet::new();
    free_vars_htm(repl, &HashSet::new(), &mut fvs);
    let safe_body = if fvs.is_empty() {
        body.clone()
    } else {
        freshen_binders(ng, body, &fvs)
    };
    subst_htm_raw(&safe_body, var, repl)
}

fn subst_htm_raw(tm: &HTm, var: &VarId, repl: &HTm) -> HTm {
    let sub = |t: &HTm| Box::new(subst_htm_raw(t, var, repl));
    match tm {
        HTm::HUnit | HTm::HNil(_) | HTm::BoolLit(_) | HTm::FUnit | HTm::FConstVal(_, _) => tm.clone(),
        HTm::Var(v, _) => {
            if v == var {
                repl.clone()
            } else {
                tm.clone()
            }
        }
        HTm::Lam(v, ty, b) => {
            if v == var {
                tm.clone()
            } else {
                HTm::Lam(v.clone(), ty.clone(), sub(b))
            }
        }
        HTm::App(f, a) => HTm::App(sub(f), sub(a)),
        HTm::Let(v, ty, rhs, b) => {
            let rhs1 = sub(rhs);
            let b1 = if v == var { b.clone() } else { sub(b) };
            HTm::Let(v.clone(), ty.clone(), rhs1, b1)
        }
        HTm::HPair(a, b) => HTm::HPair(sub(a), sub(b)),
        HTm::HFst(x) => HTm::HFst(sub(x)),
        HTm::HSnd(x) => HTm::HSnd(sub(x)),
        HTm::HInl(a, b, x) => HTm::HInl(a.clone(), b.clone(), sub(x)),
        HTm::HInr(a, b, x) => HTm::HInr(a.clone(), b.clone(), sub(x)),
        HTm::HCase(s, lv, lt, l, rv, rt, r) => HTm::HCase(
            sub(s),
            lv.clone(),
            lt.clone(),
            if lv == var { l.clone() } else { sub(l) },
            rv.clone(),
            rt.clone(),
            if rv == var { r.clone() } else { sub(r) },
        ),
        HTm::If(c, t, e) => HTm::If(sub(c), sub(t), sub(e)),
        HTm::BoolBin(op, a, b) => HTm::BoolBin(*op, sub(a), sub(b)),
        HTm::BoolNot(x) => HTm::BoolNot(sub(x)),
        HTm::Absurd(t, x) => HTm::Absurd(t.clone(), sub(x)),
        HTm::FPair(a, b) => HTm::FPair(sub(a), sub(b)),
        HTm::FFst(x) => HTm::FFst(sub(x)),
        HTm::FSnd(x) => HTm::FSnd(sub(x)),
        HTm::FInl(a, b, x) => HTm::FInl(a.clone(), b.clone(), sub(x)),
        HTm::FInr(a, b, x) => HTm::FInr(a.clone(), b.clone(), sub(x)),
        HTm::FCase(s, lv, lt, l, rv, rt, r) => HTm::FCase(
            sub(s),
            lv.clone(),
            lt.clone(),
            if lv == var { l.clone() } else { sub(l) },
            rv.clone(),
            rt.clone(),
            if rv == var { r.clone() } else { sub(r) },
        ),
        HTm::FIn(f, x) => HTm::FIn(f.clone(), sub(x)),
        HTm::FOut(x) => HTm::FOut(sub(x)),
        HTm::FMap {
            func_ty,
            alphas,
            res_ty,
            arg,
            branches,
        } => HTm::FMap {
            func_ty: func_ty.clone(),
            alphas: alphas.clone(),
            res_ty: res_ty.clone(),
            arg: sub(arg),
            branches: branches
                .iter()
                .map(|(bv, bt, b)| {
                    (
                        bv.clone(),
                        bt.clone(),
                        if bv == var {
                            b.clone()
                        } else {
                            subst_htm_raw(b, var, repl)
                        },
                    )
                })
                .collect(),
        },
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step_ty,
            step,
            bound,
        } => HTm::FIter {
            f_body: f_body.clone(),
            target_ty: target_ty.clone(),
            scrut: sub(scrut),
            step_var: step_var.clone(),
            step_ty: step_ty.clone(),
            step: if step_var == var {
                step.clone()
            } else {
                sub(step)
            },
            bound: sub(bound),
        },
        HTm::FAdd(a, b) => HTm::FAdd(sub(a), sub(b)),
        HTm::FMul(a, b) => HTm::FMul(sub(a), sub(b)),
        HTm::FNorm(x) => HTm::FNorm(sub(x)),
        HTm::TermEq(t, a, b) => HTm::TermEq(t.clone(), sub(a), sub(b)),
        HTm::TermSub(s, t, a, b) => HTm::TermSub(s.clone(), t.clone(), sub(a), sub(b)),
        HTm::EnumSubsBottomUp(s, t, x) => HTm::EnumSubsBottomUp(s.clone(), t.clone(), sub(x)),
        HTm::ListLookup {
            key_ty,
            val_ty,
            list,
            key,
            default,
        } => HTm::ListLookup {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            list: sub(list),
            key: sub(key),
            default: sub(default),
        },
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var: bv,
            pred,
        } => HTm::BoundedForallSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            bound: sub(bound),
            var: bv.clone(),
            pred: if bv == var { pred.clone() } else { sub(pred) },
        },
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var: bv,
            pred,
        } => HTm::BoundedFindSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            bound: sub(bound),
            var: bv.clone(),
            pred: if bv == var { pred.clone() } else { sub(pred) },
        },
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            val_ty,
            bound,
            var: bv,
            body,
        } => HTm::BoundedTabulateSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            val_ty: val_ty.clone(),
            bound: sub(bound),
            var: bv.clone(),
            body: if bv == var { body.clone() } else { sub(body) },
        },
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
        } => HTm::BoundedIndDP {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            wit_ty: wit_ty.clone(),
            bound: sub(bound),
            x_var: x_var.clone(),
            lookup_var: lookup_var.clone(),
            step_wit: if x_var == var || lookup_var == var {
                step_wit.clone()
            } else {
                sub(step_wit)
            },
            cand_var: cand_var.clone(),
            reify_wit: if x_var == var || cand_var == var {
                reify_wit.clone()
            } else {
                sub(reify_wit)
            },
            check_valid: if x_var == var || cand_var == var {
                check_valid.clone()
            } else {
                sub(check_valid)
            },
        },
    }
}

pub fn is_cheap_atom(tm: &HTm) -> bool {
    matches!(
        tm,
        HTm::HUnit
            | HTm::HNil(_)
            | HTm::BoolLit(_)
            | HTm::Var(_, _)
            | HTm::FUnit
            | HTm::FConstVal(_, _)
    )
}

pub fn htm_size_at_most(tm: &HTm, budget: usize) -> Option<usize> {
    if budget == 0 {
        return None;
    }
    let rem = match tm {
        HTm::HUnit
        | HTm::HNil(_)
        | HTm::BoolLit(_)
        | HTm::Var(_, _)
        | HTm::FUnit
        | HTm::FConstVal(_, _) => budget - 1,
        HTm::Lam(_, _, b)
        | HTm::HFst(b)
        | HTm::HSnd(b)
        | HTm::HInl(_, _, b)
        | HTm::HInr(_, _, b)
        | HTm::BoolNot(b)
        | HTm::Absurd(_, b)
        | HTm::FFst(b)
        | HTm::FSnd(b)
        | HTm::FInl(_, _, b)
        | HTm::FInr(_, _, b)
        | HTm::FIn(_, b)
        | HTm::FOut(b)
        | HTm::FNorm(b)
        | HTm::EnumSubsBottomUp(_, _, b) => htm_size_at_most(b, budget - 1)?,
        HTm::App(a, b)
        | HTm::Let(_, _, a, b)
        | HTm::HPair(a, b)
        | HTm::BoolBin(_, a, b)
        | HTm::FPair(a, b)
        | HTm::FAdd(a, b)
        | HTm::FMul(a, b)
        | HTm::TermEq(_, a, b)
        | HTm::TermSub(_, _, a, b)
        | HTm::BoundedForallSub {
            bound: a, pred: b, ..
        }
        | HTm::BoundedFindSub {
            bound: a, pred: b, ..
        }
        | HTm::BoundedTabulateSub {
            bound: a, body: b, ..
        } => {
            let r1 = htm_size_at_most(a, budget - 1)?;
            htm_size_at_most(b, r1)?
        }
        HTm::HCase(a, _, _, b, _, _, c)
        | HTm::FCase(a, _, _, b, _, _, c)
        | HTm::If(a, b, c)
        | HTm::FIter {
            scrut: a,
            step: b,
            bound: c,
            ..
        }
        | HTm::ListLookup {
            list: a,
            key: b,
            default: c,
            ..
        } => {
            let r1 = htm_size_at_most(a, budget - 1)?;
            let r2 = htm_size_at_most(b, r1)?;
            htm_size_at_most(c, r2)?
        }
        HTm::FMap { arg, branches, .. } => {
            let mut r = htm_size_at_most(arg, budget - 1)?;
            for (_, _, br) in branches {
                r = htm_size_at_most(br, r)?;
            }
            r
        }
        HTm::BoundedIndDP {
            bound,
            step_wit,
            reify_wit,
            check_valid,
            ..
        } => {
            let r1 = htm_size_at_most(bound, budget - 1)?;
            let r2 = htm_size_at_most(step_wit, r1)?;
            let r3 = htm_size_at_most(reify_wit, r2)?;
            htm_size_at_most(check_valid, r3)?
        }
    };
    Some(rem)
}

fn should_inline_let(var: &VarId, rhs: &HTm, body: &HTm) -> bool {
    if is_cheap_atom(rhs) {
        return true;
    }
    let uses = count_var_uses(var, body);
    if uses <= 1 {
        return true;
    }
    if matches!(
        rhs,
        HTm::Lam(_, _, _) | HTm::HPair(_, _) | HTm::HInl(_, _, _) | HTm::HInr(_, _, _)
    ) {
        return uses <= 2 && htm_size_at_most(rhs, 20).is_some();
    }
    false
}

fn alpha_var_eq(va: &VarId, vb: &VarId, env: &[(VarId, VarId)]) -> bool {
    for (ba, bb) in env.iter().rev() {
        if ba == va || bb == vb {
            return ba == va && bb == vb;
        }
    }
    va == vb
}

fn htm_alpha_eq_inner(a: &HTm, b: &HTm, env: &mut Vec<(VarId, VarId)>) -> bool {
    match (a, b) {
        (HTm::HUnit, HTm::HUnit) | (HTm::FUnit, HTm::FUnit) => true,
        (HTm::BoolLit(x), HTm::BoolLit(y)) => x == y,
        (HTm::Var(va, ta), HTm::Var(vb, tb)) => ta == tb && alpha_var_eq(va, vb, env),
        (HTm::Lam(va, ta, ba), HTm::Lam(vb, tb, bb)) => {
            if ta != tb {
                return false;
            }
            env.push((va.clone(), vb.clone()));
            let ok = htm_alpha_eq_inner(ba, bb, env);
            env.pop();
            ok
        }
        (HTm::App(fa, aa), HTm::App(fb, ab)) => {
            htm_alpha_eq_inner(fa, fb, env) && htm_alpha_eq_inner(aa, ab, env)
        }
        (HTm::Let(va, ta, ra, ba), HTm::Let(vb, tb, rb, bb)) => {
            if ta != tb || !htm_alpha_eq_inner(ra, rb, env) {
                return false;
            }
            env.push((va.clone(), vb.clone()));
            let ok = htm_alpha_eq_inner(ba, bb, env);
            env.pop();
            ok
        }
        (HTm::HPair(a1, a2), HTm::HPair(b1, b2)) | (HTm::FPair(a1, a2), HTm::FPair(b1, b2)) => {
            htm_alpha_eq_inner(a1, b1, env) && htm_alpha_eq_inner(a2, b2, env)
        }
        (HTm::HFst(x), HTm::HFst(y))
        | (HTm::HSnd(x), HTm::HSnd(y))
        | (HTm::BoolNot(x), HTm::BoolNot(y))
        | (HTm::FFst(x), HTm::FFst(y))
        | (HTm::FSnd(x), HTm::FSnd(y))
        | (HTm::FOut(x), HTm::FOut(y))
        | (HTm::FNorm(x), HTm::FNorm(y)) => htm_alpha_eq_inner(x, y, env),
        (HTm::HInl(ta1, tb1, x), HTm::HInl(ta2, tb2, y))
        | (HTm::HInr(ta1, tb1, x), HTm::HInr(ta2, tb2, y)) => {
            ta1 == ta2 && tb1 == tb2 && htm_alpha_eq_inner(x, y, env)
        }
        (HTm::FInl(ta1, tb1, x), HTm::FInl(ta2, tb2, y))
        | (HTm::FInr(ta1, tb1, x), HTm::FInr(ta2, tb2, y)) => {
            ta1 == ta2 && tb1 == tb2 && htm_alpha_eq_inner(x, y, env)
        }
        (
            HTm::HCase(sa, lva, lta, la, rva, rta, ra),
            HTm::HCase(sb, lvb, ltb, lb, rvb, rtb, rb),
        ) => {
            if lta != ltb || rta != rtb || !htm_alpha_eq_inner(sa, sb, env) {
                return false;
            }
            env.push((lva.clone(), lvb.clone()));
            let ok_l = htm_alpha_eq_inner(la, lb, env);
            env.pop();
            if !ok_l {
                return false;
            }
            env.push((rva.clone(), rvb.clone()));
            let ok_r = htm_alpha_eq_inner(ra, rb, env);
            env.pop();
            ok_r
        }
        (
            HTm::FCase(sa, lva, lta, la, rva, rta, ra),
            HTm::FCase(sb, lvb, ltb, lb, rvb, rtb, rb),
        ) => {
            if lta != ltb || rta != rtb || !htm_alpha_eq_inner(sa, sb, env) {
                return false;
            }
            env.push((lva.clone(), lvb.clone()));
            let ok_l = htm_alpha_eq_inner(la, lb, env);
            env.pop();
            if !ok_l {
                return false;
            }
            env.push((rva.clone(), rvb.clone()));
            let ok_r = htm_alpha_eq_inner(ra, rb, env);
            env.pop();
            ok_r
        }
        (HTm::HNil(ta), HTm::HNil(tb)) => ta == tb,
        (HTm::If(ca, ta, ea), HTm::If(cb, tb, eb)) => {
            htm_alpha_eq_inner(ca, cb, env)
                && htm_alpha_eq_inner(ta, tb, env)
                && htm_alpha_eq_inner(ea, eb, env)
        }
        (HTm::BoolBin(oa, a1, a2), HTm::BoolBin(ob, b1, b2)) => {
            oa == ob && htm_alpha_eq_inner(a1, b1, env) && htm_alpha_eq_inner(a2, b2, env)
        }
        (HTm::Absurd(ta, xa), HTm::Absurd(tb, xb)) => {
            ta == tb && htm_alpha_eq_inner(xa, xb, env)
        }
        (HTm::FConstVal(ta, va), HTm::FConstVal(tb, vb)) => ta == tb && va == vb,
        (HTm::FIn(fa, xa), HTm::FIn(fb, xb)) => fa == fb && htm_alpha_eq_inner(xa, xb, env),
        (
            HTm::FMap {
                func_ty: fa,
                alphas: aa,
                res_ty: ra,
                arg: arga,
                branches: ba,
            },
            HTm::FMap {
                func_ty: fb,
                alphas: ab,
                res_ty: rb,
                arg: argb,
                branches: bb,
            },
        ) => {
            if fa != fb
                || aa != ab
                || ra != rb
                || ba.len() != bb.len()
                || !htm_alpha_eq_inner(arga, argb, env)
            {
                return false;
            }
            for ((va, ta, bodya), (vb, tb, bodyb)) in ba.iter().zip(bb.iter()) {
                if ta != tb {
                    return false;
                }
                env.push((va.clone(), vb.clone()));
                let ok = htm_alpha_eq_inner(bodya, bodyb, env);
                env.pop();
                if !ok {
                    return false;
                }
            }
            true
        }
        (
            HTm::FIter {
                f_body: fa,
                target_ty: ta,
                scrut: sa,
                step_var: sva,
                step_ty: sta,
                step: stepa,
                bound: ba,
            },
            HTm::FIter {
                f_body: fb,
                target_ty: tb,
                scrut: sb,
                step_var: svb,
                step_ty: stb,
                step: stepb,
                bound: bb,
            },
        ) => {
            if fa != fb
                || ta != tb
                || sta != stb
                || !htm_alpha_eq_inner(sa, sb, env)
                || !htm_alpha_eq_inner(ba, bb, env)
            {
                return false;
            }
            env.push((sva.clone(), svb.clone()));
            let ok = htm_alpha_eq_inner(stepa, stepb, env);
            env.pop();
            ok
        }
        (HTm::FAdd(a1, a2), HTm::FAdd(b1, b2)) | (HTm::FMul(a1, a2), HTm::FMul(b1, b2)) => {
            htm_alpha_eq_inner(a1, b1, env) && htm_alpha_eq_inner(a2, b2, env)
        }
        (HTm::TermEq(ta, a1, a2), HTm::TermEq(tb, b1, b2)) => {
            ta == tb && htm_alpha_eq_inner(a1, b1, env) && htm_alpha_eq_inner(a2, b2, env)
        }
        (HTm::EnumSubsBottomUp(sa, ta, xa), HTm::EnumSubsBottomUp(sb, tb, xb)) => {
            sa == sb && ta == tb && htm_alpha_eq_inner(xa, xb, env)
        }
        (HTm::TermSub(sa, ta, a1, a2), HTm::TermSub(sb, tb, b1, b2)) => {
            sa == sb && ta == tb && htm_alpha_eq_inner(a1, b1, env) && htm_alpha_eq_inner(a2, b2, env)
        }
        (
            HTm::ListLookup {
                key_ty: ka,
                val_ty: va,
                list: la,
                key: kya,
                default: da,
            },
            HTm::ListLookup {
                key_ty: kb,
                val_ty: vb,
                list: lb,
                key: kyb,
                default: db,
            },
        ) => {
            ka == kb
                && va == vb
                && htm_alpha_eq_inner(la, lb, env)
                && htm_alpha_eq_inner(kya, kyb, env)
                && htm_alpha_eq_inner(da, db, env)
        }
        (
            HTm::BoundedForallSub {
                elem_ty: ea,
                bound_ty: bta,
                bound: ba,
                var: va,
                pred: pa,
            },
            HTm::BoundedForallSub {
                elem_ty: eb,
                bound_ty: btb,
                bound: bb,
                var: vb,
                pred: pb,
            },
        )
        | (
            HTm::BoundedFindSub {
                elem_ty: ea,
                bound_ty: bta,
                bound: ba,
                var: va,
                pred: pa,
            },
            HTm::BoundedFindSub {
                elem_ty: eb,
                bound_ty: btb,
                bound: bb,
                var: vb,
                pred: pb,
            },
        ) => {
            if ea != eb || bta != btb || !htm_alpha_eq_inner(ba, bb, env) {
                return false;
            }
            env.push((va.clone(), vb.clone()));
            let ok = htm_alpha_eq_inner(pa, pb, env);
            env.pop();
            ok
        }
        (
            HTm::BoundedTabulateSub {
                elem_ty: ea,
                bound_ty: bta,
                val_ty: vta,
                bound: ba,
                var: va,
                body: bodya,
            },
            HTm::BoundedTabulateSub {
                elem_ty: eb,
                bound_ty: btb,
                val_ty: vtb,
                bound: bb,
                var: vb,
                body: bodyb,
            },
        ) => {
            if ea != eb || bta != btb || vta != vtb || !htm_alpha_eq_inner(ba, bb, env) {
                return false;
            }
            env.push((va.clone(), vb.clone()));
            let ok = htm_alpha_eq_inner(bodya, bodyb, env);
            env.pop();
            ok
        }
        (
            HTm::BoundedIndDP {
                elem_ty: eta,
                bound_ty: bta,
                wit_ty: wta,
                bound: ba,
                x_var: xva,
                lookup_var: lva,
                step_wit: sa,
                cand_var: cva,
                reify_wit: ra,
                check_valid: va,
            },
            HTm::BoundedIndDP {
                elem_ty: etb,
                bound_ty: btb,
                wit_ty: wtb,
                bound: bb,
                x_var: xvb,
                lookup_var: lvb,
                step_wit: sb,
                cand_var: cvb,
                reify_wit: rb,
                check_valid: vb,
            },
        ) => {
            if eta != etb || bta != btb || wta != wtb || !htm_alpha_eq_inner(ba, bb, env) {
                return false;
            }
            env.push((xva.clone(), xvb.clone()));
            env.push((lva.clone(), lvb.clone()));
            let ok_step = htm_alpha_eq_inner(sa, sb, env);
            env.pop();
            if !ok_step {
                env.pop();
                return false;
            }
            env.push((cva.clone(), cvb.clone()));
            let ok_rest = htm_alpha_eq_inner(ra, rb, env) && htm_alpha_eq_inner(va, vb, env);
            env.pop();
            env.pop();
            ok_rest
        }
        _ => false,
    }
}

pub fn htm_alpha_eq(a: &HTm, b: &HTm) -> bool {
    if a == b {
        return true;
    }
    let mut env = Vec::new();
    htm_alpha_eq_inner(a, b, &mut env)
}

/// Normalize `HTm` via beta-reduction, pair/sum/conditional reductions, boolean laws,
/// and Unit erasure (`HTy::Unit` expressions collapse to `HUnit`).
pub fn simplify_htm(ng: &mut NameGen, tm: &HTm) -> HTm {
    let mut cur = tm.clone();
    for _ in 0..24 {
        let next = simp_pass(ng, &cur);
        if next == cur {
            return next;
        }
        cur = next;
    }
    cur
}

fn bind_case_arm(
    ng: &mut NameGen,
    var: &VarId,
    var_ty: &HTy,
    payload: &HTm,
    arm: &HTm,
) -> HTm {
    if should_inline_let(var, payload, arm) {
        subst_htm(ng, arm, var, payload)
    } else {
        HTm::Let(
            var.clone(),
            var_ty.clone(),
            Box::new(payload.clone()),
            Box::new(arm.clone()),
        )
    }
}

fn can_fuse_inj_pair(b1: &HTm, b2: &HTm, l1: &HTm, r1: &HTm) -> bool {
    match (b1, b2) {
        (HTm::HInl(_, _, _), HTm::HInr(_, _, _))
        | (HTm::HInr(_, _, _), HTm::HInl(_, _, _)) => true,
        (HTm::HInl(_, _, _), HTm::HInl(_, _, _)) => htm_size_at_most(l1, 24).is_some(),
        (HTm::HInr(_, _, _), HTm::HInr(_, _, _)) => htm_size_at_most(r1, 24).is_some(),
        _ => false,
    }
}

fn freshen_arm_binder(
    ng: &mut NameGen,
    var: VarId,
    var_ty: &HTy,
    body: HTm,
    avoid: &HashSet<VarId>,
) -> (VarId, HTm) {
    if avoid.contains(&var) {
        let fresh = ng.fresh(&var.hint);
        let new_body = subst_htm(ng, &body, &var, &HTm::Var(fresh.clone(), var_ty.clone()));
        (fresh, new_body)
    } else {
        (var, body)
    }
}

#[allow(clippy::too_many_arguments)]
fn fuse_inj_arm(
    ng: &mut NameGen,
    br: HTm,
    lv: &VarId,
    lt: &HTy,
    l1: &HTm,
    rv: &VarId,
    rt: &HTy,
    r1: &HTm,
) -> HTm {
    match br {
        HTm::HInl(_, _, a) => bind_case_arm(ng, lv, lt, &a, l1),
        HTm::HInr(_, _, b) => bind_case_arm(ng, rv, rt, &b, r1),
        other => other,
    }
}

fn simp_pass(ng: &mut NameGen, tm: &HTm) -> HTm {
    if infer_hty(tm) == HTy::Unit && !matches!(tm, HTm::HUnit) {
        return HTm::HUnit;
    }
    match tm {
        HTm::HUnit
        | HTm::HNil(_)
        | HTm::BoolLit(_)
        | HTm::Var(_, _)
        | HTm::FUnit
        | HTm::FConstVal(_, _) => tm.clone(),
        HTm::Lam(v, ty, body) => HTm::Lam(v.clone(), ty.clone(), Box::new(simp_pass(ng, body))),
        HTm::App(f, a) => {
            let f1 = simp_pass(ng, f);
            let a1 = simp_pass(ng, a);
            match f1 {
                HTm::Lam(v, dom, body) => {
                    if should_inline_let(&v, &a1, &body) {
                        subst_htm(ng, &body, &v, &a1)
                    } else {
                        HTm::Let(v, dom, Box::new(a1), body)
                    }
                }
                HTm::If(c, t, e) => {
                    if is_cheap_atom(&a1) {
                        HTm::If(
                            c,
                            Box::new(HTm::App(t, Box::new(a1.clone()))),
                            Box::new(HTm::App(e, Box::new(a1))),
                        )
                    } else {
                        let av = ng.fresh("app_arg");
                        let at = infer_hty(&a1);
                        let aref = HTm::Var(av.clone(), at.clone());
                        HTm::Let(
                            av,
                            at,
                            Box::new(a1),
                            Box::new(HTm::If(
                                c,
                                Box::new(HTm::App(t, Box::new(aref.clone()))),
                                Box::new(HTm::App(e, Box::new(aref))),
                            )),
                        )
                    }
                }
                HTm::HCase(s, lv, lt, l, rv, rt, r) => {
                    if is_cheap_atom(&a1) {
                        HTm::HCase(
                            s,
                            lv,
                            lt,
                            Box::new(HTm::App(l, Box::new(a1.clone()))),
                            rv,
                            rt,
                            Box::new(HTm::App(r, Box::new(a1))),
                        )
                    } else {
                        let av = ng.fresh("app_arg");
                        let at = infer_hty(&a1);
                        let aref = HTm::Var(av.clone(), at.clone());
                        HTm::Let(
                            av,
                            at,
                            Box::new(a1),
                            Box::new(HTm::HCase(
                                s,
                                lv,
                                lt,
                                Box::new(HTm::App(l, Box::new(aref.clone()))),
                                rv,
                                rt,
                                Box::new(HTm::App(r, Box::new(aref))),
                            )),
                        )
                    }
                }
                HTm::Let(v, vt, rhs, body) => {
                    HTm::Let(v, vt, rhs, Box::new(HTm::App(body, Box::new(a1))))
                }
                other => HTm::App(Box::new(other), Box::new(a1)),
            }
        }
        HTm::Let(v, ty, rhs, body) => {
            let r1 = simp_pass(ng, rhs);
            let b1 = simp_pass(ng, body);
            if should_inline_let(v, &r1, &b1) {
                return subst_htm(ng, &b1, v, &r1);
            }
            if let (HTy::Pair(ta, tb), HTm::HPair(a, b)) = (ty, &r1) {
                if !is_cheap_atom(a) || !is_cheap_atom(b) {
                    let va = ng.fresh(&format!("{}_fst", v.hint));
                    let vb = ng.fresh(&format!("{}_snd", v.hint));
                    let pair_vars = HTm::HPair(
                        Box::new(HTm::Var(va.clone(), (**ta).clone())),
                        Box::new(HTm::Var(vb.clone(), (**tb).clone())),
                    );
                    let b_split = subst_htm(ng, &b1, v, &pair_vars);
                    return HTm::Let(
                        va,
                        (**ta).clone(),
                        a.clone(),
                        Box::new(HTm::Let(vb, (**tb).clone(), b.clone(), Box::new(b_split))),
                    );
                }
            }
            if let (HTy::Arr(dom, cod), HTm::Lam(x, _, lam_body)) = (ty, &r1) {
                if let (HTy::Pair(ta, tb), HTm::HPair(a, b)) = (cod.as_ref(), lam_body.as_ref()) {
                    if !is_cheap_atom(a) || !is_cheap_atom(b) {
                        let fw = ng.fresh(&format!("{}_w", v.hint));
                        let fc = ng.fresh(&format!("{}_c", v.hint));
                        let z = ng.fresh(&format!("{}_z", x.hint));
                        let fw_ty = HTy::arr((**dom).clone(), (**ta).clone());
                        let fc_ty = HTy::arr((**dom).clone(), (**tb).clone());
                        let eta_pair = HTm::Lam(
                            z.clone(),
                            (**dom).clone(),
                            Box::new(HTm::HPair(
                                Box::new(HTm::App(
                                    Box::new(HTm::Var(fw.clone(), fw_ty.clone())),
                                    Box::new(HTm::Var(z.clone(), (**dom).clone())),
                                )),
                                Box::new(HTm::App(
                                    Box::new(HTm::Var(fc.clone(), fc_ty.clone())),
                                    Box::new(HTm::Var(z, (**dom).clone())),
                                )),
                            )),
                        );
                        let b_split = subst_htm(ng, &b1, v, &eta_pair);
                        return HTm::Let(
                            fw,
                            fw_ty,
                            Box::new(HTm::Lam(x.clone(), (**dom).clone(), a.clone())),
                            Box::new(HTm::Let(
                                fc,
                                fc_ty,
                                Box::new(HTm::Lam(x.clone(), (**dom).clone(), b.clone())),
                                Box::new(b_split),
                            )),
                        );
                    }
                }
            }
            HTm::Let(v.clone(), ty.clone(), Box::new(r1), Box::new(b1))
        }
        HTm::HPair(a, b) => HTm::HPair(Box::new(simp_pass(ng, a)), Box::new(simp_pass(ng, b))),
        HTm::HFst(p) => match simp_pass(ng, p) {
            HTm::HPair(a, _) => *a,
            HTm::If(c, t, e) => HTm::If(c, Box::new(HTm::HFst(t)), Box::new(HTm::HFst(e))),
            HTm::Let(v, vt, rhs, body) => {
                HTm::Let(v, vt, rhs, Box::new(HTm::HFst(body)))
            }
            HTm::HCase(s, lv, lt, l, rv, rt, r) => HTm::HCase(
                s,
                lv,
                lt,
                Box::new(HTm::HFst(l)),
                rv,
                rt,
                Box::new(HTm::HFst(r)),
            ),
            HTm::FCase(s, lv, lt, l, rv, rt, r) => HTm::FCase(
                s,
                lv,
                lt,
                Box::new(HTm::HFst(l)),
                rv,
                rt,
                Box::new(HTm::HFst(r)),
            ),
            other => HTm::HFst(Box::new(other)),
        },
        HTm::HSnd(p) => match simp_pass(ng, p) {
            HTm::HPair(_, b) => *b,
            HTm::If(c, t, e) => HTm::If(c, Box::new(HTm::HSnd(t)), Box::new(HTm::HSnd(e))),
            HTm::Let(v, vt, rhs, body) => {
                HTm::Let(v, vt, rhs, Box::new(HTm::HSnd(body)))
            }
            HTm::HCase(s, lv, lt, l, rv, rt, r) => HTm::HCase(
                s,
                lv,
                lt,
                Box::new(HTm::HSnd(l)),
                rv,
                rt,
                Box::new(HTm::HSnd(r)),
            ),
            HTm::FCase(s, lv, lt, l, rv, rt, r) => HTm::FCase(
                s,
                lv,
                lt,
                Box::new(HTm::HSnd(l)),
                rv,
                rt,
                Box::new(HTm::HSnd(r)),
            ),
            other => HTm::HSnd(Box::new(other)),
        },
        HTm::HInl(a, b, x) => HTm::HInl(a.clone(), b.clone(), Box::new(simp_pass(ng, x))),
        HTm::HInr(a, b, x) => HTm::HInr(a.clone(), b.clone(), Box::new(simp_pass(ng, x))),
        HTm::HCase(s, lv, lt, l, rv, rt, r) => {
            let s1 = simp_pass(ng, s);
            match s1 {
                HTm::HInl(_, _, v) => {
                    let l1 = simp_pass(ng, l);
                    bind_case_arm(ng, lv, lt, &v, &l1)
                }
                HTm::HInr(_, _, v) => {
                    let r1 = simp_pass(ng, r);
                    bind_case_arm(ng, rv, rt, &v, &r1)
                }
                other => {
                    let l1 = simp_pass(ng, l);
                    let r1 = simp_pass(ng, r);
                    if let HTy::Sum(ta, tb) = infer_hty(&other) {
                        if *ta == *lt
                            && *tb == *rt
                            && matches!(&l1, HTm::HInl(_, _, x) if matches!(x.as_ref(), HTm::Var(v, _) if v == lv))
                            && matches!(&r1, HTm::HInr(_, _, y) if matches!(y.as_ref(), HTm::Var(v, _) if v == rv))
                        {
                            return other;
                        }
                    }
                    let compute_outer_fvs = || {
                        let mut fvs = HashSet::new();
                        let mut bl = HashSet::new();
                        bl.insert(lv.clone());
                        free_vars_htm(&l1, &bl, &mut fvs);
                        let mut br = HashSet::new();
                        br.insert(rv.clone());
                        free_vars_htm(&r1, &br, &mut fvs);
                        fvs
                    };
                    match other {
                        HTm::FCase(is, ilv, ilt, il, irv, irt, ir)
                            if can_fuse_inj_pair(&il, &ir, &l1, &r1) =>
                        {
                            let avoid = compute_outer_fvs();
                            let lt_b = HTy::Base(ilt.clone());
                            let rt_b = HTy::Base(irt.clone());
                            let (ilv_c, il_c) = freshen_arm_binder(ng, ilv, &lt_b, *il, &avoid);
                            let (irv_c, ir_c) = freshen_arm_binder(ng, irv, &rt_b, *ir, &avoid);
                            let new_il = fuse_inj_arm(ng, il_c, lv, lt, &l1, rv, rt, &r1);
                            let new_ir = fuse_inj_arm(ng, ir_c, lv, lt, &l1, rv, rt, &r1);
                            HTm::FCase(
                                is,
                                ilv_c,
                                ilt,
                                Box::new(new_il),
                                irv_c,
                                irt,
                                Box::new(new_ir),
                            )
                        }
                        HTm::HCase(is, ilv, ilt, il, irv, irt, ir)
                            if can_fuse_inj_pair(&il, &ir, &l1, &r1) =>
                        {
                            let avoid = compute_outer_fvs();
                            let (ilv_c, il_c) = freshen_arm_binder(ng, ilv, &ilt, *il, &avoid);
                            let (irv_c, ir_c) = freshen_arm_binder(ng, irv, &irt, *ir, &avoid);
                            let new_il = fuse_inj_arm(ng, il_c, lv, lt, &l1, rv, rt, &r1);
                            let new_ir = fuse_inj_arm(ng, ir_c, lv, lt, &l1, rv, rt, &r1);
                            HTm::HCase(
                                is,
                                ilv_c,
                                ilt,
                                Box::new(new_il),
                                irv_c,
                                irt,
                                Box::new(new_ir),
                            )
                        }
                        HTm::If(ic, it, ie) if can_fuse_inj_pair(&it, &ie, &l1, &r1) => {
                            let new_it = fuse_inj_arm(ng, *it, lv, lt, &l1, rv, rt, &r1);
                            let new_ie = fuse_inj_arm(ng, *ie, lv, lt, &l1, rv, rt, &r1);
                            HTm::If(ic, Box::new(new_it), Box::new(new_ie))
                        }
                        other => HTm::HCase(
                            Box::new(other),
                            lv.clone(),
                            lt.clone(),
                            Box::new(l1),
                            rv.clone(),
                            rt.clone(),
                            Box::new(r1),
                        ),
                    }
                }
            }
        }
        HTm::If(c, t, e) => {
            let c1 = simp_pass(ng, c);
            match c1 {
                HTm::BoolLit(true) => simp_pass(ng, t),
                HTm::BoolLit(false) => simp_pass(ng, e),
                _ => {
                    let t1 = simp_pass(ng, t);
                    let e1 = simp_pass(ng, e);
                    if htm_alpha_eq(&t1, &e1) {
                        t1
                    } else if (&t1, &e1) == (&HTm::BoolLit(true), &HTm::BoolLit(false)) {
                        c1
                    } else if (&t1, &e1) == (&HTm::BoolLit(false), &HTm::BoolLit(true)) {
                        HTm::BoolNot(Box::new(c1))
                    } else if let HTm::BoolNot(inner_c) = c1 {
                        HTm::If(inner_c, Box::new(e1), Box::new(t1))
                    } else {
                        HTm::If(Box::new(c1), Box::new(t1), Box::new(e1))
                    }
                }
            }
        }
        HTm::BoolBin(op, a, b) => {
            let a1 = simp_pass(ng, a);
            let b1 = simp_pass(ng, b);
            match (op, &a1, &b1) {
                (BoolOp::And, HTm::BoolLit(true), _) => b1,
                (BoolOp::And, _, HTm::BoolLit(true)) => a1,
                (BoolOp::And, HTm::BoolLit(false), _) | (BoolOp::And, _, HTm::BoolLit(false)) => {
                    HTm::BoolLit(false)
                }
                (BoolOp::Or, HTm::BoolLit(false), _) => b1,
                (BoolOp::Or, _, HTm::BoolLit(false)) => a1,
                (BoolOp::Or, HTm::BoolLit(true), _) | (BoolOp::Or, _, HTm::BoolLit(true)) => {
                    HTm::BoolLit(true)
                }
                (BoolOp::Imp, HTm::BoolLit(false), _) | (BoolOp::Imp, _, HTm::BoolLit(true)) => {
                    HTm::BoolLit(true)
                }
                (BoolOp::Imp, HTm::BoolLit(true), _) => b1,
                (BoolOp::Imp, _, HTm::BoolLit(false)) => HTm::BoolNot(Box::new(a1)),
                (BoolOp::Imp, _, _) if htm_alpha_eq(&a1, &b1) => HTm::BoolLit(true),
                (BoolOp::And, _, _) | (BoolOp::Or, _, _) if htm_alpha_eq(&a1, &b1) => a1,
                _ => HTm::BoolBin(*op, Box::new(a1), Box::new(b1)),
            }
        }
        HTm::BoolNot(x) => match simp_pass(ng, x) {
            HTm::BoolLit(b) => HTm::BoolLit(!b),
            HTm::BoolNot(inner) => *inner,
            other => HTm::BoolNot(Box::new(other)),
        },
        HTm::Absurd(t, x) => HTm::Absurd(t.clone(), Box::new(simp_pass(ng, x))),
        HTm::FPair(a, b) => HTm::FPair(Box::new(simp_pass(ng, a)), Box::new(simp_pass(ng, b))),
        HTm::FFst(x) => match simp_pass(ng, x) {
            HTm::FPair(a, _) => *a,
            HTm::If(c, t, e) => HTm::If(c, Box::new(HTm::FFst(t)), Box::new(HTm::FFst(e))),
            HTm::Let(v, vt, rhs, body) => HTm::Let(v, vt, rhs, Box::new(HTm::FFst(body))),
            HTm::HCase(s, lv, lt, l, rv, rt, r) => HTm::HCase(
                s,
                lv,
                lt,
                Box::new(HTm::FFst(l)),
                rv,
                rt,
                Box::new(HTm::FFst(r)),
            ),
            HTm::FCase(s, lv, lt, l, rv, rt, r) => HTm::FCase(
                s,
                lv,
                lt,
                Box::new(HTm::FFst(l)),
                rv,
                rt,
                Box::new(HTm::FFst(r)),
            ),
            other => HTm::FFst(Box::new(other)),
        },
        HTm::FSnd(x) => match simp_pass(ng, x) {
            HTm::FPair(_, b) => *b,
            HTm::If(c, t, e) => HTm::If(c, Box::new(HTm::FSnd(t)), Box::new(HTm::FSnd(e))),
            HTm::Let(v, vt, rhs, body) => HTm::Let(v, vt, rhs, Box::new(HTm::FSnd(body))),
            HTm::HCase(s, lv, lt, l, rv, rt, r) => HTm::HCase(
                s,
                lv,
                lt,
                Box::new(HTm::FSnd(l)),
                rv,
                rt,
                Box::new(HTm::FSnd(r)),
            ),
            HTm::FCase(s, lv, lt, l, rv, rt, r) => HTm::FCase(
                s,
                lv,
                lt,
                Box::new(HTm::FSnd(l)),
                rv,
                rt,
                Box::new(HTm::FSnd(r)),
            ),
            other => HTm::FSnd(Box::new(other)),
        },
        HTm::FInl(a, b, x) => HTm::FInl(a.clone(), b.clone(), Box::new(simp_pass(ng, x))),
        HTm::FInr(a, b, x) => HTm::FInr(a.clone(), b.clone(), Box::new(simp_pass(ng, x))),
        HTm::FCase(s, lv, lt, l, rv, rt, r) => match simp_pass(ng, s) {
            HTm::FInl(_, _, a) => {
                let l1 = simp_pass(ng, l);
                if should_inline_let(lv, &a, &l1) {
                    subst_htm(ng, &l1, lv, &a)
                } else {
                    HTm::Let(lv.clone(), HTy::Base(lt.clone()), a, Box::new(l1))
                }
            }
            HTm::FInr(_, _, b) => {
                let r1 = simp_pass(ng, r);
                if should_inline_let(rv, &b, &r1) {
                    subst_htm(ng, &r1, rv, &b)
                } else {
                    HTm::Let(rv.clone(), HTy::Base(rt.clone()), b, Box::new(r1))
                }
            }
            other => {
                let l1 = simp_pass(ng, l);
                let r1 = simp_pass(ng, r);
                if infer_hty(&other) == HTy::Base(Ty::sum(lt.clone(), rt.clone()))
                    && matches!(&l1, HTm::FInl(a, b, x) if a == lt && b == rt && matches!(x.as_ref(), HTm::Var(v, _) if v == lv))
                    && matches!(&r1, HTm::FInr(a, b, y) if a == lt && b == rt && matches!(y.as_ref(), HTm::Var(v, _) if v == rv))
                {
                    return other;
                }
                HTm::FCase(
                    Box::new(other),
                    lv.clone(),
                    lt.clone(),
                    Box::new(l1),
                    rv.clone(),
                    rt.clone(),
                    Box::new(r1),
                )
            }
        },
        HTm::FIn(f, x) => HTm::FIn(f.clone(), Box::new(simp_pass(ng, x))),
        HTm::FOut(x) => match simp_pass(ng, x) {
            HTm::FIn(_, v) => *v,
            other => HTm::FOut(Box::new(other)),
        },
        HTm::FMap {
            func_ty,
            alphas,
            res_ty,
            arg,
            branches,
        } => HTm::FMap {
            func_ty: func_ty.clone(),
            alphas: alphas.clone(),
            res_ty: res_ty.clone(),
            arg: Box::new(simp_pass(ng, arg)),
            branches: branches
                .iter()
                .map(|(bv, bt, b)| (bv.clone(), bt.clone(), simp_pass(ng, b)))
                .collect(),
        },
        HTm::FIter {
            f_body,
            target_ty,
            scrut,
            step_var,
            step_ty,
            step,
            bound,
        } => HTm::FIter {
            f_body: f_body.clone(),
            target_ty: target_ty.clone(),
            scrut: Box::new(simp_pass(ng, scrut)),
            step_var: step_var.clone(),
            step_ty: step_ty.clone(),
            step: Box::new(simp_pass(ng, step)),
            bound: Box::new(simp_pass(ng, bound)),
        },
        HTm::FAdd(a, b) => HTm::FAdd(Box::new(simp_pass(ng, a)), Box::new(simp_pass(ng, b))),
        HTm::FMul(a, b) => HTm::FMul(Box::new(simp_pass(ng, a)), Box::new(simp_pass(ng, b))),
        HTm::FNorm(x) => HTm::FNorm(Box::new(simp_pass(ng, x))),
        HTm::TermEq(t, a, b) => {
            let a1 = simp_pass(ng, a);
            let b1 = simp_pass(ng, b);
            if htm_alpha_eq(&a1, &b1) {
                HTm::BoolLit(true)
            } else {
                HTm::TermEq(t.clone(), Box::new(a1), Box::new(b1))
            }
        }
        HTm::TermSub(s, t, a, b) => {
            let a1 = simp_pass(ng, a);
            let b1 = simp_pass(ng, b);
            if s == t && htm_alpha_eq(&a1, &b1) {
                HTm::BoolLit(true)
            } else {
                HTm::TermSub(s.clone(), t.clone(), Box::new(a1), Box::new(b1))
            }
        }
        HTm::EnumSubsBottomUp(s, t, x) => {
            HTm::EnumSubsBottomUp(s.clone(), t.clone(), Box::new(simp_pass(ng, x)))
        }
        HTm::ListLookup {
            key_ty,
            val_ty,
            list,
            key,
            default,
        } => HTm::ListLookup {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            list: Box::new(simp_pass(ng, list)),
            key: Box::new(simp_pass(ng, key)),
            default: Box::new(simp_pass(ng, default)),
        },
        HTm::BoundedForallSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => HTm::BoundedForallSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            bound: Box::new(simp_pass(ng, bound)),
            var: var.clone(),
            pred: Box::new(simp_pass(ng, pred)),
        },
        HTm::BoundedFindSub {
            elem_ty,
            bound_ty,
            bound,
            var,
            pred,
        } => HTm::BoundedFindSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            bound: Box::new(simp_pass(ng, bound)),
            var: var.clone(),
            pred: Box::new(simp_pass(ng, pred)),
        },
        HTm::BoundedTabulateSub {
            elem_ty,
            bound_ty,
            val_ty,
            bound,
            var,
            body,
        } => HTm::BoundedTabulateSub {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            val_ty: val_ty.clone(),
            bound: Box::new(simp_pass(ng, bound)),
            var: var.clone(),
            body: Box::new(simp_pass(ng, body)),
        },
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
        } => HTm::BoundedIndDP {
            elem_ty: elem_ty.clone(),
            bound_ty: bound_ty.clone(),
            wit_ty: wit_ty.clone(),
            bound: Box::new(simp_pass(ng, bound)),
            x_var: x_var.clone(),
            lookup_var: lookup_var.clone(),
            step_wit: Box::new(simp_pass(ng, step_wit)),
            cand_var: cand_var.clone(),
            reify_wit: Box::new(simp_pass(ng, reify_wit)),
            check_valid: Box::new(simp_pass(ng, check_valid)),
        },
    }
}

/// Human-readable pretty printer for `HTm` (`--target ir`).
pub fn print_htm(tm: &HTm) -> String {
    let mut out = String::new();
    fmt_htm(tm, 0, &mut out);
    out
}

fn pad(indent: usize, out: &mut String) {
    for _ in 0..indent {
        out.push_str("  ");
    }
}

fn fmt_htm(tm: &HTm, indent: usize, out: &mut String) {
    match tm {
        HTm::HUnit => out.push_str("()"),
        HTm::HNil(_) => out.push_str("[]"),
        HTm::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        HTm::Var(v, _) => out.push_str(&v.to_string()),
        HTm::Lam(v, ty, body) => {
            out.push_str(&format!("fun ({} : {}) =>\n", v, ty));
            pad(indent + 1, out);
            fmt_htm(body, indent + 1, out);
        }
        HTm::App(f, a) => {
            out.push('(');
            fmt_htm(f, indent, out);
            out.push(' ');
            fmt_htm(a, indent, out);
            out.push(')');
        }
        HTm::Let(v, ty, rhs, body) => {
            out.push_str(&format!("let {} : {} = ", v, ty));
            fmt_htm(rhs, indent, out);
            out.push_str(" in\n");
            pad(indent, out);
            fmt_htm(body, indent, out);
        }
        HTm::HPair(a, b) => {
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(", ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::HFst(x) => {
            out.push_str("fst(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::HSnd(x) => {
            out.push_str("snd(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::HInl(_, _, x) => {
            out.push_str("inl(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::HInr(_, _, x) => {
            out.push_str("inr(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::HCase(s, lv, _, l, rv, _, r) | HTm::FCase(s, lv, _, l, rv, _, r) => {
            out.push_str("case ");
            fmt_htm(s, indent, out);
            out.push_str(" of\n");
            pad(indent + 1, out);
            out.push_str(&format!("| inl {} => ", lv));
            fmt_htm(l, indent + 2, out);
            out.push('\n');
            pad(indent + 1, out);
            out.push_str(&format!("| inr {} => ", rv));
            fmt_htm(r, indent + 2, out);
        }
        HTm::If(c, t, e) => {
            out.push_str("if ");
            fmt_htm(c, indent, out);
            out.push_str(" then\n");
            pad(indent + 1, out);
            fmt_htm(t, indent + 1, out);
            out.push('\n');
            pad(indent, out);
            out.push_str("else\n");
            pad(indent + 1, out);
            fmt_htm(e, indent + 1, out);
        }
        HTm::BoolBin(op, a, b) => {
            let sym = match op {
                BoolOp::And => "&&",
                BoolOp::Or => "||",
                BoolOp::Imp => "=>",
            };
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(&format!(" {} ", sym));
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::BoolNot(x) => {
            out.push('!');
            fmt_htm(x, indent, out);
        }
        HTm::Absurd(t, x) => {
            out.push_str(&format!("absurd[{}](", t));
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FUnit => out.push_str("unit"),
        HTm::FConstVal(_, val) => out.push_str(&val_bool_str(val)),
        HTm::FPair(a, b) => {
            out.push_str("pair(");
            fmt_htm(a, indent, out);
            out.push_str(", ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::FFst(x) => {
            out.push_str("fst_base(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FSnd(x) => {
            out.push_str("snd_base(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FInl(_, _, x) => {
            out.push_str("inl_base(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FInr(_, _, x) => {
            out.push_str("inr_base(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FIn(_, x) => {
            out.push_str("in(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FOut(x) => {
            out.push_str("out(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::FMap {
            func_ty,
            arg,
            branches,
            ..
        } => {
            out.push_str(&format!("map[{}](", func_ty));
            fmt_htm(arg, indent, out);
            for (bv, _, b) in branches {
                out.push_str(&format!(", {} => ", bv));
                fmt_htm(b, indent, out);
            }
            out.push(')');
        }
        HTm::FIter {
            target_ty,
            scrut,
            step_var,
            step,
            bound,
            ..
        } => {
            out.push_str(&format!("iter[{}](", target_ty));
            fmt_htm(scrut, indent, out);
            out.push_str(&format!(", {} => ", step_var));
            fmt_htm(step, indent, out);
            out.push_str(", ");
            fmt_htm(bound, indent, out);
            out.push(')');
        }
        HTm::FAdd(a, b) => {
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(" + ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::FMul(a, b) => {
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(" * ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::FNorm(x) => {
            out.push('|');
            fmt_htm(x, indent, out);
            out.push('|');
        }
        HTm::TermEq(_, a, b) => {
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(" == ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::TermSub(_, _, a, b) => {
            out.push('(');
            fmt_htm(a, indent, out);
            out.push_str(" <=_sub ");
            fmt_htm(b, indent, out);
            out.push(')');
        }
        HTm::EnumSubsBottomUp(_, _, x) => {
            out.push_str("enum_subs_bu(");
            fmt_htm(x, indent, out);
            out.push(')');
        }
        HTm::ListLookup {
            list, key, default, ..
        } => {
            out.push_str("lookup(");
            fmt_htm(list, indent, out);
            out.push_str(", ");
            fmt_htm(key, indent, out);
            out.push_str(", ");
            fmt_htm(default, indent, out);
            out.push(')');
        }
        HTm::BoundedForallSub {
            elem_ty,
            bound,
            var,
            pred,
            ..
        } => {
            out.push_str(&format!("bforall ({} : {} <= ", var, elem_ty));
            fmt_htm(bound, indent, out);
            out.push_str("). ");
            fmt_htm(pred, indent, out);
        }
        HTm::BoundedFindSub {
            elem_ty,
            bound,
            var,
            pred,
            ..
        } => {
            out.push_str(&format!("bfind ({} : {} <= ", var, elem_ty));
            fmt_htm(bound, indent, out);
            out.push_str("). ");
            fmt_htm(pred, indent, out);
        }
        HTm::BoundedTabulateSub {
            elem_ty,
            bound,
            var,
            body,
            ..
        } => {
            out.push_str(&format!("btabulate ({} : {} <= ", var, elem_ty));
            fmt_htm(bound, indent, out);
            out.push_str("). ");
            fmt_htm(body, indent, out);
        }
        HTm::BoundedIndDP {
            elem_ty,
            bound,
            x_var,
            lookup_var,
            step_wit,
            cand_var,
            reify_wit,
            check_valid,
            ..
        } => {
            out.push_str(&format!("bounded_ind_dp ({} : {} <= ", x_var, elem_ty));
            fmt_htm(bound, indent, out);
            out.push_str(") {\n");
            pad(indent + 1, out);
            out.push_str(&format!("step {} => ", lookup_var));
            fmt_htm(step_wit, indent + 2, out);
            out.push('\n');
            pad(indent + 1, out);
            out.push_str(&format!("reify {} => ", cand_var));
            fmt_htm(reify_wit, indent + 2, out);
            out.push('\n');
            pad(indent + 1, out);
            out.push_str(&format!("valid {} => ", cand_var));
            fmt_htm(check_valid, indent + 2, out);
            out.push('\n');
            pad(indent, out);
            out.push('}');
        }
    }
}
