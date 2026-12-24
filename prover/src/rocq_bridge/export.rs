//! Proof-certificate export and live `coqc` verification bridge (`KernelChecker.v`).

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::kernel::footprint::{Footprint, IndTier, Mode};
use crate::kernel::formulas::KFm;
use crate::kernel::proof::{check_module, KAxiom, KProof, KThmEntry, KernelError};
use crate::kernel::terms::KTm;
use crate::kernel::types::Ty;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TyKey {
    Zero,
    One,
    Var(usize),
    Sum(usize, usize),
    Prod(usize, usize),
    Mu(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KTmKey {
    Var(usize),
    Absurd(usize, usize),
    Unit,
    Pair(usize, usize),
    Fst(usize),
    Snd(usize),
    Inl(usize, usize, usize),
    Inr(usize, usize, usize),
    Case(usize, usize, usize),
    In(usize, usize),
    Out(usize),
    Map {
        func_ty: usize,
        alphas: Vec<usize>,
        arg: usize,
        branches: Vec<usize>,
    },
    Norm(usize),
    Add(usize, usize),
    Mul(usize, usize),
    Iter {
        f_body: usize,
        target_ty: usize,
        scrut: usize,
        step: usize,
        bound: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KFmKey {
    Bot,
    Top,
    Eq(usize, usize, usize),
    Sub(usize, usize, usize, usize),
    And(usize, usize),
    Or(usize, usize),
    Imp(usize, usize),
    Forall(usize, usize),
    Exists(usize, usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KAxiomKey {
    D1Zero(usize),
    D1One(usize),
    D2Fst(usize, usize),
    D2Snd(usize, usize),
    D2Eta(usize),
    D3BetaL(usize, usize, usize, usize),
    D3BetaR(usize, usize, usize, usize),
    D3Disj(usize, usize),
    D3Exhaust(usize),
    D4Beta(usize, usize),
    D4Eta(usize),
    D5Var(Vec<usize>, Vec<usize>, usize, usize),
    D5One(Vec<usize>, Vec<usize>),
    D5Prod(usize, usize, Vec<usize>, Vec<usize>, usize, usize),
    D5SumL(usize, usize, Vec<usize>, Vec<usize>, usize),
    D5SumR(usize, usize, Vec<usize>, Vec<usize>, usize),
    D5Mu(usize, Vec<usize>, Vec<usize>, usize),
    S1(usize),
    S2(usize, usize, usize),
    S3L(usize, usize, usize),
    S3R(usize, usize, usize),
    S4(usize, usize, usize),
    S5Trans(usize, usize, usize),
    S5NormMono(usize, usize),
    N1AddZero(usize),
    N1AddSucc(usize, usize),
    N1MulZero(usize),
    N1MulSucc(usize, usize),
    N2Unit,
    N2Pair(usize, usize),
    N2Inl(usize, usize),
    N2Inr(usize, usize),
    N2In(usize, usize),
    I1(usize, usize, usize, usize, usize),
    SubInd(Mode, usize, usize, usize),
    Si2Ind(usize, usize, usize, usize),
    ISi2Ind(usize, usize, usize, usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KProofKey {
    Ax(KAxiomKey),
    Hyp(usize),
    Lemma(usize, Vec<usize>),
    TopI,
    BotE(usize, usize),
    AndI(usize, usize),
    AndE1(usize),
    AndE2(usize),
    OrI1(usize, usize),
    OrI2(usize, usize),
    OrE(usize, usize, usize),
    ImpI(usize, usize),
    ImpE(usize, usize),
    ForallI(usize, usize),
    ForallE(usize, usize),
    ExistsI(usize, usize, usize, usize),
    ExistsE(usize, usize, usize),
    EqI(usize),
    EqE(usize, usize, usize),
    Lem(usize),
}

struct RocqDag {
    ty_nodes: Vec<TyKey>,
    ty_map: HashMap<TyKey, usize>,
    ty_ptr: HashMap<*const Ty, usize>,
    ty_refs: Vec<usize>,
    ty_weight: Vec<usize>,

    tm_nodes: Vec<KTmKey>,
    tm_map: HashMap<KTmKey, usize>,
    tm_ptr: HashMap<*const KTm, usize>,
    tm_refs: Vec<usize>,
    tm_weight: Vec<usize>,

    fm_nodes: Vec<KFmKey>,
    fm_map: HashMap<KFmKey, usize>,
    fm_ptr: HashMap<*const KFm, usize>,
    fm_refs: Vec<usize>,
    fm_weight: Vec<usize>,

    pf_nodes: Vec<KProofKey>,
    pf_map: HashMap<KProofKey, usize>,
    pf_ptr: HashMap<*const KProof, usize>,
    pf_refs: Vec<usize>,
    pf_weight: Vec<usize>,
}

impl RocqDag {
    fn new() -> Self {
        Self {
            ty_nodes: Vec::new(),
            ty_map: HashMap::new(),
            ty_ptr: HashMap::new(),
            ty_refs: Vec::new(),
            ty_weight: Vec::new(),
            tm_nodes: Vec::new(),
            tm_map: HashMap::new(),
            tm_ptr: HashMap::new(),
            tm_refs: Vec::new(),
            tm_weight: Vec::new(),
            fm_nodes: Vec::new(),
            fm_map: HashMap::new(),
            fm_ptr: HashMap::new(),
            fm_refs: Vec::new(),
            fm_weight: Vec::new(),
            pf_nodes: Vec::new(),
            pf_map: HashMap::new(),
            pf_ptr: HashMap::new(),
            pf_refs: Vec::new(),
            pf_weight: Vec::new(),
        }
    }

    fn intern_ty(&mut self, ty: &Ty) -> usize {
        let ptr = ty as *const Ty;
        if let Some(&id) = self.ty_ptr.get(&ptr) {
            return id;
        }
        let key = match ty {
            Ty::Zero => TyKey::Zero,
            Ty::One => TyKey::One,
            Ty::Var(n) => TyKey::Var(*n),
            Ty::Sum(a, b) => {
                let ia = self.intern_ty(a);
                let ib = self.intern_ty(b);
                TyKey::Sum(ia, ib)
            }
            Ty::Prod(a, b) => {
                let ia = self.intern_ty(a);
                let ib = self.intern_ty(b);
                TyKey::Prod(ia, ib)
            }
            Ty::Mu(body) => {
                let ib = self.intern_ty(body);
                TyKey::Mu(ib)
            }
        };
        let id = if let Some(&existing) = self.ty_map.get(&key) {
            existing
        } else {
            let w = match &key {
                TyKey::Zero | TyKey::One | TyKey::Var(_) => 1usize,
                TyKey::Sum(a, b) | TyKey::Prod(a, b) => 1usize
                    .saturating_add(self.ty_weight[*a])
                    .saturating_add(self.ty_weight[*b]),
                TyKey::Mu(b) => 1usize.saturating_add(self.ty_weight[*b]),
            };
            let new_id = self.ty_nodes.len();
            self.ty_nodes.push(key.clone());
            self.ty_map.insert(key, new_id);
            self.ty_refs.push(0);
            self.ty_weight.push(w);
            new_id
        };
        self.ty_ptr.insert(ptr, id);
        id
    }

    fn intern_tm(&mut self, tm: &KTm) -> usize {
        let ptr = tm as *const KTm;
        if let Some(&id) = self.tm_ptr.get(&ptr) {
            return id;
        }
        let key = match tm {
            KTm::Var(n) => KTmKey::Var(*n),
            KTm::Absurd(s, r) => {
                let is = self.intern_ty(s);
                let ir = self.intern_tm(r);
                KTmKey::Absurd(is, ir)
            }
            KTm::Unit => KTmKey::Unit,
            KTm::Pair(a, b) => {
                let ia = self.intern_tm(a);
                let ib = self.intern_tm(b);
                KTmKey::Pair(ia, ib)
            }
            KTm::Fst(r) => KTmKey::Fst(self.intern_tm(r)),
            KTm::Snd(r) => KTmKey::Snd(self.intern_tm(r)),
            KTm::Inl(s, t, r) => {
                let is = self.intern_ty(s);
                let it = self.intern_ty(t);
                let ir = self.intern_tm(r);
                KTmKey::Inl(is, it, ir)
            }
            KTm::Inr(s, t, r) => {
                let is = self.intern_ty(s);
                let it = self.intern_ty(t);
                let ir = self.intern_tm(r);
                KTmKey::Inr(is, it, ir)
            }
            KTm::Case(r, u, v) => {
                let ir = self.intern_tm(r);
                let iu = self.intern_tm(u);
                let iv = self.intern_tm(v);
                KTmKey::Case(ir, iu, iv)
            }
            KTm::In(f, r) => {
                let if_id = self.intern_ty(f);
                let ir = self.intern_tm(r);
                KTmKey::In(if_id, ir)
            }
            KTm::Out(r) => KTmKey::Out(self.intern_tm(r)),
            KTm::Map {
                func_ty,
                alphas,
                arg,
                branches,
            } => {
                let ft = self.intern_ty(func_ty);
                let als: Vec<usize> = alphas.iter().map(|a| self.intern_ty(a)).collect();
                let ar = self.intern_tm(arg);
                let brs: Vec<usize> = branches.iter().map(|b| self.intern_tm(b)).collect();
                KTmKey::Map {
                    func_ty: ft,
                    alphas: als,
                    arg: ar,
                    branches: brs,
                }
            }
            KTm::Norm(r) => KTmKey::Norm(self.intern_tm(r)),
            KTm::Add(a, b) => {
                let ia = self.intern_tm(a);
                let ib = self.intern_tm(b);
                KTmKey::Add(ia, ib)
            }
            KTm::Mul(a, b) => {
                let ia = self.intern_tm(a);
                let ib = self.intern_tm(b);
                KTmKey::Mul(ia, ib)
            }
            KTm::Iter {
                f_body,
                target_ty,
                scrut,
                step,
                bound,
            } => {
                let fb = self.intern_ty(f_body);
                let tt = self.intern_ty(target_ty);
                let sc = self.intern_tm(scrut);
                let st = self.intern_tm(step);
                let bn = self.intern_tm(bound);
                KTmKey::Iter {
                    f_body: fb,
                    target_ty: tt,
                    scrut: sc,
                    step: st,
                    bound: bn,
                }
            }
        };
        let id = if let Some(&existing) = self.tm_map.get(&key) {
            existing
        } else {
            let w = match &key {
                KTmKey::Var(_) | KTmKey::Unit => 1usize,
                KTmKey::Absurd(s, r) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.tm_weight[*r]),
                KTmKey::Pair(a, b) | KTmKey::Add(a, b) | KTmKey::Mul(a, b) => 1usize
                    .saturating_add(self.tm_weight[*a])
                    .saturating_add(self.tm_weight[*b]),
                KTmKey::Fst(r) | KTmKey::Snd(r) | KTmKey::Out(r) | KTmKey::Norm(r) => {
                    1usize.saturating_add(self.tm_weight[*r])
                }
                KTmKey::Inl(s, t, r) | KTmKey::Inr(s, t, r) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.ty_weight[*t])
                    .saturating_add(self.tm_weight[*r]),
                KTmKey::Case(r, u, v) => 1usize
                    .saturating_add(self.tm_weight[*r])
                    .saturating_add(self.tm_weight[*u])
                    .saturating_add(self.tm_weight[*v]),
                KTmKey::In(f, r) => 1usize
                    .saturating_add(self.ty_weight[*f])
                    .saturating_add(self.tm_weight[*r]),
                KTmKey::Map {
                    func_ty,
                    alphas,
                    arg,
                    branches,
                } => {
                    let mut acc = 1usize
                        .saturating_add(self.ty_weight[*func_ty])
                        .saturating_add(self.tm_weight[*arg]);
                    for &a in alphas {
                        acc = acc.saturating_add(self.ty_weight[a]);
                    }
                    for &b in branches {
                        acc = acc.saturating_add(self.tm_weight[b]);
                    }
                    acc
                }
                KTmKey::Iter {
                    f_body,
                    target_ty,
                    scrut,
                    step,
                    bound,
                } => 1usize
                    .saturating_add(self.ty_weight[*f_body])
                    .saturating_add(self.ty_weight[*target_ty])
                    .saturating_add(self.tm_weight[*scrut])
                    .saturating_add(self.tm_weight[*step])
                    .saturating_add(self.tm_weight[*bound]),
            };
            let new_id = self.tm_nodes.len();
            self.tm_nodes.push(key.clone());
            self.tm_map.insert(key, new_id);
            self.tm_refs.push(0);
            self.tm_weight.push(w);
            new_id
        };
        self.tm_ptr.insert(ptr, id);
        id
    }

    fn intern_fm(&mut self, fm: &KFm) -> usize {
        let ptr = fm as *const KFm;
        if let Some(&id) = self.fm_ptr.get(&ptr) {
            return id;
        }
        let key = match fm {
            KFm::Bot => KFmKey::Bot,
            KFm::Top => KFmKey::Top,
            KFm::Eq(s, a, b) => {
                let is = self.intern_ty(s);
                let ia = self.intern_tm(a);
                let ib = self.intern_tm(b);
                KFmKey::Eq(is, ia, ib)
            }
            KFm::Sub(s, t, a, b) => {
                let is = self.intern_ty(s);
                let it = self.intern_ty(t);
                let ia = self.intern_tm(a);
                let ib = self.intern_tm(b);
                KFmKey::Sub(is, it, ia, ib)
            }
            KFm::And(a, b) => {
                let ia = self.intern_fm(a);
                let ib = self.intern_fm(b);
                KFmKey::And(ia, ib)
            }
            KFm::Or(a, b) => {
                let ia = self.intern_fm(a);
                let ib = self.intern_fm(b);
                KFmKey::Or(ia, ib)
            }
            KFm::Imp(a, b) => {
                let ia = self.intern_fm(a);
                let ib = self.intern_fm(b);
                KFmKey::Imp(ia, ib)
            }
            KFm::Forall(s, a) => {
                let is = self.intern_ty(s);
                let ia = self.intern_fm(a);
                KFmKey::Forall(is, ia)
            }
            KFm::Exists(s, a) => {
                let is = self.intern_ty(s);
                let ia = self.intern_fm(a);
                KFmKey::Exists(is, ia)
            }
        };
        let id = if let Some(&existing) = self.fm_map.get(&key) {
            existing
        } else {
            let w = match &key {
                KFmKey::Bot | KFmKey::Top => 1usize,
                KFmKey::Eq(s, a, b) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.tm_weight[*a])
                    .saturating_add(self.tm_weight[*b]),
                KFmKey::Sub(s, t, a, b) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.ty_weight[*t])
                    .saturating_add(self.tm_weight[*a])
                    .saturating_add(self.tm_weight[*b]),
                KFmKey::And(a, b) | KFmKey::Or(a, b) | KFmKey::Imp(a, b) => 1usize
                    .saturating_add(self.fm_weight[*a])
                    .saturating_add(self.fm_weight[*b]),
                KFmKey::Forall(s, a) | KFmKey::Exists(s, a) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.fm_weight[*a]),
            };
            let new_id = self.fm_nodes.len();
            self.fm_nodes.push(key.clone());
            self.fm_map.insert(key, new_id);
            self.fm_refs.push(0);
            self.fm_weight.push(w);
            new_id
        };
        self.fm_ptr.insert(ptr, id);
        id
    }

    fn intern_axiom(&mut self, ax: &KAxiom) -> KAxiomKey {
        match ax {
            KAxiom::D1Zero(r) => KAxiomKey::D1Zero(self.intern_tm(r)),
            KAxiom::D1One(r) => KAxiomKey::D1One(self.intern_tm(r)),
            KAxiom::D2Fst(s, t) => KAxiomKey::D2Fst(self.intern_tm(s), self.intern_tm(t)),
            KAxiom::D2Snd(s, t) => KAxiomKey::D2Snd(self.intern_tm(s), self.intern_tm(t)),
            KAxiom::D2Eta(z) => KAxiomKey::D2Eta(self.intern_tm(z)),
            KAxiom::D3BetaL(tau, s, u, v) => KAxiomKey::D3BetaL(
                self.intern_ty(tau),
                self.intern_tm(s),
                self.intern_tm(u),
                self.intern_tm(v),
            ),
            KAxiom::D3BetaR(sig, t, u, v) => KAxiomKey::D3BetaR(
                self.intern_ty(sig),
                self.intern_tm(t),
                self.intern_tm(u),
                self.intern_tm(v),
            ),
            KAxiom::D3Disj(x, y) => KAxiomKey::D3Disj(self.intern_tm(x), self.intern_tm(y)),
            KAxiom::D3Exhaust(z) => KAxiomKey::D3Exhaust(self.intern_tm(z)),
            KAxiom::D4Beta(f, v) => KAxiomKey::D4Beta(self.intern_ty(f), self.intern_tm(v)),
            KAxiom::D4Eta(u) => KAxiomKey::D4Eta(self.intern_tm(u)),
            KAxiom::D5Var(alphas, bs, i, v) => KAxiomKey::D5Var(
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
                *i,
                self.intern_tm(v),
            ),
            KAxiom::D5One(alphas, bs) => KAxiomKey::D5One(
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
            ),
            KAxiom::D5Prod(g1, g2, alphas, bs, v1, v2) => KAxiomKey::D5Prod(
                self.intern_ty(g1),
                self.intern_ty(g2),
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
                self.intern_tm(v1),
                self.intern_tm(v2),
            ),
            KAxiom::D5SumL(g1, g2, alphas, bs, v1) => KAxiomKey::D5SumL(
                self.intern_ty(g1),
                self.intern_ty(g2),
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
                self.intern_tm(v1),
            ),
            KAxiom::D5SumR(g1, g2, alphas, bs, v2) => KAxiomKey::D5SumR(
                self.intern_ty(g1),
                self.intern_ty(g2),
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
                self.intern_tm(v2),
            ),
            KAxiom::D5Mu(h, alphas, bs, v) => KAxiomKey::D5Mu(
                self.intern_ty(h),
                alphas.iter().map(|a| self.intern_ty(a)).collect(),
                bs.iter().map(|b| self.intern_tm(b)).collect(),
                self.intern_tm(v),
            ),
            KAxiom::S1(x) => KAxiomKey::S1(self.intern_tm(x)),
            KAxiom::S2(x, y1, y2) => {
                KAxiomKey::S2(self.intern_tm(x), self.intern_tm(y1), self.intern_tm(y2))
            }
            KAxiom::S3L(tau2, x, y1) => {
                KAxiomKey::S3L(self.intern_ty(tau2), self.intern_tm(x), self.intern_tm(y1))
            }
            KAxiom::S3R(tau1, x, y2) => {
                KAxiomKey::S3R(self.intern_ty(tau1), self.intern_tm(x), self.intern_tm(y2))
            }
            KAxiom::S4(f, x, z) => {
                KAxiomKey::S4(self.intern_ty(f), self.intern_tm(x), self.intern_tm(z))
            }
            KAxiom::S5Trans(x, y, z) => {
                KAxiomKey::S5Trans(self.intern_tm(x), self.intern_tm(y), self.intern_tm(z))
            }
            KAxiom::S5NormMono(x, y) => {
                KAxiomKey::S5NormMono(self.intern_tm(x), self.intern_tm(y))
            }
            KAxiom::N1AddZero(n) => KAxiomKey::N1AddZero(self.intern_tm(n)),
            KAxiom::N1AddSucc(m, n) => KAxiomKey::N1AddSucc(self.intern_tm(m), self.intern_tm(n)),
            KAxiom::N1MulZero(n) => KAxiomKey::N1MulZero(self.intern_tm(n)),
            KAxiom::N1MulSucc(m, n) => KAxiomKey::N1MulSucc(self.intern_tm(m), self.intern_tm(n)),
            KAxiom::N2Unit => KAxiomKey::N2Unit,
            KAxiom::N2Pair(x, y) => KAxiomKey::N2Pair(self.intern_tm(x), self.intern_tm(y)),
            KAxiom::N2Inl(s2, x) => KAxiomKey::N2Inl(self.intern_ty(s2), self.intern_tm(x)),
            KAxiom::N2Inr(s1, x) => KAxiomKey::N2Inr(self.intern_ty(s1), self.intern_tm(x)),
            KAxiom::N2In(f, z) => KAxiomKey::N2In(self.intern_ty(f), self.intern_tm(z)),
            KAxiom::I1(f, s, v, t, b) => KAxiomKey::I1(
                self.intern_ty(f),
                self.intern_ty(s),
                self.intern_tm(v),
                self.intern_tm(t),
                self.intern_tm(b),
            ),
            KAxiom::SubInd(m, tau, u, phi) => KAxiomKey::SubInd(
                *m,
                self.intern_ty(tau),
                self.intern_tm(u),
                self.intern_fm(phi),
            ),
            KAxiom::Si2Ind(i, tau, u, phi) => KAxiomKey::Si2Ind(
                *i,
                self.intern_ty(tau),
                self.intern_tm(u),
                self.intern_fm(phi),
            ),
            KAxiom::ISi2Ind(i, tau, u, phi) => KAxiomKey::ISi2Ind(
                *i,
                self.intern_ty(tau),
                self.intern_tm(u),
                self.intern_fm(phi),
            ),
        }
    }

    fn axiom_weight(&self, ax: &KAxiomKey) -> usize {
        let mut acc = 1usize;
        match ax {
            KAxiomKey::D1Zero(r)
            | KAxiomKey::D1One(r)
            | KAxiomKey::D2Eta(r)
            | KAxiomKey::D3Exhaust(r)
            | KAxiomKey::D4Eta(r)
            | KAxiomKey::S1(r)
            | KAxiomKey::N1AddZero(r)
            | KAxiomKey::N1MulZero(r) => acc = acc.saturating_add(self.tm_weight[*r]),
            KAxiomKey::D2Fst(a, b)
            | KAxiomKey::D2Snd(a, b)
            | KAxiomKey::D3Disj(a, b)
            | KAxiomKey::S5NormMono(a, b)
            | KAxiomKey::N1AddSucc(a, b)
            | KAxiomKey::N1MulSucc(a, b)
            | KAxiomKey::N2Pair(a, b) => {
                acc = acc
                    .saturating_add(self.tm_weight[*a])
                    .saturating_add(self.tm_weight[*b]);
            }
            KAxiomKey::D3BetaL(t, s, u, v) | KAxiomKey::D3BetaR(t, s, u, v) => {
                acc = acc
                    .saturating_add(self.ty_weight[*t])
                    .saturating_add(self.tm_weight[*s])
                    .saturating_add(self.tm_weight[*u])
                    .saturating_add(self.tm_weight[*v]);
            }
            KAxiomKey::D4Beta(t, v)
            | KAxiomKey::N2Inl(t, v)
            | KAxiomKey::N2Inr(t, v)
            | KAxiomKey::N2In(t, v) => {
                acc = acc
                    .saturating_add(self.ty_weight[*t])
                    .saturating_add(self.tm_weight[*v]);
            }
            KAxiomKey::D5Var(als, bs, _, v) => {
                for &a in als {
                    acc = acc.saturating_add(self.ty_weight[a]);
                }
                for &b in bs {
                    acc = acc.saturating_add(self.tm_weight[b]);
                }
                acc = acc.saturating_add(self.tm_weight[*v]);
            }
            KAxiomKey::D5One(als, bs) => {
                for &a in als {
                    acc = acc.saturating_add(self.ty_weight[a]);
                }
                for &b in bs {
                    acc = acc.saturating_add(self.tm_weight[b]);
                }
            }
            KAxiomKey::D5Prod(g1, g2, als, bs, v1, v2) => {
                acc = acc
                    .saturating_add(self.ty_weight[*g1])
                    .saturating_add(self.ty_weight[*g2])
                    .saturating_add(self.tm_weight[*v1])
                    .saturating_add(self.tm_weight[*v2]);
                for &a in als {
                    acc = acc.saturating_add(self.ty_weight[a]);
                }
                for &b in bs {
                    acc = acc.saturating_add(self.tm_weight[b]);
                }
            }
            KAxiomKey::D5SumL(g1, g2, als, bs, v) | KAxiomKey::D5SumR(g1, g2, als, bs, v) => {
                acc = acc
                    .saturating_add(self.ty_weight[*g1])
                    .saturating_add(self.ty_weight[*g2])
                    .saturating_add(self.tm_weight[*v]);
                for &a in als {
                    acc = acc.saturating_add(self.ty_weight[a]);
                }
                for &b in bs {
                    acc = acc.saturating_add(self.tm_weight[b]);
                }
            }
            KAxiomKey::D5Mu(h, als, bs, v) => {
                acc = acc
                    .saturating_add(self.ty_weight[*h])
                    .saturating_add(self.tm_weight[*v]);
                for &a in als {
                    acc = acc.saturating_add(self.ty_weight[a]);
                }
                for &b in bs {
                    acc = acc.saturating_add(self.tm_weight[b]);
                }
            }
            KAxiomKey::S2(x, y, z) | KAxiomKey::S5Trans(x, y, z) => {
                acc = acc
                    .saturating_add(self.tm_weight[*x])
                    .saturating_add(self.tm_weight[*y])
                    .saturating_add(self.tm_weight[*z]);
            }
            KAxiomKey::S3L(t, x, y) | KAxiomKey::S3R(t, x, y) | KAxiomKey::S4(t, x, y) => {
                acc = acc
                    .saturating_add(self.ty_weight[*t])
                    .saturating_add(self.tm_weight[*x])
                    .saturating_add(self.tm_weight[*y]);
            }
            KAxiomKey::N2Unit => {}
            KAxiomKey::I1(f, s, v, t, b) => {
                acc = acc
                    .saturating_add(self.ty_weight[*f])
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.tm_weight[*v])
                    .saturating_add(self.tm_weight[*t])
                    .saturating_add(self.tm_weight[*b]);
            }
            KAxiomKey::SubInd(_, tau, u, phi)
            | KAxiomKey::Si2Ind(_, tau, u, phi)
            | KAxiomKey::ISi2Ind(_, tau, u, phi) => {
                acc = acc
                    .saturating_add(self.ty_weight[*tau])
                    .saturating_add(self.tm_weight[*u])
                    .saturating_add(self.fm_weight[*phi]);
            }
        }
        acc
    }

    fn intern_proof(&mut self, p: &KProof) -> Result<usize, KernelError> {
        let ptr = p as *const KProof;
        if let Some(&id) = self.pf_ptr.get(&ptr) {
            return Ok(id);
        }
        let key = match p {
            KProof::Ax(ax) => KProofKey::Ax(self.intern_axiom(ax)),
            KProof::Hyp(n) => KProofKey::Hyp(*n),
            KProof::Lemma(lid, args) => {
                KProofKey::Lemma(*lid, args.iter().map(|a| self.intern_tm(a)).collect())
            }
            KProof::TopI => KProofKey::TopI,
            KProof::BotE(phi, p0) => {
                let iphi = self.intern_fm(phi);
                let ip0 = self.intern_proof(p0)?;
                KProofKey::BotE(iphi, ip0)
            }
            KProof::AndI(p1, p2) => {
                let i1 = self.intern_proof(p1)?;
                let i2 = self.intern_proof(p2)?;
                KProofKey::AndI(i1, i2)
            }
            KProof::AndE1(p0) => KProofKey::AndE1(self.intern_proof(p0)?),
            KProof::AndE2(p0) => KProofKey::AndE2(self.intern_proof(p0)?),
            KProof::OrI1(p0, psi) => {
                let i0 = self.intern_proof(p0)?;
                let ipsi = self.intern_fm(psi);
                KProofKey::OrI1(i0, ipsi)
            }
            KProof::OrI2(phi, p0) => {
                let iphi = self.intern_fm(phi);
                let i0 = self.intern_proof(p0)?;
                KProofKey::OrI2(iphi, i0)
            }
            KProof::OrE(por, pl, pr) => {
                let io = self.intern_proof(por)?;
                let il = self.intern_proof(pl)?;
                let ir = self.intern_proof(pr)?;
                KProofKey::OrE(io, il, ir)
            }
            KProof::ImpI(phi, p0) => {
                let iphi = self.intern_fm(phi);
                let i0 = self.intern_proof(p0)?;
                KProofKey::ImpI(iphi, i0)
            }
            KProof::ImpE(p1, p2) => {
                let i1 = self.intern_proof(p1)?;
                let i2 = self.intern_proof(p2)?;
                KProofKey::ImpE(i1, i2)
            }
            KProof::ForallI(sig, p0) => {
                let is = self.intern_ty(sig);
                let i0 = self.intern_proof(p0)?;
                KProofKey::ForallI(is, i0)
            }
            KProof::ForallE(p0, t) => {
                let i0 = self.intern_proof(p0)?;
                let it = self.intern_tm(t);
                KProofKey::ForallE(i0, it)
            }
            KProof::ExistsI(sig, phi, t, p0) => {
                let is = self.intern_ty(sig);
                let iphi = self.intern_fm(phi);
                let it = self.intern_tm(t);
                let i0 = self.intern_proof(p0)?;
                KProofKey::ExistsI(is, iphi, it, i0)
            }
            KProof::ExistsE(psi, pex, pbody) => {
                let ipsi = self.intern_fm(psi);
                let ie = self.intern_proof(pex)?;
                let ib = self.intern_proof(pbody)?;
                KProofKey::ExistsE(ipsi, ie, ib)
            }
            KProof::EqI(t) => KProofKey::EqI(self.intern_tm(t)),
            KProof::EqE(phi, peq, psub) => {
                let iphi = self.intern_fm(phi);
                let ie = self.intern_proof(peq)?;
                let isub = self.intern_proof(psub)?;
                KProofKey::EqE(iphi, ie, isub)
            }
            KProof::Lem(phi) => KProofKey::Lem(self.intern_fm(phi)),
            KProof::EqSym(_) | KProof::EqTrans(_, _) | KProof::SumCases { .. } => {
                return Err(KernelError {
                    theorem: None,
                    message: "internal error: unexpanded macro node in Rocq export".to_string(),
                });
            }
        };
        let id = if let Some(&existing) = self.pf_map.get(&key) {
            existing
        } else {
            let w = match &key {
                KProofKey::Ax(ax) => 1usize.saturating_add(self.axiom_weight(ax)),
                KProofKey::Hyp(_) | KProofKey::TopI => 1usize,
                KProofKey::Lemma(_, args) => {
                    let mut acc = 1usize;
                    for &a in args {
                        acc = acc.saturating_add(self.tm_weight[a]);
                    }
                    acc
                }
                KProofKey::BotE(phi, p0) | KProofKey::OrI2(phi, p0) | KProofKey::ImpI(phi, p0) => {
                    1usize
                        .saturating_add(self.fm_weight[*phi])
                        .saturating_add(self.pf_weight[*p0])
                }
                KProofKey::AndI(a, b) | KProofKey::ImpE(a, b) => 1usize
                    .saturating_add(self.pf_weight[*a])
                    .saturating_add(self.pf_weight[*b]),
                KProofKey::AndE1(p0) | KProofKey::AndE2(p0) => {
                    1usize.saturating_add(self.pf_weight[*p0])
                }
                KProofKey::OrI1(p0, psi) => 1usize
                    .saturating_add(self.pf_weight[*p0])
                    .saturating_add(self.fm_weight[*psi]),
                KProofKey::OrE(a, b, c) => 1usize
                    .saturating_add(self.pf_weight[*a])
                    .saturating_add(self.pf_weight[*b])
                    .saturating_add(self.pf_weight[*c]),
                KProofKey::ForallI(s, p0) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.pf_weight[*p0]),
                KProofKey::ForallE(p0, t) => 1usize
                    .saturating_add(self.pf_weight[*p0])
                    .saturating_add(self.tm_weight[*t]),
                KProofKey::ExistsI(s, phi, t, p0) => 1usize
                    .saturating_add(self.ty_weight[*s])
                    .saturating_add(self.fm_weight[*phi])
                    .saturating_add(self.tm_weight[*t])
                    .saturating_add(self.pf_weight[*p0]),
                KProofKey::ExistsE(psi, a, b) | KProofKey::EqE(psi, a, b) => 1usize
                    .saturating_add(self.fm_weight[*psi])
                    .saturating_add(self.pf_weight[*a])
                    .saturating_add(self.pf_weight[*b]),
                KProofKey::EqI(t) => 1usize.saturating_add(self.tm_weight[*t]),
                KProofKey::Lem(phi) => 1usize.saturating_add(self.fm_weight[*phi]),
            };
            let new_id = self.pf_nodes.len();
            self.pf_nodes.push(key.clone());
            self.pf_map.insert(key, new_id);
            self.pf_refs.push(0);
            self.pf_weight.push(w);
            new_id
        };
        self.pf_ptr.insert(ptr, id);
        Ok(id)
    }

    /// Count structural DAG edge references once per unique parent node (plus entry roots).
    fn compute_ref_counts(&mut self, roots: &[(Vec<usize>, usize, usize)]) {
        self.ty_refs.fill(0);
        self.tm_refs.fill(0);
        self.fm_refs.fill(0);
        self.pf_refs.fill(0);

        for (ctx_ids, goal_id, pf_id) in roots {
            for &id in ctx_ids {
                self.ty_refs[id] = self.ty_refs[id].saturating_add(1);
            }
            self.fm_refs[*goal_id] = self.fm_refs[*goal_id].saturating_add(1);
            self.pf_refs[*pf_id] = self.pf_refs[*pf_id].saturating_add(1);
        }

        for node in &self.pf_nodes {
            match node {
                KProofKey::Ax(ax) => match ax {
                    KAxiomKey::D1Zero(r)
                    | KAxiomKey::D1One(r)
                    | KAxiomKey::D2Eta(r)
                    | KAxiomKey::D3Exhaust(r)
                    | KAxiomKey::D4Eta(r)
                    | KAxiomKey::S1(r)
                    | KAxiomKey::N1AddZero(r)
                    | KAxiomKey::N1MulZero(r) => {
                        self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                    }
                    KAxiomKey::D2Fst(a, b)
                    | KAxiomKey::D2Snd(a, b)
                    | KAxiomKey::D3Disj(a, b)
                    | KAxiomKey::S5NormMono(a, b)
                    | KAxiomKey::N1AddSucc(a, b)
                    | KAxiomKey::N1MulSucc(a, b)
                    | KAxiomKey::N2Pair(a, b) => {
                        self.tm_refs[*a] = self.tm_refs[*a].saturating_add(1);
                        self.tm_refs[*b] = self.tm_refs[*b].saturating_add(1);
                    }
                    KAxiomKey::D3BetaL(t, s, u, v) | KAxiomKey::D3BetaR(t, s, u, v) => {
                        self.ty_refs[*t] = self.ty_refs[*t].saturating_add(1);
                        self.tm_refs[*s] = self.tm_refs[*s].saturating_add(1);
                        self.tm_refs[*u] = self.tm_refs[*u].saturating_add(1);
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                    }
                    KAxiomKey::D4Beta(t, v)
                    | KAxiomKey::N2Inl(t, v)
                    | KAxiomKey::N2Inr(t, v)
                    | KAxiomKey::N2In(t, v) => {
                        self.ty_refs[*t] = self.ty_refs[*t].saturating_add(1);
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                    }
                    KAxiomKey::D5Var(als, bs, _, v) => {
                        for &a in als {
                            self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                        }
                        for &b in bs {
                            self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                        }
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                    }
                    KAxiomKey::D5One(als, bs) => {
                        for &a in als {
                            self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                        }
                        for &b in bs {
                            self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                        }
                    }
                    KAxiomKey::D5Prod(g1, g2, als, bs, v1, v2) => {
                        self.ty_refs[*g1] = self.ty_refs[*g1].saturating_add(1);
                        self.ty_refs[*g2] = self.ty_refs[*g2].saturating_add(1);
                        for &a in als {
                            self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                        }
                        for &b in bs {
                            self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                        }
                        self.tm_refs[*v1] = self.tm_refs[*v1].saturating_add(1);
                        self.tm_refs[*v2] = self.tm_refs[*v2].saturating_add(1);
                    }
                    KAxiomKey::D5SumL(g1, g2, als, bs, v)
                    | KAxiomKey::D5SumR(g1, g2, als, bs, v) => {
                        self.ty_refs[*g1] = self.ty_refs[*g1].saturating_add(1);
                        self.ty_refs[*g2] = self.ty_refs[*g2].saturating_add(1);
                        for &a in als {
                            self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                        }
                        for &b in bs {
                            self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                        }
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                    }
                    KAxiomKey::D5Mu(h, als, bs, v) => {
                        self.ty_refs[*h] = self.ty_refs[*h].saturating_add(1);
                        for &a in als {
                            self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                        }
                        for &b in bs {
                            self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                        }
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                    }
                    KAxiomKey::S2(x, y, z) | KAxiomKey::S5Trans(x, y, z) => {
                        self.tm_refs[*x] = self.tm_refs[*x].saturating_add(1);
                        self.tm_refs[*y] = self.tm_refs[*y].saturating_add(1);
                        self.tm_refs[*z] = self.tm_refs[*z].saturating_add(1);
                    }
                    KAxiomKey::S3L(t, x, y) | KAxiomKey::S3R(t, x, y) | KAxiomKey::S4(t, x, y) => {
                        self.ty_refs[*t] = self.ty_refs[*t].saturating_add(1);
                        self.tm_refs[*x] = self.tm_refs[*x].saturating_add(1);
                        self.tm_refs[*y] = self.tm_refs[*y].saturating_add(1);
                    }
                    KAxiomKey::N2Unit => {}
                    KAxiomKey::I1(f, s, v, t, b) => {
                        self.ty_refs[*f] = self.ty_refs[*f].saturating_add(1);
                        self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                        self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                        self.tm_refs[*t] = self.tm_refs[*t].saturating_add(1);
                        self.tm_refs[*b] = self.tm_refs[*b].saturating_add(1);
                    }
                    KAxiomKey::SubInd(_, tau, u, phi)
                    | KAxiomKey::Si2Ind(_, tau, u, phi)
                    | KAxiomKey::ISi2Ind(_, tau, u, phi) => {
                        self.ty_refs[*tau] = self.ty_refs[*tau].saturating_add(1);
                        self.tm_refs[*u] = self.tm_refs[*u].saturating_add(1);
                        self.fm_refs[*phi] = self.fm_refs[*phi].saturating_add(1);
                    }
                },
                KProofKey::Hyp(_) | KProofKey::TopI => {}
                KProofKey::Lemma(_, args) => {
                    for &a in args {
                        self.tm_refs[a] = self.tm_refs[a].saturating_add(1);
                    }
                }
                KProofKey::BotE(phi, p0) | KProofKey::OrI2(phi, p0) | KProofKey::ImpI(phi, p0) => {
                    self.fm_refs[*phi] = self.fm_refs[*phi].saturating_add(1);
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                }
                KProofKey::AndI(a, b) | KProofKey::ImpE(a, b) => {
                    self.pf_refs[*a] = self.pf_refs[*a].saturating_add(1);
                    self.pf_refs[*b] = self.pf_refs[*b].saturating_add(1);
                }
                KProofKey::AndE1(p0) | KProofKey::AndE2(p0) => {
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                }
                KProofKey::OrI1(p0, psi) => {
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                    self.fm_refs[*psi] = self.fm_refs[*psi].saturating_add(1);
                }
                KProofKey::OrE(a, b, c) => {
                    self.pf_refs[*a] = self.pf_refs[*a].saturating_add(1);
                    self.pf_refs[*b] = self.pf_refs[*b].saturating_add(1);
                    self.pf_refs[*c] = self.pf_refs[*c].saturating_add(1);
                }
                KProofKey::ForallI(s, p0) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                }
                KProofKey::ForallE(p0, t) => {
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                    self.tm_refs[*t] = self.tm_refs[*t].saturating_add(1);
                }
                KProofKey::ExistsI(s, phi, t, p0) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.fm_refs[*phi] = self.fm_refs[*phi].saturating_add(1);
                    self.tm_refs[*t] = self.tm_refs[*t].saturating_add(1);
                    self.pf_refs[*p0] = self.pf_refs[*p0].saturating_add(1);
                }
                KProofKey::ExistsE(psi, a, b) | KProofKey::EqE(psi, a, b) => {
                    self.fm_refs[*psi] = self.fm_refs[*psi].saturating_add(1);
                    self.pf_refs[*a] = self.pf_refs[*a].saturating_add(1);
                    self.pf_refs[*b] = self.pf_refs[*b].saturating_add(1);
                }
                KProofKey::EqI(t) => {
                    self.tm_refs[*t] = self.tm_refs[*t].saturating_add(1);
                }
                KProofKey::Lem(phi) => {
                    self.fm_refs[*phi] = self.fm_refs[*phi].saturating_add(1);
                }
            }
        }

        for node in &self.fm_nodes {
            match node {
                KFmKey::Bot | KFmKey::Top => {}
                KFmKey::Eq(s, a, b) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.tm_refs[*a] = self.tm_refs[*a].saturating_add(1);
                    self.tm_refs[*b] = self.tm_refs[*b].saturating_add(1);
                }
                KFmKey::Sub(s, t, a, b) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.ty_refs[*t] = self.ty_refs[*t].saturating_add(1);
                    self.tm_refs[*a] = self.tm_refs[*a].saturating_add(1);
                    self.tm_refs[*b] = self.tm_refs[*b].saturating_add(1);
                }
                KFmKey::And(a, b) | KFmKey::Or(a, b) | KFmKey::Imp(a, b) => {
                    self.fm_refs[*a] = self.fm_refs[*a].saturating_add(1);
                    self.fm_refs[*b] = self.fm_refs[*b].saturating_add(1);
                }
                KFmKey::Forall(s, a) | KFmKey::Exists(s, a) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.fm_refs[*a] = self.fm_refs[*a].saturating_add(1);
                }
            }
        }

        for node in &self.tm_nodes {
            match node {
                KTmKey::Var(_) | KTmKey::Unit => {}
                KTmKey::Absurd(s, r) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                }
                KTmKey::Pair(a, b) | KTmKey::Add(a, b) | KTmKey::Mul(a, b) => {
                    self.tm_refs[*a] = self.tm_refs[*a].saturating_add(1);
                    self.tm_refs[*b] = self.tm_refs[*b].saturating_add(1);
                }
                KTmKey::Fst(r) | KTmKey::Snd(r) | KTmKey::Out(r) | KTmKey::Norm(r) => {
                    self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                }
                KTmKey::Inl(s, t, r) | KTmKey::Inr(s, t, r) => {
                    self.ty_refs[*s] = self.ty_refs[*s].saturating_add(1);
                    self.ty_refs[*t] = self.ty_refs[*t].saturating_add(1);
                    self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                }
                KTmKey::Case(r, u, v) => {
                    self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                    self.tm_refs[*u] = self.tm_refs[*u].saturating_add(1);
                    self.tm_refs[*v] = self.tm_refs[*v].saturating_add(1);
                }
                KTmKey::In(f, r) => {
                    self.ty_refs[*f] = self.ty_refs[*f].saturating_add(1);
                    self.tm_refs[*r] = self.tm_refs[*r].saturating_add(1);
                }
                KTmKey::Map {
                    func_ty,
                    alphas,
                    arg,
                    branches,
                } => {
                    self.ty_refs[*func_ty] = self.ty_refs[*func_ty].saturating_add(1);
                    for &a in alphas {
                        self.ty_refs[a] = self.ty_refs[a].saturating_add(1);
                    }
                    self.tm_refs[*arg] = self.tm_refs[*arg].saturating_add(1);
                    for &b in branches {
                        self.tm_refs[b] = self.tm_refs[b].saturating_add(1);
                    }
                }
                KTmKey::Iter {
                    f_body,
                    target_ty,
                    scrut,
                    step,
                    bound,
                } => {
                    self.ty_refs[*f_body] = self.ty_refs[*f_body].saturating_add(1);
                    self.ty_refs[*target_ty] = self.ty_refs[*target_ty].saturating_add(1);
                    self.tm_refs[*scrut] = self.tm_refs[*scrut].saturating_add(1);
                    self.tm_refs[*step] = self.tm_refs[*step].saturating_add(1);
                    self.tm_refs[*bound] = self.tm_refs[*bound].saturating_add(1);
                }
            }
        }

        for node in &self.ty_nodes {
            match node {
                TyKey::Zero | TyKey::One | TyKey::Var(_) => {}
                TyKey::Sum(a, b) | TyKey::Prod(a, b) => {
                    self.ty_refs[*a] = self.ty_refs[*a].saturating_add(1);
                    self.ty_refs[*b] = self.ty_refs[*b].saturating_add(1);
                }
                TyKey::Mu(b) => {
                    self.ty_refs[*b] = self.ty_refs[*b].saturating_add(1);
                }
            }
        }
    }

    fn emit_hoisted(
        &self,
        out: &mut String,
    ) -> (
        Vec<Option<String>>,
        Vec<Option<String>>,
        Vec<Option<String>>,
        Vec<Option<String>>,
    ) {
        let mut ty_names: Vec<Option<String>> = vec![None; self.ty_nodes.len()];
        let mut tm_names: Vec<Option<String>> = vec![None; self.tm_nodes.len()];
        let mut fm_names: Vec<Option<String>> = vec![None; self.fm_nodes.len()];
        let mut pf_names: Vec<Option<String>> = vec![None; self.pf_nodes.len()];

        let mut ty_cost = vec![1usize; self.ty_nodes.len()];
        let mut next_ty = 0usize;
        for id in 0..self.ty_nodes.len() {
            let cost = match &self.ty_nodes[id] {
                TyKey::Zero | TyKey::One | TyKey::Var(_) => 1,
                TyKey::Sum(a, b) | TyKey::Prod(a, b) => {
                    1usize.saturating_add(ty_cost[*a]).saturating_add(ty_cost[*b])
                }
                TyKey::Mu(b) => 1usize.saturating_add(ty_cost[*b]),
            };
            if (self.ty_refs[id] >= 2 && cost >= 5 && self.ty_weight[id] >= 4)
                || (self.ty_refs[id] >= 4 && cost >= 3)
                || cost >= 80
            {
                let nm = format!("_t{}", next_ty);
                next_ty += 1;
                let expr = self.render_ty_inline(id, &ty_names);
                let _ = writeln!(out, "Local Definition {} : ty := {}.", nm, expr);
                ty_names[id] = Some(nm);
                ty_cost[id] = 1;
            } else {
                ty_cost[id] = cost;
            }
        }
        if next_ty > 0 {
            let _ = writeln!(out);
        }

        let mut tm_cost = vec![1usize; self.tm_nodes.len()];
        let mut next_tm = 0usize;
        for id in 0..self.tm_nodes.len() {
            let cost = match &self.tm_nodes[id] {
                KTmKey::Var(_) | KTmKey::Unit => 1,
                KTmKey::Absurd(s, r) => {
                    1usize.saturating_add(ty_cost[*s]).saturating_add(tm_cost[*r])
                }
                KTmKey::Pair(a, b) | KTmKey::Add(a, b) | KTmKey::Mul(a, b) => {
                    1usize.saturating_add(tm_cost[*a]).saturating_add(tm_cost[*b])
                }
                KTmKey::Fst(r) | KTmKey::Snd(r) | KTmKey::Out(r) | KTmKey::Norm(r) => {
                    1usize.saturating_add(tm_cost[*r])
                }
                KTmKey::Inl(s, t, r) | KTmKey::Inr(s, t, r) => 1usize
                    .saturating_add(ty_cost[*s])
                    .saturating_add(ty_cost[*t])
                    .saturating_add(tm_cost[*r]),
                KTmKey::Case(r, u, v) => 1usize
                    .saturating_add(tm_cost[*r])
                    .saturating_add(tm_cost[*u])
                    .saturating_add(tm_cost[*v]),
                KTmKey::In(f, r) => {
                    1usize.saturating_add(ty_cost[*f]).saturating_add(tm_cost[*r])
                }
                KTmKey::Map {
                    func_ty,
                    alphas,
                    arg,
                    branches,
                } => {
                    let mut c = 1usize
                        .saturating_add(ty_cost[*func_ty])
                        .saturating_add(tm_cost[*arg]);
                    for &a in alphas {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in branches {
                        c = c.saturating_add(tm_cost[b]);
                    }
                    c
                }
                KTmKey::Iter {
                    f_body,
                    target_ty,
                    scrut,
                    step,
                    bound,
                } => 1usize
                    .saturating_add(ty_cost[*f_body])
                    .saturating_add(ty_cost[*target_ty])
                    .saturating_add(tm_cost[*scrut])
                    .saturating_add(tm_cost[*step])
                    .saturating_add(tm_cost[*bound]),
            };
            if (self.tm_refs[id] >= 2 && cost >= 5 && self.tm_weight[id] >= 4)
                || (self.tm_refs[id] >= 4 && cost >= 3)
                || cost >= 80
            {
                let nm = format!("_m{}", next_tm);
                next_tm += 1;
                let expr = self.render_tm_inline(id, &ty_names, &tm_names);
                let _ = writeln!(out, "Local Definition {} : ktm := {}.", nm, expr);
                tm_names[id] = Some(nm);
                tm_cost[id] = 1;
            } else {
                tm_cost[id] = cost;
            }
        }
        if next_tm > 0 {
            let _ = writeln!(out);
        }

        let mut fm_cost = vec![1usize; self.fm_nodes.len()];
        let mut next_fm = 0usize;
        for id in 0..self.fm_nodes.len() {
            let cost = match &self.fm_nodes[id] {
                KFmKey::Bot | KFmKey::Top => 1,
                KFmKey::Eq(s, a, b) => 1usize
                    .saturating_add(ty_cost[*s])
                    .saturating_add(tm_cost[*a])
                    .saturating_add(tm_cost[*b]),
                KFmKey::Sub(s, t, a, b) => 1usize
                    .saturating_add(ty_cost[*s])
                    .saturating_add(ty_cost[*t])
                    .saturating_add(tm_cost[*a])
                    .saturating_add(tm_cost[*b]),
                KFmKey::And(a, b) | KFmKey::Or(a, b) | KFmKey::Imp(a, b) => {
                    1usize.saturating_add(fm_cost[*a]).saturating_add(fm_cost[*b])
                }
                KFmKey::Forall(s, a) | KFmKey::Exists(s, a) => {
                    1usize.saturating_add(ty_cost[*s]).saturating_add(fm_cost[*a])
                }
            };
            if (self.fm_refs[id] >= 2 && cost >= 5 && self.fm_weight[id] >= 4)
                || (self.fm_refs[id] >= 4 && cost >= 3)
                || cost >= 80
            {
                let nm = format!("_f{}", next_fm);
                next_fm += 1;
                let expr = self.render_fm_inline(id, &ty_names, &tm_names, &fm_names);
                let _ = writeln!(out, "Local Definition {} : kfm := {}.", nm, expr);
                fm_names[id] = Some(nm);
                fm_cost[id] = 1;
            } else {
                fm_cost[id] = cost;
            }
        }
        if next_fm > 0 {
            let _ = writeln!(out);
        }

        let ax_cost = |ax: &KAxiomKey| -> usize {
            let mut c = 1usize;
            match ax {
                KAxiomKey::D1Zero(r)
                | KAxiomKey::D1One(r)
                | KAxiomKey::D2Eta(r)
                | KAxiomKey::D3Exhaust(r)
                | KAxiomKey::D4Eta(r)
                | KAxiomKey::S1(r)
                | KAxiomKey::N1AddZero(r)
                | KAxiomKey::N1MulZero(r) => c = c.saturating_add(tm_cost[*r]),
                KAxiomKey::D2Fst(a, b)
                | KAxiomKey::D2Snd(a, b)
                | KAxiomKey::D3Disj(a, b)
                | KAxiomKey::S5NormMono(a, b)
                | KAxiomKey::N1AddSucc(a, b)
                | KAxiomKey::N1MulSucc(a, b)
                | KAxiomKey::N2Pair(a, b) => {
                    c = c.saturating_add(tm_cost[*a]).saturating_add(tm_cost[*b]);
                }
                KAxiomKey::D3BetaL(t, s, u, v) | KAxiomKey::D3BetaR(t, s, u, v) => {
                    c = c
                        .saturating_add(ty_cost[*t])
                        .saturating_add(tm_cost[*s])
                        .saturating_add(tm_cost[*u])
                        .saturating_add(tm_cost[*v]);
                }
                KAxiomKey::D4Beta(t, v)
                | KAxiomKey::N2Inl(t, v)
                | KAxiomKey::N2Inr(t, v)
                | KAxiomKey::N2In(t, v) => {
                    c = c.saturating_add(ty_cost[*t]).saturating_add(tm_cost[*v]);
                }
                KAxiomKey::D5Var(als, bs, _, v) => {
                    for &a in als {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in bs {
                        c = c.saturating_add(tm_cost[b]);
                    }
                    c = c.saturating_add(tm_cost[*v]);
                }
                KAxiomKey::D5One(als, bs) => {
                    for &a in als {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in bs {
                        c = c.saturating_add(tm_cost[b]);
                    }
                }
                KAxiomKey::D5Prod(g1, g2, als, bs, v1, v2) => {
                    c = c
                        .saturating_add(ty_cost[*g1])
                        .saturating_add(ty_cost[*g2])
                        .saturating_add(tm_cost[*v1])
                        .saturating_add(tm_cost[*v2]);
                    for &a in als {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in bs {
                        c = c.saturating_add(tm_cost[b]);
                    }
                }
                KAxiomKey::D5SumL(g1, g2, als, bs, v) | KAxiomKey::D5SumR(g1, g2, als, bs, v) => {
                    c = c
                        .saturating_add(ty_cost[*g1])
                        .saturating_add(ty_cost[*g2])
                        .saturating_add(tm_cost[*v]);
                    for &a in als {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in bs {
                        c = c.saturating_add(tm_cost[b]);
                    }
                }
                KAxiomKey::D5Mu(h, als, bs, v) => {
                    c = c.saturating_add(ty_cost[*h]).saturating_add(tm_cost[*v]);
                    for &a in als {
                        c = c.saturating_add(ty_cost[a]);
                    }
                    for &b in bs {
                        c = c.saturating_add(tm_cost[b]);
                    }
                }
                KAxiomKey::S2(x, y, z) | KAxiomKey::S5Trans(x, y, z) => {
                    c = c
                        .saturating_add(tm_cost[*x])
                        .saturating_add(tm_cost[*y])
                        .saturating_add(tm_cost[*z]);
                }
                KAxiomKey::S3L(t, x, y) | KAxiomKey::S3R(t, x, y) | KAxiomKey::S4(t, x, y) => {
                    c = c
                        .saturating_add(ty_cost[*t])
                        .saturating_add(tm_cost[*x])
                        .saturating_add(tm_cost[*y]);
                }
                KAxiomKey::N2Unit => {}
                KAxiomKey::I1(f, s, v, t, b) => {
                    c = c
                        .saturating_add(ty_cost[*f])
                        .saturating_add(ty_cost[*s])
                        .saturating_add(tm_cost[*v])
                        .saturating_add(tm_cost[*t])
                        .saturating_add(tm_cost[*b]);
                }
                KAxiomKey::SubInd(_, tau, u, phi)
                | KAxiomKey::Si2Ind(_, tau, u, phi)
                | KAxiomKey::ISi2Ind(_, tau, u, phi) => {
                    c = c
                        .saturating_add(ty_cost[*tau])
                        .saturating_add(tm_cost[*u])
                        .saturating_add(fm_cost[*phi]);
                }
            }
            c
        };

        let mut pf_cost = vec![1usize; self.pf_nodes.len()];
        let mut next_pf = 0usize;
        for id in 0..self.pf_nodes.len() {
            let cost = match &self.pf_nodes[id] {
                KProofKey::Ax(ax) => 1usize.saturating_add(ax_cost(ax)),
                KProofKey::Hyp(_) | KProofKey::TopI => 1,
                KProofKey::Lemma(_, args) => {
                    let mut c = 1usize;
                    for &a in args {
                        c = c.saturating_add(tm_cost[a]);
                    }
                    c
                }
                KProofKey::BotE(phi, p0) | KProofKey::OrI2(phi, p0) | KProofKey::ImpI(phi, p0) => {
                    1usize.saturating_add(fm_cost[*phi]).saturating_add(pf_cost[*p0])
                }
                KProofKey::AndI(a, b) | KProofKey::ImpE(a, b) => {
                    1usize.saturating_add(pf_cost[*a]).saturating_add(pf_cost[*b])
                }
                KProofKey::AndE1(p0) | KProofKey::AndE2(p0) => 1usize.saturating_add(pf_cost[*p0]),
                KProofKey::OrI1(p0, psi) => {
                    1usize.saturating_add(pf_cost[*p0]).saturating_add(fm_cost[*psi])
                }
                KProofKey::OrE(a, b, c) => 1usize
                    .saturating_add(pf_cost[*a])
                    .saturating_add(pf_cost[*b])
                    .saturating_add(pf_cost[*c]),
                KProofKey::ForallI(s, p0) => {
                    1usize.saturating_add(ty_cost[*s]).saturating_add(pf_cost[*p0])
                }
                KProofKey::ForallE(p0, t) => {
                    1usize.saturating_add(pf_cost[*p0]).saturating_add(tm_cost[*t])
                }
                KProofKey::ExistsI(s, phi, t, p0) => 1usize
                    .saturating_add(ty_cost[*s])
                    .saturating_add(fm_cost[*phi])
                    .saturating_add(tm_cost[*t])
                    .saturating_add(pf_cost[*p0]),
                KProofKey::ExistsE(psi, a, b) | KProofKey::EqE(psi, a, b) => 1usize
                    .saturating_add(fm_cost[*psi])
                    .saturating_add(pf_cost[*a])
                    .saturating_add(pf_cost[*b]),
                KProofKey::EqI(t) => 1usize.saturating_add(tm_cost[*t]),
                KProofKey::Lem(phi) => 1usize.saturating_add(fm_cost[*phi]),
            };
            if (self.pf_refs[id] >= 2 && cost >= 5 && self.pf_weight[id] >= 4)
                || (self.pf_refs[id] >= 4 && cost >= 3)
                || cost >= 80
            {
                let nm = format!("_p{}", next_pf);
                next_pf += 1;
                let expr = self.render_pf_inline(id, &ty_names, &tm_names, &fm_names, &pf_names);
                let _ = writeln!(out, "Local Definition {} : kproof := {}.", nm, expr);
                pf_names[id] = Some(nm);
                pf_cost[id] = 1;
            } else {
                pf_cost[id] = cost;
            }
        }
        if next_pf > 0 {
            let _ = writeln!(out);
        }

        (ty_names, tm_names, fm_names, pf_names)
    }

    fn fmt_ty_ref(&self, id: usize, ty_names: &[Option<String>]) -> String {
        if let Some(ref nm) = ty_names[id] {
            nm.clone()
        } else {
            self.render_ty_inline(id, ty_names)
        }
    }

    fn render_ty_inline(&self, id: usize, ty_names: &[Option<String>]) -> String {
        match &self.ty_nodes[id] {
            TyKey::Zero => "TyZero".to_string(),
            TyKey::One => "TyOne".to_string(),
            TyKey::Var(n) => format!("(TyVar {})", n),
            TyKey::Sum(a, b) => format!(
                "(TySum {} {})",
                self.fmt_ty_ref(*a, ty_names),
                self.fmt_ty_ref(*b, ty_names)
            ),
            TyKey::Prod(a, b) => format!(
                "(TyProd {} {})",
                self.fmt_ty_ref(*a, ty_names),
                self.fmt_ty_ref(*b, ty_names)
            ),
            TyKey::Mu(body) => format!("(TyMu {})", self.fmt_ty_ref(*body, ty_names)),
        }
    }

    fn fmt_tm_ref(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
    ) -> String {
        if let Some(ref nm) = tm_names[id] {
            nm.clone()
        } else {
            self.render_tm_inline(id, ty_names, tm_names)
        }
    }

    fn render_tm_inline(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
    ) -> String {
        match &self.tm_nodes[id] {
            KTmKey::Var(n) => format!("(KTmVar {})", n),
            KTmKey::Absurd(s, r) => format!(
                "(KTmAbsurd {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_tm_ref(*r, ty_names, tm_names)
            ),
            KTmKey::Unit => "KTmUnit".to_string(),
            KTmKey::Pair(a, b) => format!(
                "(KTmPair {} {})",
                self.fmt_tm_ref(*a, ty_names, tm_names),
                self.fmt_tm_ref(*b, ty_names, tm_names)
            ),
            KTmKey::Fst(r) => format!("(KTmFst {})", self.fmt_tm_ref(*r, ty_names, tm_names)),
            KTmKey::Snd(r) => format!("(KTmSnd {})", self.fmt_tm_ref(*r, ty_names, tm_names)),
            KTmKey::Inl(s, t, r) => format!(
                "(KTmInl {} {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_ty_ref(*t, ty_names),
                self.fmt_tm_ref(*r, ty_names, tm_names)
            ),
            KTmKey::Inr(s, t, r) => format!(
                "(KTmInr {} {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_ty_ref(*t, ty_names),
                self.fmt_tm_ref(*r, ty_names, tm_names)
            ),
            KTmKey::Case(r, u, v) => format!(
                "(KTmCase {} {} {})",
                self.fmt_tm_ref(*r, ty_names, tm_names),
                self.fmt_tm_ref(*u, ty_names, tm_names),
                self.fmt_tm_ref(*v, ty_names, tm_names)
            ),
            KTmKey::In(f, r) => format!(
                "(KTmIn {} {})",
                self.fmt_ty_ref(*f, ty_names),
                self.fmt_tm_ref(*r, ty_names, tm_names)
            ),
            KTmKey::Out(r) => format!("(KTmOut {})", self.fmt_tm_ref(*r, ty_names, tm_names)),
            KTmKey::Map {
                func_ty,
                alphas,
                arg,
                branches,
            } => format!(
                "(KTmMap {} {} {} {})",
                self.fmt_ty_ref(*func_ty, ty_names),
                fmt_list(alphas, |a| self.fmt_ty_ref(*a, ty_names)),
                self.fmt_tm_ref(*arg, ty_names, tm_names),
                fmt_list(branches, |b| self.fmt_tm_ref(*b, ty_names, tm_names))
            ),
            KTmKey::Norm(r) => format!("(KTmNorm {})", self.fmt_tm_ref(*r, ty_names, tm_names)),
            KTmKey::Add(a, b) => format!(
                "(KTmAdd {} {})",
                self.fmt_tm_ref(*a, ty_names, tm_names),
                self.fmt_tm_ref(*b, ty_names, tm_names)
            ),
            KTmKey::Mul(a, b) => format!(
                "(KTmMul {} {})",
                self.fmt_tm_ref(*a, ty_names, tm_names),
                self.fmt_tm_ref(*b, ty_names, tm_names)
            ),
            KTmKey::Iter {
                f_body,
                target_ty,
                scrut,
                step,
                bound,
            } => format!(
                "(KTmIter {} {} {} {} {})",
                self.fmt_ty_ref(*f_body, ty_names),
                self.fmt_ty_ref(*target_ty, ty_names),
                self.fmt_tm_ref(*scrut, ty_names, tm_names),
                self.fmt_tm_ref(*step, ty_names, tm_names),
                self.fmt_tm_ref(*bound, ty_names, tm_names)
            ),
        }
    }

    fn fmt_fm_ref(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
        fm_names: &[Option<String>],
    ) -> String {
        if let Some(ref nm) = fm_names[id] {
            nm.clone()
        } else {
            self.render_fm_inline(id, ty_names, tm_names, fm_names)
        }
    }

    fn render_fm_inline(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
        fm_names: &[Option<String>],
    ) -> String {
        match &self.fm_nodes[id] {
            KFmKey::Bot => "KFmBot".to_string(),
            KFmKey::Top => "KFmTop".to_string(),
            KFmKey::Eq(s, a, b) => format!(
                "(KFmEq {} {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_tm_ref(*a, ty_names, tm_names),
                self.fmt_tm_ref(*b, ty_names, tm_names)
            ),
            KFmKey::Sub(s, t, a, b) => format!(
                "(KFmSub {} {} {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_ty_ref(*t, ty_names),
                self.fmt_tm_ref(*a, ty_names, tm_names),
                self.fmt_tm_ref(*b, ty_names, tm_names)
            ),
            KFmKey::And(a, b) => format!(
                "(KFmAnd {} {})",
                self.fmt_fm_ref(*a, ty_names, tm_names, fm_names),
                self.fmt_fm_ref(*b, ty_names, tm_names, fm_names)
            ),
            KFmKey::Or(a, b) => format!(
                "(KFmOr {} {})",
                self.fmt_fm_ref(*a, ty_names, tm_names, fm_names),
                self.fmt_fm_ref(*b, ty_names, tm_names, fm_names)
            ),
            KFmKey::Imp(a, b) => format!(
                "(KFmImp {} {})",
                self.fmt_fm_ref(*a, ty_names, tm_names, fm_names),
                self.fmt_fm_ref(*b, ty_names, tm_names, fm_names)
            ),
            KFmKey::Forall(s, a) => format!(
                "(KFmForall {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_fm_ref(*a, ty_names, tm_names, fm_names)
            ),
            KFmKey::Exists(s, a) => format!(
                "(KFmExists {} {})",
                self.fmt_ty_ref(*s, ty_names),
                self.fmt_fm_ref(*a, ty_names, tm_names, fm_names)
            ),
        }
    }

    fn render_axiom(
        &self,
        ax: &KAxiomKey,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
        fm_names: &[Option<String>],
    ) -> String {
        let ty = |id: &usize| self.fmt_ty_ref(*id, ty_names);
        let tm = |id: &usize| self.fmt_tm_ref(*id, ty_names, tm_names);
        let fm = |id: &usize| self.fmt_fm_ref(*id, ty_names, tm_names, fm_names);
        match ax {
            KAxiomKey::D1Zero(r) => format!("(KAx_D1_Zero {})", tm(r)),
            KAxiomKey::D1One(r) => format!("(KAx_D1_One {})", tm(r)),
            KAxiomKey::D2Fst(s, t) => format!("(KAx_D2_Fst {} {})", tm(s), tm(t)),
            KAxiomKey::D2Snd(s, t) => format!("(KAx_D2_Snd {} {})", tm(s), tm(t)),
            KAxiomKey::D2Eta(z) => format!("(KAx_D2_Eta {})", tm(z)),
            KAxiomKey::D3BetaL(tau, s, u, v) => {
                format!("(KAx_D3_BetaL {} {} {} {})", ty(tau), tm(s), tm(u), tm(v))
            }
            KAxiomKey::D3BetaR(sig, t, u, v) => {
                format!("(KAx_D3_BetaR {} {} {} {})", ty(sig), tm(t), tm(u), tm(v))
            }
            KAxiomKey::D3Disj(x, y) => format!("(KAx_D3_Disj {} {})", tm(x), tm(y)),
            KAxiomKey::D3Exhaust(z) => format!("(KAx_D3_Exhaust {})", tm(z)),
            KAxiomKey::D4Beta(f, v) => format!("(KAx_D4_Beta {} {})", ty(f), tm(v)),
            KAxiomKey::D4Eta(u) => format!("(KAx_D4_Eta {})", tm(u)),
            KAxiomKey::D5Var(alphas, bs, i, v) => format!(
                "(KAx_D5_Var {} {} {} {})",
                fmt_list(alphas, ty),
                fmt_list(bs, tm),
                i,
                tm(v)
            ),
            KAxiomKey::D5One(alphas, bs) => format!(
                "(KAx_D5_One {} {})",
                fmt_list(alphas, ty),
                fmt_list(bs, tm)
            ),
            KAxiomKey::D5Prod(g1, g2, alphas, bs, v1, v2) => format!(
                "(KAx_D5_Prod {} {} {} {} {} {})",
                ty(g1),
                ty(g2),
                fmt_list(alphas, ty),
                fmt_list(bs, tm),
                tm(v1),
                tm(v2)
            ),
            KAxiomKey::D5SumL(g1, g2, alphas, bs, v1) => format!(
                "(KAx_D5_SumL {} {} {} {} {})",
                ty(g1),
                ty(g2),
                fmt_list(alphas, ty),
                fmt_list(bs, tm),
                tm(v1)
            ),
            KAxiomKey::D5SumR(g1, g2, alphas, bs, v2) => format!(
                "(KAx_D5_SumR {} {} {} {} {})",
                ty(g1),
                ty(g2),
                fmt_list(alphas, ty),
                fmt_list(bs, tm),
                tm(v2)
            ),
            KAxiomKey::D5Mu(h, alphas, bs, v) => format!(
                "(KAx_D5_Mu {} {} {} {})",
                ty(h),
                fmt_list(alphas, ty),
                fmt_list(bs, tm),
                tm(v)
            ),
            KAxiomKey::S1(x) => format!("(KAx_S1 {})", tm(x)),
            KAxiomKey::S2(x, y1, y2) => format!("(KAx_S2 {} {} {})", tm(x), tm(y1), tm(y2)),
            KAxiomKey::S3L(tau2, x, y1) => format!("(KAx_S3_L {} {} {})", ty(tau2), tm(x), tm(y1)),
            KAxiomKey::S3R(tau1, x, y2) => format!("(KAx_S3_R {} {} {})", ty(tau1), tm(x), tm(y2)),
            KAxiomKey::S4(f, x, z) => format!("(KAx_S4 {} {} {})", ty(f), tm(x), tm(z)),
            KAxiomKey::S5Trans(x, y, z) => {
                format!("(KAx_S5_Trans {} {} {})", tm(x), tm(y), tm(z))
            }
            KAxiomKey::S5NormMono(x, y) => format!("(KAx_S5_NormMono {} {})", tm(x), tm(y)),
            KAxiomKey::N1AddZero(n) => format!("(KAx_N1_AddZero {})", tm(n)),
            KAxiomKey::N1AddSucc(m, n) => format!("(KAx_N1_AddSucc {} {})", tm(m), tm(n)),
            KAxiomKey::N1MulZero(n) => format!("(KAx_N1_MulZero {})", tm(n)),
            KAxiomKey::N1MulSucc(m, n) => format!("(KAx_N1_MulSucc {} {})", tm(m), tm(n)),
            KAxiomKey::N2Unit => "KAx_N2_Unit".to_string(),
            KAxiomKey::N2Pair(x, y) => format!("(KAx_N2_Pair {} {})", tm(x), tm(y)),
            KAxiomKey::N2Inl(s2, x) => format!("(KAx_N2_Inl {} {})", ty(s2), tm(x)),
            KAxiomKey::N2Inr(s1, x) => format!("(KAx_N2_Inr {} {})", ty(s1), tm(x)),
            KAxiomKey::N2In(f, z) => format!("(KAx_N2_In {} {})", ty(f), tm(z)),
            KAxiomKey::I1(f, s, v, t, b) => {
                format!("(KAx_I1 {} {} {} {} {})", ty(f), ty(s), tm(v), tm(t), tm(b))
            }
            KAxiomKey::SubInd(m, tau, u, phi) => {
                format!("(KAx_SubInd {} {} {} {})", fmt_mode(*m), ty(tau), tm(u), fm(phi))
            }
            KAxiomKey::Si2Ind(i, tau, u, phi) => {
                format!("(KAx_Si2_Ind {} {} {} {})", i, ty(tau), tm(u), fm(phi))
            }
            KAxiomKey::ISi2Ind(i, tau, u, phi) => {
                format!("(KAx_ISi2_Ind {} {} {} {})", i, ty(tau), tm(u), fm(phi))
            }
        }
    }

    fn fmt_pf_ref(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
        fm_names: &[Option<String>],
        pf_names: &[Option<String>],
    ) -> String {
        if let Some(ref nm) = pf_names[id] {
            nm.clone()
        } else {
            self.render_pf_inline(id, ty_names, tm_names, fm_names, pf_names)
        }
    }

    fn render_pf_inline(
        &self,
        id: usize,
        ty_names: &[Option<String>],
        tm_names: &[Option<String>],
        fm_names: &[Option<String>],
        pf_names: &[Option<String>],
    ) -> String {
        let ty = |i: &usize| self.fmt_ty_ref(*i, ty_names);
        let tm = |i: &usize| self.fmt_tm_ref(*i, ty_names, tm_names);
        let fm = |i: &usize| self.fmt_fm_ref(*i, ty_names, tm_names, fm_names);
        let pf = |i: &usize| self.fmt_pf_ref(*i, ty_names, tm_names, fm_names, pf_names);
        match &self.pf_nodes[id] {
            KProofKey::Ax(ax) => format!("(KP_Ax {})", self.render_axiom(ax, ty_names, tm_names, fm_names)),
            KProofKey::Hyp(n) => format!("(KP_Hyp {})", n),
            KProofKey::Lemma(lid, args) => format!("(KP_Lemma {} {})", lid, fmt_list(args, tm)),
            KProofKey::TopI => "KP_TopI".to_string(),
            KProofKey::BotE(phi, p0) => format!("(KP_BotE {} {})", fm(phi), pf(p0)),
            KProofKey::AndI(p1, p2) => format!("(KP_AndI {} {})", pf(p1), pf(p2)),
            KProofKey::AndE1(p0) => format!("(KP_AndE1 {})", pf(p0)),
            KProofKey::AndE2(p0) => format!("(KP_AndE2 {})", pf(p0)),
            KProofKey::OrI1(p0, psi) => format!("(KP_OrI1 {} {})", pf(p0), fm(psi)),
            KProofKey::OrI2(phi, p0) => format!("(KP_OrI2 {} {})", fm(phi), pf(p0)),
            KProofKey::OrE(por, pl, pr) => format!("(KP_OrE {} {} {})", pf(por), pf(pl), pf(pr)),
            KProofKey::ImpI(phi, p0) => format!("(KP_ImpI {} {})", fm(phi), pf(p0)),
            KProofKey::ImpE(p1, p2) => format!("(KP_ImpE {} {})", pf(p1), pf(p2)),
            KProofKey::ForallI(sig, p0) => format!("(KP_ForallI {} {})", ty(sig), pf(p0)),
            KProofKey::ForallE(p0, t) => format!("(KP_ForallE {} {})", pf(p0), tm(t)),
            KProofKey::ExistsI(sig, phi, t, p0) => {
                format!("(KP_ExistsI {} {} {} {})", ty(sig), fm(phi), tm(t), pf(p0))
            }
            KProofKey::ExistsE(psi, pex, pbody) => {
                format!("(KP_ExistsE {} {} {})", fm(psi), pf(pex), pf(pbody))
            }
            KProofKey::EqI(t) => format!("(KP_EqI {})", tm(t)),
            KProofKey::EqE(phi, peq, psub) => {
                format!("(KP_EqE {} {} {})", fm(phi), pf(peq), pf(psub))
            }
            KProofKey::Lem(phi) => format!("(KP_LEM {})", fm(phi)),
        }
    }
}

fn fmt_list<T>(items: &[T], f: impl Fn(&T) -> String) -> String {
    if items.is_empty() {
        "[]".to_string()
    } else {
        let parts: Vec<String> = items.iter().map(f).collect();
        format!("[{}]", parts.join("; "))
    }
}

fn fmt_mode(mode: Mode) -> &'static str {
    match mode {
        Mode::Intuitionistic => "Intuitionistic",
        Mode::Classical => "Classical",
    }
}

fn fmt_tier(tier: IndTier) -> String {
    match tier {
        IndTier::Delta0 => "Tier_Delta0".to_string(),
        IndTier::Si2(n) => format!("(Tier_Si2 {})", n),
    }
}

fn fmt_footprint(fp: Footprint) -> String {
    format!(
        "{{| kfp_mode := {}; kfp_tier := {} |}}",
        fmt_mode(fp.mode),
        fmt_tier(fp.tier)
    )
}

fn collect_kproof_lemmas(p: &KProof, out: &mut Vec<usize>) {
    let mut stack = vec![p];
    while let Some(cur) = stack.pop() {
        match cur {
            KProof::Ax(_) | KProof::Hyp(_) | KProof::TopI | KProof::EqI(_) | KProof::Lem(_) => {}
            KProof::Lemma(lid, _) => out.push(*lid),
            KProof::BotE(_, p0)
            | KProof::AndE1(p0)
            | KProof::AndE2(p0)
            | KProof::OrI1(p0, _)
            | KProof::OrI2(_, p0)
            | KProof::ImpI(_, p0)
            | KProof::ForallI(_, p0)
            | KProof::ForallE(p0, _)
            | KProof::ExistsI(_, _, _, p0)
            | KProof::EqSym(p0) => stack.push(p0),
            KProof::AndI(a, b)
            | KProof::ImpE(a, b)
            | KProof::ExistsE(_, a, b)
            | KProof::EqE(_, a, b)
            | KProof::EqTrans(a, b)
            | KProof::SumCases {
                left_branch: a,
                right_branch: b,
                ..
            } => {
                stack.push(a);
                stack.push(b);
            }
            KProof::OrE(a, b, c) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
            }
        }
    }
}

fn remap_kproof_lemmas(p: &KProof, map: &[Option<usize>]) -> Result<KProof, String> {
    Ok(match p {
        KProof::Ax(ax) => KProof::Ax(ax.clone()),
        KProof::Hyp(n) => KProof::Hyp(*n),
        KProof::Lemma(lid, args) => {
            let new_id = map
                .get(*lid)
                .copied()
                .flatten()
                .ok_or_else(|| format!("slice_module_closure: unmapped lemma dependency {}", lid))?;
            KProof::Lemma(new_id, args.clone())
        }
        KProof::TopI => KProof::TopI,
        KProof::BotE(phi, p0) => {
            KProof::BotE(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::AndI(a, b) => KProof::AndI(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::AndE1(p0) => KProof::AndE1(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::AndE2(p0) => KProof::AndE2(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::OrI1(p0, psi) => {
            KProof::OrI1(Box::new(remap_kproof_lemmas(p0, map)?), psi.clone())
        }
        KProof::OrI2(phi, p0) => {
            KProof::OrI2(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::OrE(a, b, c) => KProof::OrE(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
            Box::new(remap_kproof_lemmas(c, map)?),
        ),
        KProof::ImpI(phi, p0) => {
            KProof::ImpI(phi.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::ImpE(a, b) => KProof::ImpE(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::ForallI(sig, p0) => {
            KProof::ForallI(sig.clone(), Box::new(remap_kproof_lemmas(p0, map)?))
        }
        KProof::ForallE(p0, t) => {
            KProof::ForallE(Box::new(remap_kproof_lemmas(p0, map)?), t.clone())
        }
        KProof::ExistsI(sig, phi, t, p0) => KProof::ExistsI(
            sig.clone(),
            phi.clone(),
            t.clone(),
            Box::new(remap_kproof_lemmas(p0, map)?),
        ),
        KProof::ExistsE(psi, pex, pbody) => KProof::ExistsE(
            psi.clone(),
            Box::new(remap_kproof_lemmas(pex, map)?),
            Box::new(remap_kproof_lemmas(pbody, map)?),
        ),
        KProof::EqI(t) => KProof::EqI(t.clone()),
        KProof::EqE(phi, peq, psub) => KProof::EqE(
            phi.clone(),
            Box::new(remap_kproof_lemmas(peq, map)?),
            Box::new(remap_kproof_lemmas(psub, map)?),
        ),
        KProof::Lem(phi) => KProof::Lem(phi.clone()),
        KProof::EqSym(p0) => KProof::EqSym(Box::new(remap_kproof_lemmas(p0, map)?)),
        KProof::EqTrans(a, b) => KProof::EqTrans(
            Box::new(remap_kproof_lemmas(a, map)?),
            Box::new(remap_kproof_lemmas(b, map)?),
        ),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => KProof::SumCases {
            scrut: scrut.clone(),
            motive: motive.clone(),
            left_branch: Box::new(remap_kproof_lemmas(left_branch, map)?),
            right_branch: Box::new(remap_kproof_lemmas(right_branch, map)?),
        },
    })
}

/// Extract the transitive `KProof::Lemma` closure of `target_indices` with strictly ascending remapped lemma indices.
pub fn slice_module_closure(
    entries: &[KThmEntry],
    target_indices: &[usize],
) -> Result<Vec<KThmEntry>, String> {
    for &idx in target_indices {
        if idx >= entries.len() {
            return Err(format!(
                "slice_module_closure: target index {} out of bounds (len={})",
                idx,
                entries.len()
            ));
        }
    }
    let mut keep = vec![false; entries.len()];
    let mut stack = target_indices.to_vec();
    while let Some(idx) = stack.pop() {
        if keep[idx] {
            continue;
        }
        keep[idx] = true;
        let mut deps = Vec::new();
        collect_kproof_lemmas(&entries[idx].proof, &mut deps);
        for dep in deps {
            if dep >= idx {
                return Err(format!(
                    "slice_module_closure: theorem `{}` at index {} references non-preceding lemma {}",
                    entries[idx].name, idx, dep
                ));
            }
            if !keep[dep] {
                stack.push(dep);
            }
        }
    }

    run_with_large_stack("polly-slice-remap", || {
        let mut map = vec![None; entries.len()];
        let mut out = Vec::new();
        for old_idx in 0..entries.len() {
            if !keep[old_idx] {
                continue;
            }
            let new_idx = out.len();
            map[old_idx] = Some(new_idx);
            let mut entry = entries[old_idx].clone();
            entry.proof = remap_kproof_lemmas(&entry.proof, &map)?;
            out.push(entry);
        }
        Ok(out)
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn run_with_large_stack<T: Send>(name: &str, f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .name(name.to_string())
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, f)
            .expect("failed to spawn large-stack helper thread")
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

#[cfg(target_arch = "wasm32")]
fn run_with_large_stack<T>(_name: &str, f: impl FnOnce() -> T) -> T {
    f()
}

/// Slice a module to the transitive dependency closure of `target_names`.
pub fn slice_module_by_names(
    entries: &[KThmEntry],
    root_start_idx: usize,
    target_names: &[String],
) -> Result<Vec<KThmEntry>, String> {
    if target_names.is_empty() {
        return Err("slice_module_by_names: at least one target theorem name is required".to_string());
    }
    let root_start = root_start_idx.min(entries.len());
    let root_slice = &entries[root_start..];
    let mut idxs = Vec::with_capacity(target_names.len());
    for tname in target_names {
        let idx = if let Some(rel) = root_slice.iter().position(|t| t.name == *tname) {
            root_start + rel
        } else if let Some(abs) = entries.iter().position(|t| t.name == *tname) {
            abs
        } else {
            let suffix = format!(".{}", tname);
            let matches: Vec<usize> = entries[..root_start]
                .iter()
                .enumerate()
                .filter_map(|(i, t)| if t.name.ends_with(&suffix) { Some(i) } else { None })
                .collect();
            if matches.len() == 1 {
                matches[0]
            } else if matches.len() > 1 {
                return Err(format!(
                    "theorem `{}` is ambiguous across imported modules; use qualified `<module>.{}`",
                    tname, tname
                ));
            } else {
                return Err(format!("theorem `{}` not found in module", tname));
            }
        };
        idxs.push(idx);
    }
    slice_module_closure(entries, &idxs)
}

fn sanitize_comment(s: &str) -> String {
    s.replace("(*", "( *").replace("*)", "* )")
}

/// Check `entries`, expand all macros cleanly, and emit a self-contained Rocq verification file
/// with bottom-up DAG `Local Definition` sharing (`IMP-01`).
pub fn export_module_to_rocq(
    module_name: &str,
    entries: &[KThmEntry],
) -> Result<String, KernelError> {
    let checked = run_with_large_stack("polly-export-check", || check_module(entries))?;
    let mut dag = RocqDag::new();
    let mut roots: Vec<(Vec<usize>, usize, usize)> = Vec::with_capacity(entries.len());
    for (entry, chk) in entries.iter().zip(checked.iter()) {
        let ctx_ids: Vec<usize> = entry.ctx.iter().map(|t| dag.intern_ty(t)).collect();
        let goal_id = dag.intern_fm(&entry.goal);
        let pf_id = dag.intern_proof(&chk.expanded_proof)?;
        roots.push((ctx_ids, goal_id, pf_id));
    }
    dag.compute_ref_counts(&roots);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "(* Auto-generated certificate from polly-prover v0.1.0-alpha (pre-alpha prerelease) for module `{}` *)",
        sanitize_comment(module_name)
    );
    let _ = writeln!(out, "From Coq Require Import List.");
    let _ = writeln!(out, "Import ListNotations.");
    let _ = writeln!(
        out,
        "From MuPV Require Import Types Terms Semantics Formulas ProofSystems KernelChecker."
    );
    let _ = writeln!(out);

    let (ty_names, tm_names, fm_names, pf_names) = dag.emit_hoisted(&mut out);

    for (idx, ((entry, chk), (ctx_ids, goal_id, pf_id))) in entries
        .iter()
        .zip(checked.iter())
        .zip(roots.iter())
        .enumerate()
    {
        let budget_str = match entry.max_footprint {
            Some(b) => format!("Some {}", fmt_footprint(b)),
            None => format!("Some {}", fmt_footprint(chk.exported_footprint)),
        };
        let ctx_str = fmt_list(ctx_ids, |id| dag.fmt_ty_ref(*id, &ty_names));
        let goal_str = dag.fmt_fm_ref(*goal_id, &ty_names, &tm_names, &fm_names);
        let prf_str = dag.fmt_pf_ref(*pf_id, &ty_names, &tm_names, &fm_names, &pf_names);
        let _ = writeln!(
            out,
            "(* thm[{}]: {} (actual={}, exported={}) *)",
            idx,
            sanitize_comment(&entry.name),
            crate::surface::pretty::pretty_footprint(chk.actual_footprint),
            crate::surface::pretty::pretty_footprint(chk.exported_footprint)
        );
        let _ = writeln!(
            out,
            "Local Definition exported_thm_{} : kthm_entry :=",
            idx
        );
        let _ = writeln!(
            out,
            "  {{| kthm_ctx := {}; kthm_goal := {}; kthm_budget := {}; kthm_proof := {} |}}.",
            ctx_str, goal_str, budget_str, prf_str
        );
        let _ = writeln!(out);
    }

    if checked.is_empty() {
        let _ = writeln!(out, "Definition exported_module : list kthm_entry := [].");
    } else {
        let _ = writeln!(out, "Definition exported_module : list kthm_entry := [");
        for idx in 0..checked.len() {
            let sep = if idx + 1 < checked.len() { ";" } else { "" };
            let _ = writeln!(out, "  exported_thm_{}{}", idx, sep);
        }
        let _ = writeln!(out, "].");
    }
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Theorem exported_module_verified : module_valid exported_module."
    );
    let _ = writeln!(out, "Proof.");
    let _ = writeln!(out, "  apply check_module_sound.");
    let _ = writeln!(out, "  vm_compute.");
    let _ = writeln!(out, "  reflexivity.");
    let _ = writeln!(out, "Qed.");
    let _ = writeln!(out);
    let _ = writeln!(out, "Print Assumptions exported_module_verified.");
    Ok(out)
}

/// Resolve `rocq/theories` relative to current directory or `CARGO_MANIFEST_DIR`.
pub fn default_rocq_theories_dir() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let from_manifest = manifest_dir
        .parent()
        .map(|p| p.join("rocq").join("theories"));
    if let Some(p) = from_manifest {
        if p.is_dir() {
            return p;
        }
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let candidate1 = cwd.join("rocq").join("theories");
    if candidate1.is_dir() {
        return candidate1;
    }
    let candidate2 = cwd.join("..").join("rocq").join("theories");
    if candidate2.is_dir() {
        return candidate2;
    }
    candidate1
}

struct TempCoqGuard {
    dir: PathBuf,
    stem: String,
}

impl Drop for TempCoqGuard {
    fn drop(&mut self) {
        let exts = ["v", "vo", "vok", "vos", "glob"];
        for ext in exts {
            let p = self.dir.join(format!("{}.{}", self.stem, ext));
            let _ = fs::remove_file(p);
        }
        let aux = self.dir.join(format!(".{}.aux", self.stem));
        let _ = fs::remove_file(aux);
    }
}

/// Run `coqc -Q <rocq_theories_dir> MuPV` on `rocq_src` using `std::env::temp_dir()`.
///
/// Asserts exit status 0 and `"Closed under the global context"` in output,
/// and cleans up all temporary files unconditionally.
pub fn verify_with_coqc(rocq_src: &str, rocq_theories_dir: &Path) -> Result<String, String> {
    if !rocq_theories_dir.is_dir() {
        return Err(format!(
            "Rocq theories directory not found: {}",
            rocq_theories_dir.display()
        ));
    }
    let temp_dir = std::env::temp_dir();
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let stem = format!("polly_cert_{}_{}", std::process::id(), seq);
    let v_path = temp_dir.join(format!("{}.v", stem));

    let _guard = TempCoqGuard {
        dir: temp_dir,
        stem,
    };

    fs::write(&v_path, rocq_src)
        .map_err(|e| format!("failed to write temporary .v certificate: {}", e))?;

    let output = Command::new("coqc")
        .arg("-Q")
        .arg(rocq_theories_dir)
        .arg("MuPV")
        .arg(&v_path)
        .output()
        .map_err(|e| format!("failed to execute coqc: {}", e))?;

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();

    if !output.status.success() {
        return Err(format!(
            "coqc exited with status {}:\nstdout:\n{}\nstderr:\n{}",
            output.status, stdout, stderr
        ));
    }
    if !stdout.contains("Closed under the global context") {
        return Err(format!(
            "coqc succeeded but theorem is not axiom-free:\nstdout:\n{}\nstderr:\n{}",
            stdout, stderr
        ));
    }
    Ok(stdout)
}
