//! Surface AST for `.mupv` files (Layer 2).

use crate::kernel::Footprint;
use crate::surface::lexer::Span;

#[derive(Debug, Clone)]
pub struct SImport {
    pub span: Span,
    pub path: Vec<String>,
    pub alias: Option<String>,
}

#[derive(Debug, Clone)]
pub struct SModule {
    pub name: String,
    pub imports: Vec<SImport>,
    pub decls: Vec<SDecl>,
}

#[derive(Debug, Clone)]
pub enum SRecBody {
    N1Match {
        scrut: String,
        zero_body: STm,
        k_var: String,
        rec_var: String,
        succ_body: STm,
    },
    ListMatch {
        scrut: String,
        nil_body: STm,
        h_var: String,
        t_var: String,
        rec_var: String,
        cons_body: STm,
    },
    TreeMatch {
        scrut: String,
        leaf_body: STm,
        l_var: String,
        r_var: String,
        rec_l_var: String,
        rec_r_var: String,
        node_body: STm,
    },
    FunctorStep {
        scrut: String,
        z_var: String,
        step_body: STm,
    },
}

#[derive(Debug, Clone)]
pub enum SDecl {
    TypeDef {
        span: Span,
        name: String,
        params: Vec<String>,
        body: STy,
    },
    TermDef {
        span: Span,
        name: String,
        params: Vec<(String, STy)>,
        ret: STy,
        body: STm,
    },
    RecDef {
        span: Span,
        name: String,
        params: Vec<(String, STy)>,
        ret: STy,
        bound: Option<STm>,
        body: SRecBody,
    },
    Theorem {
        span: Span,
        name: String,
        params: Vec<(String, STy)>,
        goal: SFm,
        max_footprint: Option<Footprint>,
        proof: SProof,
    },
}

#[derive(Debug, Clone)]
pub enum STy {
    Zero(Span),
    One(Span),
    Two(Span),
    N1(Span),
    W2(Span),
    PureTree(Span),
    List(Span, Box<STy>),
    Rose(Span, Box<STy>),
    Sum(Span, Box<STy>, Box<STy>),
    Prod(Span, Box<STy>, Box<STy>),
    Mu(Span, String, Box<STy>),
    App(Span, String, Vec<STy>),
}

impl STy {
    pub fn span(&self) -> Span {
        match self {
            STy::Zero(s)
            | STy::One(s)
            | STy::Two(s)
            | STy::N1(s)
            | STy::W2(s)
            | STy::PureTree(s)
            | STy::List(s, _)
            | STy::Rose(s, _)
            | STy::Sum(s, _, _)
            | STy::Prod(s, _, _)
            | STy::Mu(s, _, _)
            | STy::App(s, _, _) => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub enum STm {
    Ident(Span, String),
    Call(Span, String, Vec<STm>),
    Nat(Span, usize),
    Unit(Span),
    FF(Span),
    TT(Span),
    Pair(Span, Box<STm>, Box<STm>),
    Fst(Span, Box<STm>),
    Snd(Span, Box<STm>),
    Succ(Span, Box<STm>),
    Norm(Span, Box<STm>),
    Add(Span, Box<STm>, Box<STm>),
    Mul(Span, Box<STm>, Box<STm>),
    Out(Span, Box<STm>),
    Inl(Span, Option<(STy, STy)>, Box<STm>),
    Inr(Span, Option<(STy, STy)>, Box<STm>),
    In(Span, Option<STy>, Box<STm>),
    Absurd(Span, Option<STy>, Box<STm>),
    Nil(Span, Option<STy>),
    Cons(Span, Box<STm>, Box<STm>),
    DefVal(Span, STy),
    EmpZero(Span, STy, Box<STm>),
    Case {
        span: Span,
        scrut: Box<STm>,
        l_var: String,
        l_body: Box<STm>,
        r_var: String,
        r_body: Box<STm>,
    },
    Map {
        span: Span,
        params: Vec<(String, STy)>,
        func_ty: STy,
        arg: Box<STm>,
        branches: Vec<(String, Box<STm>)>,
    },
    Iter {
        span: Span,
        target_ty: Option<STy>,
        scrut: Box<STm>,
        step_var: String,
        step_body: Box<STm>,
        bound: Box<STm>,
    },
    Ann(Span, Box<STm>, STy),
}

impl STm {
    pub fn span(&self) -> Span {
        match self {
            STm::Ident(s, _)
            | STm::Call(s, _, _)
            | STm::Nat(s, _)
            | STm::Unit(s)
            | STm::FF(s)
            | STm::TT(s)
            | STm::Pair(s, _, _)
            | STm::Fst(s, _)
            | STm::Snd(s, _)
            | STm::Succ(s, _)
            | STm::Norm(s, _)
            | STm::Add(s, _, _)
            | STm::Mul(s, _, _)
            | STm::Out(s, _)
            | STm::Inl(s, _, _)
            | STm::Inr(s, _, _)
            | STm::In(s, _, _)
            | STm::Absurd(s, _, _)
            | STm::Nil(s, _)
            | STm::Cons(s, _, _)
            | STm::DefVal(s, _)
            | STm::EmpZero(s, _, _)
            | STm::Case { span: s, .. }
            | STm::Map { span: s, .. }
            | STm::Iter { span: s, .. }
            | STm::Ann(s, _, _) => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub enum SBoundKind {
    Sub,
    StrictSub,
    Prec,
}

#[derive(Debug, Clone)]
pub enum SFm {
    Bot(Span),
    Top(Span),
    Eq(Span, STm, STm),
    Neq(Span, STm, STm),
    Sub(Span, STm, STm),
    StrictSub(Span, STm, STm),
    Prec(Span, STm, STm),
    Not(Span, Box<SFm>),
    And(Span, Box<SFm>, Box<SFm>),
    Or(Span, Box<SFm>, Box<SFm>),
    Imp(Span, Box<SFm>, Box<SFm>),
    Iff(Span, Box<SFm>, Box<SFm>),
    Forall {
        span: Span,
        var: String,
        ty: STy,
        bound: Option<(SBoundKind, STm)>,
        body: Box<SFm>,
    },
    Exists {
        span: Span,
        var: String,
        ty: STy,
        bound: Option<(SBoundKind, STm)>,
        body: Box<SFm>,
    },
}

impl SFm {
    pub fn span(&self) -> Span {
        match self {
            SFm::Bot(s)
            | SFm::Top(s)
            | SFm::Eq(s, _, _)
            | SFm::Neq(s, _, _)
            | SFm::Sub(s, _, _)
            | SFm::StrictSub(s, _, _)
            | SFm::Prec(s, _, _)
            | SFm::Not(s, _)
            | SFm::And(s, _, _)
            | SFm::Or(s, _, _)
            | SFm::Imp(s, _, _)
            | SFm::Iff(s, _, _)
            | SFm::Forall { span: s, .. }
            | SFm::Exists { span: s, .. } => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub enum SProof {
    By(Span, Vec<STactic>),
    Ref(Span, String, Vec<STm>),
    AxCall(Span, String, Vec<SAxArg>),
    Hole(Span, Option<String>),
}

impl SProof {
    pub fn span(&self) -> Span {
        match self {
            SProof::By(s, _) | SProof::Ref(s, _, _) | SProof::AxCall(s, _, _) | SProof::Hole(s, _) => {
                *s
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum SAxArg {
    Term(STm),
    Type(STy),
    Formula(SFm),
    ModeOrNat(Span, String),
    TermBinder(Span, String, STm),
    FmBinder(Span, String, SFm),
}

#[derive(Debug, Clone)]
pub enum SCasesPat {
    Ff,
    Tt,
    Zero,
    Succ(String),
    Nil,
    Cons(String, String),
    Leaf,
    Node(String, String),
    Inl(String),
    Inr(String),
    Pair(String, String),
    In(String),
}

#[derive(Debug, Clone)]
pub struct SCasesArm {
    pub span: Span,
    pub pat: SCasesPat,
    pub body: Vec<STactic>,
}

#[derive(Debug, Clone)]
pub enum STactic {
    Intro(Span, Vec<String>),
    BIntro(Span, String, String),
    Have(Span, String, SFm, SProof),
    Rw(Span, bool, SProof),
    Simp(Span),
    N1Ring(Span),
    N1Linarith(Span),
    SubAuto(Span),
    Contradiction(Span),
    Decide(Span),
    Delta0Lem(Span),
    UnfoldIter(Span, Vec<STactic>),
    Cases {
        span: Span,
        scrut: STm,
        eq_hyp: Option<String>,
        arms: Vec<SCasesArm>,
    },
    Hole(Span, Option<String>),
    Sym(Span),
    Left(Span),
    Right(Span),
    Exfalso(Span),
    Exists(Span, STm),
    Exact(Span, SProof),
    Assumption(Span),
    Trivial(Span),
    Refl(Span),
    SimpEq(Span),
    Cong {
        span: Span,
        var: String,
        var_ty: Option<STy>,
        template: STm,
        eq_proof: SProof,
    },
    Trans(Span, STm, Vec<STactic>, Vec<STactic>),
    TransSub(Span, STm, Vec<STactic>, Vec<STactic>),
    Split(Span, Vec<STactic>, Vec<STactic>),
    BExists(Span, STm, Vec<STactic>, Vec<STactic>),
    Apply(Span, SProof, Vec<Vec<STactic>>),
    CasesAnd {
        span: Span,
        scrut: SProof,
        h1: String,
        h2: String,
        body: Vec<STactic>,
    },
    CasesOr {
        span: Span,
        scrut: SProof,
        l_hyp: String,
        l_tacs: Vec<STactic>,
        r_hyp: String,
        r_tacs: Vec<STactic>,
    },
    CasesExists {
        span: Span,
        scrut: SProof,
        var: String,
        hyp: String,
        body: Vec<STactic>,
    },
    BCasesExists {
        span: Span,
        scrut: SProof,
        var: String,
        bnd_hyp: String,
        body_hyp: String,
        body: Vec<STactic>,
    },
    CasesSum {
        span: Span,
        scrut: STm,
        l_var: String,
        l_tacs: Vec<STactic>,
        r_var: String,
        r_tacs: Vec<STactic>,
    },
    ByLem {
        span: Span,
        phi: SFm,
        pos_hyp: String,
        pos_tacs: Vec<STactic>,
        neg_hyp: String,
        neg_tacs: Vec<STactic>,
    },
    ByCases {
        span: Span,
        phi: SFm,
        pos_hyp: String,
        pos_tacs: Vec<STactic>,
        neg_hyp: String,
        neg_tacs: Vec<STactic>,
    },
    N1Ind {
        span: Span,
        target: STm,
        zero_tacs: Vec<STactic>,
        k_var: String,
        ih_hyp: String,
        succ_tacs: Vec<STactic>,
    },
    ListInd {
        span: Span,
        target: STm,
        nil_tacs: Vec<STactic>,
        h_var: String,
        t_var: String,
        ih_hyp: String,
        cons_tacs: Vec<STactic>,
    },
    TreeInd {
        span: Span,
        target: STm,
        leaf_tacs: Vec<STactic>,
        l_var: String,
        r_var: String,
        ihl_hyp: String,
        ihr_hyp: String,
        node_tacs: Vec<STactic>,
    },
    SubInd {
        span: Span,
        hint: Option<Footprint>,
        target: STm,
        x_var: String,
        bnd_hyp: String,
        ih_hyp: String,
        body: Vec<STactic>,
    },
}

impl STactic {
    pub fn span(&self) -> Span {
        match self {
            STactic::Intro(s, _)
            | STactic::BIntro(s, _, _)
            | STactic::Have(s, _, _, _)
            | STactic::Rw(s, _, _)
            | STactic::Simp(s)
            | STactic::N1Ring(s)
            | STactic::N1Linarith(s)
            | STactic::SubAuto(s)
            | STactic::Contradiction(s)
            | STactic::Decide(s)
            | STactic::Delta0Lem(s)
            | STactic::UnfoldIter(s, _)
            | STactic::Cases { span: s, .. }
            | STactic::Hole(s, _)
            | STactic::Sym(s)
            | STactic::Left(s)
            | STactic::Right(s)
            | STactic::Exfalso(s)
            | STactic::Exists(s, _)
            | STactic::Exact(s, _)
            | STactic::Assumption(s)
            | STactic::Trivial(s)
            | STactic::Refl(s)
            | STactic::SimpEq(s)
            | STactic::Cong { span: s, .. }
            | STactic::Trans(s, _, _, _)
            | STactic::TransSub(s, _, _, _)
            | STactic::Split(s, _, _)
            | STactic::BExists(s, _, _, _)
            | STactic::Apply(s, _, _)
            | STactic::CasesAnd { span: s, .. }
            | STactic::CasesOr { span: s, .. }
            | STactic::CasesExists { span: s, .. }
            | STactic::BCasesExists { span: s, .. }
            | STactic::CasesSum { span: s, .. }
            | STactic::ByLem { span: s, .. }
            | STactic::ByCases { span: s, .. }
            | STactic::N1Ind { span: s, .. }
            | STactic::ListInd { span: s, .. }
            | STactic::TreeInd { span: s, .. }
            | STactic::SubInd { span: s, .. } => *s,
        }
    }
}
