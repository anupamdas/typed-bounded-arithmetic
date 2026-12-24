//! Recursive-descent parser for `.polly` surface syntax (Layer 2).

use crate::surface::ast::*;
use crate::surface::lexer::{tokenize, Span, SurfaceError, TokKind, Token};

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(toks: Vec<Token>) -> Self {
        Self { toks, pos: 0 }
    }

    fn peek(&self) -> &Token {
        &self.toks[self.pos]
    }

    fn span(&self) -> Span {
        self.peek().span
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek().kind, TokKind::Eof)
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if !matches!(t.kind, TokKind::Eof) {
            self.pos += 1;
        }
        t
    }

    fn eat_kind(&mut self, kind: &TokKind) -> bool {
        if &self.peek().kind == kind {
            self.bump();
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokKind::Ident(s) if s == kw)
            && {
                self.bump();
                true
            }
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokKind::Ident(s) if s == kw)
    }

    fn expect_kind(&mut self, kind: TokKind, msg: &str) -> Result<Span, SurfaceError> {
        let sp = self.span();
        if self.peek().kind == kind {
            self.bump();
            Ok(sp)
        } else {
            Err(SurfaceError::new(sp, msg))
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<Span, SurfaceError> {
        let sp = self.span();
        if self.is_kw(kw) {
            self.bump();
            Ok(sp)
        } else {
            Err(SurfaceError::new(sp, format!("expected `{}`", kw)))
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<(Span, String), SurfaceError> {
        let sp = self.span();
        match &self.peek().kind {
            TokKind::Ident(s) => {
                let s = s.clone();
                self.bump();
                Ok((sp, s))
            }
            _ => Err(SurfaceError::new(sp, format!("expected {}", what))),
        }
    }

    fn expect_nat(&mut self, what: &str) -> Result<(Span, usize), SurfaceError> {
        let sp = self.span();
        match self.peek().kind {
            TokKind::NatLit(n) => {
                self.bump();
                Ok((sp, n))
            }
            _ => Err(SurfaceError::new(sp, format!("expected {}", what))),
        }
    }

    fn parse_qname(&mut self, first: String) -> Result<String, SurfaceError> {
        let mut out = first;
        while self.eat_kind(&TokKind::Dot) {
            let (_, seg) = self.expect_ident("identifier after `.`")?;
            out.push('.');
            out.push_str(&seg);
        }
        Ok(out)
    }

    pub fn parse_module(&mut self) -> Result<SModule, SurfaceError> {
        let name = if self.eat_kw("module") {
            let (_, n) = self.expect_ident("module name")?;
            let _ = self.eat_kind(&TokKind::Semi);
            n
        } else {
            "module".to_string()
        };
        let mut imports = Vec::new();
        while self.is_kw("import") {
            let sp = self.span();
            self.bump();
            let (_, first_seg) = self.expect_ident("module import path")?;
            let mut path = vec![first_seg];
            while self.eat_kind(&TokKind::Dot) {
                let (_, seg) = self.expect_ident("module path segment after `.`")?;
                path.push(seg);
            }
            let alias = if self.eat_kw("as") {
                let (_, a) = self.expect_ident("import alias")?;
                Some(a)
            } else {
                None
            };
            let _ = self.eat_kind(&TokKind::Semi);
            imports.push(SImport { span: sp, path, alias });
        }
        let mut decls = Vec::new();
        while !self.at_eof() {
            decls.push(self.parse_decl()?);
            while self.eat_kind(&TokKind::Semi) {}
        }
        Ok(SModule {
            name,
            imports,
            decls,
        })
    }

    fn parse_decl(&mut self) -> Result<SDecl, SurfaceError> {
        let sp = self.span();
        if self.is_kw("import") {
            return Err(SurfaceError::new(
                sp,
                "`import` declarations must appear at the top of the module",
            ));
        }
        if self.eat_kw("type") {
            let (_, name) = self.expect_ident("type name")?;
            let mut params = Vec::new();
            if self.eat_kind(&TokKind::LParen) {
                if !self.eat_kind(&TokKind::RParen) {
                    loop {
                        let (_, p) = self.expect_ident("type parameter")?;
                        params.push(p);
                        if self.eat_kind(&TokKind::RParen) {
                            break;
                        }
                        self.expect_kind(TokKind::Comma, "expected `,` or `)` in type params")?;
                    }
                }
            }
            self.expect_kind(TokKind::Assign, "expected `:=` in type definition")?;
            let body = self.parse_ty()?;
            return Ok(SDecl::TypeDef {
                span: sp,
                name,
                params,
                body,
            });
        }

        if self.eat_kw("def") {
            let (_, name) = self.expect_ident("definition name")?;
            let params = self.parse_param_list()?;
            self.expect_kind(TokKind::Colon, "expected `:` and return type in `def`")?;
            let ret = self.parse_ty()?;
            self.expect_kind(TokKind::Assign, "expected `:=` in `def`")?;
            let body = self.parse_tm()?;
            return Ok(SDecl::TermDef {
                span: sp,
                name,
                params,
                ret,
                body,
            });
        }

        if self.eat_kw("rec") {
            self.expect_kw("def")?;
            let (_, name) = self.expect_ident("recursive definition name")?;
            let params = self.parse_param_list()?;
            self.expect_kind(TokKind::Colon, "expected `:` and return type in `rec def`")?;
            let ret = self.parse_ty()?;
            let bound = if self.eat_kw("bounded_by") {
                Some(self.parse_tm()?)
            } else {
                None
            };
            self.expect_kind(TokKind::Assign, "expected `:=` in `rec def`")?;
            let body = self.parse_rec_body()?;
            return Ok(SDecl::RecDef {
                span: sp,
                name,
                params,
                ret,
                bound,
                body,
            });
        }

        if self.eat_kw("theorem") || self.eat_kw("lemma") {
            let max_footprint = if self.eat_kind(&TokKind::LBracket) {
                let fp = self.parse_theory_budget()?;
                self.expect_kind(TokKind::RBracket, "expected `]` after theory tag")?;
                Some(fp)
            } else {
                None
            };
            let (_, name) = self.expect_ident("theorem name")?;
            let params = self.parse_param_list()?;
            self.expect_kind(TokKind::Colon, "expected `:` before theorem goal")?;
            let goal = self.parse_fm()?;
            if matches!(self.peek().kind, TokKind::LBracket) {
                return Err(SurfaceError::new(
                    self.span(),
                    "theory tag `[...]` must appear immediately after `theorem` or `lemma` (e.g. `theorem [PV] name ...`)",
                ));
            }
            self.expect_kind(TokKind::Assign, "expected `:=` before theorem proof")?;
            let proof = self.parse_proof()?;
            return Ok(SDecl::Theorem {
                span: sp,
                name,
                params,
                goal,
                max_footprint,
                proof,
            });
        }

        Err(SurfaceError::new(
            sp,
            "expected top-level `type`, `def`, `rec def`, `theorem`, or `lemma`",
        ))
    }

    fn parse_rec_binders_n(&mut self, whats: &[&str]) -> Result<Vec<String>, SurfaceError> {
        let mut out = Vec::with_capacity(whats.len());
        if self.eat_kind(&TokKind::LParen) {
            for (i, w) in whats.iter().enumerate() {
                if i > 0 {
                    self.expect_kind(TokKind::Comma, "expected `,` in pattern")?;
                }
                out.push(self.expect_ident(w)?.1);
            }
            self.expect_kind(TokKind::RParen, "expected `)` in pattern")?;
        } else {
            for w in whats {
                out.push(self.expect_ident(w)?.1);
            }
        }
        Ok(out)
    }

    fn parse_rec_body(&mut self) -> Result<SRecBody, SurfaceError> {
        let sp = self.span();
        if self.eat_kw("on") {
            let (_, scrut) = self.expect_ident("scrutinee parameter name after `on`")?;
            self.expect_kw("step")?;
            let paren = self.eat_kind(&TokKind::LParen);
            let (_, z_var) = self.expect_ident("step binder variable")?;
            self.expect_kind(TokKind::DArrow, "expected `=>` after step binder")?;
            let step_body = self.parse_tm()?;
            if paren {
                self.expect_kind(TokKind::RParen, "expected `)` after step body")?;
            }
            return Ok(SRecBody::FunctorStep {
                scrut,
                z_var,
                step_body,
            });
        }
        self.expect_kw("match")?;
        let (_, scrut) = self.expect_ident("scrutinee parameter name in `match`")?;
        self.expect_kind(TokKind::LBrace, "expected `{` in `match`")?;
        let _ = self.eat_kind(&TokKind::Pipe);

        #[derive(Clone)]
        enum Arm {
            Zero(STm),
            Succ(String, String, STm),
            Nil(STm),
            Cons(String, String, String, STm),
            Leaf(STm),
            Node(String, String, String, String, STm),
        }

        let mut arms = Vec::new();
        while !matches!(self.peek().kind, TokKind::RBrace) {
            let arm_sp = self.span();
            let arm = if let TokKind::NatLit(0) = self.peek().kind {
                self.bump();
                self.expect_kind(TokKind::DArrow, "expected `=>` after `0`")?;
                Arm::Zero(self.parse_tm()?)
            } else {
                let (_, kw) = self.expect_ident("constructor pattern in `rec def`")?;
                match kw.as_str() {
                    "zero" => {
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `zero`")?;
                        Arm::Zero(self.parse_tm()?)
                    }
                    "succ" => {
                        let vs = self.parse_rec_binders_n(&["predecessor var", "recursive var"])?;
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `succ`")?;
                        Arm::Succ(vs[0].clone(), vs[1].clone(), self.parse_tm()?)
                    }
                    "nil" => {
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `nil`")?;
                        Arm::Nil(self.parse_tm()?)
                    }
                    "cons" => {
                        let vs = self.parse_rec_binders_n(&[
                            "head var",
                            "tail var",
                            "recursive result var",
                        ])?;
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `cons`")?;
                        Arm::Cons(
                            vs[0].clone(),
                            vs[1].clone(),
                            vs[2].clone(),
                            self.parse_tm()?,
                        )
                    }
                    "leaf" => {
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `leaf`")?;
                        Arm::Leaf(self.parse_tm()?)
                    }
                    "node" => {
                        let vs = self.parse_rec_binders_n(&[
                            "left var",
                            "right var",
                            "left recursive var",
                            "right recursive var",
                        ])?;
                        self.expect_kind(TokKind::DArrow, "expected `=>` after `node`")?;
                        Arm::Node(
                            vs[0].clone(),
                            vs[1].clone(),
                            vs[2].clone(),
                            vs[3].clone(),
                            self.parse_tm()?,
                        )
                    }
                    other => {
                        return Err(SurfaceError::new(
                            arm_sp,
                            format!("unknown `rec def` match constructor `{}`", other),
                        ))
                    }
                }
            };
            arms.push(arm);
            if !self.eat_kind(&TokKind::Pipe) {
                break;
            }
        }
        self.expect_kind(TokKind::RBrace, "expected `}` after `match`")?;
        if arms.len() != 2 {
            return Err(SurfaceError::new(
                sp,
                "`rec def` match expects exactly two exhaustive constructor branches",
            ));
        }
        let a0 = arms.remove(0);
        let a1 = arms.remove(0);
        match (a0, a1) {
            (Arm::Zero(z), Arm::Succ(k, r, s)) | (Arm::Succ(k, r, s), Arm::Zero(z)) => {
                Ok(SRecBody::N1Match {
                    scrut,
                    zero_body: z,
                    k_var: k,
                    rec_var: r,
                    succ_body: s,
                })
            }
            (Arm::Nil(n), Arm::Cons(h, t, r, c)) | (Arm::Cons(h, t, r, c), Arm::Nil(n)) => {
                Ok(SRecBody::ListMatch {
                    scrut,
                    nil_body: n,
                    h_var: h,
                    t_var: t,
                    rec_var: r,
                    cons_body: c,
                })
            }
            (Arm::Leaf(lf), Arm::Node(l, r, rl, rr, nd))
            | (Arm::Node(l, r, rl, rr, nd), Arm::Leaf(lf)) => Ok(SRecBody::TreeMatch {
                scrut,
                leaf_body: lf,
                l_var: l,
                r_var: r,
                rec_l_var: rl,
                rec_r_var: rr,
                node_body: nd,
            }),
            _ => Err(SurfaceError::new(
                sp,
                "mismatched constructor pair in `rec def` match",
            )),
        }
    }

    fn parse_param_list(&mut self) -> Result<Vec<(String, STy)>, SurfaceError> {
        let mut params = Vec::new();
        while self.eat_kind(&TokKind::LParen) {
            let mut names = Vec::new();
            loop {
                let (_, n) = self.expect_ident("parameter name")?;
                names.push(n);
                if self.eat_kind(&TokKind::Colon) {
                    break;
                }
                let _ = self.eat_kind(&TokKind::Comma);
            }
            let ty = self.parse_ty()?;
            self.expect_kind(TokKind::RParen, "expected `)` after parameter binding")?;
            for n in names {
                params.push((n, ty.clone()));
            }
        }
        Ok(params)
    }

    fn parse_theory_budget(&mut self) -> Result<STheoryBudget, SurfaceError> {
        let (sp, tag) = self.expect_ident("theory name (IPV, PV, IS12, S12, ..., IS2, S2)")?;
        let core = tag.strip_prefix("mu").unwrap_or(tag.as_str());
        match core {
            "IPV" => Ok(STheoryBudget::ipv()),
            "PV" => Ok(STheoryBudget::pv()),
            "IS2" => {
                if matches!(self.peek().kind, TokKind::LParen) {
                    return Err(SurfaceError::new(
                        sp,
                        "use `[IS12]`, `[IS22]`, ... instead of `[IS2(i)]` (`[IS2]` is the union of all `IS^i_2`)",
                    ));
                }
                Ok(STheoryBudget::IS2)
            }
            "S2" => {
                if matches!(self.peek().kind, TokKind::LParen) {
                    return Err(SurfaceError::new(
                        sp,
                        "use `[S12]`, `[S22]`, ... instead of `[S2(i)]` (`[S2]` is the union of all `S^i_2`)",
                    ));
                }
                Ok(STheoryBudget::S2)
            }
            _ => {
                if core.starts_with("IS") && core.ends_with('2') && core.len() > 3 {
                    let mid = &core[2..core.len() - 1];
                    let digits = mid.strip_suffix('_').unwrap_or(mid);
                    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                        let i = digits.parse::<usize>().map_err(|_| {
                            SurfaceError::new(sp, format!("invalid tier index in `{}`", tag))
                        })?;
                        return Ok(STheoryBudget::isi2(i));
                    }
                } else if core.starts_with('S') && core.ends_with('2') && core.len() > 2 {
                    let mid = &core[1..core.len() - 1];
                    let digits = mid.strip_suffix('_').unwrap_or(mid);
                    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                        let i = digits.parse::<usize>().map_err(|_| {
                            SurfaceError::new(sp, format!("invalid tier index in `{}`", tag))
                        })?;
                        return Ok(STheoryBudget::si2(i));
                    }
                }
                Err(SurfaceError::new(
                    sp,
                    format!(
                        "unknown theory `{}` (expected IPV, PV, IS12, S12, IS22, S22, ..., IS2, or S2)",
                        tag
                    ),
                ))
            }
        }
    }

    // ---- Types: `+` weakest, then `*`, then atoms ----

    pub fn parse_ty(&mut self) -> Result<STy, SurfaceError> {
        self.parse_ty_sum()
    }

    fn parse_ty_sum(&mut self) -> Result<STy, SurfaceError> {
        let mut lhs = self.parse_ty_prod()?;
        while self.eat_kind(&TokKind::Plus) {
            let sp = lhs.span();
            let rhs = self.parse_ty_prod()?;
            lhs = STy::Sum(sp, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_ty_prod(&mut self) -> Result<STy, SurfaceError> {
        let mut lhs = self.parse_ty_atom()?;
        while self.eat_kind(&TokKind::Star) {
            let sp = lhs.span();
            let rhs = self.parse_ty_atom()?;
            lhs = STy::Prod(sp, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_ty_atom(&mut self) -> Result<STy, SurfaceError> {
        let sp = self.span();
        if self.eat_kind(&TokKind::LParen) {
            let t = self.parse_ty()?;
            self.expect_kind(TokKind::RParen, "expected `)` in type")?;
            return Ok(t);
        }
        match &self.peek().kind {
            TokKind::NatLit(0) => {
                self.bump();
                Ok(STy::Zero(sp))
            }
            TokKind::NatLit(1) => {
                self.bump();
                Ok(STy::One(sp))
            }
            TokKind::NatLit(2) => {
                self.bump();
                Ok(STy::Two(sp))
            }
            TokKind::Ident(s) => {
                let name = s.clone();
                self.bump();
                match name.as_str() {
                    "Zero" => Ok(STy::Zero(sp)),
                    "One" | "Unit" => Ok(STy::One(sp)),
                    "Two" | "Bool" => Ok(STy::Two(sp)),
                    "N1" | "Nat1" => Ok(STy::N1(sp)),
                    "W2" => Ok(STy::W2(sp)),
                    "PureTree" => Ok(STy::PureTree(sp)),
                    "List" => {
                        self.expect_kind(TokKind::LParen, "expected `(T)` after `List`")?;
                        let inner = self.parse_ty()?;
                        self.expect_kind(TokKind::RParen, "expected `)`")?;
                        Ok(STy::List(sp, Box::new(inner)))
                    }
                    "Rose" => {
                        self.expect_kind(TokKind::LParen, "expected `(T)` after `Rose`")?;
                        let inner = self.parse_ty()?;
                        self.expect_kind(TokKind::RParen, "expected `)`")?;
                        Ok(STy::Rose(sp, Box::new(inner)))
                    }
                    "mu" => {
                        let (_, binder) = self.expect_ident("mu binder variable")?;
                        self.expect_kind(TokKind::Dot, "expected `.` after `mu` variable")?;
                        let body = self.parse_ty()?;
                        Ok(STy::Mu(sp, binder, Box::new(body)))
                    }
                    _ => {
                        let name = self.parse_qname(name)?;
                        let mut args = Vec::new();
                        if self.eat_kind(&TokKind::LParen) {
                            if !self.eat_kind(&TokKind::RParen) {
                                loop {
                                    args.push(self.parse_ty()?);
                                    if self.eat_kind(&TokKind::RParen) {
                                        break;
                                    }
                                    self.expect_kind(TokKind::Comma, "expected `,` or `)`")?;
                                }
                            }
                        }
                        Ok(STy::App(sp, name, args))
                    }
                }
            }
            _ => Err(SurfaceError::new(sp, "expected type expression")),
        }
    }

    // ---- Terms: `+` weakest, then `*`, then atoms ----

    pub fn parse_tm(&mut self) -> Result<STm, SurfaceError> {
        self.parse_tm_add()
    }

    fn parse_tm_add(&mut self) -> Result<STm, SurfaceError> {
        let mut lhs = self.parse_tm_mul()?;
        while self.eat_kind(&TokKind::Plus) {
            let sp = lhs.span();
            let rhs = self.parse_tm_mul()?;
            lhs = STm::Add(sp, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_tm_mul(&mut self) -> Result<STm, SurfaceError> {
        let mut lhs = self.parse_tm_atom()?;
        while self.eat_kind(&TokKind::Star) {
            let sp = lhs.span();
            let rhs = self.parse_tm_atom()?;
            lhs = STm::Mul(sp, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_opt_bracket_one_ty(&mut self) -> Result<Option<STy>, SurfaceError> {
        if self.eat_kind(&TokKind::LBracket) {
            let t = self.parse_ty()?;
            self.expect_kind(TokKind::RBracket, "expected `]`")?;
            Ok(Some(t))
        } else {
            Ok(None)
        }
    }

    fn parse_opt_bracket_pair_ty(&mut self) -> Result<Option<(STy, STy)>, SurfaceError> {
        if self.eat_kind(&TokKind::LBracket) {
            let t1 = self.parse_ty()?;
            if self.eat_kind(&TokKind::Comma) {
                let t2 = self.parse_ty()?;
                self.expect_kind(TokKind::RBracket, "expected `]`")?;
                Ok(Some((t1, t2)))
            } else {
                // Single omitted complement annotation is not ambiguous if we require `[T1, T2]`;
                // allow `[T1, T2]` or error clearly.
                Err(SurfaceError::new(
                    self.span(),
                    "expected `[LeftTy, RightTy]` inside inj annotation",
                ))
            }
        } else {
            Ok(None)
        }
    }

    fn parse_tm_atom(&mut self) -> Result<STm, SurfaceError> {
        let sp = self.span();
        if self.eat_kind(&TokKind::LParen) {
            if self.eat_kind(&TokKind::RParen) {
                return Ok(STm::Unit(sp));
            }
            let first = self.parse_tm()?;
            if self.eat_kind(&TokKind::Colon) {
                let ty = self.parse_ty()?;
                self.expect_kind(TokKind::RParen, "expected `)` after type ascription")?;
                return Ok(STm::Ann(sp, Box::new(first), ty));
            }
            if self.eat_kind(&TokKind::Comma) {
                let second = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)` after pair")?;
                return Ok(STm::Pair(sp, Box::new(first), Box::new(second)));
            }
            self.expect_kind(TokKind::RParen, "expected `)`")?;
            return Ok(first);
        }

        if self.eat_kind(&TokKind::Pipe) {
            let inner = self.parse_tm()?;
            self.expect_kind(TokKind::Pipe, "expected closing `|` around norm `|...|`")?;
            return Ok(STm::Norm(sp, Box::new(inner)));
        }

        if let TokKind::NatLit(n) = self.peek().kind {
            self.bump();
            return Ok(STm::Nat(sp, n));
        }

        let (_, name) = self.expect_ident("term")?;
        match name.as_str() {
            "unit" => Ok(STm::Unit(sp)),
            "zero" => Ok(STm::Nat(sp, 0)),
            "ff" | "false" => Ok(STm::FF(sp)),
            "tt" | "true" => Ok(STm::TT(sp)),
            "nil" => {
                let ty = self.parse_opt_bracket_one_ty()?;
                Ok(STm::Nil(sp, ty))
            }
            "cons" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `cons`")?;
                let h = self.parse_tm()?;
                self.expect_kind(TokKind::Comma, "expected `,` in `cons`")?;
                let t = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Cons(sp, Box::new(h), Box::new(t)))
            }
            "pair" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `pair`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::Comma, "expected `,` in `pair`")?;
                let b = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Pair(sp, Box::new(a), Box::new(b)))
            }
            "fst" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `fst`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Fst(sp, Box::new(a)))
            }
            "snd" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `snd`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Snd(sp, Box::new(a)))
            }
            "succ" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `succ`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Succ(sp, Box::new(a)))
            }
            "norm" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `norm`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Norm(sp, Box::new(a)))
            }
            "out" => {
                self.expect_kind(TokKind::LParen, "expected `(` after `out`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Out(sp, Box::new(a)))
            }
            "in" => {
                let mu_ty = self.parse_opt_bracket_one_ty()?;
                self.expect_kind(TokKind::LParen, "expected `(` after `in`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::In(sp, mu_ty, Box::new(a)))
            }
            "inl" => {
                let ann = self.parse_opt_bracket_pair_ty()?;
                self.expect_kind(TokKind::LParen, "expected `(` after `inl`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Inl(sp, ann, Box::new(a)))
            }
            "inr" => {
                let ann = self.parse_opt_bracket_pair_ty()?;
                self.expect_kind(TokKind::LParen, "expected `(` after `inr`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Inr(sp, ann, Box::new(a)))
            }
            "absurd" => {
                let ty = self.parse_opt_bracket_one_ty()?;
                self.expect_kind(TokKind::LParen, "expected `(` after `absurd`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::Absurd(sp, ty, Box::new(a)))
            }
            "def_val" => {
                self.expect_kind(TokKind::LBracket, "expected `[T]` after `def_val`")?;
                let ty = self.parse_ty()?;
                self.expect_kind(TokKind::RBracket, "expected `]`")?;
                Ok(STm::DefVal(sp, ty))
            }
            "emp_zero" => {
                self.expect_kind(TokKind::LBracket, "expected `[T]` after `emp_zero`")?;
                let ty = self.parse_ty()?;
                self.expect_kind(TokKind::RBracket, "expected `]`")?;
                self.expect_kind(TokKind::LParen, "expected `(t)` after `emp_zero[T]`")?;
                let a = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                Ok(STm::EmpZero(sp, ty, Box::new(a)))
            }
            "case" => {
                let scrut = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `case`")?;
                self.expect_kw("inl")?;
                let (_, l_var) = self.expect_ident("left binder variable in `case`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` in `case`")?;
                let l_body = self.parse_tm()?;
                self.expect_kind(TokKind::Pipe, "expected `|` before `inr` branch in `case`")?;
                self.expect_kw("inr")?;
                let (_, r_var) = self.expect_ident("right binder variable in `case`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` in `case`")?;
                let r_body = self.parse_tm()?;
                self.expect_kind(TokKind::RBrace, "expected `}` after `case`")?;
                Ok(STm::Case {
                    span: sp,
                    scrut: Box::new(scrut),
                    l_var,
                    l_body: Box::new(l_body),
                    r_var,
                    r_body: Box::new(r_body),
                })
            }
            "map" => {
                self.expect_kind(TokKind::LBracket, "expected `[` after `map`")?;
                let mut params = Vec::new();
                loop {
                    let (_, x) = self.expect_ident("type variable in `map`")?;
                    self.expect_kind(TokKind::Colon, "expected `:` in `map` parameter")?;
                    let ty = self.parse_ty()?;
                    params.push((x, ty));
                    if self.eat_kind(&TokKind::DArrow) {
                        break;
                    }
                    self.expect_kind(TokKind::Comma, "expected `,` or `=>` in `map`")?;
                }
                let func_ty = self.parse_ty()?;
                self.expect_kind(TokKind::RBracket, "expected `]` after `map` functor")?;
                self.expect_kind(TokKind::LParen, "expected `(` in `map`")?;
                let arg = self.parse_tm()?;
                let mut branches = Vec::new();
                while self.eat_kind(&TokKind::Comma) {
                    let (_, bvar) = self.expect_ident("branch variable in `map`")?;
                    self.expect_kind(TokKind::DArrow, "expected `=>` in `map` branch")?;
                    let bbody = self.parse_tm()?;
                    branches.push((bvar, Box::new(bbody)));
                }
                self.expect_kind(TokKind::RParen, "expected `)` after `map` branches")?;
                Ok(STm::Map {
                    span: sp,
                    params,
                    func_ty,
                    arg: Box::new(arg),
                    branches,
                })
            }
            "iter" => {
                let target_ty = self.parse_opt_bracket_one_ty()?;
                self.expect_kind(TokKind::LParen, "expected `(` after `iter`")?;
                let scrut = self.parse_tm()?;
                self.expect_kind(TokKind::Comma, "expected `,` after `iter` scrutinee")?;
                let (_, step_var) = self.expect_ident("step binder variable in `iter`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` in `iter` step")?;
                let step_body = self.parse_tm()?;
                self.expect_kind(TokKind::Comma, "expected `,` after `iter` step")?;
                let bound = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)` after `iter` bound")?;
                Ok(STm::Iter {
                    span: sp,
                    target_ty,
                    scrut: Box::new(scrut),
                    step_var,
                    step_body: Box::new(step_body),
                    bound: Box::new(bound),
                })
            }
            "if" => {
                let cond = self.parse_tm()?;
                let (then_tm, else_tm) = if self.eat_kw("then") {
                    let t = self.parse_tm()?;
                    self.expect_kw("else")?;
                    let e = self.parse_tm()?;
                    (t, e)
                } else {
                    self.expect_kind(TokKind::LBrace, "expected `then` or `{` after `if` condition")?;
                    let t = self.parse_tm()?;
                    self.expect_kind(TokKind::RBrace, "expected `}` after `if` then-branch")?;
                    self.expect_kw("else")?;
                    let e = if self.eat_kind(&TokKind::LBrace) {
                        let inner = self.parse_tm()?;
                        self.expect_kind(TokKind::RBrace, "expected `}` after `else` branch")?;
                        inner
                    } else {
                        self.parse_tm()?
                    };
                    (t, e)
                };
                Ok(STm::If(sp, Box::new(cond), Box::new(then_tm), Box::new(else_tm)))
            }
            "match" => {
                let scrut = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` after `match` scrutinee")?;
                let _ = self.eat_kind(&TokKind::Pipe);
                let mut arms = Vec::new();
                loop {
                    let arm_sp = self.span();
                    let pat = if matches!(self.peek().kind, TokKind::NatLit(0)) {
                        self.bump();
                        STmMatchPat::Zero
                    } else {
                        let (_, kw) = self.expect_ident("pattern constructor in `match`")?;
                        match kw.as_str() {
                            "ff" | "false" => STmMatchPat::Ff,
                            "tt" | "true" => STmMatchPat::Tt,
                            "zero" => STmMatchPat::Zero,
                            "succ" => {
                                let vs = self.parse_rec_binders_n(&["predecessor var"])?;
                                STmMatchPat::Succ(vs[0].clone())
                            }
                            "nil" => STmMatchPat::Nil,
                            "cons" => {
                                let vs = self.parse_rec_binders_n(&["head var", "tail var"])?;
                                STmMatchPat::Cons(vs[0].clone(), vs[1].clone())
                            }
                            "leaf" => STmMatchPat::Leaf,
                            "node" => {
                                let vs = self.parse_rec_binders_n(&["left var", "right var"])?;
                                STmMatchPat::Node(vs[0].clone(), vs[1].clone())
                            }
                            "inl" => {
                                let vs = self.parse_rec_binders_n(&["left var"])?;
                                STmMatchPat::Inl(vs[0].clone())
                            }
                            "inr" => {
                                let vs = self.parse_rec_binders_n(&["right var"])?;
                                STmMatchPat::Inr(vs[0].clone())
                            }
                            other => {
                                return Err(SurfaceError::new(
                                    arm_sp,
                                    format!("unknown pattern constructor `{}` in term `match`", other),
                                ))
                            }
                        }
                    };
                    self.expect_kind(TokKind::DArrow, "expected `=>` after `match` pattern")?;
                    let body = self.parse_tm()?;
                    arms.push(STmMatchArm {
                        span: arm_sp,
                        pat,
                        body,
                    });
                    if !self.eat_kind(&TokKind::Pipe) {
                        break;
                    }
                }
                self.expect_kind(TokKind::RBrace, "expected `}` after `match`")?;
                Ok(STm::Match {
                    span: sp,
                    scrut: Box::new(scrut),
                    arms,
                })
            }
            _ => {
                let name = self.parse_qname(name)?;
                if self.eat_kind(&TokKind::LParen) {
                    let mut args = Vec::new();
                    if !self.eat_kind(&TokKind::RParen) {
                        loop {
                            args.push(self.parse_tm()?);
                            if self.eat_kind(&TokKind::RParen) {
                                break;
                            }
                            self.expect_kind(TokKind::Comma, "expected `,` or `)` in call")?;
                        }
                    }
                    Ok(STm::Call(sp, name, args))
                } else {
                    Ok(STm::Ident(sp, name))
                }
            }
        }
    }

    // ---- Formulas ----

    pub fn parse_fm(&mut self) -> Result<SFm, SurfaceError> {
        self.parse_fm_quant()
    }

    fn parse_fm_quant(&mut self) -> Result<SFm, SurfaceError> {
        let sp = self.span();
        if self.eat_kw("forall") {
            let binders = self.parse_quant_binders()?;
            self.expect_kind(TokKind::Comma, "expected `,` after `forall` binders")?;
            let mut body = self.parse_fm()?;
            for (var, ty, bound) in binders.into_iter().rev() {
                body = SFm::Forall {
                    span: sp,
                    var,
                    ty,
                    bound,
                    body: Box::new(body),
                };
            }
            return Ok(body);
        }
        if self.eat_kw("exists") {
            let binders = self.parse_quant_binders()?;
            self.expect_kind(TokKind::Comma, "expected `,` after `exists` binders")?;
            let mut body = self.parse_fm()?;
            for (var, ty, bound) in binders.into_iter().rev() {
                body = SFm::Exists {
                    span: sp,
                    var,
                    ty,
                    bound,
                    body: Box::new(body),
                };
            }
            return Ok(body);
        }
        self.parse_fm_iff()
    }

    fn parse_quant_binders(
        &mut self,
    ) -> Result<Vec<(String, STy, Option<(SBoundKind, STm)>)>, SurfaceError> {
        let mut binders = Vec::new();
        if self.eat_kind(&TokKind::LParen) {
            loop {
                let (_, var) = self.expect_ident("quantified variable")?;
                self.expect_kind(TokKind::Colon, "expected `:` in quantifier binder")?;
                let ty = self.parse_ty()?;
                let bound = if self.eat_kind(&TokKind::Le) {
                    Some((SBoundKind::Sub, self.parse_tm()?))
                } else if self.eat_kind(&TokKind::Lt) {
                    Some((SBoundKind::StrictSub, self.parse_tm()?))
                } else if self.eat_kind(&TokKind::LeNorm) {
                    Some((SBoundKind::Prec, self.parse_tm()?))
                } else {
                    None
                };
                self.expect_kind(TokKind::RParen, "expected `)` in quantifier binder")?;
                binders.push((var, ty, bound));
                if !self.eat_kind(&TokKind::LParen) {
                    break;
                }
            }
        } else {
            let (_, var) = self.expect_ident("quantified variable")?;
            self.expect_kind(TokKind::Colon, "expected `:` in quantifier binder")?;
            let ty = self.parse_ty()?;
            let bound = if self.eat_kind(&TokKind::Le) {
                Some((SBoundKind::Sub, self.parse_tm()?))
            } else if self.eat_kind(&TokKind::Lt) {
                Some((SBoundKind::StrictSub, self.parse_tm()?))
            } else if self.eat_kind(&TokKind::LeNorm) {
                Some((SBoundKind::Prec, self.parse_tm()?))
            } else {
                None
            };
            binders.push((var, ty, bound));
        }
        Ok(binders)
    }

    fn parse_fm_iff(&mut self) -> Result<SFm, SurfaceError> {
        let lhs = self.parse_fm_imp()?;
        if self.eat_kind(&TokKind::Iff) {
            let sp = lhs.span();
            let rhs = self.parse_fm_iff()?;
            Ok(SFm::Iff(sp, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_fm_imp(&mut self) -> Result<SFm, SurfaceError> {
        let lhs = self.parse_fm_or()?;
        if self.eat_kind(&TokKind::Arrow) {
            let sp = lhs.span();
            let rhs = self.parse_fm()?;
            Ok(SFm::Imp(sp, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_fm_or(&mut self) -> Result<SFm, SurfaceError> {
        let lhs = self.parse_fm_and()?;
        if self.eat_kind(&TokKind::Or) {
            let sp = lhs.span();
            let rhs = self.parse_fm_or()?;
            Ok(SFm::Or(sp, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_fm_and(&mut self) -> Result<SFm, SurfaceError> {
        let lhs = self.parse_fm_neg()?;
        if self.eat_kind(&TokKind::And) {
            let sp = lhs.span();
            let rhs = self.parse_fm_and()?;
            Ok(SFm::And(sp, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_fm_neg(&mut self) -> Result<SFm, SurfaceError> {
        if matches!(&self.peek().kind, TokKind::Ident(s) if s == "forall" || s == "exists") {
            return self.parse_fm_quant();
        }
        let sp = self.span();
        if self.eat_kind(&TokKind::Tilde) || self.eat_kw("not") {
            let sub = self.parse_fm_neg()?;
            Ok(SFm::Not(sp, Box::new(sub)))
        } else {
            self.parse_fm_atom()
        }
    }

    fn parse_fm_atom(&mut self) -> Result<SFm, SurfaceError> {
        let sp = self.span();
        if self.eat_kw("bot") {
            return Ok(SFm::Bot(sp));
        }
        if self.eat_kw("top") {
            return Ok(SFm::Top(sp));
        }
        // Try relational term comparison first (so `(a + b) = c` works cleanly);
        // on failure backtrack and try `( fm )` when leading `(`.
        let saved = self.pos;
        if let Ok(lhs) = self.parse_tm() {
            if self.eat_kind(&TokKind::Eq) {
                let rhs = self.parse_tm()?;
                return Ok(SFm::Eq(sp, lhs, rhs));
            }
            if self.eat_kind(&TokKind::Neq) {
                let rhs = self.parse_tm()?;
                return Ok(SFm::Neq(sp, lhs, rhs));
            }
            if self.eat_kind(&TokKind::Le) {
                let rhs = self.parse_tm()?;
                return Ok(SFm::Sub(sp, lhs, rhs));
            }
            if self.eat_kind(&TokKind::Lt) {
                let rhs = self.parse_tm()?;
                return Ok(SFm::StrictSub(sp, lhs, rhs));
            }
            if self.eat_kind(&TokKind::LeNorm) {
                let rhs = self.parse_tm()?;
                return Ok(SFm::Prec(sp, lhs, rhs));
            }
        }
        self.pos = saved;

        if self.eat_kind(&TokKind::LParen) {
            let f = self.parse_fm()?;
            self.expect_kind(TokKind::RParen, "expected `)` around formula")?;
            return Ok(f);
        }

        Err(SurfaceError::new(sp, "expected atomic formula or relation"))
    }

    // ---- Proofs & Tactics ----

    pub fn parse_proof(&mut self) -> Result<SProof, SurfaceError> {
        let sp = self.span();
        if let TokKind::Hole(lbl) = &self.peek().kind {
            let lbl = lbl.clone();
            self.bump();
            return Ok(SProof::Hole(sp, lbl));
        }
        if self.eat_kw("by") {
            let body = self.parse_brace_tactic_block()?;
            return Ok(SProof::By(sp, body));
        }
        let (_, name) = self.expect_ident("proof term, `?`, or `by { ... }`")?;
        if (name.starts_with("ax_") || name == "ax")
            && !matches!(self.peek().kind, TokKind::Dot)
        {
            return self.parse_ax_call(sp, name);
        }
        let name = self.parse_qname(name)?;
        if self.eat_kind(&TokKind::LParen) {
            let mut args = Vec::new();
            if !self.eat_kind(&TokKind::RParen) {
                loop {
                    args.push(self.parse_tm()?);
                    if self.eat_kind(&TokKind::RParen) {
                        break;
                    }
                    self.expect_kind(TokKind::Comma, "expected `,` or `)` in proof call")?;
                }
            }
            Ok(SProof::Ref(sp, name, args))
        } else {
            Ok(SProof::Ref(sp, name, Vec::new()))
        }
    }

    fn parse_ax_call(&mut self, sp: Span, head_name: String) -> Result<SProof, SurfaceError> {
        let ax_name = if head_name == "ax" {
            self.expect_kind(TokKind::LParen, "expected `(` after `ax`")?;
            let (_, nm) = self.expect_ident("axiom name")?;
            if !self.eat_kind(&TokKind::Comma) {
                self.expect_kind(TokKind::RParen, "expected `)` after axiom name")?;
                return Ok(SProof::AxCall(sp, nm, Vec::new()));
            }
            let args = self.parse_ax_args(&nm, true)?;
            return Ok(SProof::AxCall(sp, nm, args));
        } else {
            if self.eat_kind(&TokKind::LParen) {
                if self.eat_kind(&TokKind::RParen) {
                    Vec::new()
                } else {
                    let args = self.parse_ax_args(&head_name, true)?;
                    return Ok(SProof::AxCall(sp, head_name, args));
                }
            } else {
                Vec::new()
            }
        };
        Ok(SProof::AxCall(sp, head_name, ax_name))
    }

    fn parse_ax_args(&mut self, nm: &str, close_paren: bool) -> Result<Vec<SAxArg>, SurfaceError> {
        let mut args = Vec::new();
        let norm = nm.strip_prefix("ax_").unwrap_or(nm);
        match norm {
            "d3_beta_l" | "d3_beta_r" => {
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(self.parse_tm_binder()?);
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(self.parse_tm_binder()?);
            }
            "d4_beta" | "s4" | "n2_in" => {
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                if norm == "s4" {
                    self.expect_kind(TokKind::Comma, "expected `,`")?;
                    args.push(SAxArg::Term(self.parse_tm()?));
                }
            }
            "s3_l" | "s3_r" => {
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
            }
            "n2_inl" | "n2_inr" => {
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
            }
            "i1" => {
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(self.parse_tm_binder()?);
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
            }
            "sub_ind" => {
                let (msp, mode_id) = self.expect_ident("mode (`intuitionistic`/`classical`)")?;
                args.push(SAxArg::ModeOrNat(msp, mode_id));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(self.parse_fm_binder()?);
            }
            "isi2_ind" | "si2_ind" => {
                let (tsp, n) = self.expect_nat("tier index")?;
                args.push(SAxArg::ModeOrNat(tsp, n.to_string()));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Type(self.parse_ty()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(SAxArg::Term(self.parse_tm()?));
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                args.push(self.parse_fm_binder()?);
            }
            _ => loop {
                args.push(SAxArg::Term(self.parse_tm()?));
                if !self.eat_kind(&TokKind::Comma) {
                    break;
                }
            },
        }
        if close_paren {
            self.expect_kind(TokKind::RParen, "expected `)` after axiom arguments")?;
        }
        Ok(args)
    }

    fn parse_tm_binder(&mut self) -> Result<SAxArg, SurfaceError> {
        let (sp, var) = self.expect_ident("binder variable")?;
        self.expect_kind(TokKind::DArrow, "expected `=>` in binder")?;
        let tm = self.parse_tm()?;
        Ok(SAxArg::TermBinder(sp, var, tm))
    }

    fn parse_fm_binder(&mut self) -> Result<SAxArg, SurfaceError> {
        let (sp, var) = self.expect_ident("binder variable")?;
        self.expect_kind(TokKind::DArrow, "expected `=>` in binder")?;
        let fm = self.parse_fm()?;
        Ok(SAxArg::FmBinder(sp, var, fm))
    }

    fn parse_brace_tactic_block(&mut self) -> Result<Vec<STactic>, SurfaceError> {
        self.expect_kind(TokKind::LBrace, "expected `{`")?;
        let stmts = self.parse_tactic_seq_until(&[TokKind::RBrace])?;
        self.expect_kind(TokKind::RBrace, "expected `}`")?;
        Ok(stmts)
    }

    fn parse_branch_body(&mut self) -> Result<Vec<STactic>, SurfaceError> {
        if matches!(self.peek().kind, TokKind::LBrace) {
            self.parse_brace_tactic_block()
        } else {
            self.parse_tactic_seq_until(&[TokKind::Pipe, TokKind::RBrace])
        }
    }

    fn parse_tactic_seq_until(&mut self, stops: &[TokKind]) -> Result<Vec<STactic>, SurfaceError> {
        let mut stmts = Vec::new();
        while !self.at_eof() && !stops.contains(&self.peek().kind) {
            if self.eat_kind(&TokKind::Semi) {
                continue;
            }
            stmts.push(self.parse_tactic()?);
            let _ = self.eat_kind(&TokKind::Semi);
        }
        Ok(stmts)
    }

    fn parse_tactic(&mut self) -> Result<STactic, SurfaceError> {
        let sp = self.span();
        if let TokKind::Hole(lbl) = &self.peek().kind {
            let lbl = lbl.clone();
            self.bump();
            return Ok(STactic::Hole(sp, lbl));
        }
        let (_, kw) = self.expect_ident("tactic keyword or `?`")?;
        match kw.as_str() {
            "intro" | "intros" => {
                let mut vars = Vec::new();
                let mut intro_line = sp.line;
                while let TokKind::Ident(s) = &self.peek().kind {
                    if vars.is_empty() {
                        intro_line = self.peek().span.line;
                    } else if self.peek().span.line != intro_line {
                        break;
                    }
                    vars.push(s.clone());
                    self.bump();
                }
                if vars.is_empty() {
                    return Err(SurfaceError::new(sp, "expected identifier after `intro`"));
                }
                Ok(STactic::Intro(sp, vars))
            }
            "bintro" => {
                let (_, v) = self.expect_ident("variable name for `bintro`")?;
                let (_, h) = self.expect_ident("bound hypothesis name for `bintro`")?;
                Ok(STactic::BIntro(sp, v, h))
            }
            "have" => {
                let (_, h) = self.expect_ident("hypothesis name")?;
                self.expect_kind(TokKind::Colon, "expected `:` in `have`")?;
                let fm = self.parse_fm()?;
                self.expect_kind(TokKind::Assign, "expected `:=` in `have`")?;
                let prf = self.parse_proof()?;
                Ok(STactic::Have(sp, h, fm, prf))
            }
            "rw" => {
                let forward = !self.eat_kind(&TokKind::LArrow);
                let prf = self.parse_proof()?;
                Ok(STactic::Rw(sp, forward, prf))
            }
            "simp" => {
                let mut items = Vec::new();
                if self.eat_kind(&TokKind::LBracket) {
                    if !self.eat_kind(&TokKind::RBracket) {
                        loop {
                            let reverse = self.eat_kind(&TokKind::LArrow);
                            let proof = self.parse_proof()?;
                            items.push(SSimpArg { reverse, proof });
                            if self.eat_kind(&TokKind::RBracket) {
                                break;
                            }
                            self.expect_kind(TokKind::Comma, "expected `,` or `]` in `simp [...]`")?;
                        }
                    }
                }
                Ok(STactic::Simp(sp, items))
            }
            "unfold_iter" => {
                let bnd_tacs = if matches!(self.peek().kind, TokKind::LBrace) {
                    self.parse_brace_tactic_block()?
                } else {
                    Vec::new()
                };
                Ok(STactic::UnfoldIter(sp, bnd_tacs))
            }
            "n1_ring" => Ok(STactic::N1Ring(sp)),
            "n1_linarith" | "linarith" => Ok(STactic::N1Linarith(sp)),
            "sub_auto" => Ok(STactic::SubAuto(sp)),
            "contradiction" | "discriminate" => Ok(STactic::Contradiction(sp)),
            "decide" => Ok(STactic::Decide(sp)),
            "delta0_lem" => Ok(STactic::Delta0Lem(sp)),
            "sym" => Ok(STactic::Sym(sp)),
            "left" => Ok(STactic::Left(sp)),
            "right" => Ok(STactic::Right(sp)),
            "exfalso" => Ok(STactic::Exfalso(sp)),
            "exists" => {
                let tm = self.parse_tm()?;
                Ok(STactic::Exists(sp, tm))
            }
            "exact" => {
                let prf = self.parse_proof()?;
                Ok(STactic::Exact(sp, prf))
            }
            "assumption" => Ok(STactic::Assumption(sp)),
            "trivial" => Ok(STactic::Trivial(sp)),
            "refl" => Ok(STactic::Refl(sp)),
            "simp_eq" => Ok(STactic::SimpEq(sp)),
            "cong" => {
                self.expect_kind(TokKind::LParen, "expected `(` in `cong (x => template) eq`")?;
                let (_, var) = self.expect_ident("congruence variable")?;
                let var_ty = if self.eat_kind(&TokKind::Colon) {
                    Some(self.parse_ty()?)
                } else {
                    None
                };
                self.expect_kind(TokKind::DArrow, "expected `=>` in `cong` template")?;
                let template = self.parse_tm()?;
                self.expect_kind(TokKind::RParen, "expected `)` after `cong` template")?;
                let eq_proof = self.parse_proof()?;
                Ok(STactic::Cong {
                    span: sp,
                    var,
                    var_ty,
                    template,
                    eq_proof,
                })
            }
            "trans" => {
                let mid = self.parse_tm()?;
                let left = self.parse_brace_tactic_block()?;
                let right = self.parse_brace_tactic_block()?;
                Ok(STactic::Trans(sp, mid, left, right))
            }
            "trans_sub" => {
                let mid = self.parse_tm()?;
                let left = self.parse_brace_tactic_block()?;
                let right = self.parse_brace_tactic_block()?;
                Ok(STactic::TransSub(sp, mid, left, right))
            }
            "split" => {
                let left = self.parse_brace_tactic_block()?;
                let right = self.parse_brace_tactic_block()?;
                Ok(STactic::Split(sp, left, right))
            }
            "bexists" => {
                let w = self.parse_tm()?;
                let bnd = self.parse_brace_tactic_block()?;
                let body = self.parse_brace_tactic_block()?;
                Ok(STactic::BExists(sp, w, bnd, body))
            }
            "apply" => {
                let prf = self.parse_proof()?;
                let mut arg_blocks = Vec::new();
                while matches!(self.peek().kind, TokKind::LBrace) {
                    arg_blocks.push(self.parse_brace_tactic_block()?);
                }
                Ok(STactic::Apply(sp, prf, arg_blocks))
            }
            "cases_and" => {
                let scrut = self.parse_proof()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `cases_and`")?;
                self.expect_kind(TokKind::LParen, "expected `(h1, h2)`")?;
                let (_, h1) = self.expect_ident("first conjunction hypothesis")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, h2) = self.expect_ident("second conjunction hypothesis")?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let body = self.parse_tactic_seq_until(&[TokKind::RBrace])?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::CasesAnd {
                    span: sp,
                    scrut,
                    h1,
                    h2,
                    body,
                })
            }
            "cases_or" => {
                let scrut = self.parse_proof()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `cases_or`")?;
                let (_, l_hyp) = self.expect_ident("left hypothesis name")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` in `cases_or`")?;
                let l_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` in `cases_or`")?;
                let (_, r_hyp) = self.expect_ident("right hypothesis name")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` in `cases_or`")?;
                let r_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}` in `cases_or`")?;
                Ok(STactic::CasesOr {
                    span: sp,
                    scrut,
                    l_hyp,
                    l_tacs,
                    r_hyp,
                    r_tacs,
                })
            }
            "cases_exists" => {
                let scrut = self.parse_proof()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `cases_exists`")?;
                self.expect_kind(TokKind::LParen, "expected `(var, hyp)`")?;
                let (_, var) = self.expect_ident("witness variable")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, hyp) = self.expect_ident("witness hypothesis")?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let body = self.parse_tactic_seq_until(&[TokKind::RBrace])?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::CasesExists {
                    span: sp,
                    scrut,
                    var,
                    hyp,
                    body,
                })
            }
            "bcases_exists" => {
                let scrut = self.parse_proof()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `bcases_exists`")?;
                self.expect_kind(TokKind::LParen, "expected `(var, bnd, hyp)`")?;
                let (_, var) = self.expect_ident("witness variable")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, bnd_hyp) = self.expect_ident("bound hypothesis")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, body_hyp) = self.expect_ident("body hypothesis")?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let body = self.parse_tactic_seq_until(&[TokKind::RBrace])?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::BCasesExists {
                    span: sp,
                    scrut,
                    var,
                    bnd_hyp,
                    body_hyp,
                    body,
                })
            }
            "cases_sum" => {
                let scrut = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `cases_sum`")?;
                self.expect_kw("inl")?;
                let (_, l_var) = self.expect_ident("inl variable")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let l_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` in `cases_sum`")?;
                self.expect_kw("inr")?;
                let (_, r_var) = self.expect_ident("inr variable")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let r_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::CasesSum {
                    span: sp,
                    scrut,
                    l_var,
                    l_tacs,
                    r_var,
                    r_tacs,
                })
            }
            "by_lem" => {
                let phi = self.parse_fm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `by_lem`")?;
                let (_, pos_hyp) = self.expect_ident("positive hypothesis")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let pos_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` in `by_lem`")?;
                let (_, neg_hyp) = self.expect_ident("negative hypothesis")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let neg_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::ByLem {
                    span: sp,
                    phi,
                    pos_hyp,
                    pos_tacs,
                    neg_hyp,
                    neg_tacs,
                })
            }
            "by_cases" => {
                let phi = self.parse_fm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `by_cases`")?;
                let (_, pos_hyp) = self.expect_ident("positive hypothesis")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let pos_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` in `by_cases`")?;
                let (_, neg_hyp) = self.expect_ident("negative hypothesis")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let neg_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::ByCases {
                    span: sp,
                    phi,
                    pos_hyp,
                    pos_tacs,
                    neg_hyp,
                    neg_tacs,
                })
            }
            "n1_ind" => {
                let target = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `n1_ind`")?;
                self.expect_kw("zero")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `zero`")?;
                let zero_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` before `succ`")?;
                self.expect_kw("succ")?;
                let (_, k_var) = self.expect_ident("step variable in `n1_ind`")?;
                let (_, ih_hyp) = self.expect_ident("IH hypothesis in `n1_ind`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `succ` binders")?;
                let succ_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}` after `n1_ind`")?;
                Ok(STactic::N1Ind {
                    span: sp,
                    target,
                    zero_tacs,
                    k_var,
                    ih_hyp,
                    succ_tacs,
                })
            }
            "list_ind" => {
                let target = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `list_ind`")?;
                self.expect_kw("nil")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `nil`")?;
                let nil_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` before `cons`")?;
                self.expect_kw("cons")?;
                let (_, h_var) = self.expect_ident("head variable in `list_ind`")?;
                let (_, t_var) = self.expect_ident("tail variable in `list_ind`")?;
                let (_, ih_hyp) = self.expect_ident("IH hypothesis in `list_ind`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `cons` binders")?;
                let cons_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}` after `list_ind`")?;
                Ok(STactic::ListInd {
                    span: sp,
                    target,
                    nil_tacs,
                    h_var,
                    t_var,
                    ih_hyp,
                    cons_tacs,
                })
            }
            "tree_ind" => {
                let target = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `tree_ind`")?;
                self.expect_kw("leaf")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `leaf`")?;
                let leaf_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::Pipe, "expected `|` before `node`")?;
                self.expect_kw("node")?;
                let (_, l_var) = self.expect_ident("left child variable in `tree_ind`")?;
                let (_, r_var) = self.expect_ident("right child variable in `tree_ind`")?;
                let (_, ihl_hyp) = self.expect_ident("left IH hypothesis in `tree_ind`")?;
                let (_, ihr_hyp) = self.expect_ident("right IH hypothesis in `tree_ind`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>` after `node` binders")?;
                let node_tacs = self.parse_branch_body()?;
                self.expect_kind(TokKind::RBrace, "expected `}` after `tree_ind`")?;
                Ok(STactic::TreeInd {
                    span: sp,
                    target,
                    leaf_tacs,
                    l_var,
                    r_var,
                    ihl_hyp,
                    ihr_hyp,
                    node_tacs,
                })
            }
            "sub_ind" => {
                let hint = if self.eat_kind(&TokKind::LBracket) {
                    let fp = self.parse_theory_budget()?;
                    self.expect_kind(TokKind::RBracket, "expected `]`")?;
                    Some(fp)
                } else {
                    None
                };
                let target = self.parse_tm()?;
                self.expect_kind(TokKind::LBrace, "expected `{` in `sub_ind`")?;
                self.expect_kind(TokKind::LParen, "expected `(x, bnd, ih)`")?;
                let (_, x_var) = self.expect_ident("induction variable")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, bnd_hyp) = self.expect_ident("bound hypothesis")?;
                self.expect_kind(TokKind::Comma, "expected `,`")?;
                let (_, ih_hyp) = self.expect_ident("induction hypothesis")?;
                self.expect_kind(TokKind::RParen, "expected `)`")?;
                self.expect_kind(TokKind::DArrow, "expected `=>`")?;
                let body = self.parse_tactic_seq_until(&[TokKind::RBrace])?;
                self.expect_kind(TokKind::RBrace, "expected `}`")?;
                Ok(STactic::SubInd {
                    span: sp,
                    hint,
                    target,
                    x_var,
                    bnd_hyp,
                    ih_hyp,
                    body,
                })
            }
            "cases" => {
                let scrut = self.parse_tm()?;
                let eq_hyp = if self.eat_kw("as") {
                    Some(
                        self.expect_ident("equality hypothesis name after `as`")?
                            .1,
                    )
                } else {
                    None
                };
                self.expect_kind(TokKind::LBrace, "expected `{` in `cases`")?;
                let _ = self.eat_kind(&TokKind::Pipe);
                let mut arms = Vec::new();
                while !matches!(self.peek().kind, TokKind::RBrace) {
                    let arm_sp = self.span();
                    let pat = self.parse_cases_pat()?;
                    self.expect_kind(TokKind::DArrow, "expected `=>` after pattern in `cases`")?;
                    let body = self.parse_branch_body()?;
                    arms.push(SCasesArm {
                        span: arm_sp,
                        pat,
                        body,
                    });
                    if !self.eat_kind(&TokKind::Pipe) {
                        break;
                    }
                }
                self.expect_kind(TokKind::RBrace, "expected `}` after `cases`")?;
                if arms.is_empty() {
                    return Err(SurfaceError::new(
                        sp,
                        "`cases` requires at least one branch arm",
                    ));
                }
                Ok(STactic::Cases {
                    span: sp,
                    scrut,
                    eq_hyp,
                    arms,
                })
            }
            other => Err(SurfaceError::new(sp, format!("unknown tactic `{}`", other))),
        }
    }

    fn parse_pat_binder1(&mut self, what: &str) -> Result<String, SurfaceError> {
        if self.eat_kind(&TokKind::LParen) {
            let (_, v) = self.expect_ident(what)?;
            self.expect_kind(TokKind::RParen, "expected `)` in pattern")?;
            Ok(v)
        } else {
            Ok(self.expect_ident(what)?.1)
        }
    }

    fn parse_pat_binder2(&mut self, w1: &str, w2: &str) -> Result<(String, String), SurfaceError> {
        if self.eat_kind(&TokKind::LParen) {
            let (_, v1) = self.expect_ident(w1)?;
            self.expect_kind(TokKind::Comma, "expected `,` in pattern")?;
            let (_, v2) = self.expect_ident(w2)?;
            self.expect_kind(TokKind::RParen, "expected `)` in pattern")?;
            Ok((v1, v2))
        } else {
            let (_, v1) = self.expect_ident(w1)?;
            let (_, v2) = self.expect_ident(w2)?;
            Ok((v1, v2))
        }
    }

    fn parse_cases_pat(&mut self) -> Result<SCasesPat, SurfaceError> {
        let sp = self.span();
        if let TokKind::NatLit(0) = self.peek().kind {
            self.bump();
            return Ok(SCasesPat::Zero);
        }
        if self.eat_kind(&TokKind::LParen) {
            let (_, v1) = self.expect_ident("first pair pattern variable")?;
            self.expect_kind(TokKind::Comma, "expected `,` in pair pattern")?;
            let (_, v2) = self.expect_ident("second pair pattern variable")?;
            self.expect_kind(TokKind::RParen, "expected `)` in pair pattern")?;
            return Ok(SCasesPat::Pair(v1, v2));
        }
        let (_, kw) = self.expect_ident("constructor pattern")?;
        match kw.as_str() {
            "ff" => Ok(SCasesPat::Ff),
            "tt" => Ok(SCasesPat::Tt),
            "zero" => Ok(SCasesPat::Zero),
            "succ" => Ok(SCasesPat::Succ(
                self.parse_pat_binder1("`succ` predecessor variable")?,
            )),
            "nil" => Ok(SCasesPat::Nil),
            "cons" => {
                let (h, t) =
                    self.parse_pat_binder2("`cons` head variable", "`cons` tail variable")?;
                Ok(SCasesPat::Cons(h, t))
            }
            "leaf" => Ok(SCasesPat::Leaf),
            "node" => {
                let (l, r) = self.parse_pat_binder2("`node` left variable", "`node` right variable")?;
                Ok(SCasesPat::Node(l, r))
            }
            "inl" => Ok(SCasesPat::Inl(self.parse_pat_binder1("`inl` variable")?)),
            "inr" => Ok(SCasesPat::Inr(self.parse_pat_binder1("`inr` variable")?)),
            "pair" => {
                let (a, b) = self.parse_pat_binder2("first pair variable", "second pair variable")?;
                Ok(SCasesPat::Pair(a, b))
            }
            "in" => Ok(SCasesPat::In(self.parse_pat_binder1("`in` payload variable")?)),
            other => Err(SurfaceError::new(
                sp,
                format!("unknown pattern constructor `{}` in `cases`", other),
            )),
        }
    }
}

pub fn parse_surface_module(input: &str) -> Result<SModule, SurfaceError> {
    let toks = tokenize(input)?;
    let mut p = Parser::new(toks);
    let m = p.parse_module()?;
    if !p.at_eof() {
        return Err(SurfaceError::new(p.span(), "unexpected trailing tokens"));
    }
    Ok(m)
}

pub fn parse_surface_term(input: &str) -> Result<STm, SurfaceError> {
    let toks = tokenize(input)?;
    let mut p = Parser::new(toks);
    let t = p.parse_tm()?;
    if !p.at_eof() {
        return Err(SurfaceError::new(p.span(), "unexpected trailing tokens in term"));
    }
    Ok(t)
}
