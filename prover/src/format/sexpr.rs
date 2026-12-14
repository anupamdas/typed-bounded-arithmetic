//! S-expression parser/printer for kernel modules, terms, formulas, and JSON reporting.

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::kernel::footprint::{Footprint, IndTier, Mode};
use crate::kernel::formulas::{
    kfm_bexists_prec, kfm_bexists_strict_sub, kfm_bexists_sub, kfm_bforall_prec,
    kfm_bforall_strict_sub, kfm_bforall_sub, kfm_guard_eq, kfm_iff, kfm_not, kfm_prec,
    kfm_strict_sub, sub_ind_fm, KFm,
};
use crate::kernel::proof::{CheckedThm, KAxiom, KProof, KThmEntry};
use crate::kernel::terms::{
    def_ktm, emp_ktm, ktm_cons, ktm_ff, ktm_nat, ktm_nil, ktm_succ, ktm_tt, ktm_zero_n1, KTm,
};
use crate::kernel::types::{
    ty_list, ty_n1, ty_pure_tree, ty_rose, ty_two, ty_w2, Ty,
};

/// Generic S-expression AST.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

impl SExpr {
    fn as_atom(&self) -> Result<&str, String> {
        match self {
            SExpr::Atom(s) => Ok(s.as_str()),
            SExpr::List(_) => Err(format!("expected atom, got list: {}", self.pretty())),
        }
    }

    fn as_list(&self) -> Result<&[SExpr], String> {
        match self {
            SExpr::List(items) => Ok(items.as_slice()),
            SExpr::Atom(s) => Err(format!("expected list, got atom `{}`", s)),
        }
    }

    pub fn pretty(&self) -> String {
        match self {
            SExpr::Atom(s) => {
                if s.is_empty()
                    || s.chars()
                        .any(|c| c.is_whitespace() || matches!(c, '(' | ')' | ';' | '"'))
                {
                    let escaped = s.replace('\\', "\\\\").replace('"', "\\\"");
                    format!("\"{}\"", escaped)
                } else {
                    s.clone()
                }
            }
            SExpr::List(items) => {
                let parts: Vec<String> = items.iter().map(SExpr::pretty).collect();
                format!("({})", parts.join(" "))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    LParen,
    RParen,
    Atom(String),
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let mut toks = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_whitespace() {
            chars.next();
        } else if c == ';' {
            while let Some(&ch) = chars.peek() {
                chars.next();
                if ch == '\n' {
                    break;
                }
            }
        } else if c == '(' {
            chars.next();
            toks.push(Tok::LParen);
        } else if c == ')' {
            chars.next();
            toks.push(Tok::RParen);
        } else if c == '"' {
            chars.next();
            let mut buf = String::new();
            let mut closed = false;
            while let Some(ch) = chars.next() {
                if ch == '"' {
                    closed = true;
                    break;
                } else if ch == '\\' {
                    let esc = chars
                        .next()
                        .ok_or_else(|| "unterminated escape in string literal".to_string())?;
                    match esc {
                        'n' => buf.push('\n'),
                        't' => buf.push('\t'),
                        '\\' => buf.push('\\'),
                        '"' => buf.push('"'),
                        other => buf.push(other),
                    }
                } else {
                    buf.push(ch);
                }
            }
            if !closed {
                return Err("unterminated string literal".to_string());
            }
            toks.push(Tok::Atom(buf));
        } else {
            let mut buf = String::new();
            while let Some(&ch) = chars.peek() {
                if ch.is_whitespace() || matches!(ch, '(' | ')' | ';' | '"') {
                    break;
                }
                buf.push(ch);
                chars.next();
            }
            toks.push(Tok::Atom(buf));
        }
    }
    Ok(toks)
}

fn parse_one(toks: &[Tok], pos: &mut usize) -> Result<SExpr, String> {
    match toks.get(*pos) {
        Some(Tok::LParen) => {
            *pos += 1;
            let mut items = Vec::new();
            loop {
                match toks.get(*pos) {
                    Some(Tok::RParen) => {
                        *pos += 1;
                        return Ok(SExpr::List(items));
                    }
                    None => return Err("unexpected EOF while reading list".to_string()),
                    _ => items.push(parse_one(toks, pos)?),
                }
            }
        }
        Some(Tok::RParen) => Err("unexpected `)`".to_string()),
        Some(Tok::Atom(s)) => {
            *pos += 1;
            Ok(SExpr::Atom(s.clone()))
        }
        None => Err("unexpected EOF while parsing S-expression".to_string()),
    }
}

pub fn parse_sexprs(input: &str) -> Result<Vec<SExpr>, String> {
    let toks = tokenize(input)?;
    let mut pos = 0;
    let mut out = Vec::new();
    while pos < toks.len() {
        out.push(parse_one(&toks, &mut pos)?);
    }
    Ok(out)
}

pub fn parse_sexpr(input: &str) -> Result<SExpr, String> {
    let exprs = parse_sexprs(input)?;
    if exprs.len() != 1 {
        return Err(format!("expected 1 S-expression, found {}", exprs.len()));
    }
    Ok(exprs.into_iter().next().unwrap())
}

fn parse_usize(s: &SExpr) -> Result<usize, String> {
    let a = s.as_atom()?;
    a.parse::<usize>()
        .map_err(|_| format!("expected non-negative integer, got `{}`", a))
}

fn check_arity(head: &str, items: &[SExpr], expected: usize) -> Result<(), String> {
    if items.len() != expected {
        Err(format!(
            "`{}` expects {} arguments, got {}",
            head,
            expected - 1,
            items.len().saturating_sub(1)
        ))
    } else {
        Ok(())
    }
}

pub fn parse_mode(s: &SExpr) -> Result<Mode, String> {
    match s.as_atom()? {
        "intuitionistic" | "Intuitionistic" | "i" => Ok(Mode::Intuitionistic),
        "classical" | "Classical" | "c" => Ok(Mode::Classical),
        other => Err(format!("unknown mode `{}`", other)),
    }
}

fn parse_footprint_atom(a: &str) -> Result<Footprint, String> {
    let core = a.strip_prefix("mu").unwrap_or(a);
    match core {
        "IPV" => Ok(Footprint::mu_ipv()),
        "PV" => Ok(Footprint::mu_pv()),
        _ => {
            if core.starts_with("IS") && core.ends_with('2') && core.len() > 3 {
                let mid = &core[2..core.len() - 1];
                let digits = mid.strip_suffix('_').unwrap_or(mid);
                if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                    let i = digits
                        .parse::<usize>()
                        .map_err(|_| format!("invalid tier index in `{}`", a))?;
                    return Ok(Footprint::mu_isi2(i));
                }
            } else if core.starts_with('S') && core.ends_with('2') && core.len() > 2 {
                let mid = &core[1..core.len() - 1];
                let digits = mid.strip_suffix('_').unwrap_or(mid);
                if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                    let i = digits
                        .parse::<usize>()
                        .map_err(|_| format!("invalid tier index in `{}`", a))?;
                    return Ok(Footprint::mu_si2(i));
                }
            }
            Err(format!("unknown footprint `{}`", a))
        }
    }
}

pub fn parse_footprint(s: &SExpr) -> Result<Footprint, String> {
    match s {
        SExpr::Atom(a) => parse_footprint_atom(a),
        SExpr::List(items) if !items.is_empty() => {
            let head = items[0].as_atom()?;
            let core = head.strip_prefix("mu").unwrap_or(head);
            match core {
                "IS2" if items.len() == 2 => Ok(Footprint::mu_isi2(parse_usize(&items[1])?)),
                "S2" if items.len() == 2 => Ok(Footprint::mu_si2(parse_usize(&items[1])?)),
                _ => {
                    check_arity(head, items, 1)?;
                    parse_footprint_atom(head)
                }
            }
        }
        _ => Err("empty list is not a valid footprint".to_string()),
    }
}

pub fn parse_ty(s: &SExpr) -> Result<Ty, String> {
    match s {
        SExpr::Atom(a) => match a.as_str() {
            "0" | "zero" => Ok(Ty::Zero),
            "1" | "one" => Ok(Ty::One),
            "2" | "two" => Ok(ty_two()),
            "n1" | "N1" => Ok(ty_n1()),
            "w2" | "W2" => Ok(ty_w2()),
            "puretree" => Ok(ty_pure_tree()),
            _ if a.starts_with('X') => {
                let idx = a[1..]
                    .parse::<usize>()
                    .map_err(|_| format!("invalid type `{}`", a))?;
                Ok(Ty::Var(idx))
            }
            _ => Err(format!("unknown type `{}`", a)),
        },
        SExpr::List(items) if !items.is_empty() => {
            let head = items[0].as_atom()?;
            match head {
                "0" | "zero" => {
                    check_arity(head, items, 1)?;
                    Ok(Ty::Zero)
                }
                "1" | "one" => {
                    check_arity(head, items, 1)?;
                    Ok(Ty::One)
                }
                "2" | "two" => {
                    check_arity(head, items, 1)?;
                    Ok(ty_two())
                }
                "n1" | "N1" => {
                    check_arity(head, items, 1)?;
                    Ok(ty_n1())
                }
                "w2" | "W2" => {
                    check_arity(head, items, 1)?;
                    Ok(ty_w2())
                }
                "puretree" => {
                    check_arity(head, items, 1)?;
                    Ok(ty_pure_tree())
                }
                "var" => {
                    check_arity(head, items, 2)?;
                    Ok(Ty::Var(parse_usize(&items[1])?))
                }
                "sum" => {
                    check_arity(head, items, 3)?;
                    Ok(Ty::sum(parse_ty(&items[1])?, parse_ty(&items[2])?))
                }
                "prod" => {
                    check_arity(head, items, 3)?;
                    Ok(Ty::prod(parse_ty(&items[1])?, parse_ty(&items[2])?))
                }
                "mu" => {
                    check_arity(head, items, 2)?;
                    Ok(Ty::mu(parse_ty(&items[1])?))
                }
                "list" => {
                    check_arity(head, items, 2)?;
                    Ok(ty_list(&parse_ty(&items[1])?))
                }
                "rose" => {
                    check_arity(head, items, 2)?;
                    Ok(ty_rose(&parse_ty(&items[1])?))
                }
                _ => Err(format!("unknown type constructor `{}`", head)),
            }
        }
        _ => Err("empty list is not a valid type".to_string()),
    }
}

pub fn parse_ty_list(s: &SExpr) -> Result<Vec<Ty>, String> {
    s.as_list()?.iter().map(parse_ty).collect()
}

pub fn parse_ktm(s: &SExpr) -> Result<KTm, String> {
    match s {
        SExpr::Atom(a) => match a.as_str() {
            "unit" => Ok(KTm::Unit),
            "zero-n1" => Ok(ktm_zero_n1()),
            "ff" => Ok(ktm_ff()),
            "tt" => Ok(ktm_tt()),
            _ => Err(format!("unknown term atom `{}`", a)),
        },
        SExpr::List(items) if !items.is_empty() => {
            let head = items[0].as_atom()?;
            match head {
                "var" => {
                    check_arity(head, items, 2)?;
                    Ok(KTm::Var(parse_usize(&items[1])?))
                }
                "absurd" => {
                    check_arity(head, items, 3)?;
                    Ok(KTm::Absurd(
                        parse_ty(&items[1])?,
                        Box::new(parse_ktm(&items[2])?),
                    ))
                }
                "unit" => {
                    check_arity(head, items, 1)?;
                    Ok(KTm::Unit)
                }
                "pair" => {
                    check_arity(head, items, 3)?;
                    Ok(KTm::Pair(
                        Box::new(parse_ktm(&items[1])?),
                        Box::new(parse_ktm(&items[2])?),
                    ))
                }
                "fst" => {
                    check_arity(head, items, 2)?;
                    Ok(KTm::Fst(Box::new(parse_ktm(&items[1])?)))
                }
                "snd" => {
                    check_arity(head, items, 2)?;
                    Ok(KTm::Snd(Box::new(parse_ktm(&items[1])?)))
                }
                "inl" => {
                    check_arity(head, items, 4)?;
                    Ok(KTm::Inl(
                        parse_ty(&items[1])?,
                        parse_ty(&items[2])?,
                        Box::new(parse_ktm(&items[3])?),
                    ))
                }
                "inr" => {
                    check_arity(head, items, 4)?;
                    Ok(KTm::Inr(
                        parse_ty(&items[1])?,
                        parse_ty(&items[2])?,
                        Box::new(parse_ktm(&items[3])?),
                    ))
                }
                "case" => {
                    check_arity(head, items, 4)?;
                    Ok(KTm::Case(
                        Box::new(parse_ktm(&items[1])?),
                        Box::new(parse_ktm(&items[2])?),
                        Box::new(parse_ktm(&items[3])?),
                    ))
                }
                "in" => {
                    check_arity(head, items, 3)?;
                    Ok(KTm::In(
                        parse_ty(&items[1])?,
                        Box::new(parse_ktm(&items[2])?),
                    ))
                }
                "out" => {
                    check_arity(head, items, 2)?;
                    Ok(KTm::Out(Box::new(parse_ktm(&items[1])?)))
                }
                "map" => {
                    check_arity(head, items, 5)?;
                    let func_ty = parse_ty(&items[1])?;
                    let alphas = parse_ty_list(&items[2])?;
                    let arg = Box::new(parse_ktm(&items[3])?);
                    let branches: Result<Vec<KTm>, String> =
                        items[4].as_list()?.iter().map(parse_ktm).collect();
                    Ok(KTm::Map {
                        func_ty,
                        alphas,
                        arg,
                        branches: branches?,
                    })
                }
                "norm" => {
                    check_arity(head, items, 2)?;
                    Ok(KTm::Norm(Box::new(parse_ktm(&items[1])?)))
                }
                "add" => {
                    check_arity(head, items, 3)?;
                    Ok(KTm::Add(
                        Box::new(parse_ktm(&items[1])?),
                        Box::new(parse_ktm(&items[2])?),
                    ))
                }
                "mul" => {
                    check_arity(head, items, 3)?;
                    Ok(KTm::Mul(
                        Box::new(parse_ktm(&items[1])?),
                        Box::new(parse_ktm(&items[2])?),
                    ))
                }
                "iter" => {
                    check_arity(head, items, 6)?;
                    Ok(KTm::Iter {
                        f_body: parse_ty(&items[1])?,
                        target_ty: parse_ty(&items[2])?,
                        scrut: Box::new(parse_ktm(&items[3])?),
                        step: Box::new(parse_ktm(&items[4])?),
                        bound: Box::new(parse_ktm(&items[5])?),
                    })
                }
                // Syntactic sugar
                "zero-n1" => {
                    check_arity(head, items, 1)?;
                    Ok(ktm_zero_n1())
                }
                "succ" => {
                    check_arity(head, items, 2)?;
                    Ok(ktm_succ(parse_ktm(&items[1])?))
                }
                "nat" => {
                    check_arity(head, items, 2)?;
                    Ok(ktm_nat(parse_usize(&items[1])?))
                }
                "nil" => {
                    check_arity(head, items, 2)?;
                    Ok(ktm_nil(&parse_ty(&items[1])?))
                }
                "cons" => {
                    check_arity(head, items, 4)?;
                    Ok(ktm_cons(
                        &parse_ty(&items[1])?,
                        parse_ktm(&items[2])?,
                        parse_ktm(&items[3])?,
                    ))
                }
                "def" => {
                    check_arity(head, items, 2)?;
                    let ty = parse_ty(&items[1])?;
                    def_ktm(&ty).ok_or_else(|| format!("sort `{}` is not closed/inhabited", ty))
                }
                "emp" => {
                    check_arity(head, items, 2)?;
                    let ty = parse_ty(&items[1])?;
                    emp_ktm(&ty).ok_or_else(|| format!("sort `{}` is not closed/uninhabited", ty))
                }
                _ => Err(format!("unknown term constructor `{}`", head)),
            }
        }
        _ => Err("empty list is not a valid term".to_string()),
    }
}

pub fn parse_ktm_list(s: &SExpr) -> Result<Vec<KTm>, String> {
    s.as_list()?.iter().map(parse_ktm).collect()
}

pub fn parse_kfm(s: &SExpr) -> Result<KFm, String> {
    match s {
        SExpr::Atom(a) => match a.as_str() {
            "bot" => Ok(KFm::Bot),
            "top" => Ok(KFm::Top),
            _ => Err(format!("unknown formula atom `{}`", a)),
        },
        SExpr::List(items) if !items.is_empty() => {
            let head = items[0].as_atom()?;
            match head {
                "bot" => {
                    check_arity(head, items, 1)?;
                    Ok(KFm::Bot)
                }
                "top" => {
                    check_arity(head, items, 1)?;
                    Ok(KFm::Top)
                }
                "eq" => {
                    check_arity(head, items, 4)?;
                    Ok(KFm::Eq(
                        parse_ty(&items[1])?,
                        parse_ktm(&items[2])?,
                        parse_ktm(&items[3])?,
                    ))
                }
                "sub" => {
                    check_arity(head, items, 5)?;
                    Ok(KFm::Sub(
                        parse_ty(&items[1])?,
                        parse_ty(&items[2])?,
                        parse_ktm(&items[3])?,
                        parse_ktm(&items[4])?,
                    ))
                }
                "and" => {
                    check_arity(head, items, 3)?;
                    Ok(KFm::And(
                        Box::new(parse_kfm(&items[1])?),
                        Box::new(parse_kfm(&items[2])?),
                    ))
                }
                "or" => {
                    check_arity(head, items, 3)?;
                    Ok(KFm::Or(
                        Box::new(parse_kfm(&items[1])?),
                        Box::new(parse_kfm(&items[2])?),
                    ))
                }
                "imp" => {
                    check_arity(head, items, 3)?;
                    Ok(KFm::Imp(
                        Box::new(parse_kfm(&items[1])?),
                        Box::new(parse_kfm(&items[2])?),
                    ))
                }
                "forall" => {
                    check_arity(head, items, 3)?;
                    Ok(KFm::Forall(
                        parse_ty(&items[1])?,
                        Box::new(parse_kfm(&items[2])?),
                    ))
                }
                "exists" => {
                    check_arity(head, items, 3)?;
                    Ok(KFm::Exists(
                        parse_ty(&items[1])?,
                        Box::new(parse_kfm(&items[2])?),
                    ))
                }
                // Syntactic sugar
                "not" => {
                    check_arity(head, items, 2)?;
                    Ok(kfm_not(parse_kfm(&items[1])?))
                }
                "iff" => {
                    check_arity(head, items, 3)?;
                    Ok(kfm_iff(parse_kfm(&items[1])?, parse_kfm(&items[2])?))
                }
                "guard-eq" => {
                    check_arity(head, items, 4)?;
                    Ok(kfm_guard_eq(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        parse_kfm(&items[3])?,
                    ))
                }
                "strict-sub" => {
                    check_arity(head, items, 5)?;
                    Ok(kfm_strict_sub(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        parse_ktm(&items[3])?,
                        parse_ktm(&items[4])?,
                    ))
                }
                "bforall-sub" => {
                    check_arity(head, items, 5)?;
                    Ok(kfm_bforall_sub(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        &parse_ktm(&items[3])?,
                        parse_kfm(&items[4])?,
                    ))
                }
                "bexists-sub" => {
                    check_arity(head, items, 5)?;
                    Ok(kfm_bexists_sub(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        &parse_ktm(&items[3])?,
                        parse_kfm(&items[4])?,
                    ))
                }
                "bforall-strict-sub" => {
                    check_arity(head, items, 5)?;
                    Ok(kfm_bforall_strict_sub(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        &parse_ktm(&items[3])?,
                        parse_kfm(&items[4])?,
                    ))
                }
                "bexists-strict-sub" => {
                    check_arity(head, items, 5)?;
                    Ok(kfm_bexists_strict_sub(
                        &parse_ty(&items[1])?,
                        &parse_ty(&items[2])?,
                        &parse_ktm(&items[3])?,
                        parse_kfm(&items[4])?,
                    ))
                }
                "prec" => {
                    check_arity(head, items, 3)?;
                    Ok(kfm_prec(parse_ktm(&items[1])?, parse_ktm(&items[2])?))
                }
                "bforall-prec" => {
                    check_arity(head, items, 4)?;
                    Ok(kfm_bforall_prec(
                        &parse_ty(&items[1])?,
                        &parse_ktm(&items[2])?,
                        parse_kfm(&items[3])?,
                    ))
                }
                "bexists-prec" => {
                    check_arity(head, items, 4)?;
                    Ok(kfm_bexists_prec(
                        &parse_ty(&items[1])?,
                        &parse_ktm(&items[2])?,
                        parse_kfm(&items[3])?,
                    ))
                }
                "subind" => {
                    check_arity(head, items, 6)?;
                    Ok(sub_ind_fm(
                        parse_mode(&items[1])?,
                        &parse_ty(&items[2])?,
                        &parse_ty(&items[3])?,
                        &parse_ktm(&items[4])?,
                        &parse_kfm(&items[5])?,
                    ))
                }
                _ => Err(format!("unknown formula constructor `{}`", head)),
            }
        }
        _ => Err("empty list is not a valid formula".to_string()),
    }
}

pub fn parse_kaxiom(s: &SExpr) -> Result<KAxiom, String> {
    if let SExpr::Atom(a) = s {
        return match a.as_str() {
            "n2-unit" => Ok(KAxiom::N2Unit),
            _ => Err(format!("unknown axiom atom `{}`", a)),
        };
    }
    let items = s.as_list()?;
    if items.is_empty() {
        return Err("empty list is not a valid axiom".to_string());
    }
    let head = items[0].as_atom()?;
    match head {
        "d1-zero" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::D1Zero(parse_ktm(&items[1])?))
        }
        "d1-one" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::D1One(parse_ktm(&items[1])?))
        }
        "d2-fst" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::D2Fst(parse_ktm(&items[1])?, parse_ktm(&items[2])?))
        }
        "d2-snd" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::D2Snd(parse_ktm(&items[1])?, parse_ktm(&items[2])?))
        }
        "d2-eta" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::D2Eta(parse_ktm(&items[1])?))
        }
        "d3-beta-l" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::D3BetaL(
                parse_ty(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
                parse_ktm(&items[4])?,
            ))
        }
        "d3-beta-r" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::D3BetaR(
                parse_ty(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
                parse_ktm(&items[4])?,
            ))
        }
        "d3-disj" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::D3Disj(parse_ktm(&items[1])?, parse_ktm(&items[2])?))
        }
        "d3-exhaust" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::D3Exhaust(parse_ktm(&items[1])?))
        }
        "d4-beta" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::D4Beta(parse_ty(&items[1])?, parse_ktm(&items[2])?))
        }
        "d4-eta" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::D4Eta(parse_ktm(&items[1])?))
        }
        "d5-var" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::D5Var(
                parse_ty_list(&items[1])?,
                parse_ktm_list(&items[2])?,
                parse_usize(&items[3])?,
                parse_ktm(&items[4])?,
            ))
        }
        "d5-one" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::D5One(
                parse_ty_list(&items[1])?,
                parse_ktm_list(&items[2])?,
            ))
        }
        "d5-prod" => {
            check_arity(head, items, 7)?;
            Ok(KAxiom::D5Prod(
                parse_ty(&items[1])?,
                parse_ty(&items[2])?,
                parse_ty_list(&items[3])?,
                parse_ktm_list(&items[4])?,
                parse_ktm(&items[5])?,
                parse_ktm(&items[6])?,
            ))
        }
        "d5-sum-l" => {
            check_arity(head, items, 6)?;
            Ok(KAxiom::D5SumL(
                parse_ty(&items[1])?,
                parse_ty(&items[2])?,
                parse_ty_list(&items[3])?,
                parse_ktm_list(&items[4])?,
                parse_ktm(&items[5])?,
            ))
        }
        "d5-sum-r" => {
            check_arity(head, items, 6)?;
            Ok(KAxiom::D5SumR(
                parse_ty(&items[1])?,
                parse_ty(&items[2])?,
                parse_ty_list(&items[3])?,
                parse_ktm_list(&items[4])?,
                parse_ktm(&items[5])?,
            ))
        }
        "d5-mu" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::D5Mu(
                parse_ty(&items[1])?,
                parse_ty_list(&items[2])?,
                parse_ktm_list(&items[3])?,
                parse_ktm(&items[4])?,
            ))
        }
        "s1" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::S1(parse_ktm(&items[1])?))
        }
        "s2" => {
            check_arity(head, items, 4)?;
            Ok(KAxiom::S2(
                parse_ktm(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
            ))
        }
        "s3-l" => {
            check_arity(head, items, 4)?;
            Ok(KAxiom::S3L(
                parse_ty(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
            ))
        }
        "s3-r" => {
            check_arity(head, items, 4)?;
            Ok(KAxiom::S3R(
                parse_ty(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
            ))
        }
        "s4" => {
            check_arity(head, items, 4)?;
            Ok(KAxiom::S4(
                parse_ty(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
            ))
        }
        "s5-trans" => {
            check_arity(head, items, 4)?;
            Ok(KAxiom::S5Trans(
                parse_ktm(&items[1])?,
                parse_ktm(&items[2])?,
                parse_ktm(&items[3])?,
            ))
        }
        "s5-norm-mono" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::S5NormMono(
                parse_ktm(&items[1])?,
                parse_ktm(&items[2])?,
            ))
        }
        "n1-add-zero" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::N1AddZero(parse_ktm(&items[1])?))
        }
        "n1-add-succ" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N1AddSucc(
                parse_ktm(&items[1])?,
                parse_ktm(&items[2])?,
            ))
        }
        "n1-mul-zero" => {
            check_arity(head, items, 2)?;
            Ok(KAxiom::N1MulZero(parse_ktm(&items[1])?))
        }
        "n1-mul-succ" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N1MulSucc(
                parse_ktm(&items[1])?,
                parse_ktm(&items[2])?,
            ))
        }
        "n2-unit" => {
            check_arity(head, items, 1)?;
            Ok(KAxiom::N2Unit)
        }
        "n2-pair" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N2Pair(parse_ktm(&items[1])?, parse_ktm(&items[2])?))
        }
        "n2-inl" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N2Inl(parse_ty(&items[1])?, parse_ktm(&items[2])?))
        }
        "n2-inr" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N2Inr(parse_ty(&items[1])?, parse_ktm(&items[2])?))
        }
        "n2-in" => {
            check_arity(head, items, 3)?;
            Ok(KAxiom::N2In(parse_ty(&items[1])?, parse_ktm(&items[2])?))
        }
        "i1" => {
            check_arity(head, items, 6)?;
            Ok(KAxiom::I1(
                parse_ty(&items[1])?,
                parse_ty(&items[2])?,
                parse_ktm(&items[3])?,
                parse_ktm(&items[4])?,
                parse_ktm(&items[5])?,
            ))
        }
        "sub-ind" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::SubInd(
                parse_mode(&items[1])?,
                parse_ty(&items[2])?,
                parse_ktm(&items[3])?,
                parse_kfm(&items[4])?,
            ))
        }
        "si2-ind" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::Si2Ind(
                parse_usize(&items[1])?,
                parse_ty(&items[2])?,
                parse_ktm(&items[3])?,
                parse_kfm(&items[4])?,
            ))
        }
        "isi2-ind" => {
            check_arity(head, items, 5)?;
            Ok(KAxiom::ISi2Ind(
                parse_usize(&items[1])?,
                parse_ty(&items[2])?,
                parse_ktm(&items[3])?,
                parse_kfm(&items[4])?,
            ))
        }
        _ => Err(format!("unknown axiom `{}`", head)),
    }
}

pub fn parse_kproof(s: &SExpr, lemma_names: &HashMap<String, usize>) -> Result<KProof, String> {
    if let SExpr::Atom(a) = s {
        return match a.as_str() {
            "top-i" => Ok(KProof::TopI),
            _ => Err(format!("unknown proof atom `{}`", a)),
        };
    }
    let items = s.as_list()?;
    if items.is_empty() {
        return Err("empty list is not a valid proof".to_string());
    }
    let head = items[0].as_atom()?;
    match head {
        "ax" => {
            check_arity(head, items, 2)?;
            Ok(KProof::Ax(parse_kaxiom(&items[1])?))
        }
        "hyp" => {
            check_arity(head, items, 2)?;
            Ok(KProof::Hyp(parse_usize(&items[1])?))
        }
        "lemma" => {
            if items.len() != 2 && items.len() != 3 {
                return Err("`lemma` expects `(lemma <name_or_id> [(arg ...)])`".to_string());
            }
            let key = items[1].as_atom()?;
            let lid = if let Some(&id) = lemma_names.get(key) {
                id
            } else {
                key.parse::<usize>()
                    .map_err(|_| format!("unknown lemma reference `{}`", key))?
            };
            let args = if items.len() == 3 {
                parse_ktm_list(&items[2])?
            } else {
                Vec::new()
            };
            Ok(KProof::Lemma(lid, args))
        }
        "top-i" => {
            check_arity(head, items, 1)?;
            Ok(KProof::TopI)
        }
        "bot-e" => {
            check_arity(head, items, 3)?;
            Ok(KProof::BotE(
                parse_kfm(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "and-i" => {
            check_arity(head, items, 3)?;
            Ok(KProof::AndI(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "and-e1" => {
            check_arity(head, items, 2)?;
            Ok(KProof::AndE1(Box::new(parse_kproof(&items[1], lemma_names)?)))
        }
        "and-e2" => {
            check_arity(head, items, 2)?;
            Ok(KProof::AndE2(Box::new(parse_kproof(&items[1], lemma_names)?)))
        }
        "or-i1" => {
            check_arity(head, items, 3)?;
            Ok(KProof::OrI1(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                parse_kfm(&items[2])?,
            ))
        }
        "or-i2" => {
            check_arity(head, items, 3)?;
            Ok(KProof::OrI2(
                parse_kfm(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "or-e" => {
            check_arity(head, items, 4)?;
            Ok(KProof::OrE(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                Box::new(parse_kproof(&items[2], lemma_names)?),
                Box::new(parse_kproof(&items[3], lemma_names)?),
            ))
        }
        "imp-i" => {
            check_arity(head, items, 3)?;
            Ok(KProof::ImpI(
                parse_kfm(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "imp-e" => {
            check_arity(head, items, 3)?;
            Ok(KProof::ImpE(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "forall-i" => {
            check_arity(head, items, 3)?;
            Ok(KProof::ForallI(
                parse_ty(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "forall-e" => {
            check_arity(head, items, 3)?;
            Ok(KProof::ForallE(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                parse_ktm(&items[2])?,
            ))
        }
        "exists-i" => {
            check_arity(head, items, 5)?;
            Ok(KProof::ExistsI(
                parse_ty(&items[1])?,
                parse_kfm(&items[2])?,
                parse_ktm(&items[3])?,
                Box::new(parse_kproof(&items[4], lemma_names)?),
            ))
        }
        "exists-e" => {
            check_arity(head, items, 4)?;
            Ok(KProof::ExistsE(
                parse_kfm(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
                Box::new(parse_kproof(&items[3], lemma_names)?),
            ))
        }
        "eq-i" => {
            check_arity(head, items, 2)?;
            Ok(KProof::EqI(parse_ktm(&items[1])?))
        }
        "eq-e" => {
            check_arity(head, items, 4)?;
            Ok(KProof::EqE(
                parse_kfm(&items[1])?,
                Box::new(parse_kproof(&items[2], lemma_names)?),
                Box::new(parse_kproof(&items[3], lemma_names)?),
            ))
        }
        "lem" => {
            check_arity(head, items, 2)?;
            Ok(KProof::Lem(parse_kfm(&items[1])?))
        }
        "eq-sym" => {
            check_arity(head, items, 2)?;
            Ok(KProof::EqSym(Box::new(parse_kproof(&items[1], lemma_names)?)))
        }
        "eq-trans" => {
            check_arity(head, items, 3)?;
            Ok(KProof::EqTrans(
                Box::new(parse_kproof(&items[1], lemma_names)?),
                Box::new(parse_kproof(&items[2], lemma_names)?),
            ))
        }
        "sum-cases" => {
            check_arity(head, items, 5)?;
            Ok(KProof::SumCases {
                scrut: parse_ktm(&items[1])?,
                motive: parse_kfm(&items[2])?,
                left_branch: Box::new(parse_kproof(&items[3], lemma_names)?),
                right_branch: Box::new(parse_kproof(&items[4], lemma_names)?),
            })
        }
        _ => Err(format!("unknown proof constructor `{}`", head)),
    }
}

/// Parse `(module (theorem <name> :ctx (...) :goal <fm> [:max-footprint <fp>] :proof <prf>) ...)`.
pub fn parse_module(input: &str) -> Result<(String, Vec<KThmEntry>), String> {
    let root = parse_sexpr(input)?;
    let items = root.as_list()?;
    if items.is_empty() || items[0].as_atom()? != "module" {
        return Err("expected top-level `(module ...)`".to_string());
    }
    let mut idx = 1;
    let mut mod_name = "module".to_string();
    if let Some(SExpr::Atom(maybe_name)) = items.get(1) {
        mod_name = maybe_name.clone();
        idx = 2;
    }

    let mut thm_names: HashMap<String, usize> = HashMap::new();
    let mut entries = Vec::new();
    for item in &items[idx..] {
        let fields = item.as_list()?;
        if fields.len() < 2 || fields[0].as_atom()? != "theorem" {
            return Err("expected `(theorem <name> :ctx ... :goal ... :proof ...)`".to_string());
        }
        let name = fields[1].as_atom()?.to_string();
        let mut ctx_val = None;
        let mut goal_val = None;
        let mut budget_val = None;
        let mut proof_val = None;

        let mut i = 2;
        while i < fields.len() {
            let kw = fields[i].as_atom()?;
            let val = fields
                .get(i + 1)
                .ok_or_else(|| format!("missing value after `{}` in theorem `{}`", kw, name))?;
            match kw {
                ":ctx" => ctx_val = Some(parse_ty_list(val)?),
                ":goal" => goal_val = Some(parse_kfm(val)?),
                ":max-footprint" => budget_val = Some(parse_footprint(val)?),
                ":proof" => proof_val = Some(parse_kproof(val, &thm_names)?),
                other => {
                    return Err(format!(
                        "unknown theorem keyword `{}` in `{}`",
                        other, name
                    ))
                }
            }
            i += 2;
        }

        let entry = KThmEntry {
            name: name.clone(),
            ctx: ctx_val.ok_or_else(|| format!("theorem `{}` missing :ctx", name))?,
            goal: goal_val.ok_or_else(|| format!("theorem `{}` missing :goal", name))?,
            max_footprint: budget_val,
            proof: proof_val.ok_or_else(|| format!("theorem `{}` missing :proof", name))?,
        };
        let thm_id = entries.len();
        thm_names.insert(name, thm_id);
        entries.push(entry);
    }

    Ok((mod_name, entries))
}

pub fn print_ty(ty: &Ty) -> String {
    if *ty == ty_two() {
        return "two".to_string();
    }
    if *ty == ty_n1() {
        return "n1".to_string();
    }
    if *ty == ty_w2() {
        return "w2".to_string();
    }
    match ty {
        Ty::Zero => "0".to_string(),
        Ty::One => "1".to_string(),
        Ty::Var(i) => format!("(var {})", i),
        Ty::Sum(a, b) => format!("(sum {} {})", print_ty(a), print_ty(b)),
        Ty::Prod(a, b) => format!("(prod {} {})", print_ty(a), print_ty(b)),
        Ty::Mu(body) => format!("(mu {})", print_ty(body)),
    }
}

pub fn print_ktm(tm: &KTm) -> String {
    match tm {
        KTm::Var(i) => format!("(var {})", i),
        KTm::Absurd(s, r) => format!("(absurd {} {})", print_ty(s), print_ktm(r)),
        KTm::Unit => "unit".to_string(),
        KTm::Pair(a, b) => format!("(pair {} {})", print_ktm(a), print_ktm(b)),
        KTm::Fst(r) => format!("(fst {})", print_ktm(r)),
        KTm::Snd(r) => format!("(snd {})", print_ktm(r)),
        KTm::Inl(s, t, r) => format!("(inl {} {} {})", print_ty(s), print_ty(t), print_ktm(r)),
        KTm::Inr(s, t, r) => format!("(inr {} {} {})", print_ty(s), print_ty(t), print_ktm(r)),
        KTm::Case(r, u, v) => format!("(case {} {} {})", print_ktm(r), print_ktm(u), print_ktm(v)),
        KTm::In(f, r) => format!("(in {} {})", print_ty(f), print_ktm(r)),
        KTm::Out(r) => format!("(out {})", print_ktm(r)),
        KTm::Map {
            func_ty,
            alphas,
            arg,
            branches,
        } => {
            let als: Vec<String> = alphas.iter().map(print_ty).collect();
            let bs: Vec<String> = branches.iter().map(print_ktm).collect();
            format!(
                "(map {} ({}) {} ({}))",
                print_ty(func_ty),
                als.join(" "),
                print_ktm(arg),
                bs.join(" ")
            )
        }
        KTm::Norm(r) => format!("(norm {})", print_ktm(r)),
        KTm::Add(a, b) => format!("(add {} {})", print_ktm(a), print_ktm(b)),
        KTm::Mul(a, b) => format!("(mul {} {})", print_ktm(a), print_ktm(b)),
        KTm::Iter {
            f_body,
            target_ty,
            scrut,
            step,
            bound,
        } => format!(
            "(iter {} {} {} {} {})",
            print_ty(f_body),
            print_ty(target_ty),
            print_ktm(scrut),
            print_ktm(step),
            print_ktm(bound)
        ),
    }
}

pub fn print_kfm(fm: &KFm) -> String {
    match fm {
        KFm::Bot => "bot".to_string(),
        KFm::Top => "top".to_string(),
        KFm::Eq(s, a, b) => format!("(eq {} {} {})", print_ty(s), print_ktm(a), print_ktm(b)),
        KFm::Sub(s, t, a, b) => format!(
            "(sub {} {} {} {})",
            print_ty(s),
            print_ty(t),
            print_ktm(a),
            print_ktm(b)
        ),
        KFm::And(a, b) => format!("(and {} {})", print_kfm(a), print_kfm(b)),
        KFm::Or(a, b) => format!("(or {} {})", print_kfm(a), print_kfm(b)),
        KFm::Imp(a, b) => format!("(imp {} {})", print_kfm(a), print_kfm(b)),
        KFm::Forall(s, a) => format!("(forall {} {})", print_ty(s), print_kfm(a)),
        KFm::Exists(s, a) => format!("(exists {} {})", print_ty(s), print_kfm(a)),
    }
}

pub fn print_footprint(fp: Footprint) -> String {
    match (fp.mode, fp.tier) {
        (Mode::Intuitionistic, IndTier::Delta0) => "IPV".to_string(),
        (Mode::Classical, IndTier::Delta0) => "PV".to_string(),
        (Mode::Intuitionistic, IndTier::Si2(0)) => "IPV".to_string(),
        (Mode::Classical, IndTier::Si2(0)) => "PV".to_string(),
        (Mode::Intuitionistic, IndTier::Si2(i)) => format!("IS{}2", i),
        (Mode::Classical, IndTier::Si2(i)) => format!("S{}2", i),
    }
}

pub fn print_mode(m: Mode) -> &'static str {
    match m {
        Mode::Intuitionistic => "intuitionistic",
        Mode::Classical => "classical",
    }
}

fn print_atom(s: &str) -> String {
    if s.is_empty()
        || s.chars()
            .any(|c| c.is_whitespace() || matches!(c, '(' | ')' | ';' | '"'))
    {
        let escaped = s.replace('\\', "\\\\").replace('"', "\\\"");
        format!("\"{}\"", escaped)
    } else {
        s.to_string()
    }
}

fn print_ty_list(tys: &[Ty]) -> String {
    let parts: Vec<String> = tys.iter().map(print_ty).collect();
    format!("({})", parts.join(" "))
}

fn print_ktm_list(tms: &[KTm]) -> String {
    let parts: Vec<String> = tms.iter().map(print_ktm).collect();
    format!("({})", parts.join(" "))
}

pub fn print_kaxiom(ax: &KAxiom) -> String {
    match ax {
        KAxiom::D1Zero(r) => format!("(d1-zero {})", print_ktm(r)),
        KAxiom::D1One(r) => format!("(d1-one {})", print_ktm(r)),
        KAxiom::D2Fst(s, t) => format!("(d2-fst {} {})", print_ktm(s), print_ktm(t)),
        KAxiom::D2Snd(s, t) => format!("(d2-snd {} {})", print_ktm(s), print_ktm(t)),
        KAxiom::D2Eta(z) => format!("(d2-eta {})", print_ktm(z)),
        KAxiom::D3BetaL(tau, s, u, v) => format!(
            "(d3-beta-l {} {} {} {})",
            print_ty(tau),
            print_ktm(s),
            print_ktm(u),
            print_ktm(v)
        ),
        KAxiom::D3BetaR(sig, t, u, v) => format!(
            "(d3-beta-r {} {} {} {})",
            print_ty(sig),
            print_ktm(t),
            print_ktm(u),
            print_ktm(v)
        ),
        KAxiom::D3Disj(x, y) => format!("(d3-disj {} {})", print_ktm(x), print_ktm(y)),
        KAxiom::D3Exhaust(z) => format!("(d3-exhaust {})", print_ktm(z)),
        KAxiom::D4Beta(f, v) => format!("(d4-beta {} {})", print_ty(f), print_ktm(v)),
        KAxiom::D4Eta(u) => format!("(d4-eta {})", print_ktm(u)),
        KAxiom::D5Var(alphas, bs, i, v) => format!(
            "(d5-var {} {} {} {})",
            print_ty_list(alphas),
            print_ktm_list(bs),
            i,
            print_ktm(v)
        ),
        KAxiom::D5One(alphas, bs) => {
            format!("(d5-one {} {})", print_ty_list(alphas), print_ktm_list(bs))
        }
        KAxiom::D5Prod(g1, g2, alphas, bs, v1, v2) => format!(
            "(d5-prod {} {} {} {} {} {})",
            print_ty(g1),
            print_ty(g2),
            print_ty_list(alphas),
            print_ktm_list(bs),
            print_ktm(v1),
            print_ktm(v2)
        ),
        KAxiom::D5SumL(g1, g2, alphas, bs, v1) => format!(
            "(d5-sum-l {} {} {} {} {})",
            print_ty(g1),
            print_ty(g2),
            print_ty_list(alphas),
            print_ktm_list(bs),
            print_ktm(v1)
        ),
        KAxiom::D5SumR(g1, g2, alphas, bs, v2) => format!(
            "(d5-sum-r {} {} {} {} {})",
            print_ty(g1),
            print_ty(g2),
            print_ty_list(alphas),
            print_ktm_list(bs),
            print_ktm(v2)
        ),
        KAxiom::D5Mu(h, alphas, bs, v) => format!(
            "(d5-mu {} {} {} {})",
            print_ty(h),
            print_ty_list(alphas),
            print_ktm_list(bs),
            print_ktm(v)
        ),
        KAxiom::S1(x) => format!("(s1 {})", print_ktm(x)),
        KAxiom::S2(x, y1, y2) => {
            format!("(s2 {} {} {})", print_ktm(x), print_ktm(y1), print_ktm(y2))
        }
        KAxiom::S3L(tau2, x, y1) => {
            format!("(s3-l {} {} {})", print_ty(tau2), print_ktm(x), print_ktm(y1))
        }
        KAxiom::S3R(tau1, x, y2) => {
            format!("(s3-r {} {} {})", print_ty(tau1), print_ktm(x), print_ktm(y2))
        }
        KAxiom::S4(f, x, z) => format!("(s4 {} {} {})", print_ty(f), print_ktm(x), print_ktm(z)),
        KAxiom::S5Trans(x, y, z) => {
            format!("(s5-trans {} {} {})", print_ktm(x), print_ktm(y), print_ktm(z))
        }
        KAxiom::S5NormMono(x, y) => format!("(s5-norm-mono {} {})", print_ktm(x), print_ktm(y)),
        KAxiom::N1AddZero(n) => format!("(n1-add-zero {})", print_ktm(n)),
        KAxiom::N1AddSucc(m, n) => format!("(n1-add-succ {} {})", print_ktm(m), print_ktm(n)),
        KAxiom::N1MulZero(n) => format!("(n1-mul-zero {})", print_ktm(n)),
        KAxiom::N1MulSucc(m, n) => format!("(n1-mul-succ {} {})", print_ktm(m), print_ktm(n)),
        KAxiom::N2Unit => "n2-unit".to_string(),
        KAxiom::N2Pair(x, y) => format!("(n2-pair {} {})", print_ktm(x), print_ktm(y)),
        KAxiom::N2Inl(s2, x) => format!("(n2-inl {} {})", print_ty(s2), print_ktm(x)),
        KAxiom::N2Inr(s1, x) => format!("(n2-inr {} {})", print_ty(s1), print_ktm(x)),
        KAxiom::N2In(f, z) => format!("(n2-in {} {})", print_ty(f), print_ktm(z)),
        KAxiom::I1(f, s, v, t, b) => format!(
            "(i1 {} {} {} {} {})",
            print_ty(f),
            print_ty(s),
            print_ktm(v),
            print_ktm(t),
            print_ktm(b)
        ),
        KAxiom::SubInd(m, tau, u, phi) => format!(
            "(sub-ind {} {} {} {})",
            print_mode(*m),
            print_ty(tau),
            print_ktm(u),
            print_kfm(phi)
        ),
        KAxiom::Si2Ind(i, tau, u, phi) => format!(
            "(si2-ind {} {} {} {})",
            i,
            print_ty(tau),
            print_ktm(u),
            print_kfm(phi)
        ),
        KAxiom::ISi2Ind(i, tau, u, phi) => format!(
            "(isi2-ind {} {} {} {})",
            i,
            print_ty(tau),
            print_ktm(u),
            print_kfm(phi)
        ),
    }
}

pub fn print_kproof(p: &KProof) -> String {
    match p {
        KProof::Ax(ax) => format!("(ax {})", print_kaxiom(ax)),
        KProof::Hyp(n) => format!("(hyp {})", n),
        KProof::Lemma(lid, args) => format!("(lemma {} {})", lid, print_ktm_list(args)),
        KProof::TopI => "top-i".to_string(),
        KProof::BotE(phi, p0) => format!("(bot-e {} {})", print_kfm(phi), print_kproof(p0)),
        KProof::AndI(p1, p2) => format!("(and-i {} {})", print_kproof(p1), print_kproof(p2)),
        KProof::AndE1(p0) => format!("(and-e1 {})", print_kproof(p0)),
        KProof::AndE2(p0) => format!("(and-e2 {})", print_kproof(p0)),
        KProof::OrI1(p0, psi) => format!("(or-i1 {} {})", print_kproof(p0), print_kfm(psi)),
        KProof::OrI2(phi, p0) => format!("(or-i2 {} {})", print_kfm(phi), print_kproof(p0)),
        KProof::OrE(por, pl, pr) => format!(
            "(or-e {} {} {})",
            print_kproof(por),
            print_kproof(pl),
            print_kproof(pr)
        ),
        KProof::ImpI(phi, p0) => format!("(imp-i {} {})", print_kfm(phi), print_kproof(p0)),
        KProof::ImpE(p1, p2) => format!("(imp-e {} {})", print_kproof(p1), print_kproof(p2)),
        KProof::ForallI(sig, p0) => format!("(forall-i {} {})", print_ty(sig), print_kproof(p0)),
        KProof::ForallE(p0, t) => format!("(forall-e {} {})", print_kproof(p0), print_ktm(t)),
        KProof::ExistsI(sig, phi, t, p0) => format!(
            "(exists-i {} {} {} {})",
            print_ty(sig),
            print_kfm(phi),
            print_ktm(t),
            print_kproof(p0)
        ),
        KProof::ExistsE(psi, pex, pbody) => format!(
            "(exists-e {} {} {})",
            print_kfm(psi),
            print_kproof(pex),
            print_kproof(pbody)
        ),
        KProof::EqI(t) => format!("(eq-i {})", print_ktm(t)),
        KProof::EqE(phi, peq, psub) => format!(
            "(eq-e {} {} {})",
            print_kfm(phi),
            print_kproof(peq),
            print_kproof(psub)
        ),
        KProof::Lem(phi) => format!("(lem {})", print_kfm(phi)),
        KProof::EqSym(p0) => format!("(eq-sym {})", print_kproof(p0)),
        KProof::EqTrans(p1, p2) => format!("(eq-trans {} {})", print_kproof(p1), print_kproof(p2)),
        KProof::SumCases {
            scrut,
            motive,
            left_branch,
            right_branch,
        } => format!(
            "(sum-cases {} {} {} {})",
            print_ktm(scrut),
            print_kfm(motive),
            print_kproof(left_branch),
            print_kproof(right_branch)
        ),
    }
}

pub fn print_module(mod_name: &str, entries: &[KThmEntry]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "(module {}", print_atom(mod_name));
    for (idx, e) in entries.iter().enumerate() {
        let _ = writeln!(out, "  (theorem {}", print_atom(&e.name));
        let _ = writeln!(out, "    :ctx {}", print_ty_list(&e.ctx));
        let _ = writeln!(out, "    :goal {}", print_kfm(&e.goal));
        if let Some(fp) = e.max_footprint {
            let _ = writeln!(out, "    :max-footprint {}", print_footprint(fp));
        }
        let sep = if idx + 1 < entries.len() { "\n" } else { "" };
        let _ = write!(out, "    :proof {}){}", print_kproof(&e.proof), sep);
        if idx + 1 < entries.len() {
            out.push('\n');
        }
    }
    out.push_str(")\n");
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Format checked theorems into a self-contained JSON report without external dependencies.
pub fn format_check_report_json(module_name: &str, checked: &[CheckedThm]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"module\": {},", json_escape(module_name));
    let _ = writeln!(out, "  \"ok\": true,");
    let _ = writeln!(out, "  \"theorem_count\": {},", checked.len());
    let _ = writeln!(out, "  \"theorems\": [");
    for (idx, thm) in checked.iter().enumerate() {
        let comma = if idx + 1 < checked.len() { "," } else { "" };
        let ctx_items: Vec<String> = thm.ctx.iter().map(|t| json_escape(&print_ty(t))).collect();
        let _ = writeln!(out, "    {{");
        let _ = writeln!(out, "      \"id\": {},", idx);
        let _ = writeln!(out, "      \"name\": {},", json_escape(&thm.name));
        let _ = writeln!(out, "      \"ctx\": [{}],", ctx_items.join(", "));
        let _ = writeln!(out, "      \"goal\": {},", json_escape(&print_kfm(&thm.goal)));
        let _ = writeln!(
            out,
            "      \"actual_footprint\": {},",
            json_escape(&crate::surface::pretty::pretty_footprint(thm.actual_footprint))
        );
        let _ = writeln!(
            out,
            "      \"exported_footprint\": {}",
            json_escape(&crate::surface::pretty::pretty_footprint(thm.exported_footprint))
        );
        let _ = writeln!(out, "    }}{}", comma);
    }
    let _ = writeln!(out, "  ]");
    let _ = write!(out, "}}");
    out
}
