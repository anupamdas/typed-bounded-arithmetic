//! Multi-sorted strict positive inductive types (`ty` in `Types.v`).

use std::fmt;

/// Strict positive inductive types matching `Types.ty` in Rocq.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Zero,
    One,
    Var(usize),
    Sum(Box<Ty>, Box<Ty>),
    Prod(Box<Ty>, Box<Ty>),
    Mu(Box<Ty>),
}

/// Term-variable typing context. Head `ctx[0]` is de Bruijn index `0`.
pub type Ctx = Vec<Ty>;

impl Ty {
    pub fn zero() -> Self {
        Ty::Zero
    }

    pub fn one() -> Self {
        Ty::One
    }

    pub fn var(i: usize) -> Self {
        Ty::Var(i)
    }

    pub fn sum(a: Ty, b: Ty) -> Self {
        Ty::Sum(Box::new(a), Box::new(b))
    }

    pub fn prod(a: Ty, b: Ty) -> Self {
        Ty::Prod(Box::new(a), Box::new(b))
    }

    pub fn mu(body: Ty) -> Self {
        Ty::Mu(Box::new(body))
    }
}

/// Lift a renaming under one type binder.
pub fn up_ren(xi: impl Fn(usize) -> usize, i: usize) -> usize {
    if i == 0 {
        0
    } else {
        xi(i - 1) + 1
    }
}

/// Apply renaming `xi` to all free type variables in `ty`.
pub fn ty_ren(ty: &Ty, xi: &dyn Fn(usize) -> usize) -> Ty {
    match ty {
        Ty::Zero => Ty::Zero,
        Ty::One => Ty::One,
        Ty::Var(i) => Ty::Var(xi(*i)),
        Ty::Sum(a, b) => Ty::sum(ty_ren(a, xi), ty_ren(b, xi)),
        Ty::Prod(a, b) => Ty::prod(ty_ren(a, xi), ty_ren(b, xi)),
        Ty::Mu(body) => {
            let lifted = |i| up_ren(xi, i);
            Ty::mu(ty_ren(body, &lifted))
        }
    }
}

/// Shift all free type variables up by `1`.
pub fn ty_shift(ty: &Ty) -> Ty {
    ty_ren(ty, &|i| i + 1)
}

/// Capture-avoiding parallel type substitution.
pub fn ty_subst(ty: &Ty, sigma: &dyn Fn(usize) -> Ty) -> Ty {
    match ty {
        Ty::Zero => Ty::Zero,
        Ty::One => Ty::One,
        Ty::Var(i) => sigma(*i),
        Ty::Sum(a, b) => Ty::sum(ty_subst(a, sigma), ty_subst(b, sigma)),
        Ty::Prod(a, b) => Ty::prod(ty_subst(a, sigma), ty_subst(b, sigma)),
        Ty::Mu(body) => {
            let lifted = |i| {
                if i == 0 {
                    Ty::Var(0)
                } else {
                    ty_shift(&sigma(i - 1))
                }
            };
            Ty::mu(ty_subst(body, &lifted))
        }
    }
}

/// Substitute `arg` for `Var(0)` in `body`, decrementing remaining variables.
pub fn ty_subst0(arg: &Ty, body: &Ty) -> Ty {
    let sub = |i| {
        if i == 0 {
            arg.clone()
        } else {
            Ty::Var(i - 1)
        }
    };
    ty_subst(body, &sub)
}

/// Unfold `mu X. F(X)` once to `F[X := mu X. F(X)]`.
pub fn unfold_mu(f_body: &Ty) -> Ty {
    let mu_f = Ty::mu(f_body.clone());
    ty_subst0(&mu_f, f_body)
}

/// Substitution function induced by a vector `alphas` (out-of-range variables shift down).
pub fn list_ty_subst(alphas: &[Ty], i: usize) -> Ty {
    if i < alphas.len() {
        alphas[i].clone()
    } else {
        Ty::Var(i - alphas.len())
    }
}

/// Instantiate functor `g` with parameter types `alphas`.
pub fn ty_inst(alphas: &[Ty], g: &Ty) -> Ty {
    ty_subst(g, &|i| list_ty_subst(alphas, i))
}

/// Well-formedness check under `k` free type variables (`wf_ty k ty` in `Types.v`).
pub fn wf_ty(k: usize, ty: &Ty) -> bool {
    match ty {
        Ty::Zero | Ty::One => true,
        Ty::Var(i) => *i < k,
        Ty::Sum(a, b) | Ty::Prod(a, b) => wf_ty(k, a) && wf_ty(k, b),
        Ty::Mu(body) => wf_ty(k + 1, body),
    }
}

/// Closedness check (`wf_ty 0 ty`).
pub fn is_closed(ty: &Ty) -> bool {
    wf_ty(0, ty)
}

/// Well-formedness of a typing context (`forall s in ctx, is_closed s`).
pub fn wf_ctx(ctx: &[Ty]) -> bool {
    ctx.iter().all(is_closed)
}

/// Decidable inhabitation (`inhab_ty` in `Types.v`, Lemma 2.4(a)).
///
/// `env[0]` corresponds to `Var(0)`. Binding `Mu` pushes `false` at head (least fixed point).
pub fn inhab_ty(env: &[bool], ty: &Ty) -> bool {
    match ty {
        Ty::Zero => false,
        Ty::One => true,
        Ty::Var(i) => env.get(*i).copied().unwrap_or(false),
        Ty::Sum(a, b) => inhab_ty(env, a) || inhab_ty(env, b),
        Ty::Prod(a, b) => inhab_ty(env, a) && inhab_ty(env, b),
        Ty::Mu(body) => {
            let mut next = Vec::with_capacity(env.len() + 1);
            next.push(false);
            next.extend_from_slice(env);
            inhab_ty(&next, body)
        }
    }
}

/// Decides whether a closed sort is inhabited (`is_inhabited` in `Types.v`).
pub fn is_inhabited(ty: &Ty) -> bool {
    inhab_ty(&[], ty)
}

/// Boolean sort `2 := 1 + 1`.
pub fn ty_two() -> Ty {
    Ty::sum(Ty::One, Ty::One)
}

/// Functor body of tally integers `N1`: `1 + X`.
pub fn f_n1() -> Ty {
    Ty::sum(Ty::One, Ty::Var(0))
}

/// Tally integers `N1 := mu X. (1 + X)`.
pub fn ty_n1() -> Ty {
    Ty::mu(f_n1())
}

/// Functor body of lists `List(alpha)`: `1 + alpha * X` (alpha shifted under binder).
pub fn f_list(alpha: &Ty) -> Ty {
    Ty::sum(Ty::One, Ty::prod(ty_shift(alpha), Ty::Var(0)))
}

/// Lists `List(alpha) := mu X. (1 + alpha * X)`.
pub fn ty_list(alpha: &Ty) -> Ty {
    Ty::mu(f_list(alpha))
}

/// Dyadic binary words `W2 := List(2)`.
pub fn ty_w2() -> Ty {
    ty_list(&ty_two())
}

/// Functor body of unlabelled binary trees: `1 + X * X`.
pub fn f_pure_tree() -> Ty {
    Ty::sum(Ty::One, Ty::prod(Ty::Var(0), Ty::Var(0)))
}

/// Unlabelled binary trees `PureTree := mu X. (1 + X * X)`.
pub fn ty_pure_tree() -> Ty {
    Ty::mu(f_pure_tree())
}

/// Functor body of rose trees `Rose(alpha)`: `alpha * List(X)`.
pub fn f_rose(alpha: &Ty) -> Ty {
    Ty::prod(ty_shift(alpha), ty_list(&Ty::Var(0)))
}

/// Rose trees `Rose(alpha) := mu X. (alpha * List(X))`.
pub fn ty_rose(alpha: &Ty) -> Ty {
    Ty::mu(f_rose(alpha))
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == ty_two() {
            return write!(f, "2");
        }
        if *self == ty_n1() {
            return write!(f, "N1");
        }
        if *self == ty_w2() {
            return write!(f, "W2");
        }
        match self {
            Ty::Zero => write!(f, "0"),
            Ty::One => write!(f, "1"),
            Ty::Var(i) => write!(f, "X{}", i),
            Ty::Sum(a, b) => write!(f, "({} + {})", a, b),
            Ty::Prod(a, b) => write!(f, "({} * {})", a, b),
            Ty::Mu(body) => write!(f, "(mu X. {})", body),
        }
    }
}
