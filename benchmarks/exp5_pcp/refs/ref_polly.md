# Polly (Layer 2 & 3) Proof Assistant Quick Reference

Use **no `import` statements** in your file (all primitives below are built-in). Always start your `.polly` file with `module <name>`.

## 1. Sorts, Terms & Definitions
- **Built-in sorts**: `Zero`, `One`, `Two` (`One + One`), `N1`, `W2` (`List(Two)`), `List(T)`, `PureTree` (`mu X. One + X * X`), `A * B`, `A + B`, `mu X. body`.
- **Canonical terms**:
  - `unit` (`One`); `ff` / `tt` (`Two`); `0`, `1`, ..., `succ(t)`, `a + b`, `a * b` (`N1`);
  - `nil[T]`, `cons(h, t)` (`List(T)` / `W2`);
  - Pairs: `(a, b)`, `fst(p)`, `snd(p)`; Sums: `inl[A, B](x)`, `inr[A, B](y)`, `case r { inl u => e1 | inr v => e2 }`;
  - Inductive unfold/fold: `in[F](x)`, `out(x)`, structural norm `|t|` (or `norm(t)`);
  - **Defining `PureTree` constructors** (since no `import` is allowed):
    ```polly
    def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
    def node (l : PureTree) (r : PureTree) : PureTree :=
      in[PureTree](inr[One, PureTree * PureTree]((l, r)))
    ```
- **Raw bounded iteration**: `iter[Ret](scrut, z => step, bound)` iterates `step` over inductive `scrut` (e.g., `List(T)` with `z : One + T * Ret`, or `N1` with `z : One + Ret`) guarded by a Cobham norm bound.
- **Non-recursive functions**: `def fname (x : T1) (y : T2) : Ret := term`
- **Cobham recursive functions (`rec def`)**:
  - Omit `bounded_by ...` if `Ret` is `mu`-free (e.g., `Two`, `One`, `Two * Two`): Remark 4.6 bounds it automatically.
  - Otherwise specify `bounded_by <term>` whose norm dominates base and step results:
    ```polly
    rec def f_n1 (n : N1) : N1 bounded_by <bound_tm> :=
      match n { zero => z_tm | succ k rec => s_tm }

    rec def f_list (w : W2) : Ret bounded_by <bound_tm> :=
      match w { nil => nil_tm | cons h t rec => cons_tm }

    rec def f_tree (t : PureTree) : Ret bounded_by <bound_tm> :=
      match t { leaf => leaf_tm | node l r rec_l rec_r => node_tm }
    ```
  - **Important**: In `rec def` step branches, Cobham iteration allows `rec` (and `rec_l`/`rec_r`, plus outer parameters and constants), NOT the raw recursive tail/predecessor `k`/`t`/`l`/`r` (except inside `bounded_by` or pattern binder). Every `rec def` automatically emits proved `[IPV]` equations `<name>_zero`/`<name>_succ` (or `_nil`/`_cons`, `_leaf`/`_node`) and `<name>_norm_le`! (Note: for closed `rec def f (t : ...)`, `<name>_nil` / `<name>_cons(h, t)` are already in scope; for parameterized `rec def f (p : P) (w : W2)`, Polly auto-emits `<name>_nil(p)` and `<name>_cons(p, h, t)` matching the declared parameter order.)

## 2. Formulas, Budgets & Parameter Convention
- **Syntax**: `=`, `!=`, `<=` (substructure), `<` (strict substructure), `<=_norm` (size dominance `|x| <= |y|`), `~`, `/\`, `\/`, `->`, `<->`, `forall (x : T), P`, `exists (x : T), P`, `exists (x : T <=_norm b), P`.
- **Theorems**: `theorem [BUDGET] name (p0 : S0) (p1 : S1) : Goal := by { ... }`
  - Budgets:
    - `[IPV]`: intuitionistic + $\Delta^{\sqsubset}_0$ induction.
    - `[PV]`: classical (`by_lem`) + $\Delta^{\sqsubset}_0$ induction.
    - `[IS12]`: intuitionistic + positive $\Sigma^{\prec,+}_1$ induction (NO `by_lem`!).
    - `[S12]`: classical (`by_lem`) + general $\Sigma^{\prec}_1$ induction (allows both `by_lem` AND `n1_ind`/`list_ind`/`tree_ind` on $\Sigma^{\prec}_1$ goals, including negations/implications inside $\Delta^{\sqsubset}_0$ matrices).
  - Notice `(p0 : S0) (p1 : S1)` puts `p0` first, `p1` second in parameter order. Call proved theorems as `name(a, b)` or `exact name()` (0 params).

## 3. Core Tactics
- **Goal basics**: `intro x` / `intros x h`, `bintro x hx`, `exact prf`, `assumption`, `trivial`, `refl`, `sym`, `exfalso`, `have h : F := by { ... }`.
- **Connectives**: `split { ... } { ... }` (`/\`), `left` / `right` (`\/`), `exists w`, `bexists w { bnd_prf } { body_prf }` (`exists (x : T <=_norm b)`), `cases_and h { (h1, h2) => ... }`, `cases_or h { l => ... | r => ... }`, `cases_exists h { (x, hx) => ... }`, `bcases_exists h { (x, hb, hx) => ... }`.
- **Equality & Automation**: `simp`, `simp_eq`, `rw lem(args)` / `rw <- lem(args)`, `cong (x => template) eq_prf`, `trans mid { ... } { ... }`, `trans_sub mid { ... } { ... }`, `n1_ring`, `n1_linarith`, `sub_auto`, `decide`, `contradiction`, plus built-in kernel axioms `ax_d1_one(u)` (`u = unit` for `u : One`, crucial inside `cases_sum` on `Two`/`One + ...`) and `ax_d2_eta(p)` (`(fst(p), snd(p)) = p` for `p : A * B`).
- **Unfolding raw `iter`**: `unfold_iter { <prove |cand| <= |bound|> }` rewrites `iter[Ret](in[F](v), z => step, bound)` on the LHS (or RHS) of an equality goal via Cobham's `(I1)` to `cand = rhs` (or `lhs = cand`, closed by `simp_eq`). For `n, cap : N1`, `n <= cap` implies `|n| <= |cap|` via `sub_auto` / `n1_linarith`; for lists, `|nil[T]| = 3` and `|cons(h, t)| = 3 + |h| + |t|` (on `W2`, `|cons(b, r)| = 5 + |r|` since `|b| = 2` for `b : Two`).
- **Case Splits & Induction**:
  - `cases_sum tm { inl u => ... | inr v => ... }` (on `A + B`, e.g., `Two` or `out(x)`), or `cases tm as h { ... }`.
  - `by_cases (delta0_fm) { hp => ... | hn => ... }` (constructive `[IPV]` case split on $\Delta^{\sqsubset}_0$ formulas!).
  - `by_lem (fm) { hp => ... | hn => ... }` (classical `[PV]` excluded middle).
  - `n1_ind u { zero => ... | succ k ih => ... }`
  - `list_ind u { nil => ... | cons h t ih => ... }`
  - `tree_ind u { leaf => ... | node l r ihl ihr => ... }`
  - Notice `n1_ind` / `list_ind` / `tree_ind` work automatically in `[IPV]`/$[PV]$ (for $\Delta^{\sqsubset}_0$ goals), `[IS12]` (for positive $\Sigma^{\prec,+}_1$ goals like `exists (w : W2 <=_norm b), ...`), and `[S12]` (classical $\Sigma^{\prec}_1$ goals like `exists (r : N1 <=_norm n), P(r) /\ ~Q(r)`)!

## 4. Interactive Workflow Tools (Available in This Condition)
Use `?` / `?label` holes inside `by { ... }` plus the logged `polly_tool.py` CLI to inspect proof states and bounds:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/polly_tool_exp2.py <trial_dir> inspect
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/polly_tool_exp2.py <trial_dir> bounds --def <name>
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/polly_tool_exp2.py <trial_dir> eval --expr "<expr>"
```
Before final verification, remove all `?hole` placeholders and run:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py <trial_dir>
```
