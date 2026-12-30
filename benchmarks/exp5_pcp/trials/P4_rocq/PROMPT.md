# Experiment 5 Task `P4` (rocq) — Budget `[IPV]`: Discrete Cauchy-Schwarz & Paley-Zygmund Second Moment (Pich Props 6.2 & 7.8(2) / stat)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`P4`, Footprint `IPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_rocq/Solution.v` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Footprints & shared list/boolean helpers matching the specification checker:
```coq
Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
Definition __beq  (a b : tm) : tm := TmCase a (tm_shift (__bnot b)) (tm_shift b).

Definition __list_head (elt : ty) (dflt xs : tm) : tm :=
  TmCase (TmOut xs) (tm_shift dflt) (TmFst (TmVar 0)).
Definition __list_tail (elt : ty) (xs : tm) : tm :=
  TmCase (TmOut xs) (TmNil elt) (TmSnd (TmVar 0)).
Definition __list_drop (elt : ty) (xs k : tm) : tm :=
  TmIter FN1 (TyList elt) k
    (TmCase (TmVar 0) (tm_shift (tm_shift xs)) (__list_tail elt (TmVar 0)))
    xs.
Definition __list_nth (elt : ty) (dflt xs idx : tm) : tm :=
  __list_head elt dflt (__list_drop elt xs idx).
Definition __w2_nth (w idx : tm) : tm := __list_nth TyTwo TmFF w idx.
```

**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

Hint: Define `sum_sq_at (cap vs)` via `TmIter` with bound `cap` and `sum_sq_vals(vs) := sum_sq_at(sum_vals(vs) * sum_vals(vs), vs)` (since sum of squares <= square of sums).

Export ALL of the following exact symbol names in root module scope (each `tm -> tm` macro must commute with `tm_subst` by `reflexivity`, and `sum_sq_vals vs = sum_sq_at (TmMul (sum_vals vs) (sum_vals vs)) vs` must hold by `reflexivity`):
- `sum_vals (vs : tm) : tm`
- `count_pos (vs : tm) : tm`
- `sum_sq_at (cap vs : tm) : tm`
- `sum_sq_vals (vs : tm) : tm`
- `sum_vals_nil : fp_prv __fp_ipv [] (FmEq TyN1 (sum_vals (TmNil TyN1)) TmZeroN1)`
- `sum_vals_cons : fp_prv __fp_ipv [TyN1; TyList TyN1] (FmEq TyN1 (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1))) (TmAdd (TmVar 0) (sum_vals (TmVar 1))))`
- `count_pos_nil : fp_prv __fp_ipv [] (FmEq TyN1 (count_pos (TmNil TyN1)) TmZeroN1)`
- `count_pos_cons : fp_prv __fp_ipv [TyN1; TyList TyN1] (FmEq TyN1 (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1))) (TmCase (TmOut (TmVar 0)) (tm_shift (count_pos (TmVar 1))) (TmSucc (tm_shift (count_pos (TmVar 1))))))`
- `sum_sq_at_nil : fp_prv __fp_ipv [TyN1] (FmEq TyN1 (sum_sq_at (TmVar 0) (TmNil TyN1)) TmZeroN1)`
- `sum_sq_at_cons : fp_prv __fp_ipv [TyN1; TyN1; TyList TyN1] (FmImp (FmSub TyN1 TyN1 (TmMul (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2))) (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2)))) (TmVar 0)) (FmEq TyN1 (sum_sq_at (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 2))) (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 0) (TmVar 2)))))`
- `two_ab_le_sq_add_sq : fp_prv __fp_ipv [TyN1; TyN1] (FmSub TyN1 TyN1 (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1))) (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1))))`
- `paley_zygmund_second_moment : fp_prv __fp_ipv [TyList TyN1] (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmMul (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0))))`
- `dinur_walk_amplification : fp_prv __fp_ipv [TyList TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (sum_sq_vals (TmVar 0)) (TmMul (TmVar 1) (sum_vals (TmVar 0)))) (FmSub TyN1 TyN1 (sum_vals (TmVar 0)) (TmMul (TmVar 1) (count_pos (TmVar 0)))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_rocq
```
