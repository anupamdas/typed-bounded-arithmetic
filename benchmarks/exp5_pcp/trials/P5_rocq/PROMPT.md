# Experiment 5 Task `P5` (rocq) — Budget `[IPV+PV]`: Log-Iterated CL Gap-Doubling & Query Repetition -> Pich Thm 7

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`P5`, Footprint `IPV+PV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_rocq/Solution.v` using:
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

Export ALL of the following exact symbol names in root module scope (where `amp_unsat_at` commutes with `tm_subst` by `reflexivity` and implements `TmIter FN1 TyN1 k (TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0))) cap`):
- `amp_unsat_at (cap u0 k : tm) : tm`
- `amp_unsat_at_zero : fp_prv __fp_ipv [TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1) (TmVar 1)))`
- `amp_unsat_at_succ : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))) (TmVar 0)) (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) (TmSucc (TmVar 2))) (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))))`
- `cl_amp_completeness : fp_prv __fp_ipv [TyN1; TyN1] (FmEq TyN1 (amp_unsat_at (TmVar 0) TmZeroN1 (TmVar 1)) TmZeroN1)`
- `cl_amp_linear_factor : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 1)) (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) (FmImp (FmBForallSub TyN1 TyN1 (TmVar 2) (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3)) (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)) (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmVar 1)))) (FmEq TyN1 (TmMul (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 2)) (TmVar 1)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))))))`
- `pcp_log_rounds_reach_cap : fp_prv __fp_ipv [TyN1; TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2)) (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)) (FmImp (FmBForallSub TyN1 TyN1 (TmVar 3) (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 4)) (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0)) (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0))) (TmVar 1)))) (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 3)))) (FmSub TyN1 TyN1 (TmVar 1) (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmVar 2) (TmVar 3))))))))`
- `pcp_rep2_soundness_half : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)) (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmNat 3) (TmVar 1))) (FmSub TyN1 TyN1 (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 0) (TmVar 0))) (TmMul (TmVar 2) (TmVar 2)))))`
- `pcp_gap_target_kpt : fp_prv __fp_pv [TyN1; TyN1; TyN1] (FmExists TyN1 (FmForall TyN1 (FmImp (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4)) (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 1) (TmVar 3)) (TmVar 4)))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_rocq
```
