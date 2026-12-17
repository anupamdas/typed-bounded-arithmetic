# Experiment 3 Task `D5` (rocq) — Composition Depth `d = 5`

You are participating in a controlled, blinded automechanization scaling benchmark.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_rocq`
   Write your final solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`D5`, `muIPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_rocq/Solution.v` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Define `Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.` and export ALL of the following exact symbol names in root module scope:

- **Stage 1 (`neg_bits`)**:
  - `Definition neg_bits (w : tm) : tm := ...` (must satisfy `tm_subst (scons c TmVar) (neg_bits (TmVar 0)) = neg_bits c` by `reflexivity`)
  - `neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo))`
  - `neg_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1))))`

- **Stage 2 (`dup_bits`)**:
  - `Definition dup_bits (w : tm) : tm := ...` (object-level macro)
  - `dup_bits_nil : fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo))`
  - `dup_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1)))))`

- **Stage 3 (`false_run`)**:
  - `Definition false_run (n : tm) : tm := ...` (object-level macro)
  - `false_run_zero : fp_prv __fp [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo))`
  - `false_run_succ : fp_prv __fp [TyN1] (FmEq TyW2 (false_run (TmSucc (TmVar 0))) (TmCons TyTwo TmFF (false_run (TmVar 0))))`

- **Stage 4 (`keep_tt`)**:
  - `Definition keep_tt (w : tm) : tm := ...` (object-level macro)
  - `keep_tt_nil : fp_prv __fp [] (FmEq TyW2 (keep_tt (TmNil TyTwo)) (TmNil TyTwo))`
  - `keep_tt_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (keep_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (tm_shift (keep_tt (TmVar 1))) (TmCons TyTwo TmTT (tm_shift (keep_tt (TmVar 1))))))`

- **Stage 5 (`step_cost`)**:
  - `Definition step_cost (w : tm) : tm := ...` (object-level macro)
  - `step_cost_nil : fp_prv __fp [] (FmEq TyN1 (step_cost (TmNil TyTwo)) TmZeroN1)`
  - `step_cost_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyN1 (step_cost (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (TmSucc (tm_shift (step_cost (TmVar 1)))) (TmSucc (TmSucc (tm_shift (step_cost (TmVar 1)))))))`
- **Target Composition Theorem**:
  - `d5_comp : fp_prv __fp [TyN1] (FmEq TyN1 (step_cost (keep_tt (dup_bits (neg_bits (false_run (TmVar 0)))))) (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmAdd (TmVar 0) (TmVar 0))))`

(Note: if helpful, define helper lemmas or stage composition lemmas along the way, and `vm_compute` via `check_module_sound` on `kthm_entry` or `BasicTheory` combinators are both valid zero-axiom `[IPV]` routes.)

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_rocq
```
