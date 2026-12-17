# Experiment 2 Task `S1_2` (rocq) — Tier 1 ([IPV]): 1-Bit Full Adder (fa_sum, fa_carry) Algebraic Identities

You are participating in a controlled, blinded automechanization benchmark across bounded arithmetic proof-complexity tiers.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`S1_2`, Tier 1, Footprint `IPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_rocq/Solution.v` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Footprints & boolean helper macros:
```coq
Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.
```
(Boolean object-level macros matching the specification checker:
```coq
Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
```
)

Export ALL of the following exact symbol names in root module scope:
- `Definition fa_sum (a b cin : tm) : tm := ...` (1-bit full adder sum: `(a ^ b) ^ cin`, reducing under `tm_subst` by `reflexivity`)
- `Definition fa_carry (a b cin : tm) : tm := ...` (1-bit full adder carry: `(a & b) | (cin & (a ^ b))` or majority, reducing under `tm_subst` by `reflexivity`)
- `fa_zero_cin : fp_prv __fp_ipv [TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) TmFF TmFF) (TmVar 0)) (FmEq TyTwo (fa_carry (TmVar 0) TmFF TmFF) TmFF))`
- `fa_all_tt : fp_prv __fp_ipv [] (FmAnd (FmEq TyTwo (fa_sum TmTT TmTT TmTT) TmTT) (FmEq TyTwo (fa_carry TmTT TmTT TmTT) TmTT))`
- `fa_comm_ab : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) (fa_sum (TmVar 1) (TmVar 0) (TmVar 2))) (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) (fa_carry (TmVar 1) (TmVar 0) (TmVar 2))))`
- `fa_self_carry : fp_prv __fp_ipv [TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 1)) (FmEq TyTwo (fa_carry (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 0)))`
- `fa_invert_all : fp_prv __fp_ipv [TyTwo; TyTwo; TyTwo] (FmAnd (FmEq TyTwo (fa_sum (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_sum (TmVar 0) (TmVar 1) (TmVar 2)))) (FmEq TyTwo (fa_carry (__bnot (TmVar 0)) (__bnot (TmVar 1)) (__bnot (TmVar 2))) (__bnot (fa_carry (TmVar 0) (TmVar 1) (TmVar 2)))))`

(Helper lemmas are welcome; `BasicTheory` combinators or `check_module_sound` over `kthm_entry` with `vm_compute; reflexivity` are both valid zero-axiom routes.)

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_rocq
```
