# Experiment 3 Task `D5` (lean4) — Composition Depth `d = 5`

You are participating in a controlled, blinded automechanization scaling benchmark.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_lean4`
   Write your final solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `native_decide`.

## Specification (`D5`, `muIPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_lean4/Solution.lean` exporting ALL of the following exact symbol names in root namespace:

- **Stage 1 (`neg_bits`)**:
  - `def neg_bits (w : KTm) : KTm := ...` (must satisfy `ktmSubst (scons c KTm.var) (neg_bits (.var 0)) = neg_bits c` by `rfl`)
  - `neg_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `neg_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1))))`

- **Stage 2 (`dup_bits`)**:
  - `def dup_bits (w : KTm) : KTm := ...` (object-level macro)
  - `dup_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `dup_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (dup_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1)))))`

- **Stage 3 (`false_run`)**:
  - `def false_run (n : KTm) : KTm := ...` (object-level macro)
  - `false_run_zero : NDPrv Footprint.muIPV [] [] (.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo))`
  - `false_run_succ : NDPrv Footprint.muIPV [tyN1] [] (.eq tyW2 (false_run (ktmSucc (.var 0))) (ktmCons tyTwo ktmFF (false_run (.var 0))))`

- **Stage 4 (`keep_tt`)**:
  - `def keep_tt (w : KTm) : KTm := ...` (object-level macro)
  - `keep_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (keep_tt (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `keep_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (keep_tt (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmShift (keep_tt (.var 1))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (.var 1))))))`

- **Stage 5 (`step_cost`)**:
  - `def step_cost (w : KTm) : KTm := ...` (object-level macro)
  - `step_cost_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (step_cost (ktmNil tyTwo)) ktmZeroN1)`
  - `step_cost_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (step_cost (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmSucc (ktmShift (step_cost (.var 1)))) (ktmSucc (ktmSucc (ktmShift (step_cost (.var 1)))))))`
- **Target Composition Theorem**:
  - `d5_comp : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (step_cost (keep_tt (dup_bits (neg_bits (false_run (.var 0)))))) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))))`

(Remember: `checkModule_sound` / `checkSingle_sound` over `KProof` + `Basic.lean` helpers `mkListInd`, `mkN1Ind`, `mkTwoCases`, `mkCong`, `mkEqTrans`, `mkEqSym` can prove `NDPrv Footprint.muIPV` goals concisely by `rfl`.)

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_lean4
```
