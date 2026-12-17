# Experiment 2 Task `S3_3` (lean4) — Tier 3 ([PV]): Quadratic Root Search KPT Protocol (poly_root_kpt)

You are participating in a controlled, blinded automechanization benchmark across bounded arithmetic proof-complexity tiers.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S3_3_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S3_3_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S3_3_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`S3_3`, Tier 3, Footprint `PV`)
Helper Boolean definitions matching the specification checker:
```lean
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
```

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S3_3_lean4/Solution.lean` exporting ALL of the following exact symbol names in root namespace:
- `def poly_f (x : KTm) : KTm := ...` (object-level macro `(x * x) + x`, reducing under `ktmSubst` by `rfl`)
- `poly_f_zero : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1)`
- `poly_f_one : NDPrv Footprint.muIPV [] [] (.eq tyN1 (poly_f (ktmSucc ktmZeroN1)) (ktmSucc (ktmSucc ktmZeroN1)))`
- `poly_root_kpt : NDPrv Footprint.muPV [tyN1, tyN1] [] (.exists_ tyN1 (.forall_ tyN1 (.imp (.eq tyN1 (poly_f (.var 0)) (.var 2)) (.eq tyN1 (poly_f (.var 1)) (.var 2)))))`

(Constructing `KThmEntry` / `KProof` values and closing with `checkModule_sound` / `checkSingle_sound ... (by rfl)` or using `MuPVLean.Basic` combinators `mkEqSym`, `mkEqTrans`, `mkCong`, `mkTwoCases`, `mkSumCases`, `mkN1Ind`, `mkListInd`, `mkPureTreeInd`, `ndInstArgs` are valid zero-axiom routes.)

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S3_3_lean4
```
