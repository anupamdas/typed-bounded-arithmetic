# Experiment 2 Task `S1_2` (lean4) — Tier 1 ([IPV]): 1-Bit Full Adder (fa_sum, fa_carry) Algebraic Identities

You are participating in a controlled, blinded automechanization benchmark across bounded arithmetic proof-complexity tiers.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`S1_2`, Tier 1, Footprint `IPV`)
Helper Boolean definitions matching the specification checker:
```lean
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
```

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_lean4/Solution.lean` exporting ALL of the following exact symbol names in root namespace:
- `def fa_sum (a b cin : KTm) : KTm := ...` (1-bit full adder sum: `(a ^ b) ^ cin`, object-level macro)
- `def fa_carry (a b cin : KTm) : KTm := ...` (1-bit full adder carry: `(a & b) | (cin & (a ^ b))` or majority, object-level macro)
- `fa_zero_cin : NDPrv Footprint.muIPV [tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) ktmFF ktmFF) (.var 0)) (.eq tyTwo (fa_carry (.var 0) ktmFF ktmFF) ktmFF))`
- `fa_all_tt : NDPrv Footprint.muIPV [] [] (.and (.eq tyTwo (fa_sum ktmTT ktmTT ktmTT) ktmTT) (.eq tyTwo (fa_carry ktmTT ktmTT ktmTT) ktmTT))`
- `fa_comm_ab : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 1) (.var 2)) (fa_sum (.var 1) (.var 0) (.var 2))) (.eq tyTwo (fa_carry (.var 0) (.var 1) (.var 2)) (fa_carry (.var 1) (.var 0) (.var 2))))`
- `fa_self_carry : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (.var 0) (.var 0) (.var 1)) (.var 1)) (.eq tyTwo (fa_carry (.var 0) (.var 0) (.var 1)) (.var 0)))`
- `fa_invert_all : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.and (.eq tyTwo (fa_sum (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_sum (.var 0) (.var 1) (.var 2)))) (.eq tyTwo (fa_carry (_bnot (.var 0)) (_bnot (.var 1)) (_bnot (.var 2))) (_bnot (fa_carry (.var 0) (.var 1) (.var 2)))))`

(Constructing `KThmEntry` / `KProof` values and closing with `checkModule_sound` / `checkSingle_sound ... (by rfl)` or using `MuPVLean.Basic` combinators `mkEqSym`, `mkEqTrans`, `mkCong`, `mkTwoCases`, `mkSumCases`, `mkN1Ind`, `mkListInd`, `mkPureTreeInd`, `ndInstArgs` are valid zero-axiom routes.)

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/verify_exp2.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2/trials/S1_2_lean4
```
