# Task T1 (T1_lean4): Boolean Algebra & Ternary Majority (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_lean4`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_lean4.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_lean4/Solution.lean`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.lean` with `import MuPVLean` and `open MuPVLean` (do NOT wrap definitions in a `Solution` namespace).
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_lean4
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
Define two boolean operations on `Two`:
1. `bxor(a, b : Two) : Two` (exclusive OR)
2. `maj3(a, b, c : Two) : Two` (ternary majority: `tt` iff at least two of `a, b, c` are `tt`)

Prove all 4 theorems inside **intuitionistic `[IPV]`** (zero classical `LEM`, zero higher induction):
1. `bxor_spec` (closed, `ctx = []`): truth table `bxor(ff, ff) = ff /\ bxor(ff, tt) = tt /\ bxor(tt, ff) = tt /\ bxor(tt, tt) = ff`.
2. `maj3_spec` (in context `(b : Two, c : Two)`): `maj3(ff, b, c) = band(b, c) /\ maj3(tt, b, c) = bor(b, c)`.
3. `bxor_cancel_l` (in context `(a : Two, b : Two)`): `bxor(a, bxor(a, b)) = b`.
4. `maj3_demorgan` (in context `(a : Two, b : Two, c : Two)`): `maj3(bnot(a), bnot(b), bnot(c)) = bnot(maj3(a, b, c))`.

Notice in the test harness:
- `bnot(x) := .case x ktmTT ktmFF`
- `band(a, b) := .case a ktmFF (ktmShift b)`
- `bor(a, b) := .case a (ktmShift b) ktmTT`
(In `SpecCheck.lean`, these are inlined as `__specBNot`, `__specBAnd`, `__specBOr`, `__specBNor`.)

## Exact Required Exported Signatures
- `def bxor (a b : KTm) : KTm := ...`
- `def maj3 (a b c : KTm) : KTm := ...`
- `theorem bxor_spec : NDPrv Footprint.muIPV [] [] (.and (.eq tyTwo (bxor ktmFF ktmFF) ktmFF) (.and (.eq tyTwo (bxor ktmFF ktmTT) ktmTT) (.and (.eq tyTwo (bxor ktmTT ktmFF) ktmTT) (.eq tyTwo (bxor ktmTT ktmTT) ktmFF)))) := ...`
- `theorem maj3_spec : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.and (.eq tyTwo (maj3 ktmFF (.var 0) (.var 1)) (band (.var 0) (.var 1))) (.eq tyTwo (maj3 ktmTT (.var 0) (.var 1)) (bor (.var 0) (.var 1)))) := ...`
- `theorem bxor_cancel_l : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 1))) (.var 1)) := ...`
- `theorem maj3_demorgan : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.eq tyTwo (maj3 (bnot (.var 0)) (bnot (.var 1)) (bnot (.var 2))) (bnot (maj3 (.var 0) (.var 1) (.var 2)))) := ...`
