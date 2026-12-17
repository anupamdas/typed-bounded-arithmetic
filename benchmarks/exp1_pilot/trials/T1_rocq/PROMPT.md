# Task T1 (T1_rocq): Boolean Algebra & Ternary Majority (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_rocq`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_rocq.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_rocq/Solution.v`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.v` with `From Coq Require Import Bool Arith Lia List. Import ListNotations. From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_rocq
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
- `bnot(x) := TmCase x TmTT TmFF`
- `band(a, b) := TmCase a TmFF (tm_shift b)`
- `bor(a, b) := TmCase a (tm_shift b) TmTT`
(In `SpecCheck.v`, these are inlined as `__spec_bnot`, `__spec_band`, `__spec_bor`, `__spec_bnor`.)

## Exact Required Exported Signatures
- `Definition bxor (a b : tm) : tm := ...`
- `Definition maj3 (a b c : tm) : tm := ...`
- `Theorem bxor_spec : muIPV_prv [] (FmAnd (FmEq TyTwo (bxor TmFF TmFF) TmFF) (FmAnd (FmEq TyTwo (bxor TmFF TmTT) TmTT) (FmAnd (FmEq TyTwo (bxor TmTT TmFF) TmTT) (FmEq TyTwo (bxor TmTT TmTT) TmFF)))).`
- `Theorem maj3_spec : muIPV_prv [TyTwo; TyTwo] (FmAnd (FmEq TyTwo (maj3 TmFF (TmVar 0) (TmVar 1)) (band (TmVar 0) (TmVar 1))) (FmEq TyTwo (maj3 TmTT (TmVar 0) (TmVar 1)) (bor (TmVar 0) (TmVar 1)))).`
- `Theorem bxor_cancel_l : muIPV_prv [TyTwo; TyTwo] (FmEq TyTwo (bxor (TmVar 0) (bxor (TmVar 0) (TmVar 1))) (TmVar 1)).`
- `Theorem maj3_demorgan : muIPV_prv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (maj3 (bnot (TmVar 0)) (bnot (TmVar 1)) (bnot (TmVar 2))) (bnot (maj3 (TmVar 0) (TmVar 1) (TmVar 2)))).`
