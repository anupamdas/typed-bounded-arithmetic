# Task T3 (T3_rocq): Masked Non-Zero Word Search / KPT Student-Teacher Witness (`[IPV]` + `[PV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_rocq`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_rocq.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_rocq/Solution.v`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.v` with `From Coq Require Import Bool Arith Lia List. Import ListNotations. From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_rocq
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
Define `has_tt(w : W2) : Two` checking whether binary word `w` contains at least one `tt` bit:
1. `has_tt_nil` (`[IPV]`, `ctx = []`): `has_tt(nil[Two]) = ff`.
2. `has_tt_cons` (`[IPV]`, `ctx = [Two, W2]` for `(b, w)`): `has_tt(cons(b, w)) = bor(b, has_tt(w))`.
3. `has_tt_kpt` (`[PV]` — classical Delta0-induction theory OK, `ctx = [W2, Two]` for `(w_def, mask)`):
   `exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt`.

Notice in the test harness:
- `bnot(x) := TmCase x TmTT TmFF`
- `band(a, b) := TmCase a TmFF (tm_shift b)`
- `bor(a, b) := TmCase a (tm_shift b) TmTT`
(In `SpecCheck.v`, these are inlined as `__spec_bnot`, `__spec_band`, `__spec_bor`, `__spec_bnor`.)

## Exact Required Exported Signatures
- `Definition has_tt (w : tm) : tm := ...`
- `Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).`
- `Theorem has_tt_cons : muIPV_prv [TyTwo; TyW2] (FmEq TyTwo (has_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (bor (TmVar 0) (has_tt (TmVar 1)))).`
- `Theorem has_tt_kpt : muPV_prv [TyW2; TyTwo] (FmExists TyW2 (FmForall TyW2 (FmImp (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 0))) TmTT) (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 1))) TmTT)))).`
  (Notice de Bruijn indices under `exists w, forall w_star`: `Var 0 = w_star`, `Var 1 = w`, `Var 2 = w_def`, `Var 3 = mask`.)
