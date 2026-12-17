# Task T3 (T3_lean4): Masked Non-Zero Word Search / KPT Student-Teacher Witness (`[IPV]` + `[PV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_lean4`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_lean4.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_lean4/Solution.lean`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.lean` with `import MuPVLean` and `open MuPVLean` (do NOT wrap definitions in a `Solution` namespace).
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_lean4
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
Define `has_tt(w : W2) : Two` checking whether binary word `w` contains at least one `tt` bit:
1. `has_tt_nil` (`[IPV]`, `ctx = []`): `has_tt(nil[Two]) = ff`.
2. `has_tt_cons` (`[IPV]`, `ctx = [Two, W2]` for `(b, w)`): `has_tt(cons(b, w)) = bor(b, has_tt(w))`.
3. `has_tt_kpt` (`[PV]` — classical Delta0-induction theory OK, `ctx = [W2, Two]` for `(w_def, mask)`):
   `exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt`.

Notice in the test harness:
- `bnot(x) := .case x ktmTT ktmFF`
- `band(a, b) := .case a ktmFF (ktmShift b)`
- `bor(a, b) := .case a (ktmShift b) ktmTT`
(In `SpecCheck.lean`, these are inlined as `__specBNot`, `__specBAnd`, `__specBOr`, `__specBNor`.)

## Exact Required Exported Signatures
- `def has_tt (w : KTm) : KTm := ...`
- `theorem has_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (has_tt (ktmNil tyTwo)) ktmFF) := ...`
- `theorem has_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (has_tt (ktmCons tyTwo (.var 0) (.var 1))) (bor (.var 0) (has_tt (.var 1)))) := ...`
- `theorem has_tt_kpt : NDPrv Footprint.muPV [tyW2, tyTwo] [] (.exists_ tyW2 (.forall_ tyW2 (.imp (.eq tyTwo (band (.var 3) (has_tt (.var 0))) ktmTT) (.eq tyTwo (band (.var 3) (has_tt (.var 1))) ktmTT)))) := ...`
