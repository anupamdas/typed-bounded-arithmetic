# Task T4 (T4_lean4): Constructive Sigma^prec,+_1 Hamming-Weight Realizability (`[IPV]` + `[IS12]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_lean4`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_lean4.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_lean4/Solution.lean`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.lean` with `import MuPVLean` and `open MuPVLean` (do NOT wrap definitions in a `Solution` namespace).
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_lean4
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
Define Hamming weight `ones_count(w : W2) : N1` counting `tt` bits in binary word `w` (remember Cobham's `(I1)` norm bound: e.g. `|(w, w)|` or `|w|` easily dominates `ones_count(w)`!).

Prove:
1. `ones_count_nil` (`[IPV]`, `ctx = []`): `ones_count(nil[Two]) = 0`.
2. `ones_count_cons_ff` (`[IPV]`, `ctx = [W2]` for `(w)`): `ones_count(cons(ff, w)) = ones_count(w)`.
3. `ones_count_cons_tt` (`[IPV]`, `ctx = [W2]` for `(w)`): `ones_count(cons(tt, w)) = succ(ones_count(w))`.
4. `word_with_ones_exists` (**strictly constructive `[IS12]`** = `muIS^1_2`, NO `LEM`/`Classical`, `ctx = [N1]` for `(n)`):
   `exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n`.
   (Hint on structural norms in `(N2)`: `|nil[Two]| = 3`, `|cons(tt, w)| = 5 + |w|`, while `|k| = 2k + 3`, so `|((k, k), k)| = 6k + 11 >= 5k + 3`.)



## Exact Required Exported Signatures
- `def ones_count (w : KTm) : KTm := ...`
- `theorem ones_count_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ones_count (ktmNil tyTwo)) ktmZeroN1) := ...`
- `theorem ones_count_cons_ff : NDPrv Footprint.muIPV [tyW2] [] (.eq tyN1 (ones_count (ktmCons tyTwo ktmFF (.var 0))) (ones_count (.var 0))) := ...`
- `theorem ones_count_cons_tt : NDPrv Footprint.muIPV [tyW2] [] (.eq tyN1 (ones_count (ktmCons tyTwo ktmTT (.var 0))) (ktmSucc (ones_count (.var 0)))) := ...`
- `theorem word_with_ones_exists : NDPrv (Footprint.muISi2 1) [tyN1] [] (kfmBExistsPrec tyW2 (.pair (.pair (.var 0) (.var 0)) (.var 0)) (.eq tyN1 (ones_count (.var 0)) (.var 1))) := ...`
