# Task T4 (T4_rocq): Constructive Sigma^prec,+_1 Hamming-Weight Realizability (`[IPV]` + `[IS12]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_rocq`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_rocq.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_rocq/Solution.v`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- Start `Solution.v` with `From Coq Require Import Bool Arith Lia List. Import ListNotations. From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T4_rocq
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
- `Definition ones_count (w : tm) : tm := ...`
- `Theorem ones_count_nil : muIPV_prv [] (FmEq TyN1 (ones_count (TmNil TyTwo)) TmZeroN1).`
- `Theorem ones_count_cons_ff : muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmFF (TmVar 0))) (ones_count (TmVar 0))).`
- `Theorem ones_count_cons_tt : muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (ones_count (TmVar 0)))).`
- `Theorem word_with_ones_exists : fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} [TyN1] (FmBExistsPrec TyW2 (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0)) (FmEq TyN1 (ones_count (TmVar 0)) (TmVar 1))).`
