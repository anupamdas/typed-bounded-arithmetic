# Task T3 (T3_polly): Masked Non-Zero Word Search / KPT Student-Teacher Witness (`[IPV]` + `[PV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_polly`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_polly.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_polly/solution.polly`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- You may inspect `?` holes / evaluate / check Cobham bounds with:
`/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/polly_tool.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_polly <inspect|eval|bounds> ...`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T3_polly
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
Define `has_tt(w : W2) : Two` checking whether binary word `w` contains at least one `tt` bit:
1. `has_tt_nil` (`[IPV]`, `ctx = []`): `has_tt(nil[Two]) = ff`.
2. `has_tt_cons` (`[IPV]`, `ctx = [Two, W2]` for `(b, w)`): `has_tt(cons(b, w)) = bor(b, has_tt(w))`.
3. `has_tt_kpt` (`[PV]` — classical Delta0-induction theory OK, `ctx = [W2, Two]` for `(w_def, mask)`):
   `exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt`.

Define locally (no imports allowed):
- `bnot(x) := case x { inl u => tt | inr u => ff }`
- `band(a, b) := case a { inl u => ff | inr u => b }`
- `bor(a, b) := case a { inl u => b | inr u => tt }`

## Exact Required Exported Signatures
- `rec def has_tt (w : W2) : Two := ...`
- `theorem [IPV] has_tt_nil : has_tt(nil[Two]) = ff := by { ... }`
- `theorem [IPV] has_tt_cons (b : Two) (w : W2) : has_tt(cons(b, w)) = bor(b, has_tt(w)) := by { ... }`
- `theorem [PV] has_tt_kpt (w_def : W2) (mask : Two) : exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt := by { ... }`
