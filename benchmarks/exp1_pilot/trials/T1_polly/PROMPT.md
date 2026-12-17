# Task T1 (T1_polly): Boolean Algebra & Ternary Majority (`[IPV]`)

## Blinding & Rules
- Work **ONLY** inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_polly`.
- Read `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/refs/ref_polly.md` and write your solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_polly/solution.polly`.
- **FORBIDDEN**: Do NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover/`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py`, or any other directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`.
- You may inspect `?` holes / evaluate / check Cobham bounds with:
`/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/polly_tool.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_polly <inspect|eval|bounds> ...`
- Verify ONLY by running:
  ```bash
  /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/verify_trial.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials/T1_polly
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

Define locally (no imports allowed):
- `bnot(x) := case x { inl u => tt | inr u => ff }`
- `band(a, b) := case a { inl u => ff | inr u => b }`
- `bor(a, b) := case a { inl u => b | inr u => tt }`

## Exact Required Exported Signatures
- `def bxor (a : Two) (b : Two) : Two := ...`
- `def maj3 (a : Two) (b : Two) (c : Two) : Two := ...`
- `theorem [IPV] bxor_spec : bxor(ff, ff) = ff /\ bxor(ff, tt) = tt /\ bxor(tt, ff) = tt /\ bxor(tt, tt) = ff := by { ... }`
- `theorem [IPV] maj3_spec (b : Two) (c : Two) : maj3(ff, b, c) = band(b, c) /\ maj3(tt, b, c) = bor(b, c) := by { ... }`
- `theorem [IPV] bxor_cancel_l (a : Two) (b : Two) : bxor(a, bxor(a, b)) = b := by { ... }`
- `theorem [IPV] maj3_demorgan (a : Two) (b : Two) (c : Two) : maj3(bnot(a), bnot(b), bnot(c)) = bnot(maj3(a, b, c)) := by { ... }`
