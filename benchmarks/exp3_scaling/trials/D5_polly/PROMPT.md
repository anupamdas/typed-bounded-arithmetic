# Experiment 3 Task `D5` (polly) — Composition Depth `d = 5`

You are participating in a controlled, blinded automechanization scaling benchmark.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly`
   Write your final solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly/solution.polly`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials`.
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/refs/ref_polly.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/polly_tool_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly inspect
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/polly_tool_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly bounds --def <name>
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/polly_tool_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp3_d5` (any valid module name).
   - Hint from standard Polly syntax: `Two = One + One` has `ff = inl[One, One](unit)` and `tt = inr[One, One](unit)`; inside `cases_sum x { inl u => ... | inr u => ... }`, the built-in axiom `ax_d1_one(u)` proves `u = unit` when simplifying `ff`/`tt`.

## Specification (`D5`, `[IPV]` / `muIPV`)
Implement cleanly from scratch inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly/solution.polly`:

### Stage 1 (`d = 1`) — Bitwise Word Negation
- Define bitwise negation (`ff <-> tt`) and structural recursion `neg_bits (w : W2) : W2 bounded_by w`:
  - `neg_bits(nil[Two]) = nil[Two]`
  - `neg_bits(cons(b, w)) = cons(case b { inl u => tt | inr u => ff }, neg_bits(w))`
  *(Remember: `rec def neg_bits` auto-emits `[IPV]` theorems `neg_bits_nil`, `neg_bits_cons`, `neg_bits_norm_le` — do not manually redeclare them.)*
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d1_comp (w : W2) : neg_bits(neg_bits(w)) = w`

### Stage 2 (`d = 2`, cumulative with Stage 1) — Bit Duplication + Negation
- Keep everything from Stage 1 (`neg_bits`, `neg_bits_nil`, `neg_bits_cons`; you may optionally keep `d1_comp` if useful).
- Define structural recursion `dup_bits (w : W2) : W2 bounded_by (w, w)`:
  - `dup_bits(nil[Two]) = nil[Two]`
  - `dup_bits(cons(b, w)) = cons(b, cons(b, dup_bits(w)))`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d2_comp (w : W2) : dup_bits(neg_bits(w)) = neg_bits(dup_bits(w))`

### Stage 3 (`d = 3`, cumulative with Stages 1–2) — Constant-Bit Tally Word Generation
- Keep everything from Stages 1–2 (`neg_bits`, `dup_bits`, and their defining equations).
- Define structural recursion `false_run (n : N1) : W2 bounded_by ((n, n), n)`:
  - `false_run(0) = nil[Two]`
  - `false_run(succ(n)) = cons(ff, false_run(n))`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d3_comp (n : N1) : dup_bits(neg_bits(false_run(n))) = neg_bits(false_run(n + n))`

### Stage 4 (`d = 4`, cumulative with Stages 1–3) — Predicate Bit Filtering
- Keep everything from Stages 1–3 (`neg_bits`, `dup_bits`, `false_run`, and their defining equations).
- Define structural recursion `keep_tt (w : W2) : W2 bounded_by w`:
  - `keep_tt(nil[Two]) = nil[Two]`
  - `keep_tt(cons(b, w)) = case b { inl u => keep_tt(w) | inr v => cons(tt, keep_tt(w)) }`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d4_comp (n : N1) : keep_tt(dup_bits(neg_bits(false_run(n)))) = neg_bits(false_run(n + n))`

### Stage 5 (`d = 5`, cumulative with Stages 1–4) — Weighted Bit Tally Cost
- Keep everything from Stages 1–4 (`neg_bits`, `dup_bits`, `false_run`, `keep_tt`, and their defining equations).
- Define structural recursion `step_cost (w : W2) : N1 bounded_by w`:
  - `step_cost(nil[Two]) = 0`
  - `step_cost(cons(b, w)) = case b { inl u => succ(step_cost(w)) | inr v => succ(succ(step_cost(w))) }`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d5_comp (n : N1) : step_cost(keep_tt(dup_bits(neg_bits(false_run(n))))) = (n + n) + (n + n)`

## Completion Check
Once all `?holes` are removed, verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/verify_exp3.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3/trials/D5_polly
```