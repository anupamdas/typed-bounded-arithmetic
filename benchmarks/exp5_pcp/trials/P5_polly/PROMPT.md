# Experiment 5 Task `P5` (polly) — Budget `[IPV+PV]`: Log-Iterated CL Gap-Doubling & Query Repetition -> Pich Thm 7

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly/solution.polly`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_polly.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly inspect
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly bounds --def <name>
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp5_p5` (any valid module name).

## Specification (`P5`, Budget `[IPV+PV]`)
Implement cleanly from scratch inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly/solution.polly`:
Define iterative gap amplification over `k : N1`:
```polly
def amp_unsat_at (cap : N1) (u0 : N1) (k : N1) : N1 :=
  iter[N1](k, z => case z { inl u => u0 | inr r => r + r }, cap)
```

Prove ALL of the following theorems (`[IPV]` + classical `[PV]` KPT theorem):
- `theorem [IPV] amp_unsat_at_zero (cap : N1) (u0 : N1) : u0 <= cap -> amp_unsat_at(cap, u0, 0) = u0`
- `theorem [IPV] amp_unsat_at_succ (cap : N1) (u0 : N1) (k : N1) : amp_unsat_at(cap, u0, k) + amp_unsat_at(cap, u0, k) <= cap -> amp_unsat_at(cap, u0, succ(k)) = amp_unsat_at(cap, u0, k) + amp_unsat_at(cap, u0, k)`
- `theorem [IPV] cl_amp_completeness (cap : N1) (k : N1) : amp_unsat_at(cap, 0, k) = 0`
- `theorem [IPV] cl_amp_linear_factor (cap : N1) (u0 : N1) (k : N1) : succ(0) <= u0 -> u0 <= cap -> (forall (j : N1 <= k), succ(j) <= k -> amp_unsat_at(cap, u0, j) + amp_unsat_at(cap, u0, j) <= cap) -> amp_unsat_at(cap, succ(0), k) * u0 = amp_unsat_at(cap, u0, k)`
- `theorem [IPV] pcp_log_rounds_reach_cap (cap : N1) (m0 : N1) (u0 : N1) (k : N1) : succ(0) <= u0 -> u0 <= cap -> (forall (j : N1 <= k), succ(j) <= k -> amp_unsat_at(cap, u0, j) + amp_unsat_at(cap, u0, j) <= cap) -> m0 <= 3 * amp_unsat_at(cap, succ(0), k) -> m0 <= 3 * amp_unsat_at(cap, u0, k)`
- `theorem [IPV] pcp_rep2_soundness_half (acc : N1) (unsat : N1) (m : N1) : acc + unsat = m -> m <= 3 * unsat -> (acc * acc) + (acc * acc) <= m * m`
- `theorem [PV] pcp_gap_target_kpt (cap : N1) (k : N1) (target : N1) : exists (u_wit : N1), forall (u : N1), amp_unsat_at(cap, u, k) = target -> amp_unsat_at(cap, u_wit, k) = target`

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_polly
```
