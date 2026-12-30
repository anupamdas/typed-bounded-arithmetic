# Experiment 5 Task `P5` (lean4) — Budget `[IPV+PV]`: Log-Iterated CL Gap-Doubling & Query Repetition -> Pich Thm 7

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`P5`, Footprint `IPV+PV`)
Shared list/boolean helpers matching the specification checker:
```lean
private def _bnot (x : KTm) : KTm := .case x ktmTT ktmFF
private def _band (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def _bor  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def _bxor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (_bnot b))
private def _beq  (a b : KTm) : KTm := .case a (ktmShift (_bnot b)) (ktmShift b)

private def _listHead (elt : Ty) (dflt xs : KTm) : KTm :=
  .case (.out xs) (ktmShift dflt) (.fst (.var 0))
private def _listTail (elt : Ty) (xs : KTm) : KTm :=
  .case (.out xs) (ktmNil elt) (.snd (.var 0))
private def _listDrop (elt : Ty) (xs k : KTm) : KTm :=
  .iter fN1 (tyList elt) k
    (.case (.var 0) (ktmShift (ktmShift xs)) (_listTail elt (.var 0)))
    xs
private def _listNth (elt : Ty) (dflt xs idx : KTm) : KTm :=
  _listHead elt dflt (_listDrop elt xs idx)
private def _w2Nth (w idx : KTm) : KTm := _listNth tyTwo ktmFF w idx
```

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_lean4/Solution.lean`:
Export ALL of the following exact symbol names in root namespace (where `amp_unsat_at (cap u0 k)` implements `.iter fN1 tyN1 k (.case (.var 0) (ktmShift (ktmShift u0)) (.add (.var 0) (.var 0))) cap` and reduces under `ktmSubst` by `rfl`):
- `def amp_unsat_at (cap u0 k : KTm) : KTm`
- `amp_unsat_at_zero : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) ktmZeroN1) (.var 1)))`
- `amp_unsat_at_succ : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 0) (.var 1) (.var 2)) (amp_unsat_at (.var 0) (.var 1) (.var 2))) (.var 0)) (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) (ktmSucc (.var 2))) (.add (amp_unsat_at (.var 0) (.var 1) (.var 2)) (amp_unsat_at (.var 0) (.var 1) (.var 2)))))`
- `cl_amp_completeness : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq tyN1 (amp_unsat_at (.var 0) ktmZeroN1 (.var 1)) ktmZeroN1)`
- `cl_amp_linear_factor : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 1)) (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.imp (kfmBForallSub tyN1 tyN1 (.var 2) (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 3)) (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 2) (.var 0)) (amp_unsat_at (.var 1) (.var 2) (.var 0))) (.var 1)))) (.eq tyN1 (.mul (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 2)) (.var 1)) (amp_unsat_at (.var 0) (.var 1) (.var 2))))))`
- `pcp_log_rounds_reach_cap : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 2)) (.imp (.sub tyN1 tyN1 (.var 2) (.var 0)) (.imp (kfmBForallSub tyN1 tyN1 (.var 3) (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 4)) (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 3) (.var 0)) (amp_unsat_at (.var 1) (.var 3) (.var 0))) (.var 1)))) (.imp (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 3)))) (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (.var 2) (.var 3))))))))`
- `pcp_rep2_soundness_half : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.eq tyN1 (.add (.var 0) (.var 1)) (.var 2)) (.imp (.sub tyN1 tyN1 (.var 2) (.mul (ktmNat 3) (.var 1))) (.sub tyN1 tyN1 (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 2) (.var 2)))))`
- `pcp_gap_target_kpt : NDPrv Footprint.muPV [tyN1, tyN1, tyN1] [] (.exists_ tyN1 (.forall_ tyN1 (.imp (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4)) (.eq tyN1 (amp_unsat_at (.var 2) (.var 1) (.var 3)) (.var 4)))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P5_lean4
```
