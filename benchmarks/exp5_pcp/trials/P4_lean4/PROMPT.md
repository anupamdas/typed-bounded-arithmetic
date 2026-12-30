# Experiment 5 Task `P4` (lean4) — Budget `[IPV]`: Discrete Cauchy-Schwarz & Paley-Zygmund Second Moment (Pich Props 6.2 & 7.8(2) / stat)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`P4`, Footprint `IPV`)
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

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_lean4/Solution.lean`:
**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

Hint: Define `sum_sq_at (cap vs)` via `.iter` with bound `cap` and `sum_sq_vals(vs) := sum_sq_at (.mul (sum_vals vs) (sum_vals vs)) vs` (since sum of squares <= square of sums).

Export ALL of the following exact symbol names in root namespace (each `KTm -> KTm` macro must commute with `ktmSubst` by `rfl`, and `sum_sq_vals vs = sum_sq_at (.mul (sum_vals vs) (sum_vals vs)) vs` by `rfl`):
- `def sum_vals (vs : KTm) : KTm`, `def count_pos (vs : KTm) : KTm`, `def sum_sq_at (cap vs : KTm) : KTm`, `def sum_sq_vals (vs : KTm) : KTm`
- `sum_vals_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (sum_vals (ktmNil tyN1)) ktmZeroN1)`
- `sum_vals_cons : NDPrv Footprint.muIPV [tyN1, tyList tyN1] [] (.eq tyN1 (sum_vals (ktmCons tyN1 (.var 0) (.var 1))) (.add (.var 0) (sum_vals (.var 1))))`
- `count_pos_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_pos (ktmNil tyN1)) ktmZeroN1)`
- `count_pos_cons : NDPrv Footprint.muIPV [tyN1, tyList tyN1] [] (.eq tyN1 (count_pos (ktmCons tyN1 (.var 0) (.var 1))) (.case (.out (.var 0)) (ktmShift (count_pos (.var 1))) (ktmSucc (ktmShift (count_pos (.var 1))))))`
- `sum_sq_at_nil : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (sum_sq_at (.var 0) (ktmNil tyN1)) ktmZeroN1)`
- `sum_sq_at_cons : NDPrv Footprint.muIPV [tyN1, tyN1, tyList tyN1] [] (.imp (.sub tyN1 tyN1 (.mul (sum_vals (ktmCons tyN1 (.var 1) (.var 2))) (sum_vals (ktmCons tyN1 (.var 1) (.var 2)))) (.var 0)) (.eq tyN1 (sum_sq_at (.var 0) (ktmCons tyN1 (.var 1) (.var 2))) (.add (.mul (.var 1) (.var 1)) (sum_sq_at (.var 0) (.var 2)))))`
- `two_ab_le_sq_add_sq : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.sub tyN1 tyN1 (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))`
- `paley_zygmund_second_moment : NDPrv Footprint.muIPV [tyList tyN1] [] (.sub tyN1 tyN1 (.mul (sum_vals (.var 0)) (sum_vals (.var 0))) (.mul (count_pos (.var 0)) (sum_sq_vals (.var 0))))`
- `dinur_walk_amplification : NDPrv Footprint.muIPV [tyList tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (sum_sq_vals (.var 0)) (.mul (.var 1) (sum_vals (.var 0)))) (.sub tyN1 tyN1 (sum_vals (.var 0)) (.mul (.var 1) (count_pos (.var 0)))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P4_lean4
```
