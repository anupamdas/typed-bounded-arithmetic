#!/usr/bin/env python3
"""
Generate 15 isolated trial directories (D1..D5 x polly, rocq, lean4) for
Experiment 3: Composition-Depth Scaling Law (d = 1..5).
"""

import json
import os
import sys
from pathlib import Path

EXP3_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = EXP3_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
PILOT_DIR = BENCHMARKS_DIR / "exp1_pilot"
VENV_PY = Path(sys.executable)
TRIALS_DIR = EXP3_DIR / "trials"
REFS_DIR = EXP3_DIR / "refs"

DEPTHS = [1, 2, 3, 4, 5]
SYSTEMS = ["polly", "rocq", "lean4"]

POLLY_TASK_SPECS = {
    "D1": """
### Stage 1 (`d = 1`) — Bitwise Word Negation
- Define bitwise negation (`ff <-> tt`) and structural recursion `neg_bits (w : W2) : W2 bounded_by w`:
  - `neg_bits(nil[Two]) = nil[Two]`
  - `neg_bits(cons(b, w)) = cons(case b { inl u => tt | inr u => ff }, neg_bits(w))`
  *(Remember: `rec def neg_bits` auto-emits `[IPV]` theorems `neg_bits_nil`, `neg_bits_cons`, `neg_bits_norm_le` — do not manually redeclare them.)*
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d1_comp (w : W2) : neg_bits(neg_bits(w)) = w`
""",
    "D2": """
### Stage 2 (`d = 2`, cumulative with Stage 1) — Bit Duplication + Negation
- Keep everything from Stage 1 (`neg_bits`, `neg_bits_nil`, `neg_bits_cons`; you may optionally keep `d1_comp` if useful).
- Define structural recursion `dup_bits (w : W2) : W2 bounded_by (w, w)`:
  - `dup_bits(nil[Two]) = nil[Two]`
  - `dup_bits(cons(b, w)) = cons(b, cons(b, dup_bits(w)))`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d2_comp (w : W2) : dup_bits(neg_bits(w)) = neg_bits(dup_bits(w))`
""",
    "D3": """
### Stage 3 (`d = 3`, cumulative with Stages 1–2) — Constant-Bit Tally Word Generation
- Keep everything from Stages 1–2 (`neg_bits`, `dup_bits`, and their defining equations).
- Define structural recursion `false_run (n : N1) : W2 bounded_by ((n, n), n)`:
  - `false_run(0) = nil[Two]`
  - `false_run(succ(n)) = cons(ff, false_run(n))`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d3_comp (n : N1) : dup_bits(neg_bits(false_run(n))) = neg_bits(false_run(n + n))`
""",
    "D4": """
### Stage 4 (`d = 4`, cumulative with Stages 1–3) — Predicate Bit Filtering
- Keep everything from Stages 1–3 (`neg_bits`, `dup_bits`, `false_run`, and their defining equations).
- Define structural recursion `keep_tt (w : W2) : W2 bounded_by w`:
  - `keep_tt(nil[Two]) = nil[Two]`
  - `keep_tt(cons(b, w)) = case b { inl u => keep_tt(w) | inr v => cons(tt, keep_tt(w)) }`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d4_comp (n : N1) : keep_tt(dup_bits(neg_bits(false_run(n)))) = neg_bits(false_run(n + n))`
""",
    "D5": """
### Stage 5 (`d = 5`, cumulative with Stages 1–4) — Weighted Bit Tally Cost
- Keep everything from Stages 1–4 (`neg_bits`, `dup_bits`, `false_run`, `keep_tt`, and their defining equations).
- Define structural recursion `step_cost (w : W2) : N1 bounded_by w`:
  - `step_cost(nil[Two]) = 0`
  - `step_cost(cons(b, w)) = case b { inl u => succ(step_cost(w)) | inr v => succ(succ(step_cost(w))) }`
- Prove `[IPV]` composition theorem:
  - `theorem [IPV] d5_comp (n : N1) : step_cost(keep_tt(dup_bits(neg_bits(false_run(n))))) = (n + n) + (n + n)`
""",
}

ROCQ_STAGE_EXPORTS = {
    1: """
- **Stage 1 (`neg_bits`)**:
  - `Definition neg_bits (w : tm) : tm := ...` (must satisfy `tm_subst (scons c TmVar) (neg_bits (TmVar 0)) = neg_bits c` by `reflexivity`)
  - `neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo))`
  - `neg_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1))))`
""",
    2: """
- **Stage 2 (`dup_bits`)**:
  - `Definition dup_bits (w : tm) : tm := ...` (object-level macro)
  - `dup_bits_nil : fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo))`
  - `dup_bits_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1)))))`
""",
    3: """
- **Stage 3 (`false_run`)**:
  - `Definition false_run (n : tm) : tm := ...` (object-level macro)
  - `false_run_zero : fp_prv __fp [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo))`
  - `false_run_succ : fp_prv __fp [TyN1] (FmEq TyW2 (false_run (TmSucc (TmVar 0))) (TmCons TyTwo TmFF (false_run (TmVar 0))))`
""",
    4: """
- **Stage 4 (`keep_tt`)**:
  - `Definition keep_tt (w : tm) : tm := ...` (object-level macro)
  - `keep_tt_nil : fp_prv __fp [] (FmEq TyW2 (keep_tt (TmNil TyTwo)) (TmNil TyTwo))`
  - `keep_tt_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyW2 (keep_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (tm_shift (keep_tt (TmVar 1))) (TmCons TyTwo TmTT (tm_shift (keep_tt (TmVar 1))))))`
""",
    5: """
- **Stage 5 (`step_cost`)**:
  - `Definition step_cost (w : tm) : tm := ...` (object-level macro)
  - `step_cost_nil : fp_prv __fp [] (FmEq TyN1 (step_cost (TmNil TyTwo)) TmZeroN1)`
  - `step_cost_cons : fp_prv __fp [TyTwo; TyW2] (FmEq TyN1 (step_cost (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (TmSucc (tm_shift (step_cost (TmVar 1)))) (TmSucc (TmSucc (tm_shift (step_cost (TmVar 1)))))))`
""",
}

ROCQ_FINAL_GOALS = {
    1: "d1_comp : fp_prv __fp [TyW2] (FmEq TyW2 (neg_bits (neg_bits (TmVar 0))) (TmVar 0))",
    2: "d2_comp : fp_prv __fp [TyW2] (FmEq TyW2 (dup_bits (neg_bits (TmVar 0))) (neg_bits (dup_bits (TmVar 0))))",
    3: "d3_comp : fp_prv __fp [TyN1] (FmEq TyW2 (dup_bits (neg_bits (false_run (TmVar 0)))) (neg_bits (false_run (TmAdd (TmVar 0) (TmVar 0)))))",
    4: "d4_comp : fp_prv __fp [TyN1] (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run (TmVar 0))))) (neg_bits (false_run (TmAdd (TmVar 0) (TmVar 0)))))",
    5: "d5_comp : fp_prv __fp [TyN1] (FmEq TyN1 (step_cost (keep_tt (dup_bits (neg_bits (false_run (TmVar 0)))))) (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmAdd (TmVar 0) (TmVar 0))))",
}

LEAN_STAGE_EXPORTS = {
    1: """
- **Stage 1 (`neg_bits`)**:
  - `def neg_bits (w : KTm) : KTm := ...` (must satisfy `ktmSubst (scons c KTm.var) (neg_bits (.var 0)) = neg_bits c` by `rfl`)
  - `neg_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `neg_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (neg_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.case (.var 0) ktmTT ktmFF) (neg_bits (.var 1))))`
""",
    2: """
- **Stage 2 (`dup_bits`)**:
  - `def dup_bits (w : KTm) : KTm := ...` (object-level macro)
  - `dup_bits_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `dup_bits_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (dup_bits (ktmCons tyTwo (.var 0) (.var 1))) (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1)))))`
""",
    3: """
- **Stage 3 (`false_run`)**:
  - `def false_run (n : KTm) : KTm := ...` (object-level macro)
  - `false_run_zero : NDPrv Footprint.muIPV [] [] (.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo))`
  - `false_run_succ : NDPrv Footprint.muIPV [tyN1] [] (.eq tyW2 (false_run (ktmSucc (.var 0))) (ktmCons tyTwo ktmFF (false_run (.var 0))))`
""",
    4: """
- **Stage 4 (`keep_tt`)**:
  - `def keep_tt (w : KTm) : KTm := ...` (object-level macro)
  - `keep_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyW2 (keep_tt (ktmNil tyTwo)) (ktmNil tyTwo))`
  - `keep_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyW2 (keep_tt (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmShift (keep_tt (.var 1))) (ktmCons tyTwo ktmTT (ktmShift (keep_tt (.var 1))))))`
""",
    5: """
- **Stage 5 (`step_cost`)**:
  - `def step_cost (w : KTm) : KTm := ...` (object-level macro)
  - `step_cost_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (step_cost (ktmNil tyTwo)) ktmZeroN1)`
  - `step_cost_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (step_cost (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmSucc (ktmShift (step_cost (.var 1)))) (ktmSucc (ktmSucc (ktmShift (step_cost (.var 1)))))))`
""",
}

LEAN_FINAL_GOALS = {
    1: "d1_comp : NDPrv Footprint.muIPV [tyW2] [] (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0))",
    2: "d2_comp : NDPrv Footprint.muIPV [tyW2] [] (.eq tyW2 (dup_bits (neg_bits (.var 0))) (neg_bits (dup_bits (.var 0))))",
    3: "d3_comp : NDPrv Footprint.muIPV [tyN1] [] (.eq tyW2 (dup_bits (neg_bits (false_run (.var 0)))) (neg_bits (false_run (.add (.var 0) (.var 0)))))",
    4: "d4_comp : NDPrv Footprint.muIPV [tyN1] [] (.eq tyW2 (keep_tt (dup_bits (neg_bits (false_run (.var 0))))) (neg_bits (false_run (.add (.var 0) (.var 0)))))",
    5: "d5_comp : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (step_cost (keep_tt (dup_bits (neg_bits (false_run (.var 0)))))) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))))",
}


def build_refs() -> None:
    REFS_DIR.mkdir(parents=True, exist_ok=True)
    src_refs = PILOT_DIR / "refs"
    for fname in ("ref_polly.md", "ref_rocq.md", "ref_lean4.md"):
        txt = (src_refs / fname).read_text(encoding="utf-8")
        txt = txt.replace("$PILOT_DIR/.venv/bin/python3", str(VENV_PY))
        txt = txt.replace("$PILOT_DIR/polly_tool.py", str(EXP3_DIR / "polly_tool_exp3.py"))
        txt = txt.replace("$PILOT_DIR/verify_trial.py", str(EXP3_DIR / "verify_exp3.py"))
        (REFS_DIR / fname).write_text(txt, encoding="utf-8")


def build_prompt(depth: int, system: str, trial_dir: Path, sol_file: str) -> str:
    task = f"D{depth}"
    ref_file = REFS_DIR / f"ref_{system}.md"

    common_rules = f"""# Experiment 3 Task `{task}` ({system}) — Composition Depth `d = {depth}`

You are participating in a controlled, blinded automechanization scaling benchmark.

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `{trial_dir}`
   Write your final solution to `{trial_dir / sol_file}`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `{REPO_ROOT}/`, `{PILOT_DIR / "trials"}`, `{EXP3_DIR / "verify_exp3.py"}`, or any sibling directory under `{EXP3_DIR / "trials"}`.
   - Your **ONLY** allowed system reference document is: `{ref_file}`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     {VENV_PY} {EXP3_DIR / "verify_exp3.py"} {trial_dir}
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
"""

    if system == "polly":
        common_rules += f"""   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     {VENV_PY} {EXP3_DIR / "polly_tool_exp3.py"} {trial_dir} inspect
     {VENV_PY} {EXP3_DIR / "polly_tool_exp3.py"} {trial_dir} bounds --def <name>
     {VENV_PY} {EXP3_DIR / "polly_tool_exp3.py"} {trial_dir} eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp3_{task.lower()}` (any valid module name).
   - Hint from standard Polly syntax: `Two = One + One` has `ff = inl[One, One](unit)` and `tt = inr[One, One](unit)`; inside `cases_sum x {{ inl u => ... | inr u => ... }}`, the built-in axiom `ax_d1_one(u)` proves `u = unit` when simplifying `ff`/`tt`.

## Specification (`{task}`, `[IPV]` / `muIPV`)
Implement cleanly from scratch inside `{trial_dir / sol_file}`:
"""
        for s in range(1, depth + 1):
            common_rules += POLLY_TASK_SPECS[f"D{s}"]
        common_rules += """
## Completion Check
Once all `?holes` are removed, verify with:
```bash
""" + f"{VENV_PY} {EXP3_DIR / 'verify_exp3.py'} {trial_dir}\n```"
        return common_rules

    elif system == "rocq":
        common_rules += f"""   - Zero axioms/admits allowed (`Admitted`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`{task}`, `muIPV`)
Write `{trial_dir / "Solution.v"}` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Define `Definition __fp : kfootprint := {{| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}}.` and export ALL of the following exact symbol names in root module scope:
"""
        for s in range(1, depth + 1):
            common_rules += ROCQ_STAGE_EXPORTS[s]
        common_rules += f"""- **Target Composition Theorem**:
  - `{ROCQ_FINAL_GOALS[depth]}`

(Note: if helpful, define helper lemmas or stage composition lemmas along the way, and `vm_compute` via `check_module_sound` on `kthm_entry` or `BasicTheory` combinators are both valid zero-axiom `[IPV]` routes.)

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP3_DIR / "verify_exp3.py"} {trial_dir}
```
"""
        return common_rules

    elif system == "lean4":
        common_rules += f"""   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `native_decide`.

## Specification (`{task}`, `muIPV`)
Write `{trial_dir / "Solution.lean"}` exporting ALL of the following exact symbol names in root namespace:
"""
        for s in range(1, depth + 1):
            common_rules += LEAN_STAGE_EXPORTS[s]
        common_rules += f"""- **Target Composition Theorem**:
  - `{LEAN_FINAL_GOALS[depth]}`

(Remember: `checkModule_sound` / `checkSingle_sound` over `KProof` + `Basic.lean` helpers `mkListInd`, `mkN1Ind`, `mkTwoCases`, `mkCong`, `mkEqTrans`, `mkEqSym` can prove `NDPrv Footprint.muIPV` goals concisely by `rfl`.)

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP3_DIR / "verify_exp3.py"} {trial_dir}
```
"""
        return common_rules

    raise ValueError(f"Unknown system {system}")


def main() -> int:
    build_refs()
    TRIALS_DIR.mkdir(parents=True, exist_ok=True)
    sol_map = {"polly": "solution.polly", "rocq": "Solution.v", "lean4": "Solution.lean"}

    created = []
    for d in DEPTHS:
        task = f"D{d}"
        for sys_name in SYSTEMS:
            trial_id = f"{task}_{sys_name}"
            tdir = TRIALS_DIR / trial_id
            tdir.mkdir(parents=True, exist_ok=True)

            # Clear any stale logs if regenerating before execution
            for stale in ("attempts.jsonl", "tool_calls.jsonl"):
                sp = tdir / stale
                if sp.exists():
                    sp.unlink()

            meta = {
                "trial_id": trial_id,
                "experiment": "exp3_composition_depth",
                "task": task,
                "depth": d,
                "system": sys_name,
                "solution_file": sol_map[sys_name],
                "allow_polly_tools": (sys_name == "polly"),
                "budget": "IPV",
            }
            (tdir / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
            prompt_text = build_prompt(d, sys_name, tdir, sol_map[sys_name])
            (tdir / "PROMPT.md").write_text(prompt_text, encoding="utf-8")
            created.append(trial_id)

    print(f"Generated {len(created)} isolated trial directories under {TRIALS_DIR}:")
    for tid in created:
        print(f"  - {tid}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
