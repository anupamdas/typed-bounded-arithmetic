#!/usr/bin/env python3
"""Generate all 14 isolated blinded pilot trial directories (meta.json + PROMPT.md)."""

import json
import shutil
import sys
from pathlib import Path

PILOT_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = PILOT_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
REFS_DIR = PILOT_DIR / "refs"
TRIALS_DIR = PILOT_DIR / "trials"

COMMON_BOOLEANS_POLLY = """Define locally (no imports allowed):
- `bnot(x) := case x { inl u => tt | inr u => ff }`
- `band(a, b) := case a { inl u => ff | inr u => b }`
- `bor(a, b) := case a { inl u => b | inr u => tt }`"""

COMMON_BOOLEANS_ROCQ = """Notice in the test harness:
- `bnot(x) := TmCase x TmTT TmFF`
- `band(a, b) := TmCase a TmFF (tm_shift b)`
- `bor(a, b) := TmCase a (tm_shift b) TmTT`
(In `SpecCheck.v`, these are inlined as `__spec_bnot`, `__spec_band`, `__spec_bor`, `__spec_bnor`.)"""

COMMON_BOOLEANS_LEAN = """Notice in the test harness:
- `bnot(x) := .case x ktmTT ktmFF`
- `band(a, b) := .case a ktmFF (ktmShift b)`
- `bor(a, b) := .case a (ktmShift b) ktmTT`
(In `SpecCheck.lean`, these are inlined as `__specBNot`, `__specBAnd`, `__specBOr`, `__specBNor`.)"""

TASKS = {
    "T1": {
        "title": "Boolean Algebra & Ternary Majority (`[IPV]`)",
        "math_desc": """Define two boolean operations on `Two`:
1. `bxor(a, b : Two) : Two` (exclusive OR)
2. `maj3(a, b, c : Two) : Two` (ternary majority: `tt` iff at least two of `a, b, c` are `tt`)

Prove all 4 theorems inside **intuitionistic `[IPV]`** (zero classical `LEM`, zero higher induction):
1. `bxor_spec` (closed, `ctx = []`): truth table `bxor(ff, ff) = ff /\\ bxor(ff, tt) = tt /\\ bxor(tt, ff) = tt /\\ bxor(tt, tt) = ff`.
2. `maj3_spec` (in context `(b : Two, c : Two)`): `maj3(ff, b, c) = band(b, c) /\\ maj3(tt, b, c) = bor(b, c)`.
3. `bxor_cancel_l` (in context `(a : Two, b : Two)`): `bxor(a, bxor(a, b)) = b`.
4. `maj3_demorgan` (in context `(a : Two, b : Two, c : Two)`): `maj3(bnot(a), bnot(b), bnot(c)) = bnot(maj3(a, b, c))`.""",
        "polly_sigs": """- `def bxor (a : Two) (b : Two) : Two := ...`
- `def maj3 (a : Two) (b : Two) (c : Two) : Two := ...`
- `theorem [IPV] bxor_spec : bxor(ff, ff) = ff /\\ bxor(ff, tt) = tt /\\ bxor(tt, ff) = tt /\\ bxor(tt, tt) = ff := by { ... }`
- `theorem [IPV] maj3_spec (b : Two) (c : Two) : maj3(ff, b, c) = band(b, c) /\\ maj3(tt, b, c) = bor(b, c) := by { ... }`
- `theorem [IPV] bxor_cancel_l (a : Two) (b : Two) : bxor(a, bxor(a, b)) = b := by { ... }`
- `theorem [IPV] maj3_demorgan (a : Two) (b : Two) (c : Two) : maj3(bnot(a), bnot(b), bnot(c)) = bnot(maj3(a, b, c)) := by { ... }`""",
        "rocq_sigs": """- `Definition bxor (a b : tm) : tm := ...`
- `Definition maj3 (a b c : tm) : tm := ...`
- `Theorem bxor_spec : muIPV_prv [] (FmAnd (FmEq TyTwo (bxor TmFF TmFF) TmFF) (FmAnd (FmEq TyTwo (bxor TmFF TmTT) TmTT) (FmAnd (FmEq TyTwo (bxor TmTT TmFF) TmTT) (FmEq TyTwo (bxor TmTT TmTT) TmFF)))).`
- `Theorem maj3_spec : muIPV_prv [TyTwo; TyTwo] (FmAnd (FmEq TyTwo (maj3 TmFF (TmVar 0) (TmVar 1)) (band (TmVar 0) (TmVar 1))) (FmEq TyTwo (maj3 TmTT (TmVar 0) (TmVar 1)) (bor (TmVar 0) (TmVar 1)))).`
- `Theorem bxor_cancel_l : muIPV_prv [TyTwo; TyTwo] (FmEq TyTwo (bxor (TmVar 0) (bxor (TmVar 0) (TmVar 1))) (TmVar 1)).`
- `Theorem maj3_demorgan : muIPV_prv [TyTwo; TyTwo; TyTwo] (FmEq TyTwo (maj3 (bnot (TmVar 0)) (bnot (TmVar 1)) (bnot (TmVar 2))) (bnot (maj3 (TmVar 0) (TmVar 1) (TmVar 2)))).`""",
        "lean4_sigs": """- `def bxor (a b : KTm) : KTm := ...`
- `def maj3 (a b c : KTm) : KTm := ...`
- `theorem bxor_spec : NDPrv Footprint.muIPV [] [] (.and (.eq tyTwo (bxor ktmFF ktmFF) ktmFF) (.and (.eq tyTwo (bxor ktmFF ktmTT) ktmTT) (.and (.eq tyTwo (bxor ktmTT ktmFF) ktmTT) (.eq tyTwo (bxor ktmTT ktmTT) ktmFF)))) := ...`
- `theorem maj3_spec : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.and (.eq tyTwo (maj3 ktmFF (.var 0) (.var 1)) (band (.var 0) (.var 1))) (.eq tyTwo (maj3 ktmTT (.var 0) (.var 1)) (bor (.var 0) (.var 1)))) := ...`
- `theorem bxor_cancel_l : NDPrv Footprint.muIPV [tyTwo, tyTwo] [] (.eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 1))) (.var 1)) := ...`
- `theorem maj3_demorgan : NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] [] (.eq tyTwo (maj3 (bnot (.var 0)) (bnot (.var 1)) (bnot (.var 2))) (bnot (maj3 (.var 0) (.var 1) (.var 2)))) := ...`""",
    },
    "T2": {
        "title": "Binary NOR-Tree Mirroring & Evaluation Invariance (`[IPV]`)",
        "math_desc": """With `bnor(x, y) := bnot(bor(x, y))` over binary trees `PureTree = mu X. 1 + X * X` (`leaf`, `node(l, r)`):
1. Define `swap_tree(t : PureTree) : PureTree` recursively reversing left/right subtrees at every `node`.
2. Define `eval_nor(v : Two, t : PureTree) : Two` recursively evaluating a uniform leaf bit `v` with `bnor` at internal nodes.

Prove all 5 theorems inside **intuitionistic `[IPV]`**:
1. `swap_tree_leaf` (`ctx = []`): `swap_tree(leaf) = leaf`.
2. `swap_tree_node` (`ctx = [PureTree, PureTree]` for `(l, r)`): `swap_tree(node(l, r)) = node(swap_tree(r), swap_tree(l))`.
3. `eval_nor_leaf` (`ctx = [Two]` for `(v)`): `eval_nor(v, leaf) = v`.
4. `eval_nor_node` (`ctx = [Two, PureTree, PureTree]` for `(v, l, r)`): `eval_nor(v, node(l, r)) = bnor(eval_nor(v, l), eval_nor(v, r))`.
5. `eval_nor_swap_sound` (`ctx = [Two, PureTree]` for `(v, t)`): `eval_nor(v, swap_tree(t)) = eval_nor(v, t)`.""",
        "polly_sigs": """First define `leaf` and `node` as shown in the reference card (`def leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))` and `def node ...`), and `bnor(x, y) := bnot(bor(x, y))`.
- `rec def swap_tree (t : PureTree) : PureTree bounded_by t := ...`
- `rec def eval_nor (v : Two) (t : PureTree) : Two := ...`
- `theorem [IPV] swap_tree_leaf : swap_tree(leaf) = leaf := by { ... }`
- `theorem [IPV] swap_tree_node (l : PureTree) (r : PureTree) : swap_tree(node(l, r)) = node(swap_tree(r), swap_tree(l)) := by { ... }`
- `theorem [IPV] eval_nor_leaf (v : Two) : eval_nor(v, leaf) = v := by { ... }`
- `theorem [IPV] eval_nor_node (v : Two) (l : PureTree) (r : PureTree) : eval_nor(v, node(l, r)) = bnor(eval_nor(v, l), eval_nor(v, r)) := by { ... }`
- `theorem [IPV] eval_nor_swap_sound (v : Two) (t : PureTree) : eval_nor(v, swap_tree(t)) = eval_nor(v, t) := by { ... }`""",
        "rocq_sigs": """- `Definition swap_tree (t : tm) : tm := ...`
- `Definition eval_nor (v t : tm) : tm := ...`
- `Theorem swap_tree_leaf : muIPV_prv [] (FmEq TyPureTree (swap_tree TmLeaf) TmLeaf).`
- `Theorem swap_tree_node : muIPV_prv [TyPureTree; TyPureTree] (FmEq TyPureTree (swap_tree (TmNode (TmVar 0) (TmVar 1))) (TmNode (swap_tree (TmVar 1)) (swap_tree (TmVar 0)))).`
- `Theorem eval_nor_leaf : muIPV_prv [TyTwo] (FmEq TyTwo (eval_nor (TmVar 0) TmLeaf) (TmVar 0)).`
- `Theorem eval_nor_node : muIPV_prv [TyTwo; TyPureTree; TyPureTree] (FmEq TyTwo (eval_nor (TmVar 0) (TmNode (TmVar 1) (TmVar 2))) (bnor (eval_nor (TmVar 0) (TmVar 1)) (eval_nor (TmVar 0) (TmVar 2)))).`
- `Theorem eval_nor_swap_sound : muIPV_prv [TyTwo; TyPureTree] (FmEq TyTwo (eval_nor (TmVar 0) (swap_tree (TmVar 1))) (eval_nor (TmVar 0) (TmVar 1))).`""",
        "lean4_sigs": """- `def swap_tree (t : KTm) : KTm := ...`
- `def eval_nor (v t : KTm) : KTm := ...`
- `theorem swap_tree_leaf : NDPrv Footprint.muIPV [] [] (.eq tyPureTree (swap_tree ktmLeaf) ktmLeaf) := ...`
- `theorem swap_tree_node : NDPrv Footprint.muIPV [tyPureTree, tyPureTree] [] (.eq tyPureTree (swap_tree (ktmNode (.var 0) (.var 1))) (ktmNode (swap_tree (.var 1)) (swap_tree (.var 0)))) := ...`
- `theorem eval_nor_leaf : NDPrv Footprint.muIPV [tyTwo] [] (.eq tyTwo (eval_nor (.var 0) ktmLeaf) (.var 0)) := ...`
- `theorem eval_nor_node : NDPrv Footprint.muIPV [tyTwo, tyPureTree, tyPureTree] [] (.eq tyTwo (eval_nor (.var 0) (ktmNode (.var 1) (.var 2))) (bnor (eval_nor (.var 0) (.var 1)) (eval_nor (.var 0) (.var 2)))) := ...`
- `theorem eval_nor_swap_sound : NDPrv Footprint.muIPV [tyTwo, tyPureTree] [] (.eq tyTwo (eval_nor (.var 0) (swap_tree (.var 1))) (eval_nor (.var 0) (.var 1))) := ...`""",
    },
    "T3": {
        "title": "Masked Non-Zero Word Search / KPT Student-Teacher Witness (`[IPV]` + `[PV]`)",
        "math_desc": """Define `has_tt(w : W2) : Two` checking whether binary word `w` contains at least one `tt` bit:
1. `has_tt_nil` (`[IPV]`, `ctx = []`): `has_tt(nil[Two]) = ff`.
2. `has_tt_cons` (`[IPV]`, `ctx = [Two, W2]` for `(b, w)`): `has_tt(cons(b, w)) = bor(b, has_tt(w))`.
3. `has_tt_kpt` (`[PV]` — classical Delta0-induction theory OK, `ctx = [W2, Two]` for `(w_def, mask)`):
   `exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt`.""",
        "polly_sigs": """- `rec def has_tt (w : W2) : Two := ...`
- `theorem [IPV] has_tt_nil : has_tt(nil[Two]) = ff := by { ... }`
- `theorem [IPV] has_tt_cons (b : Two) (w : W2) : has_tt(cons(b, w)) = bor(b, has_tt(w)) := by { ... }`
- `theorem [PV] has_tt_kpt (w_def : W2) (mask : Two) : exists (w : W2), forall (w_star : W2), band(mask, has_tt(w_star)) = tt -> band(mask, has_tt(w)) = tt := by { ... }`""",
        "rocq_sigs": """- `Definition has_tt (w : tm) : tm := ...`
- `Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).`
- `Theorem has_tt_cons : muIPV_prv [TyTwo; TyW2] (FmEq TyTwo (has_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (bor (TmVar 0) (has_tt (TmVar 1)))).`
- `Theorem has_tt_kpt : muPV_prv [TyW2; TyTwo] (FmExists TyW2 (FmForall TyW2 (FmImp (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 0))) TmTT) (FmEq TyTwo (band (TmVar 3) (has_tt (TmVar 1))) TmTT)))).`
  (Notice de Bruijn indices under `exists w, forall w_star`: `Var 0 = w_star`, `Var 1 = w`, `Var 2 = w_def`, `Var 3 = mask`.)""",
        "lean4_sigs": """- `def has_tt (w : KTm) : KTm := ...`
- `theorem has_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (has_tt (ktmNil tyTwo)) ktmFF) := ...`
- `theorem has_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (has_tt (ktmCons tyTwo (.var 0) (.var 1))) (bor (.var 0) (has_tt (.var 1)))) := ...`
- `theorem has_tt_kpt : NDPrv Footprint.muPV [tyW2, tyTwo] [] (.exists_ tyW2 (.forall_ tyW2 (.imp (.eq tyTwo (band (.var 3) (has_tt (.var 0))) ktmTT) (.eq tyTwo (band (.var 3) (has_tt (.var 1))) ktmTT)))) := ...`""",
    },
    "T4": {
        "title": "Constructive Sigma^prec,+_1 Hamming-Weight Realizability (`[IPV]` + `[IS12]`)",
        "math_desc": """Define Hamming weight `ones_count(w : W2) : N1` counting `tt` bits in binary word `w` (remember Cobham's `(I1)` norm bound: e.g. `|(w, w)|` or `|w|` easily dominates `ones_count(w)`!).

Prove:
1. `ones_count_nil` (`[IPV]`, `ctx = []`): `ones_count(nil[Two]) = 0`.
2. `ones_count_cons_ff` (`[IPV]`, `ctx = [W2]` for `(w)`): `ones_count(cons(ff, w)) = ones_count(w)`.
3. `ones_count_cons_tt` (`[IPV]`, `ctx = [W2]` for `(w)`): `ones_count(cons(tt, w)) = succ(ones_count(w))`.
4. `word_with_ones_exists` (**strictly constructive `[IS12]`** = `muIS^1_2`, NO `LEM`/`Classical`, `ctx = [N1]` for `(n)`):
   `exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n`.
   (Hint on structural norms in `(N2)`: `|nil[Two]| = 3`, `|cons(tt, w)| = 5 + |w|`, while `|k| = 2k + 3`, so `|((k, k), k)| = 6k + 11 >= 5k + 3`.)""",
        "polly_sigs": """- `rec def ones_count (w : W2) : N1 bounded_by w := ...`
- `theorem [IPV] ones_count_nil : ones_count(nil[Two]) = 0 := by { ... }`
- `theorem [IPV] ones_count_cons_ff (w : W2) : ones_count(cons(ff, w)) = ones_count(w) := by { ... }`
- `theorem [IPV] ones_count_cons_tt (w : W2) : ones_count(cons(tt, w)) = succ(ones_count(w)) := by { ... }`
- `theorem [IS12] word_with_ones_exists (n : N1) : exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n := by { ... }`""",
        "rocq_sigs": """- `Definition ones_count (w : tm) : tm := ...`
- `Theorem ones_count_nil : muIPV_prv [] (FmEq TyN1 (ones_count (TmNil TyTwo)) TmZeroN1).`
- `Theorem ones_count_cons_ff : muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmFF (TmVar 0))) (ones_count (TmVar 0))).`
- `Theorem ones_count_cons_tt : muIPV_prv [TyW2] (FmEq TyN1 (ones_count (TmCons TyTwo TmTT (TmVar 0))) (TmSucc (ones_count (TmVar 0)))).`
- `Theorem word_with_ones_exists : fp_prv {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |} [TyN1] (FmBExistsPrec TyW2 (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0)) (FmEq TyN1 (ones_count (TmVar 0)) (TmVar 1))).`""",
        "lean4_sigs": """- `def ones_count (w : KTm) : KTm := ...`
- `theorem ones_count_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (ones_count (ktmNil tyTwo)) ktmZeroN1) := ...`
- `theorem ones_count_cons_ff : NDPrv Footprint.muIPV [tyW2] [] (.eq tyN1 (ones_count (ktmCons tyTwo ktmFF (.var 0))) (ones_count (.var 0))) := ...`
- `theorem ones_count_cons_tt : NDPrv Footprint.muIPV [tyW2] [] (.eq tyN1 (ones_count (ktmCons tyTwo ktmTT (.var 0))) (ktmSucc (ones_count (.var 0)))) := ...`
- `theorem word_with_ones_exists : NDPrv (Footprint.muISi2 1) [tyN1] [] (kfmBExistsPrec tyW2 (.pair (.pair (.var 0) (.var 0)) (.var 0)) (.eq tyN1 (ones_count (.var 0)) (.var 1))) := ...`""",
    },
}

TRIALS = [
    ("T1_polly", "T1", "polly", True, "solution.polly", "ref_polly.md"),
    ("T1_rocq", "T1", "rocq", False, "Solution.v", "ref_rocq.md"),
    ("T1_lean4", "T1", "lean4", False, "Solution.lean", "ref_lean4.md"),
    ("T2_polly", "T2", "polly", True, "solution.polly", "ref_polly.md"),
    ("T2_rocq", "T2", "rocq", False, "Solution.v", "ref_rocq.md"),
    ("T2_lean4", "T2", "lean4", False, "Solution.lean", "ref_lean4.md"),
    ("T3_polly", "T3", "polly", True, "solution.polly", "ref_polly.md"),
    ("T3_rocq", "T3", "rocq", False, "Solution.v", "ref_rocq.md"),
    ("T3_lean4", "T3", "lean4", False, "Solution.lean", "ref_lean4.md"),
    ("T4_polly", "T4", "polly", True, "solution.polly", "ref_polly.md"),
    ("T4_rocq", "T4", "rocq", False, "Solution.v", "ref_rocq.md"),
    ("T4_lean4", "T4", "lean4", False, "Solution.lean", "ref_lean4.md"),
    ("T2_polly_batch", "T2", "polly", False, "solution.polly", "ref_polly_batch_only.md"),
    ("T4_polly_batch", "T4", "polly", False, "solution.polly", "ref_polly_batch_only.md"),
]


def make_prompt(trial_id: str, task: str, system: str, allow_tools: bool, sol_file: str, ref_file: str) -> str:
    t = TASKS[task]
    trial_dir = TRIALS_DIR / trial_id
    if system == "polly":
        prim = COMMON_BOOLEANS_POLLY if task in ("T1", "T2", "T3") else ""
        sigs = t["polly_sigs"]
        tools_note = (
            f"You may inspect `?` holes / evaluate / check Cobham bounds with:\n"
            f"`{sys.executable} {PILOT_DIR}/polly_tool.py {trial_dir} <inspect|eval|bounds> ...`"
            if allow_tools
            else "Interactive tools (`inspect`/`eval`/`bounds`) are disabled in this batch-only trial."
        )
    elif system == "rocq":
        prim = COMMON_BOOLEANS_ROCQ if task in ("T1", "T2", "T3") else ""
        sigs = t["rocq_sigs"]
        tools_note = "Start `Solution.v` with `From Coq Require Import Bool Arith Lia List. Import ListNotations. From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.`"
    else:
        prim = COMMON_BOOLEANS_LEAN if task in ("T1", "T2", "T3") else ""
        sigs = t["lean4_sigs"]
        tools_note = "Start `Solution.lean` with `import MuPVLean` and `open MuPVLean` (do NOT wrap definitions in a `Solution` namespace)."

    return f"""# Task {task} ({trial_id}): {t['title']}

## Blinding & Rules
- Work **ONLY** inside `{trial_dir}`.
- Read `{REFS_DIR / ref_file}` and write your solution to `{trial_dir / sol_file}`.
- **FORBIDDEN**: Do NOT inspect `{REPO_ROOT}/prover/`, `{REPO_ROOT}/rocq/`, `{PILOT_DIR}/verify_trial.py`, or any other directory under `{TRIALS_DIR}`.
- {tools_note}
- Verify ONLY by running:
  ```bash
  {sys.executable} {PILOT_DIR}/verify_trial.py {trial_dir}
  ```
- Budget cap: **15** verification attempts. Stop as soon as `VERIFICATION PASSED` is printed.

## Mathematical Specification
{t['math_desc']}

{prim}

## Exact Required Exported Signatures
{sigs}
"""


def main() -> None:
    if TRIALS_DIR.exists():
        shutil.rmtree(TRIALS_DIR)
    TRIALS_DIR.mkdir(parents=True)
    for trial_id, task, system, allow_tools, sol_file, ref_file in TRIALS:
        d = TRIALS_DIR / trial_id
        d.mkdir(parents=True)
        meta = {
            "trial_id": trial_id,
            "task": task,
            "system": system,
            "allow_polly_tools": allow_tools,
            "solution_file": sol_file,
            "ref_file": str(REFS_DIR / ref_file),
        }
        (d / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        (d / "PROMPT.md").write_text(make_prompt(trial_id, task, system, allow_tools, sol_file, ref_file), encoding="utf-8")
    print(f"Created {len(TRIALS)} blinded trial directories under {TRIALS_DIR}")


if __name__ == "__main__":
    main()
