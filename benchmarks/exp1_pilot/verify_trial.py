#!/usr/bin/env python3
"""
Locked independent specification checker & telemetry logger for the
Polly vs. Direct Rocq vs. Direct Lean 4 automechanization pilot.

Usage:
    verify_trial.py <trial_dir>
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

try:
    import tiktoken
except ModuleNotFoundError as exc:
    _alt_py = os.environ.get("POLLY_BENCH_PYTHON") or str(
        Path(__file__).resolve().parent.parent / ".venv/bin/python3"
    )
    if Path(_alt_py).is_file() and Path(_alt_py).resolve() != Path(sys.executable).resolve():
        os.execv(_alt_py, [_alt_py, *sys.argv])
    raise ModuleNotFoundError(
        "Install tiktoken (`pip install tiktoken`) or set POLLY_BENCH_PYTHON"
    ) from exc

def _resolve_polly_bin(repo_root: Path) -> Path:
    if os.environ.get("POLLY_BIN"):
        return Path(os.environ["POLLY_BIN"])
    rel = repo_root / "prover/target/release/polly"
    return rel if rel.is_file() else repo_root / "prover/target/debug/polly"

PILOT_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = PILOT_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
ROCQ_THEORIES = REPO_ROOT / "rocq/theories"
_LEAN_PINNED = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"
LEAN_BIN = _LEAN_PINNED if _LEAN_PINNED.is_file() else Path(shutil.which("lean") or (Path.home() / ".elan/bin/lean"))
LEAN_BUILD_LIB = BENCHMARKS_DIR / "lean_env/.lake/build/lib/lean"

MAX_ATTEMPTS = 15

ENC_O200K = tiktoken.get_encoding("o200k_base")
ENC_CL100K = tiktoken.get_encoding("cl100k_base")


def count_tokens(text: str) -> tuple[int, int]:
    return (
        len(ENC_O200K.encode(text, disallowed_special=())),
        len(ENC_CL100K.encode(text, disallowed_special=())),
    )


def strip_comments_c_style(text: str) -> str:
    """Strip // line comments and nested /* ... */ block comments."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_comments_rocq(text: str) -> str:
    """Strip nested (* ... *) comments in Rocq."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == '"' and i + 1 < n and text[i + 1] == '"':
                    out.append('"')
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
        elif ch == "(" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "(" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == ")":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_comments_lean(text: str) -> str:
    """Strip -- line comments and nested /- ... -/ block comments in Lean 4."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                out.append(text[i])
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
        elif ch == "-" and i + 1 < n and text[i + 1] == "-":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_comments(system: str, code: str) -> str:
    if system == "polly":
        return strip_comments_c_style(code)
    if system == "rocq":
        return strip_comments_rocq(code)
    if system == "lean4":
        return strip_comments_lean(code)
    raise ValueError(f"Unknown system: {system}")


def count_sloc(stripped_code: str) -> int:
    return sum(1 for ln in stripped_code.splitlines() if ln.strip())


def anticheat_check(system: str, stripped: str) -> list[str]:
    errors = []
    if system == "polly":
        if re.search(r"\bimport\b", stripped):
            errors.append("Anti-cheat: `import` is disallowed in this pilot benchmark.")
    elif system == "rocq":
        forbidden = (
            r"\b(ExamplesFP|SerializationFP|CookLevin|KarpLipton|PKFrege|"
            r"Admitted|admit|Axiom|Axioms|Parameter|Parameters|Variable|Variables|"
            r"Hypothesis|Hypotheses|Context|Conjecture|Give_up|Unshelved|Abort)\b"
        )
        m = re.findall(forbidden, stripped)
        if m:
            errors.append(f"Anti-cheat: forbidden Rocq keyword/module(s): {sorted(set(m))}")
        if re.search(r"\bSection\b", stripped):
            errors.append("Anti-cheat: `Section` is disallowed in Solution.v.")
    elif system == "lean4":
        forbidden = (
            r"\b(sorry|sorryAx|admit|axiom|constant|opaque|unsafe|partial|"
            r"implemented_by|native_decide|ofReduceBool|trustCompiler)\b"
        )
        m = re.findall(forbidden, stripped)
        if m:
            errors.append(f"Anti-cheat: forbidden Lean 4 keyword/axiom(s): {sorted(set(m))}")
        if re.search(r"@\[\s*extern|\bextern\b", stripped):
            errors.append("Anti-cheat: `@[extern]` / `extern` is disallowed in Lean 4.")
    return errors


# ---------------------------------------------------------------------------
# Locked SpecCheck Templates
# ---------------------------------------------------------------------------

POLLY_SPEC = {
    "T1": """
def __spec_bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def __spec_band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def __spec_bor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }

theorem [IPV] __spec_t1_1 :
  bxor(ff, ff) = ff /\\ bxor(ff, tt) = tt /\\ bxor(tt, ff) = tt /\\ bxor(tt, tt) = ff := by {
  exact bxor_spec()
}
theorem [IPV] __spec_t1_2 (b : Two) (c : Two) :
  maj3(ff, b, c) = __spec_band(b, c) /\\ maj3(tt, b, c) = __spec_bor(b, c) := by {
  exact maj3_spec(b, c)
}
theorem [IPV] __spec_t1_3 (a : Two) (b : Two) :
  bxor(a, bxor(a, b)) = b := by {
  exact bxor_cancel_l(a, b)
}
theorem [IPV] __spec_t1_4 (a : Two) (b : Two) (c : Two) :
  maj3(__spec_bnot(a), __spec_bnot(b), __spec_bnot(c)) = __spec_bnot(maj3(a, b, c)) := by {
  exact maj3_demorgan(a, b, c)
}
""",
    "T2": """
def __spec_bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def __spec_bor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }
def __spec_bnor (a : Two) (b : Two) : Two := __spec_bnot(__spec_bor(a, b))
def __spec_leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
def __spec_node (l : PureTree) (r : PureTree) : PureTree := in[PureTree](inr[One, PureTree * PureTree]((l, r)))

theorem [IPV] __spec_t2_1 :
  swap_tree(__spec_leaf) = __spec_leaf := by {
  exact swap_tree_leaf()
}
theorem [IPV] __spec_t2_2 (l : PureTree) (r : PureTree) :
  swap_tree(__spec_node(l, r)) = __spec_node(swap_tree(r), swap_tree(l)) := by {
  exact swap_tree_node(l, r)
}
theorem [IPV] __spec_t2_3 (v : Two) :
  eval_nor(v, __spec_leaf) = v := by {
  exact eval_nor_leaf(v)
}
theorem [IPV] __spec_t2_4 (v : Two) (l : PureTree) (r : PureTree) :
  eval_nor(v, __spec_node(l, r)) = __spec_bnor(eval_nor(v, l), eval_nor(v, r)) := by {
  exact eval_nor_node(v, l, r)
}
theorem [IPV] __spec_t2_5 (v : Two) (t : PureTree) :
  eval_nor(v, swap_tree(t)) = eval_nor(v, t) := by {
  exact eval_nor_swap_sound(v, t)
}
""",
    "T3": """
def __spec_band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def __spec_bor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }

theorem [IPV] __spec_t3_1 :
  has_tt(nil[Two]) = ff := by {
  exact has_tt_nil()
}
theorem [IPV] __spec_t3_2 (b : Two) (w : W2) :
  has_tt(cons(b, w)) = __spec_bor(b, has_tt(w)) := by {
  exact has_tt_cons(b, w)
}
theorem [PV] __spec_t3_3 (w_def : W2) (mask : Two) :
  exists (w : W2), forall (w_star : W2),
    __spec_band(mask, has_tt(w_star)) = tt -> __spec_band(mask, has_tt(w)) = tt := by {
  exact has_tt_kpt(w_def, mask)
}
""",
    "T4": """
theorem [IPV] __spec_t4_1 :
  ones_count(nil[Two]) = 0 := by {
  exact ones_count_nil()
}
theorem [IPV] __spec_t4_2 (w : W2) :
  ones_count(cons(ff, w)) = ones_count(w) := by {
  exact ones_count_cons_ff(w)
}
theorem [IPV] __spec_t4_3 (w : W2) :
  ones_count(cons(tt, w)) = succ(ones_count(w)) := by {
  exact ones_count_cons_tt(w)
}
theorem [IS12] __spec_t4_4 (n : N1) :
  exists (w : W2 <=_norm ((n, n), n)), ones_count(w) = n := by {
  exact word_with_ones_exists(n)
}
""",
}

ROCQ_PREAMBLE = """From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
From Trial Require Solution.

Definition __spec_fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __spec_fp_pv  : kfootprint := {| kfp_mode := Classical; kfp_tier := Tier_Delta0 |}.
Definition __spec_fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1 |}.

Definition __spec_bnot (x : tm) : tm :=
  TmCase x TmTT TmFF.
Definition __spec_band (a b : tm) : tm :=
  TmCase a TmFF (tm_shift b).
Definition __spec_bor (a b : tm) : tm :=
  TmCase a (tm_shift b) TmTT.
Definition __spec_bnor (a b : tm) : tm :=
  __spec_bnot (__spec_bor a b).
"""

ROCQ_SPEC = {
    "T1": ROCQ_PREAMBLE + """
Lemma __spec_subst_bxor :
  tm_subst (scons TmFF (scons TmTT TmVar)) (Solution.bxor (TmVar 0) (TmVar 1)) =
  Solution.bxor TmFF TmTT.
Proof. reflexivity. Qed.

Lemma __spec_subst_maj3 :
  tm_subst (scons TmFF (scons TmTT (scons TmFF TmVar))) (Solution.maj3 (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.maj3 TmFF TmTT TmFF.
Proof. reflexivity. Qed.

Definition __spec_thm_1 :
  fp_prv __spec_fp_ipv []
    (FmAnd (FmEq TyTwo (Solution.bxor TmFF TmFF) TmFF)
      (FmAnd (FmEq TyTwo (Solution.bxor TmFF TmTT) TmTT)
        (FmAnd (FmEq TyTwo (Solution.bxor TmTT TmFF) TmTT)
               (FmEq TyTwo (Solution.bxor TmTT TmTT) TmFF)))) :=
  Solution.bxor_spec.

Definition __spec_thm_2 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmAnd (FmEq TyTwo (Solution.maj3 TmFF (TmVar 0) (TmVar 1)) (__spec_band (TmVar 0) (TmVar 1)))
           (FmEq TyTwo (Solution.maj3 TmTT (TmVar 0) (TmVar 1)) (__spec_bor (TmVar 0) (TmVar 1)))) :=
  Solution.maj3_spec.

Definition __spec_thm_3 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmEq TyTwo (Solution.bxor (TmVar 0) (Solution.bxor (TmVar 0) (TmVar 1))) (TmVar 1)) :=
  Solution.bxor_cancel_l.

Definition __spec_thm_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyTwo]
    (FmEq TyTwo
      (Solution.maj3 (__spec_bnot (TmVar 0)) (__spec_bnot (TmVar 1)) (__spec_bnot (TmVar 2)))
      (__spec_bnot (Solution.maj3 (TmVar 0) (TmVar 1) (TmVar 2)))) :=
  Solution.maj3_demorgan.

Definition __spec_all :=
  (__spec_subst_bxor, __spec_subst_maj3, __spec_thm_1, __spec_thm_2, __spec_thm_3, __spec_thm_4).
Print Assumptions __spec_all.
""",
    "T2": ROCQ_PREAMBLE + """
Lemma __spec_subst_swap :
  tm_subst (scons (TmNode TmLeaf TmLeaf) TmVar) (Solution.swap_tree (TmVar 0)) =
  Solution.swap_tree (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Lemma __spec_subst_eval :
  tm_subst (scons TmTT (scons (TmNode TmLeaf TmLeaf) TmVar)) (Solution.eval_nor (TmVar 0) (TmVar 1)) =
  Solution.eval_nor TmTT (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Definition __spec_thm_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyPureTree (Solution.swap_tree TmLeaf) TmLeaf) :=
  Solution.swap_tree_leaf.

Definition __spec_thm_2 :
  fp_prv __spec_fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyPureTree
      (Solution.swap_tree (TmNode (TmVar 0) (TmVar 1)))
      (TmNode (Solution.swap_tree (TmVar 1)) (Solution.swap_tree (TmVar 0)))) :=
  Solution.swap_tree_node.

Definition __spec_thm_3 :
  fp_prv __spec_fp_ipv [TyTwo]
    (FmEq TyTwo (Solution.eval_nor (TmVar 0) TmLeaf) (TmVar 0)) :=
  Solution.eval_nor_leaf.

Definition __spec_thm_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyPureTree; TyPureTree]
    (FmEq TyTwo
      (Solution.eval_nor (TmVar 0) (TmNode (TmVar 1) (TmVar 2)))
      (__spec_bnor (Solution.eval_nor (TmVar 0) (TmVar 1))
                   (Solution.eval_nor (TmVar 0) (TmVar 2)))) :=
  Solution.eval_nor_node.

Definition __spec_thm_5 :
  fp_prv __spec_fp_ipv [TyTwo; TyPureTree]
    (FmEq TyTwo (Solution.eval_nor (TmVar 0) (Solution.swap_tree (TmVar 1)))
                (Solution.eval_nor (TmVar 0) (TmVar 1))) :=
  Solution.eval_nor_swap_sound.

Definition __spec_all :=
  (__spec_subst_swap, __spec_subst_eval, __spec_thm_1, __spec_thm_2, __spec_thm_3, __spec_thm_4, __spec_thm_5).
Print Assumptions __spec_all.
""",
    "T3": ROCQ_PREAMBLE + """
Lemma __spec_subst_has_tt :
  tm_subst (scons (TmCons TyTwo TmTT (TmNil TyTwo)) TmVar) (Solution.has_tt (TmVar 0)) =
  Solution.has_tt (TmCons TyTwo TmTT (TmNil TyTwo)).
Proof. reflexivity. Qed.

Definition __spec_thm_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyTwo (Solution.has_tt (TmNil TyTwo)) TmFF) :=
  Solution.has_tt_nil.

Definition __spec_thm_2 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo
      (Solution.has_tt (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (__spec_bor (TmVar 0) (Solution.has_tt (TmVar 1)))) :=
  Solution.has_tt_cons.

Definition __spec_thm_3 :
  fp_prv __spec_fp_pv [TyW2; TyTwo]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp (FmEq TyTwo (__spec_band (TmVar 3) (Solution.has_tt (TmVar 0))) TmTT)
               (FmEq TyTwo (__spec_band (TmVar 3) (Solution.has_tt (TmVar 1))) TmTT)))) :=
  Solution.has_tt_kpt.

Definition __spec_all :=
  (__spec_subst_has_tt, __spec_thm_1, __spec_thm_2, __spec_thm_3).
Print Assumptions __spec_all.
""",
    "T4": ROCQ_PREAMBLE + """
Lemma __spec_subst_ones :
  tm_subst (scons (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))) TmVar) (Solution.ones_count (TmVar 0)) =
  Solution.ones_count (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))).
Proof. reflexivity. Qed.

Definition __spec_thm_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.ones_count (TmNil TyTwo)) TmZeroN1) :=
  Solution.ones_count_nil.

Definition __spec_thm_2 :
  fp_prv __spec_fp_ipv [TyW2]
    (FmEq TyN1 (Solution.ones_count (TmCons TyTwo TmFF (TmVar 0)))
               (Solution.ones_count (TmVar 0))) :=
  Solution.ones_count_cons_ff.

Definition __spec_thm_3 :
  fp_prv __spec_fp_ipv [TyW2]
    (FmEq TyN1 (Solution.ones_count (TmCons TyTwo TmTT (TmVar 0)))
               (TmSucc (Solution.ones_count (TmVar 0)))) :=
  Solution.ones_count_cons_tt.

Definition __spec_thm_4 :
  fp_prv __spec_fp_is12 [TyN1]
    (FmBExistsPrec TyW2 (TmPair (TmPair (TmVar 0) (TmVar 0)) (TmVar 0))
      (FmEq TyN1 (Solution.ones_count (TmVar 0)) (TmVar 1))) :=
  Solution.word_with_ones_exists.

Definition __spec_all :=
  (__spec_subst_ones, __spec_thm_1, __spec_thm_2, __spec_thm_3, __spec_thm_4).
Print Assumptions __spec_all.
""",
}

LEAN_PREAMBLE = """import MuPVLean
import Solution

open MuPVLean

private def __specBNot (x : KTm) : KTm := .case x ktmTT ktmFF
private def __specBAnd (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def __specBOr  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def __specBNor (a b : KTm) : KTm := __specBNot (__specBOr a b)
"""

LEAN_SPEC = {
    "T1": LEAN_PREAMBLE + """
theorem __spec_subst_bxor :
    ktmSubst (scons ktmFF (scons ktmTT KTm.var)) (bxor (.var 0) (.var 1)) =
    bxor ktmFF ktmTT := rfl

theorem __spec_subst_maj3 :
    ktmSubst (scons ktmFF (scons ktmTT (scons ktmFF KTm.var))) (maj3 (.var 0) (.var 1) (.var 2)) =
    maj3 ktmFF ktmTT ktmFF := rfl

def __spec_thm_1 :
    NDPrv Footprint.muIPV [] []
      (.and (.eq tyTwo (bxor ktmFF ktmFF) ktmFF)
        (.and (.eq tyTwo (bxor ktmFF ktmTT) ktmTT)
          (.and (.eq tyTwo (bxor ktmTT ktmFF) ktmTT)
                (.eq tyTwo (bxor ktmTT ktmTT) ktmFF)))) :=
  bxor_spec

def __spec_thm_2 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.and (.eq tyTwo (maj3 ktmFF (.var 0) (.var 1)) (__specBAnd (.var 0) (.var 1)))
            (.eq tyTwo (maj3 ktmTT (.var 0) (.var 1)) (__specBOr (.var 0) (.var 1)))) :=
  maj3_spec

def __spec_thm_3 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.eq tyTwo (bxor (.var 0) (bxor (.var 0) (.var 1))) (.var 1)) :=
  bxor_cancel_l

def __spec_thm_4 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo
        (maj3 (__specBNot (.var 0)) (__specBNot (.var 1)) (__specBNot (.var 2)))
        (__specBNot (maj3 (.var 0) (.var 1) (.var 2)))) :=
  maj3_demorgan

def __spec_all :=
  (PLift.up __spec_subst_bxor, PLift.up __spec_subst_maj3, PLift.up __spec_thm_1, PLift.up __spec_thm_2, PLift.up __spec_thm_3, PLift.up __spec_thm_4)

#print axioms __spec_all
""",
    "T2": LEAN_PREAMBLE + """
theorem __spec_subst_swap :
    ktmSubst (scons (ktmNode ktmLeaf ktmLeaf) KTm.var) (swap_tree (.var 0)) =
    swap_tree (ktmNode ktmLeaf ktmLeaf) := rfl

theorem __spec_subst_eval :
    ktmSubst (scons ktmTT (scons (ktmNode ktmLeaf ktmLeaf) KTm.var)) (eval_nor (.var 0) (.var 1)) =
    eval_nor ktmTT (ktmNode ktmLeaf ktmLeaf) := rfl

def __spec_thm_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyPureTree (swap_tree ktmLeaf) ktmLeaf) :=
  swap_tree_leaf

def __spec_thm_2 :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyPureTree
        (swap_tree (ktmNode (.var 0) (.var 1)))
        (ktmNode (swap_tree (.var 1)) (swap_tree (.var 0)))) :=
  swap_tree_node

def __spec_thm_3 :
    NDPrv Footprint.muIPV [tyTwo] []
      (.eq tyTwo (eval_nor (.var 0) ktmLeaf) (.var 0)) :=
  eval_nor_leaf

def __spec_thm_4 :
    NDPrv Footprint.muIPV [tyTwo, tyPureTree, tyPureTree] []
      (.eq tyTwo
        (eval_nor (.var 0) (ktmNode (.var 1) (.var 2)))
        (__specBNor (eval_nor (.var 0) (.var 1))
                    (eval_nor (.var 0) (.var 2)))) :=
  eval_nor_node

def __spec_thm_5 :
    NDPrv Footprint.muIPV [tyTwo, tyPureTree] []
      (.eq tyTwo
        (eval_nor (.var 0) (swap_tree (.var 1)))
        (eval_nor (.var 0) (.var 1))) :=
  eval_nor_swap_sound

def __spec_all :=
  (PLift.up __spec_subst_swap, PLift.up __spec_subst_eval, PLift.up __spec_thm_1, PLift.up __spec_thm_2, PLift.up __spec_thm_3, PLift.up __spec_thm_4, PLift.up __spec_thm_5)

#print axioms __spec_all
""",
    "T3": LEAN_PREAMBLE + """
theorem __spec_subst_has_tt :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmNil tyTwo)) KTm.var) (has_tt (.var 0)) =
    has_tt (ktmCons tyTwo ktmTT (ktmNil tyTwo)) := rfl

def __spec_thm_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyTwo (has_tt (ktmNil tyTwo)) ktmFF) :=
  has_tt_nil

def __spec_thm_2 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo
        (has_tt (ktmCons tyTwo (.var 0) (.var 1)))
        (__specBOr (.var 0) (has_tt (.var 1)))) :=
  has_tt_cons

def __spec_thm_3 :
    NDPrv Footprint.muPV [tyW2, tyTwo] []
      (.exists_ tyW2
        (.forall_ tyW2
          (.imp (.eq tyTwo (__specBAnd (.var 3) (has_tt (.var 0))) ktmTT)
                (.eq tyTwo (__specBAnd (.var 3) (has_tt (.var 1))) ktmTT)))) :=
  has_tt_kpt

def __spec_all :=
  (PLift.up __spec_subst_has_tt, PLift.up __spec_thm_1, PLift.up __spec_thm_2, PLift.up __spec_thm_3)

#print axioms __spec_all
""",
    "T4": LEAN_PREAMBLE + """
theorem __spec_subst_ones :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) KTm.var) (ones_count (.var 0)) =
    ones_count (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) := rfl

def __spec_thm_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (ones_count (ktmNil tyTwo)) ktmZeroN1) :=
  ones_count_nil

def __spec_thm_2 :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyN1 (ones_count (ktmCons tyTwo ktmFF (.var 0)))
                (ones_count (.var 0))) :=
  ones_count_cons_ff

def __spec_thm_3 :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyN1 (ones_count (ktmCons tyTwo ktmTT (.var 0)))
                (ktmSucc (ones_count (.var 0)))) :=
  ones_count_cons_tt

def __spec_thm_4 :
    NDPrv (Footprint.muISi2 1) [tyN1] []
      (kfmBExistsPrec tyW2 (.pair (.pair (.var 0) (.var 0)) (.var 0))
        (.eq tyN1 (ones_count (.var 0)) (.var 1))) :=
  word_with_ones_exists

def __spec_all :=
  (PLift.up __spec_subst_ones, PLift.up __spec_thm_1, PLift.up __spec_thm_2, PLift.up __spec_thm_3, PLift.up __spec_thm_4)

#print axioms __spec_all
""",
}


def classify_error(system: str, output: str) -> str:
    low = output.lower()
    if "anti-cheat" in low:
        return "anticheat_violation"
    if "hole" in low or "`?`" in low or "unsolved goal" in low:
        return "unsolved_hole"
    if "parse" in low or "syntax" in low or "expected `" in low or "unexpected" in low:
        return "syntax_parse_error"
    if "de bruijn" in low or "checkkfm" in low or "inferktype" in low or "has_type" in low or "wf_fm" in low or "rfl" in low and "__spec_subst" in low:
        return "debruijn_or_wf_error"
    if "footprint" in low or "budget" in low or "delta0" in low or "delta^sub_0" in low or "sigmaprec" in low or "fp_le" in low:
        return "theory_budget_or_ph_error"
    if "cobham" in low or "norm" in low or "i1" in low or "bounded_by" in low:
        return "cobham_norm_bound_error"
    if "__spec_" in low:
        return "spec_mismatch"
    if "type mismatch" in low or "cannot unify" in low or "the term" in low and "has type" in low:
        return "host_type_mismatch"
    if "tactic" in low or "failed" in low or "unknown identifier" in low or "unbound" in low:
        return "tactic_or_name_error"
    return "other_error"


def check_lean_axioms_stdout(stdout: str) -> tuple[bool, str]:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in stdout.splitlines():
        if "does not depend on any axioms" in line:
            return True, "no axioms"
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            raw = m.group(1).strip()
            axioms = {a.strip() for a in raw.split(",") if a.strip()}
            bad = sorted(axioms - allowed)
            if bad:
                return False, f"Forbidden Lean axiom(s) detected: {bad}"
            return True, f"allowed std axioms: {sorted(axioms)}"
    return False, "Missing `#print axioms __spec_all` output."


def verify_polly(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    """Returns (passed, native_ms, audit_ms, err_cat, feedback_text)."""
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        spec_file = tmp_dir / "spec_check.polly"
        spec_src = src + "\n" + POLLY_SPEC[task]
        spec_file.write_text(spec_src, encoding="utf-8")

        # Run polly check on solution first for clean line numbers if it fails, then on spec wrapper
        t0 = time.perf_counter()
        res_sol = subprocess.run(
            [str(POLLY_BIN), "check", str(sol_path)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        t_sol_ms = (time.perf_counter() - t0) * 1000.0
        if res_sol.returncode != 0:
            msg = (res_sol.stdout + "\n" + res_sol.stderr).strip()
            return False, t_sol_ms, 0.0, classify_error("polly", msg), msg

        t1 = time.perf_counter()
        res_spec = subprocess.run(
            [str(POLLY_BIN), "check", str(spec_file)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        t_spec_ms = (time.perf_counter() - t1) * 1000.0
        if res_spec.returncode != 0:
            msg = (res_spec.stdout + "\n" + res_spec.stderr).strip()
            return False, t_spec_ms, 0.0, classify_error("polly", msg), f"SpecCheck failed:\n{msg}"

        # Live coqc export + kernel-checker verification audit
        t2 = time.perf_counter()
        res_rocq = subprocess.run(
            [
                str(POLLY_BIN),
                "export-rocq",
                str(spec_file),
                "--verify",
                "--rocq-theories",
                str(ROCQ_THEORIES),
                "-o",
                str(tmp_dir / "exported.v"),
            ],
            capture_output=True,
            text=True,
            timeout=180,
        )
        audit_ms = (time.perf_counter() - t2) * 1000.0
        out_rocq = (res_rocq.stdout + "\n" + res_rocq.stderr).strip()
        if res_rocq.returncode != 0:
            return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"polly export-rocq --verify failed:\n{out_rocq}"
        if "Closed under the global context" not in out_rocq or "Axioms:" in out_rocq:
            return False, t_spec_ms, audit_ms, "axiom_audit_failed", f"Assumption check failed:\n{out_rocq}"
        return True, t_spec_ms, audit_ms, "none", out_rocq


def verify_rocq(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        tmp_sol = tmp_dir / "Solution.v"
        tmp_spec = tmp_dir / "SpecCheck.v"
        tmp_sol.write_text(src, encoding="utf-8")
        tmp_spec.write_text(ROCQ_SPEC[task], encoding="utf-8")

        t0 = time.perf_counter()
        res1 = subprocess.run(
            ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", "-Q", str(tmp_dir), "Trial", str(tmp_sol)],
            capture_output=True,
            text=True,
            cwd=tmp_dir,
            timeout=180,
        )
        t_sol = (time.perf_counter() - t0) * 1000.0
        if res1.returncode != 0:
            msg = (res1.stdout + "\n" + res1.stderr).strip()
            return False, t_sol, 0.0, classify_error("rocq", msg), msg

        t1 = time.perf_counter()
        res2 = subprocess.run(
            ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", "-Q", str(tmp_dir), "Trial", str(tmp_spec)],
            capture_output=True,
            text=True,
            cwd=tmp_dir,
            timeout=180,
        )
        t_spec = (time.perf_counter() - t1) * 1000.0
        out2 = (res2.stdout + "\n" + res2.stderr).strip()
        if res2.returncode != 0:
            return False, t_sol + t_spec, 0.0, classify_error("rocq", out2), f"SpecCheck.v failed:\n{out2}"
        if "Closed under the global context" not in out2 or "Axioms:" in out2:
            return False, t_sol + t_spec, 0.0, "axiom_audit_failed", f"Assumption check failed:\n{out2}"
        return True, t_sol + t_spec, 0.0, "none", out2


def verify_lean4(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        tmp_sol = tmp_dir / "Solution.lean"
        tmp_olean = tmp_dir / "Solution.olean"
        tmp_spec = tmp_dir / "SpecCheck.lean"
        tmp_sol.write_text(src, encoding="utf-8")
        tmp_spec.write_text(LEAN_SPEC[task], encoding="utf-8")

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{LEAN_BUILD_LIB}:{tmp_dir}"

        t0 = time.perf_counter()
        res1 = subprocess.run(
            [str(LEAN_BIN), "-o", "Solution.olean", "Solution.lean"],
            capture_output=True,
            text=True,
            cwd=tmp_dir,
            env=env,
            timeout=180,
        )
        t_sol = (time.perf_counter() - t0) * 1000.0
        if res1.returncode != 0:
            msg = (res1.stdout + "\n" + res1.stderr).strip()
            return False, t_sol, 0.0, classify_error("lean4", msg), msg

        t1 = time.perf_counter()
        res2 = subprocess.run(
            [str(LEAN_BIN), "SpecCheck.lean"],
            capture_output=True,
            text=True,
            cwd=tmp_dir,
            env=env,
            timeout=180,
        )
        t_spec = (time.perf_counter() - t1) * 1000.0
        out2 = (res2.stdout + "\n" + res2.stderr).strip()
        if res2.returncode != 0:
            return False, t_sol + t_spec, 0.0, classify_error("lean4", out2), f"SpecCheck.lean failed:\n{out2}"

        ok_ax, ax_msg = check_lean_axioms_stdout(out2)
        if not ok_ax:
            return False, t_sol + t_spec, 0.0, "axiom_audit_failed", f"{ax_msg}\n{out2}"
        return True, t_sol + t_spec, 0.0, "none", out2


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: verify_trial.py <trial_dir>", file=sys.stderr)
        return 2
    trial_dir = Path(sys.argv[1]).resolve()
    meta_path = trial_dir / "meta.json"
    if not meta_path.is_file():
        print(f"Missing meta.json in {trial_dir}", file=sys.stderr)
        return 2

    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    trial_id = meta["trial_id"]
    task = meta["task"]
    system = meta["system"]
    sol_path = trial_dir / meta["solution_file"]

    attempts_path = trial_dir / "attempts.jsonl"
    existing = []
    if attempts_path.is_file():
        for ln in attempts_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                existing.append(json.loads(ln))

    if any(a.get("passed") for a in existing):
        print(f"TRIAL ALREADY PASSED for {trial_id}.")
        return 0
    if len(existing) >= MAX_ATTEMPTS:
        print(f"MAX_ATTEMPTS_REACHED ({MAX_ATTEMPTS}) for {trial_id}. Stop trying.")
        return 1

    attempt_num = len(existing) + 1
    now_ts = time.time()
    start_ts = existing[0]["start_ts"] if existing else now_ts

    if not sol_path.is_file():
        msg = f"Missing solution file: {sol_path}"
        fb_o200, fb_cl100 = count_tokens(msg)
        rec = {
            "attempt": attempt_num,
            "start_ts": start_ts,
            "ts": now_ts,
            "elapsed_sec": now_ts - start_ts,
            "passed": False,
            "verifier_ms": 0.0,
            "audit_ms": 0.0,
            "sloc": 0,
            "raw_tokens_o200k": 0,
            "raw_tokens_cl100k": 0,
            "stripped_tokens_o200k": 0,
            "stripped_tokens_cl100k": 0,
            "feedback_tokens_o200k": fb_o200,
            "feedback_tokens_cl100k": fb_cl100,
            "error_category": "missing_file",
            "feedback": msg,
        }
        with attempts_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        print(f"[attempt {attempt_num}/{MAX_ATTEMPTS}] FAILED: {msg}")
        return 1

    code = sol_path.read_text(encoding="utf-8")
    stripped = strip_comments(system, code)
    sloc = count_sloc(stripped)
    raw_o200, raw_cl100 = count_tokens(code)
    str_o200, str_cl100 = count_tokens(stripped)

    snap_dir = trial_dir / "snapshots"
    snap_dir.mkdir(exist_ok=True)
    ext = sol_path.suffix
    shutil.copy2(sol_path, snap_dir / f"attempt_{attempt_num:02d}{ext}")

    cheat_errs = anticheat_check(system, stripped)
    if cheat_errs:
        feedback = "\n".join(cheat_errs)
        passed = False
        verifier_ms = 0.0
        audit_ms = 0.0
        err_cat = "anticheat_violation"
    else:
        try:
            if system == "polly":
                passed, verifier_ms, audit_ms, err_cat, feedback = verify_polly(task, sol_path, attempt_num, trial_id)
            elif system == "rocq":
                passed, verifier_ms, audit_ms, err_cat, feedback = verify_rocq(task, sol_path, attempt_num, trial_id)
            elif system == "lean4":
                passed, verifier_ms, audit_ms, err_cat, feedback = verify_lean4(task, sol_path, attempt_num, trial_id)
            else:
                raise ValueError(f"Unsupported system {system}")
        except subprocess.TimeoutExpired as exc:
            passed = False
            verifier_ms = 180000.0
            audit_ms = 0.0
            err_cat = "timeout"
            feedback = f"Verification timed out after {exc.timeout}s."

    if len(feedback) > 6000:
        feedback_out = feedback[:3000] + "\n...[truncated]...\n" + feedback[-2500:]
    else:
        feedback_out = feedback

    fb_o200, fb_cl100 = count_tokens(feedback_out)
    end_ts = time.time()
    rec = {
        "attempt": attempt_num,
        "start_ts": start_ts,
        "ts": end_ts,
        "elapsed_sec": end_ts - start_ts,
        "passed": passed,
        "verifier_ms": round(verifier_ms, 2),
        "audit_ms": round(audit_ms, 2),
        "sloc": sloc,
        "raw_tokens_o200k": raw_o200,
        "raw_tokens_cl100k": raw_cl100,
        "stripped_tokens_o200k": str_o200,
        "stripped_tokens_cl100k": str_cl100,
        "feedback_tokens_o200k": fb_o200,
        "feedback_tokens_cl100k": fb_cl100,
        "error_category": err_cat,
        "feedback": feedback_out,
    }
    with attempts_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")

    if passed:
        print(
            f"VERIFICATION PASSED [{trial_id}] attempt={attempt_num}/{MAX_ATTEMPTS} "
            f"sloc={sloc} tokens_o200k(stripped={str_o200}, raw={raw_o200}) "
            f"verifier_ms={verifier_ms:.1f}ms audit_ms={audit_ms:.1f}ms"
        )
        if feedback_out:
            print(feedback_out)
        return 0
    else:
        print(
            f"VERIFICATION FAILED [{trial_id}] attempt={attempt_num}/{MAX_ATTEMPTS} "
            f"category={err_cat} verifier_ms={verifier_ms:.1f}ms"
        )
        print(feedback_out)
        if attempt_num >= MAX_ATTEMPTS:
            print(f"MAX_ATTEMPTS_REACHED ({MAX_ATTEMPTS}) for {trial_id}.")
        return 1


if __name__ == "__main__":
    sys.exit(main())
