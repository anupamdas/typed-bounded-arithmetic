#!/usr/bin/env python3
"""
Locked independent specification checker & telemetry logger for Experiment 3
(Composition-Depth Scaling Law, d = 1..5 across Polly, Direct Rocq, Direct Lean 4).

Usage:
    verify_exp3.py <trial_dir>
"""

import json
import os
import re
import shutil
import signal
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

EXP3_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = EXP3_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
ROCQ_THEORIES = REPO_ROOT / "rocq/theories"
PILOT_DIR = BENCHMARKS_DIR / "exp1_pilot"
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
            errors.append("Anti-cheat: `import` is disallowed in this benchmark.")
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
# Locked SpecCheck Templates (Cumulative Depths D1..D5, all in [IPV] / muIPV)
# ---------------------------------------------------------------------------

POLLY_STAGE1 = """
def __spec_bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }

theorem [IPV] __spec_s1_nil :
  neg_bits(nil[Two]) = nil[Two] := by {
  exact neg_bits_nil()
}
theorem [IPV] __spec_s1_cons (b : Two) (w : W2) :
  neg_bits(cons(b, w)) = cons(__spec_bnot(b), neg_bits(w)) := by {
  exact neg_bits_cons(b, w)
}
"""

POLLY_STAGE2 = POLLY_STAGE1 + """
theorem [IPV] __spec_s2_nil :
  dup_bits(nil[Two]) = nil[Two] := by {
  exact dup_bits_nil()
}
theorem [IPV] __spec_s2_cons (b : Two) (w : W2) :
  dup_bits(cons(b, w)) = cons(b, cons(b, dup_bits(w))) := by {
  exact dup_bits_cons(b, w)
}
"""

POLLY_STAGE3 = POLLY_STAGE2 + """
theorem [IPV] __spec_s3_zero :
  false_run(0) = nil[Two] := by {
  exact false_run_zero()
}
theorem [IPV] __spec_s3_succ (n : N1) :
  false_run(succ(n)) = cons(ff, false_run(n)) := by {
  exact false_run_succ(n)
}
"""

POLLY_STAGE4 = POLLY_STAGE3 + """
theorem [IPV] __spec_s4_nil :
  keep_tt(nil[Two]) = nil[Two] := by {
  exact keep_tt_nil()
}
theorem [IPV] __spec_s4_cons (b : Two) (w : W2) :
  keep_tt(cons(b, w)) = case b { inl u => keep_tt(w) | inr v => cons(tt, keep_tt(w)) } := by {
  exact keep_tt_cons(b, w)
}
"""

POLLY_STAGE5 = POLLY_STAGE4 + """
theorem [IPV] __spec_s5_nil :
  step_cost(nil[Two]) = 0 := by {
  exact step_cost_nil()
}
theorem [IPV] __spec_s5_cons (b : Two) (w : W2) :
  step_cost(cons(b, w)) = case b { inl u => succ(step_cost(w)) | inr v => succ(succ(step_cost(w))) } := by {
  exact step_cost_cons(b, w)
}
"""

POLLY_SPEC = {
    "D1": POLLY_STAGE1 + """
theorem [IPV] __spec_d1_comp (w : W2) :
  neg_bits(neg_bits(w)) = w := by {
  exact d1_comp(w)
}
""",
    "D2": POLLY_STAGE2 + """
theorem [IPV] __spec_d2_comp (w : W2) :
  dup_bits(neg_bits(w)) = neg_bits(dup_bits(w)) := by {
  exact d2_comp(w)
}
""",
    "D3": POLLY_STAGE3 + """
theorem [IPV] __spec_d3_comp (n : N1) :
  dup_bits(neg_bits(false_run(n))) = neg_bits(false_run(n + n)) := by {
  exact d3_comp(n)
}
""",
    "D4": POLLY_STAGE4 + """
theorem [IPV] __spec_d4_comp (n : N1) :
  keep_tt(dup_bits(neg_bits(false_run(n)))) = neg_bits(false_run(n + n)) := by {
  exact d4_comp(n)
}
""",
    "D5": POLLY_STAGE5 + """
theorem [IPV] __spec_d5_comp (n : N1) :
  step_cost(keep_tt(dup_bits(neg_bits(false_run(n))))) = (n + n) + (n + n) := by {
  exact d5_comp(n)
}
""",
}

ROCQ_PREAMBLE = """From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
From Trial Require Solution.

Definition __spec_fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __spec_bnot (x : tm) : tm := TmCase x TmTT TmFF.
"""

ROCQ_STAGE1 = ROCQ_PREAMBLE + """
Lemma __spec_subst_neg_bits :
  tm_subst (scons (TmCons TyTwo TmTT (TmNil TyTwo)) TmVar) (Solution.neg_bits (TmVar 0)) =
  Solution.neg_bits (TmCons TyTwo TmTT (TmNil TyTwo)).
Proof. reflexivity. Qed.

Definition __spec_s1_nil :
  fp_prv __spec_fp_ipv []
    (FmEq TyW2 (Solution.neg_bits (TmNil TyTwo)) (TmNil TyTwo)) :=
  Solution.neg_bits_nil.

Definition __spec_s1_cons :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyW2
      (Solution.neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCons TyTwo (__spec_bnot (TmVar 0)) (Solution.neg_bits (TmVar 1)))) :=
  Solution.neg_bits_cons.
"""

ROCQ_STAGE2 = ROCQ_STAGE1 + """
Lemma __spec_subst_dup_bits :
  tm_subst (scons (TmCons TyTwo TmFF (TmNil TyTwo)) TmVar) (Solution.dup_bits (TmVar 0)) =
  Solution.dup_bits (TmCons TyTwo TmFF (TmNil TyTwo)).
Proof. reflexivity. Qed.

Definition __spec_s2_nil :
  fp_prv __spec_fp_ipv []
    (FmEq TyW2 (Solution.dup_bits (TmNil TyTwo)) (TmNil TyTwo)) :=
  Solution.dup_bits_nil.

Definition __spec_s2_cons :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyW2
      (Solution.dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (Solution.dup_bits (TmVar 1))))) :=
  Solution.dup_bits_cons.
"""

ROCQ_STAGE3 = ROCQ_STAGE2 + """
Lemma __spec_subst_false_run :
  tm_subst (scons (TmSucc TmZeroN1) TmVar) (Solution.false_run (TmVar 0)) =
  Solution.false_run (TmSucc TmZeroN1).
Proof. reflexivity. Qed.

Definition __spec_s3_zero :
  fp_prv __spec_fp_ipv []
    (FmEq TyW2 (Solution.false_run TmZeroN1) (TmNil TyTwo)) :=
  Solution.false_run_zero.

Definition __spec_s3_succ :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyW2
      (Solution.false_run (TmSucc (TmVar 0)))
      (TmCons TyTwo TmFF (Solution.false_run (TmVar 0)))) :=
  Solution.false_run_succ.
"""

ROCQ_STAGE4 = ROCQ_STAGE3 + """
Lemma __spec_subst_keep_tt :
  tm_subst (scons (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))) TmVar) (Solution.keep_tt (TmVar 0)) =
  Solution.keep_tt (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))).
Proof. reflexivity. Qed.

Definition __spec_s4_nil :
  fp_prv __spec_fp_ipv []
    (FmEq TyW2 (Solution.keep_tt (TmNil TyTwo)) (TmNil TyTwo)) :=
  Solution.keep_tt_nil.

Definition __spec_s4_cons :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyW2
      (Solution.keep_tt (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0)
        (tm_shift (Solution.keep_tt (TmVar 1)))
        (TmCons TyTwo TmTT (tm_shift (Solution.keep_tt (TmVar 1)))))) :=
  Solution.keep_tt_cons.
"""

ROCQ_STAGE5 = ROCQ_STAGE4 + """
Lemma __spec_subst_step_cost :
  tm_subst (scons (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))) TmVar) (Solution.step_cost (TmVar 0)) =
  Solution.step_cost (TmCons TyTwo TmTT (TmCons TyTwo TmFF (TmNil TyTwo))).
Proof. reflexivity. Qed.

Definition __spec_s5_nil :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.step_cost (TmNil TyTwo)) TmZeroN1) :=
  Solution.step_cost_nil.

Definition __spec_s5_cons :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.step_cost (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0)
        (TmSucc (tm_shift (Solution.step_cost (TmVar 1))))
        (TmSucc (TmSucc (tm_shift (Solution.step_cost (TmVar 1))))))) :=
  Solution.step_cost_cons.
"""

ROCQ_SPEC = {
    "D1": ROCQ_STAGE1 + """
Definition __spec_d1_comp :
  fp_prv __spec_fp_ipv [TyW2]
    (FmEq TyW2 (Solution.neg_bits (Solution.neg_bits (TmVar 0))) (TmVar 0)) :=
  Solution.d1_comp.

Definition __spec_all :=
  (__spec_subst_neg_bits, __spec_s1_nil, __spec_s1_cons, __spec_d1_comp).
Print Assumptions __spec_all.
""",
    "D2": ROCQ_STAGE2 + """
Definition __spec_d2_comp :
  fp_prv __spec_fp_ipv [TyW2]
    (FmEq TyW2
      (Solution.dup_bits (Solution.neg_bits (TmVar 0)))
      (Solution.neg_bits (Solution.dup_bits (TmVar 0)))) :=
  Solution.d2_comp.

Definition __spec_all :=
  (__spec_subst_neg_bits, __spec_s1_nil, __spec_s1_cons,
   __spec_subst_dup_bits, __spec_s2_nil, __spec_s2_cons, __spec_d2_comp).
Print Assumptions __spec_all.
""",
    "D3": ROCQ_STAGE3 + """
Definition __spec_d3_comp :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyW2
      (Solution.dup_bits (Solution.neg_bits (Solution.false_run (TmVar 0))))
      (Solution.neg_bits (Solution.false_run (TmAdd (TmVar 0) (TmVar 0))))) :=
  Solution.d3_comp.

Definition __spec_all :=
  (__spec_subst_neg_bits, __spec_s1_nil, __spec_s1_cons,
   __spec_subst_dup_bits, __spec_s2_nil, __spec_s2_cons,
   __spec_subst_false_run, __spec_s3_zero, __spec_s3_succ, __spec_d3_comp).
Print Assumptions __spec_all.
""",
    "D4": ROCQ_STAGE4 + """
Definition __spec_d4_comp :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyW2
      (Solution.keep_tt (Solution.dup_bits (Solution.neg_bits (Solution.false_run (TmVar 0)))))
      (Solution.neg_bits (Solution.false_run (TmAdd (TmVar 0) (TmVar 0))))) :=
  Solution.d4_comp.

Definition __spec_all :=
  (__spec_subst_neg_bits, __spec_s1_nil, __spec_s1_cons,
   __spec_subst_dup_bits, __spec_s2_nil, __spec_s2_cons,
   __spec_subst_false_run, __spec_s3_zero, __spec_s3_succ,
   __spec_subst_keep_tt, __spec_s4_nil, __spec_s4_cons, __spec_d4_comp).
Print Assumptions __spec_all.
""",
    "D5": ROCQ_STAGE5 + """
Definition __spec_d5_comp :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyN1
      (Solution.step_cost (Solution.keep_tt (Solution.dup_bits (Solution.neg_bits (Solution.false_run (TmVar 0))))))
      (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmAdd (TmVar 0) (TmVar 0)))) :=
  Solution.d5_comp.

Definition __spec_all :=
  (__spec_subst_neg_bits, __spec_s1_nil, __spec_s1_cons,
   __spec_subst_dup_bits, __spec_s2_nil, __spec_s2_cons,
   __spec_subst_false_run, __spec_s3_zero, __spec_s3_succ,
   __spec_subst_keep_tt, __spec_s4_nil, __spec_s4_cons,
   __spec_subst_step_cost, __spec_s5_nil, __spec_s5_cons, __spec_d5_comp).
Print Assumptions __spec_all.
""",
}

LEAN_PREAMBLE = """import MuPVLean
import Solution

open MuPVLean

private def __specBNot (x : KTm) : KTm := .case x ktmTT ktmFF
"""

LEAN_STAGE1 = LEAN_PREAMBLE + """
theorem __spec_subst_neg_bits :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmNil tyTwo)) KTm.var) (neg_bits (.var 0)) =
    neg_bits (ktmCons tyTwo ktmTT (ktmNil tyTwo)) := rfl

theorem __spec_s1_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyW2 (neg_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  neg_bits_nil

theorem __spec_s1_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2
        (neg_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (__specBNot (.var 0)) (neg_bits (.var 1)))) :=
  neg_bits_cons
"""

LEAN_STAGE2 = LEAN_STAGE1 + """
theorem __spec_subst_dup_bits :
    ktmSubst (scons (ktmCons tyTwo ktmFF (ktmNil tyTwo)) KTm.var) (dup_bits (.var 0)) =
    dup_bits (ktmCons tyTwo ktmFF (ktmNil tyTwo)) := rfl

theorem __spec_s2_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyW2 (dup_bits (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  dup_bits_nil

theorem __spec_s2_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2
        (dup_bits (ktmCons tyTwo (.var 0) (.var 1)))
        (ktmCons tyTwo (.var 0) (ktmCons tyTwo (.var 0) (dup_bits (.var 1))))) :=
  dup_bits_cons
"""

LEAN_STAGE3 = LEAN_STAGE2 + """
theorem __spec_subst_false_run :
    ktmSubst (scons (ktmSucc ktmZeroN1) KTm.var) (false_run (.var 0)) =
    false_run (ktmSucc ktmZeroN1) := rfl

theorem __spec_s3_zero :
    NDPrv Footprint.muIPV [] []
      (.eq tyW2 (false_run ktmZeroN1) (ktmNil tyTwo)) :=
  false_run_zero

theorem __spec_s3_succ :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyW2
        (false_run (ktmSucc (.var 0)))
        (ktmCons tyTwo ktmFF (false_run (.var 0)))) :=
  false_run_succ
"""

LEAN_STAGE4 = LEAN_STAGE3 + """
theorem __spec_subst_keep_tt :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) KTm.var) (keep_tt (.var 0)) =
    keep_tt (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) := rfl

theorem __spec_s4_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyW2 (keep_tt (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  keep_tt_nil

theorem __spec_s4_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyW2
        (keep_tt (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0)
          (ktmShift (keep_tt (.var 1)))
          (ktmCons tyTwo ktmTT (ktmShift (keep_tt (.var 1)))))) :=
  keep_tt_cons
"""

LEAN_STAGE5 = LEAN_STAGE4 + """
theorem __spec_subst_step_cost :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) KTm.var) (step_cost (.var 0)) =
    step_cost (ktmCons tyTwo ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo))) := rfl

theorem __spec_s5_nil :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (step_cost (ktmNil tyTwo)) ktmZeroN1) :=
  step_cost_nil

theorem __spec_s5_cons :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1
        (step_cost (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0)
          (ktmSucc (ktmShift (step_cost (.var 1))))
          (ktmSucc (ktmSucc (ktmShift (step_cost (.var 1))))))) :=
  step_cost_cons
"""

LEAN_SPEC = {
    "D1": LEAN_STAGE1 + """
theorem __spec_d1_comp :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyW2 (neg_bits (neg_bits (.var 0))) (.var 0)) :=
  d1_comp

def __spec_all :=
  (PLift.up __spec_subst_neg_bits, PLift.up __spec_s1_nil, PLift.up __spec_s1_cons, PLift.up __spec_d1_comp)

#print axioms __spec_all
""",
    "D2": LEAN_STAGE2 + """
theorem __spec_d2_comp :
    NDPrv Footprint.muIPV [tyW2] []
      (.eq tyW2 (dup_bits (neg_bits (.var 0))) (neg_bits (dup_bits (.var 0)))) :=
  d2_comp

def __spec_all :=
  (PLift.up __spec_subst_neg_bits, PLift.up __spec_s1_nil, PLift.up __spec_s1_cons,
   PLift.up __spec_subst_dup_bits, PLift.up __spec_s2_nil, PLift.up __spec_s2_cons, PLift.up __spec_d2_comp)

#print axioms __spec_all
""",
    "D3": LEAN_STAGE3 + """
theorem __spec_d3_comp :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyW2
        (dup_bits (neg_bits (false_run (.var 0))))
        (neg_bits (false_run (.add (.var 0) (.var 0))))) :=
  d3_comp

def __spec_all :=
  (PLift.up __spec_subst_neg_bits, PLift.up __spec_s1_nil, PLift.up __spec_s1_cons,
   PLift.up __spec_subst_dup_bits, PLift.up __spec_s2_nil, PLift.up __spec_s2_cons,
   PLift.up __spec_subst_false_run, PLift.up __spec_s3_zero, PLift.up __spec_s3_succ, PLift.up __spec_d3_comp)

#print axioms __spec_all
""",
    "D4": LEAN_STAGE4 + """
theorem __spec_d4_comp :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyW2
        (keep_tt (dup_bits (neg_bits (false_run (.var 0)))))
        (neg_bits (false_run (.add (.var 0) (.var 0))))) :=
  d4_comp

def __spec_all :=
  (PLift.up __spec_subst_neg_bits, PLift.up __spec_s1_nil, PLift.up __spec_s1_cons,
   PLift.up __spec_subst_dup_bits, PLift.up __spec_s2_nil, PLift.up __spec_s2_cons,
   PLift.up __spec_subst_false_run, PLift.up __spec_s3_zero, PLift.up __spec_s3_succ,
   PLift.up __spec_subst_keep_tt, PLift.up __spec_s4_nil, PLift.up __spec_s4_cons, PLift.up __spec_d4_comp)

#print axioms __spec_all
""",
    "D5": LEAN_STAGE5 + """
theorem __spec_d5_comp :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1
        (step_cost (keep_tt (dup_bits (neg_bits (false_run (.var 0))))))
        (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))) :=
  d5_comp

def __spec_all :=
  (PLift.up __spec_subst_neg_bits, PLift.up __spec_s1_nil, PLift.up __spec_s1_cons,
   PLift.up __spec_subst_dup_bits, PLift.up __spec_s2_nil, PLift.up __spec_s2_cons,
   PLift.up __spec_subst_false_run, PLift.up __spec_s3_zero, PLift.up __spec_s3_succ,
   PLift.up __spec_subst_keep_tt, PLift.up __spec_s4_nil, PLift.up __spec_s4_cons,
   PLift.up __spec_subst_step_cost, PLift.up __spec_s5_nil, PLift.up __spec_s5_cons, PLift.up __spec_d5_comp)

#print axioms __spec_all
""",
}


def classify_error(output: str) -> str:
    low = output.lower()
    if "anti-cheat" in low:
        return "anticheat_violation"
    if "physical ram limit" in low or "exceeded" in low and "mib" in low:
        return "oom_limit_exceeded"
    if "hole" in low or "`?`" in low or "unsolved goal" in low:
        return "unsolved_hole"
    if "parse" in low or "syntax" in low or "expected `" in low or "unexpected" in low:
        return "syntax_parse_error"
    if "de bruijn" in low or "checkkfm" in low or "inferktype" in low or "has_type" in low or "wf_fm" in low or ("rfl" in low and "__spec_subst" in low):
        return "debruijn_or_wf_error"
    if "footprint" in low or "budget" in low or "delta0" in low or "delta^sub_0" in low or "sigmaprec" in low or "fp_le" in low:
        return "theory_budget_or_ph_error"
    if "cobham" in low or "norm" in low or "i1" in low or "bounded_by" in low:
        return "cobham_norm_bound_error"
    if "__spec_" in low:
        return "spec_mismatch"
    if "type mismatch" in low or "cannot unify" in low or ("the term" in low and "has type" in low):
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


def _pg_rss_mb(pgid: int) -> float:
    total_kb = 0
    try:
        entries = os.listdir("/proc")
    except OSError:
        return 0.0
    for name in entries:
        if not name.isdigit():
            continue
        try:
            with open(f"/proc/{name}/stat", "r", encoding="utf-8", errors="ignore") as f:
                stat_txt = f.read()
            rp = stat_txt.rfind(")")
            if rp == -1:
                continue
            fields = stat_txt[rp + 1 :].split()
            if len(fields) < 3 or int(fields[2]) != pgid:
                continue
            with open(f"/proc/{name}/status", "r", encoding="utf-8", errors="ignore") as f:
                for ln in f:
                    if ln.startswith("VmRSS:"):
                        parts = ln.split()
                        if len(parts) >= 2:
                            total_kb += int(parts[1])
                        break
        except (OSError, ValueError):
            continue
    return total_kb / 1024.0


def run_pg_bounded(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 180.0,
    max_rss_mb: float = 3500.0,
) -> subprocess.CompletedProcess[str]:
    out_f = tempfile.TemporaryFile(mode="w+t", encoding="utf-8", errors="replace")
    err_f = tempfile.TemporaryFile(mode="w+t", encoding="utf-8", errors="replace")
    proc = subprocess.Popen(
        cmd,
        stdout=out_f,
        stderr=err_f,
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        start_new_session=True,
    )
    pgid = proc.pid
    t0 = time.monotonic()
    oom_killed_msg: str | None = None
    timed_out = False
    try:
        while True:
            rc = proc.poll()
            if rc is not None:
                break
            elapsed = time.monotonic() - t0
            if elapsed > timeout:
                timed_out = True
                try:
                    os.killpg(pgid, signal.SIGKILL)
                except OSError:
                    pass
                proc.wait()
                break
            rss_mb = _pg_rss_mb(pgid)
            if rss_mb > max_rss_mb:
                oom_killed_msg = (
                    f"Verification killed: exceeded {max_rss_mb:.0f} MiB physical RAM limit "
                    f"(RSS={rss_mb:.0f} MiB). Avoid huge exponential tactic backtracking or giant monolithic terms."
                )
                try:
                    os.killpg(pgid, signal.SIGKILL)
                except OSError:
                    pass
                proc.wait()
                break
            time.sleep(0.25)
    finally:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except OSError:
            pass
        try:
            proc.wait(timeout=2)
        except Exception:
            pass
        out_f.seek(0)
        err_f.seek(0)
        stdout_str = out_f.read()
        stderr_str = err_f.read()
        out_f.close()
        err_f.close()

    if timed_out:
        raise subprocess.TimeoutExpired(cmd, timeout, output=stdout_str, stderr=stderr_str)
    if oom_killed_msg is not None:
        combined_err = f"{oom_killed_msg}\n{stderr_str}".strip()
        return subprocess.CompletedProcess(cmd, 137, stdout_str, combined_err)
    return subprocess.CompletedProcess(
        cmd,
        proc.returncode if proc.returncode is not None else 1,
        stdout_str,
        stderr_str,
    )


def verify_polly(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        spec_file = tmp_dir / "spec_check.polly"
        spec_file.write_text(src + "\n" + POLLY_SPEC[task], encoding="utf-8")

        t0 = time.perf_counter()
        res_sol = run_pg_bounded(
            [str(POLLY_BIN), "check", str(sol_path)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        t_sol_ms = (time.perf_counter() - t0) * 1000.0
        if res_sol.returncode != 0:
            msg = (res_sol.stdout + "\n" + res_sol.stderr).strip()
            return False, t_sol_ms, 0.0, classify_error(msg), msg

        t1 = time.perf_counter()
        res_spec = run_pg_bounded(
            [str(POLLY_BIN), "check", str(spec_file)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        t_spec_ms = (time.perf_counter() - t1) * 1000.0
        if res_spec.returncode != 0:
            msg = (res_spec.stdout + "\n" + res_spec.stderr).strip()
            return False, t_spec_ms, 0.0, classify_error(msg), f"SpecCheck failed:\n{msg}"

        t2 = time.perf_counter()
        sexpr_path = tmp_dir / "spec_check.sexpr"
        res_elab = run_pg_bounded(
            [str(POLLY_BIN), "elaborate", str(spec_file), "-o", str(sexpr_path)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        if res_elab.returncode != 0:
            audit_ms = (time.perf_counter() - t2) * 1000.0
            msg = (res_elab.stdout + "\n" + res_elab.stderr).strip()
            return False, t_spec_ms, audit_ms, classify_error(msg), f"polly elaborate failed:\n{msg}"

        res_sexpr_chk = run_pg_bounded(
            [str(POLLY_BIN), "check", str(sexpr_path)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        if res_sexpr_chk.returncode != 0:
            audit_ms = (time.perf_counter() - t2) * 1000.0
            msg = (res_sexpr_chk.stdout + "\n" + res_sexpr_chk.stderr).strip()
            return False, t_spec_ms, audit_ms, classify_error(msg), f"polly check (sexpr) failed:\n{msg}"

        exported_v = tmp_dir / "exported.v"
        res_exp = run_pg_bounded(
            [str(POLLY_BIN), "export-rocq", str(spec_file), "-o", str(exported_v)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        if res_exp.returncode != 0 or not exported_v.is_file():
            audit_ms = (time.perf_counter() - t2) * 1000.0
            msg = (res_exp.stdout + "\n" + res_exp.stderr).strip()
            return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"polly export-rocq failed:\n{msg}"

        exported_size = exported_v.stat().st_size
        if exported_size <= 20_000_000:
            res_rocq = run_pg_bounded(
                ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", str(exported_v)],
                cwd=tmp_dir,
                timeout=180,
                max_rss_mb=3500,
            )
            audit_ms = (time.perf_counter() - t2) * 1000.0
            out_rocq = (res_rocq.stdout + "\n" + res_rocq.stderr).strip()
            if res_rocq.returncode != 0:
                return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"coqc audit failed:\n{out_rocq}"
            if "Closed under the global context" not in out_rocq or "Axioms:" in out_rocq:
                return False, t_spec_ms, audit_ms, "axiom_audit_failed", f"Assumption check failed:\n{out_rocq}"
            return True, t_spec_ms, audit_ms, "none", f"sexpr+coqc verified ({exported_size} bytes):\n{out_rocq}"

        slice_v = tmp_dir / "slice.v"
        res_slice_exp = run_pg_bounded(
            [
                str(POLLY_BIN),
                "export-rocq",
                str(spec_file),
                "--theorem",
                "__spec_s1_nil",
                "-o",
                str(slice_v),
            ],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        slice_msg = ""
        if res_slice_exp.returncode == 0 and slice_v.is_file() and slice_v.stat().st_size <= 20_000_000:
            res_slice_coq = run_pg_bounded(
                ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", str(slice_v)],
                cwd=tmp_dir,
                timeout=180,
                max_rss_mb=3500,
            )
            out_slice = (res_slice_coq.stdout + "\n" + res_slice_coq.stderr).strip()
            if res_slice_coq.returncode != 0:
                audit_ms = (time.perf_counter() - t2) * 1000.0
                return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"coqc slice audit failed:\n{out_slice}"
            if "Closed under the global context" not in out_slice or "Axioms:" in out_slice:
                audit_ms = (time.perf_counter() - t2) * 1000.0
                return False, t_spec_ms, audit_ms, "axiom_audit_failed", f"Slice assumption check failed:\n{out_slice}"
            slice_msg = f"; slice coqc check (__spec_s1_nil) passed:\n{out_slice}"

        audit_ms = (time.perf_counter() - t2) * 1000.0
        return (
            True,
            t_spec_ms,
            audit_ms,
            "none",
            f"Layer-1 Rust kernel + S-expr roundtrip verified; Rocq export generated ({exported_size} bytes > 20MB coqc threshold){slice_msg}",
        )


def verify_rocq(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        tmp_sol = tmp_dir / "Solution.v"
        tmp_spec = tmp_dir / "SpecCheck.v"
        tmp_sol.write_text(src, encoding="utf-8")
        tmp_spec.write_text(ROCQ_SPEC[task], encoding="utf-8")

        t0 = time.perf_counter()
        res1 = run_pg_bounded(
            ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", "-Q", str(tmp_dir), "Trial", str(tmp_sol)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        t_sol = (time.perf_counter() - t0) * 1000.0
        if res1.returncode != 0:
            msg = (res1.stdout + "\n" + res1.stderr).strip()
            return False, t_sol, 0.0, classify_error(msg), msg

        t1 = time.perf_counter()
        res2 = run_pg_bounded(
            ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", "-Q", str(tmp_dir), "Trial", str(tmp_spec)],
            cwd=tmp_dir,
            timeout=180,
            max_rss_mb=3500,
        )
        t_spec = (time.perf_counter() - t1) * 1000.0
        out2 = (res2.stdout + "\n" + res2.stderr).strip()
        if res2.returncode != 0:
            return False, t_sol + t_spec, 0.0, classify_error(out2), f"SpecCheck.v failed:\n{out2}"
        if "Closed under the global context" not in out2 or "Axioms:" in out2:
            return False, t_sol + t_spec, 0.0, "axiom_audit_failed", f"Assumption check failed:\n{out2}"
        return True, t_sol + t_spec, 0.0, "none", out2


def verify_lean4(task: str, sol_path: Path, attempt_num: int, trial_id: str) -> tuple[bool, float, float, str, str]:
    src = sol_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix=f"verify_{trial_id}_{attempt_num}_") as tmp:
        tmp_dir = Path(tmp)
        tmp_sol = tmp_dir / "Solution.lean"
        tmp_spec = tmp_dir / "SpecCheck.lean"
        tmp_sol.write_text(src, encoding="utf-8")
        tmp_spec.write_text(LEAN_SPEC[task], encoding="utf-8")

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{LEAN_BUILD_LIB}:{tmp_dir}"

        t0 = time.perf_counter()
        res1 = run_pg_bounded(
            [str(LEAN_BIN), "-o", "Solution.olean", "Solution.lean"],
            cwd=tmp_dir,
            env=env,
            timeout=180,
            max_rss_mb=3500,
        )
        t_sol = (time.perf_counter() - t0) * 1000.0
        if res1.returncode != 0:
            msg = (res1.stdout + "\n" + res1.stderr).strip()
            return False, t_sol, 0.0, classify_error(msg), msg

        t1 = time.perf_counter()
        res2 = run_pg_bounded(
            [str(LEAN_BIN), "SpecCheck.lean"],
            cwd=tmp_dir,
            env=env,
            timeout=180,
            max_rss_mb=3500,
        )
        t_spec = (time.perf_counter() - t1) * 1000.0
        out2 = (res2.stdout + "\n" + res2.stderr).strip()
        if res2.returncode != 0:
            return False, t_sol + t_spec, 0.0, classify_error(out2), f"SpecCheck.lean failed:\n{out2}"

        ok_ax, ax_msg = check_lean_axioms_stdout(out2)
        if not ok_ax:
            return False, t_sol + t_spec, 0.0, "axiom_audit_failed", f"{ax_msg}\n{out2}"
        return True, t_sol + t_spec, 0.0, "none", out2


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: verify_exp3.py <trial_dir>", file=sys.stderr)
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
    shutil.copy2(sol_path, snap_dir / f"attempt_{attempt_num:02d}{sol_path.suffix}")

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
            verifier_ms = float(exc.timeout) * 1000.0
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
