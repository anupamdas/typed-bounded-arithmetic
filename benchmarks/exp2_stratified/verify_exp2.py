#!/usr/bin/env python3
"""
Locked independent specification checker & telemetry logger for Experiment 2
(12-task Stratified 4-Tier Bounded Arithmetic & Proof-Complexity Benchmark
 across Polly, Direct Rocq, Direct Lean 4).

Usage:
    verify_exp2.py <trial_dir>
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

EXP2_DIR = Path(__file__).resolve().parent
BENCHMARKS_DIR = EXP2_DIR.parent
REPO_ROOT = BENCHMARKS_DIR.parent
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
ROCQ_THEORIES = REPO_ROOT / "rocq/theories"
PILOT_DIR = BENCHMARKS_DIR / "exp1_pilot"
_LEAN_PINNED = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"
LEAN_BIN = _LEAN_PINNED if _LEAN_PINNED.is_file() else Path(shutil.which("lean") or (Path.home() / ".elan/bin/lean"))
LEAN_BUILD_LIB = BENCHMARKS_DIR / "lean_env/.lake/build/lib/lean"

MAX_ATTEMPTS = 15
FULL_COQC_MAX_BYTES = 25_000_000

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
            r"\b(ExamplesFP|SerializationFP|Delta0Decidability|ConservativityPV|"
            r"FPCompleteness|PropReflection|Witnessing|Summary|BoundedHierarchy|"
            r"BH[A-Za-z0-9_]*|CookLevin|KarpLipton|PKFrege|"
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
# Locked SpecCheck Templates (S1_1 .. S4_3)
# ---------------------------------------------------------------------------

POLLY_PREAMBLE = """
def __spec_bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def __spec_band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def __spec_bor  (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }
def __spec_bxor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => __spec_bnot(b) }
def __spec_leaf : PureTree := in[PureTree](inl[One, PureTree * PureTree](unit))
def __spec_node (l : PureTree) (r : PureTree) : PureTree :=
  in[PureTree](inr[One, PureTree * PureTree]((l, r)))
"""

POLLY_SPEC = {
    "S1_1": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (x : Two) (y : Two) : mux2(ff, x, y) = x := by { exact mux2_ff(x, y) }
theorem [IPV] __spec_2 (x : Two) (y : Two) : mux2(tt, x, y) = y := by { exact mux2_tt(x, y) }
theorem [IPV] __spec_3 (sel : Two) (x : Two) : mux2(sel, x, x) = x := by { exact mux2_idempotent(sel, x) }
theorem [IPV] __spec_4 (sel : Two) (x : Two) (y : Two) :
  mux2(__spec_bnot(sel), x, y) = mux2(sel, y, x) := by { exact mux2_neg_sel(sel, x, y) }
theorem [IPV] __spec_5 (sel : Two) (x : Two) (y : Two) :
  __spec_bnot(mux2(sel, x, y)) = mux2(sel, __spec_bnot(x), __spec_bnot(y)) := by {
  exact mux2_distrib_not(sel, x, y)
}
""",
    "S1_2": POLLY_PREAMBLE + r"""
theorem [IPV] __spec_1 (a : Two) : fa_sum(a, ff, ff) = a /\ fa_carry(a, ff, ff) = ff := by {
  exact fa_zero_cin(a)
}
theorem [IPV] __spec_2 : fa_sum(tt, tt, tt) = tt /\ fa_carry(tt, tt, tt) = tt := by {
  exact fa_all_tt()
}
theorem [IPV] __spec_3 (a : Two) (b : Two) (cin : Two) :
  fa_sum(a, b, cin) = fa_sum(b, a, cin) /\ fa_carry(a, b, cin) = fa_carry(b, a, cin) := by {
  exact fa_comm_ab(a, b, cin)
}
theorem [IPV] __spec_4 (a : Two) (cin : Two) :
  fa_sum(a, a, cin) = cin /\ fa_carry(a, a, cin) = a := by {
  exact fa_self_carry(a, cin)
}
theorem [IPV] __spec_5 (a : Two) (b : Two) (cin : Two) :
  fa_sum(__spec_bnot(a), __spec_bnot(b), __spec_bnot(cin)) = __spec_bnot(fa_sum(a, b, cin)) /\
  fa_carry(__spec_bnot(a), __spec_bnot(b), __spec_bnot(cin)) = __spec_bnot(fa_carry(a, b, cin)) := by {
  exact fa_invert_all(a, b, cin)
}
""",
    "S1_3": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (p : N1 * N1) : cond_swap(ff, p) = p := by { exact cond_swap_ff(p) }
theorem [IPV] __spec_2 (a : N1) (b : N1) : cond_swap(tt, (a, b)) = (b, a) := by { exact cond_swap_tt(a, b) }
theorem [IPV] __spec_3 (flag : Two) (p : N1 * N1) : cond_swap(flag, cond_swap(flag, p)) = p := by {
  exact cond_swap_involutive(flag, p)
}
theorem [IPV] __spec_4 (flag : Two) (a : N1) (b : N1) : fst(cond_swap(flag, (a, b))) <= (a, b) := by {
  exact cond_swap_fst_sub(flag, a, b)
}
theorem [IPV] __spec_5 (flag : Two) (a : N1) (b : N1) : |cond_swap(flag, (a, b))| = |(a, b)| := by {
  exact cond_swap_norm_eq(flag, a, b)
}
""",
    "S2_1": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : word_parity(nil[Two]) = ff := by { exact word_parity_nil() }
theorem [IPV] __spec_2 (b : Two) (w : W2) :
  word_parity(cons(b, w)) = __spec_bxor(b, word_parity(w)) := by {
  exact word_parity_cons(b, w)
}
theorem [IPV] __spec_3 (m : Two) : mask_bits(m, nil[Two]) = nil[Two] := by { exact mask_bits_nil(m) }
theorem [IPV] __spec_4 (m : Two) (b : Two) (w : W2) :
  mask_bits(m, cons(b, w)) = cons(__spec_band(m, b), mask_bits(m, w)) := by {
  exact mask_bits_cons(m, b, w)
}
theorem [IPV] __spec_5 (m : Two) (w : W2) :
  word_parity(mask_bits(m, w)) = __spec_band(m, word_parity(w)) := by {
  exact word_parity_mask(m, w)
}
""",
    "S2_2": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : prune_right(__spec_leaf) = __spec_leaf := by { exact prune_right_leaf() }
theorem [IPV] __spec_2 (l : PureTree) (r : PureTree) :
  prune_right(__spec_node(l, r)) = __spec_node(prune_right(l), __spec_leaf) := by {
  exact prune_right_node(l, r)
}
theorem [IPV] __spec_3 : left_depth(__spec_leaf) = 0 := by { exact left_depth_leaf() }
theorem [IPV] __spec_4 (l : PureTree) (r : PureTree) :
  left_depth(__spec_node(l, r)) = succ(left_depth(l)) := by {
  exact left_depth_node(l, r)
}
theorem [IPV] __spec_5 (t : PureTree) : prune_right(prune_right(t)) = prune_right(t) := by {
  exact prune_right_idem(t)
}
theorem [IPV] __spec_6 (t : PureTree) : left_depth(prune_right(t)) = left_depth(t) := by {
  exact left_depth_prune(t)
}
""",
    "S2_3": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (c : N1) : rep_add(c, 0) = 0 := by { exact rep_add_zero(c) }
theorem [IPV] __spec_2 (c : N1) (n : N1) : rep_add(c, succ(n)) = rep_add(c, n) + c := by {
  exact rep_add_succ(c, n)
}
theorem [IPV] __spec_3 (c : N1) (n : N1) : rep_add(c, n) = n * c := by { exact rep_add_eq_mul(c, n) }
theorem [IPV] __spec_4 (c : N1) (m : N1) (n : N1) :
  rep_add(c, m + n) = rep_add(c, m) + rep_add(c, n) := by {
  exact rep_add_hom(c, m, n)
}
""",
    "S3_1": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : zero_count(nil[Two]) = 0 := by { exact zero_count_nil() }
theorem [IPV] __spec_2 (b : Two) (w : W2) :
  zero_count(cons(b, w)) = case b { inl u => succ(zero_count(w)) | inr v => zero_count(w) } := by {
  exact zero_count_cons(b, w)
}
theorem [PV] __spec_3 (target : N1) (fallback : W2) :
  exists (y : W2), forall (z : W2), zero_count(z) = target -> zero_count(y) = target := by {
  exact zero_count_hit_kpt(target, fallback)
}
""",
    "S3_2": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : right_height(__spec_leaf) = 0 := by { exact right_height_leaf() }
theorem [IPV] __spec_2 (l : PureTree) (r : PureTree) :
  right_height(__spec_node(l, r)) = succ(right_height(r)) := by {
  exact right_height_node(l, r)
}
theorem [PV] __spec_3 (target : N1) (fallback : PureTree) :
  exists (y : PureTree), forall (z : PureTree), right_height(z) = succ(target) -> right_height(y) = succ(target) := by {
  exact right_height_hit_kpt(target, fallback)
}
""",
    "S3_3": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : poly_f(0) = 0 := by { exact poly_f_zero() }
theorem [IPV] __spec_2 : poly_f(succ(0)) = succ(succ(0)) := by { exact poly_f_one() }
theorem [PV] __spec_3 (c : N1) (guess : N1) :
  exists (y : N1), forall (z : N1), poly_f(z) = c -> poly_f(y) = c := by {
  exact poly_root_kpt(c, guess)
}
""",
    "S4_1": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (q : N1) : triple(succ(q)) = succ(succ(succ(triple(q)))) := by {
  exact triple_succ(q)
}
theorem [IS12] __spec_2 (n : N1) :
  exists (q : N1 <=_norm n), n = triple(q) \\/ (n = succ(triple(q)) \\/ n = succ(succ(triple(q)))) := by {
  exact div3_exists(n)
}
""",
    "S4_2": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 : spine_len(__spec_leaf) = 0 := by { exact spine_len_leaf() }
theorem [IPV] __spec_2 (l : PureTree) (r : PureTree) :
  spine_len(__spec_node(l, r)) = succ(spine_len(r)) := by {
  exact spine_len_node(l, r)
}
theorem [IS12] __spec_3 (n : N1) :
  exists (t : PureTree <=_norm (n + n) + n), spine_len(t) = n := by {
  exact tree_with_spine_exists(n)
}
""",
    "S4_3": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (n : N1) : 0 * 0 <= n := by { exact zero_sq_le(n) }
theorem [S12] __spec_2 (n : N1) :
  exists (r : N1 <=_norm n), r * r <= n /\\ ~(succ(r) * succ(r) <= n) := by {
  exact isqrt_exists(n)
}
""",
}

ROCQ_PREAMBLE = """From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
From Trial Require Solution.

Definition __spec_fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __spec_fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __spec_fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __spec_fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __spec_bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __spec_band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __spec_bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __spec_bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__spec_bnot b)).
"""

ROCQ_SPEC = {
    "S1_1": ROCQ_PREAMBLE + """
Lemma __spec_subst_mux2 :
  tm_subst (scons TmTT (scons TmFF (scons TmTT TmVar))) (Solution.mux2 (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.mux2 TmTT TmFF TmTT.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmEq TyTwo (Solution.mux2 TmFF (TmVar 0) (TmVar 1)) (TmVar 0)) :=
  Solution.mux2_ff.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmEq TyTwo (Solution.mux2 TmTT (TmVar 0) (TmVar 1)) (TmVar 1)) :=
  Solution.mux2_tt.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmEq TyTwo (Solution.mux2 (TmVar 0) (TmVar 1) (TmVar 1)) (TmVar 1)) :=
  Solution.mux2_idempotent.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyTwo]
    (FmEq TyTwo
      (Solution.mux2 (__spec_bnot (TmVar 0)) (TmVar 1) (TmVar 2))
      (Solution.mux2 (TmVar 0) (TmVar 2) (TmVar 1))) :=
  Solution.mux2_neg_sel.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyTwo]
    (FmEq TyTwo
      (__spec_bnot (Solution.mux2 (TmVar 0) (TmVar 1) (TmVar 2)))
      (Solution.mux2 (TmVar 0) (__spec_bnot (TmVar 1)) (__spec_bnot (TmVar 2)))) :=
  Solution.mux2_distrib_not.

Definition __spec_all :=
  (__spec_subst_mux2, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5).
Print Assumptions __spec_all.
""",
    "S1_2": ROCQ_PREAMBLE + """
Lemma __spec_subst_fa_sum :
  tm_subst (scons TmTT (scons TmFF (scons TmTT TmVar))) (Solution.fa_sum (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.fa_sum TmTT TmFF TmTT.
Proof. reflexivity. Qed.

Lemma __spec_subst_fa_carry :
  tm_subst (scons TmTT (scons TmFF (scons TmTT TmVar))) (Solution.fa_carry (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.fa_carry TmTT TmFF TmTT.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyTwo]
    (FmAnd (FmEq TyTwo (Solution.fa_sum (TmVar 0) TmFF TmFF) (TmVar 0))
           (FmEq TyTwo (Solution.fa_carry (TmVar 0) TmFF TmFF) TmFF)) :=
  Solution.fa_zero_cin.

Definition __spec_2 :
  fp_prv __spec_fp_ipv []
    (FmAnd (FmEq TyTwo (Solution.fa_sum TmTT TmTT TmTT) TmTT)
           (FmEq TyTwo (Solution.fa_carry TmTT TmTT TmTT) TmTT)) :=
  Solution.fa_all_tt.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyTwo]
    (FmAnd (FmEq TyTwo (Solution.fa_sum (TmVar 0) (TmVar 1) (TmVar 2))
                        (Solution.fa_sum (TmVar 1) (TmVar 0) (TmVar 2)))
           (FmEq TyTwo (Solution.fa_carry (TmVar 0) (TmVar 1) (TmVar 2))
                        (Solution.fa_carry (TmVar 1) (TmVar 0) (TmVar 2)))) :=
  Solution.fa_comm_ab.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo]
    (FmAnd (FmEq TyTwo (Solution.fa_sum (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 1))
           (FmEq TyTwo (Solution.fa_carry (TmVar 0) (TmVar 0) (TmVar 1)) (TmVar 0))) :=
  Solution.fa_self_carry.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyTwo]
    (FmAnd
      (FmEq TyTwo
        (Solution.fa_sum (__spec_bnot (TmVar 0)) (__spec_bnot (TmVar 1)) (__spec_bnot (TmVar 2)))
        (__spec_bnot (Solution.fa_sum (TmVar 0) (TmVar 1) (TmVar 2))))
      (FmEq TyTwo
        (Solution.fa_carry (__spec_bnot (TmVar 0)) (__spec_bnot (TmVar 1)) (__spec_bnot (TmVar 2)))
        (__spec_bnot (Solution.fa_carry (TmVar 0) (TmVar 1) (TmVar 2))))) :=
  Solution.fa_invert_all.

Definition __spec_all :=
  (__spec_subst_fa_sum, __spec_subst_fa_carry, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5).
Print Assumptions __spec_all.
""",
    "S1_3": ROCQ_PREAMBLE + """
Lemma __spec_subst_cond_swap :
  tm_subst (scons TmTT (scons (TmPair TmZeroN1 (TmSucc TmZeroN1)) TmVar)) (Solution.cond_swap (TmVar 0) (TmVar 1)) =
  Solution.cond_swap TmTT (TmPair TmZeroN1 (TmSucc TmZeroN1)).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (Solution.cond_swap TmFF (TmVar 0)) (TmVar 0)) :=
  Solution.cond_swap_ff.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmEq (TyProd TyN1 TyN1)
      (Solution.cond_swap TmTT (TmPair (TmVar 0) (TmVar 1)))
      (TmPair (TmVar 1) (TmVar 0))) :=
  Solution.cond_swap_tt.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyTwo; TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1)
      (Solution.cond_swap (TmVar 0) (Solution.cond_swap (TmVar 0) (TmVar 1)))
      (TmVar 1)) :=
  Solution.cond_swap_involutive.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyN1; TyN1]
    (FmSub TyN1 (TyProd TyN1 TyN1)
      (TmFst (Solution.cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2))))
      (TmPair (TmVar 1) (TmVar 2))) :=
  Solution.cond_swap_fst_sub.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyTwo; TyN1; TyN1]
    (FmEq TyN1
      (TmNorm (Solution.cond_swap (TmVar 0) (TmPair (TmVar 1) (TmVar 2))))
      (TmNorm (TmPair (TmVar 1) (TmVar 2)))) :=
  Solution.cond_swap_norm_eq.

Definition __spec_all :=
  (__spec_subst_cond_swap, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5).
Print Assumptions __spec_all.
""",
    "S2_1": ROCQ_PREAMBLE + """
Lemma __spec_subst_word_parity :
  tm_subst (scons (TmCons TyTwo TmTT (TmNil TyTwo)) TmVar) (Solution.word_parity (TmVar 0)) =
  Solution.word_parity (TmCons TyTwo TmTT (TmNil TyTwo)).
Proof. reflexivity. Qed.

Lemma __spec_subst_mask_bits :
  tm_subst (scons TmTT (scons (TmCons TyTwo TmFF (TmNil TyTwo)) TmVar)) (Solution.mask_bits (TmVar 0) (TmVar 1)) =
  Solution.mask_bits TmTT (TmCons TyTwo TmFF (TmNil TyTwo)).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyTwo (Solution.word_parity (TmNil TyTwo)) TmFF) :=
  Solution.word_parity_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo
      (Solution.word_parity (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (__spec_bxor (TmVar 0) (Solution.word_parity (TmVar 1)))) :=
  Solution.word_parity_cons.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyTwo]
    (FmEq TyW2 (Solution.mask_bits (TmVar 0) (TmNil TyTwo)) (TmNil TyTwo)) :=
  Solution.mask_bits_nil.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyTwo; TyTwo; TyW2]
    (FmEq TyW2
      (Solution.mask_bits (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 2)))
      (TmCons TyTwo (__spec_band (TmVar 0) (TmVar 1)) (Solution.mask_bits (TmVar 0) (TmVar 2)))) :=
  Solution.mask_bits_cons.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo
      (Solution.word_parity (Solution.mask_bits (TmVar 0) (TmVar 1)))
      (__spec_band (TmVar 0) (Solution.word_parity (TmVar 1)))) :=
  Solution.word_parity_mask.

Definition __spec_all :=
  (__spec_subst_word_parity, __spec_subst_mask_bits, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5).
Print Assumptions __spec_all.
""",
    "S2_2": ROCQ_PREAMBLE + """
Lemma __spec_subst_prune_right :
  tm_subst (scons (TmNode TmLeaf TmLeaf) TmVar) (Solution.prune_right (TmVar 0)) =
  Solution.prune_right (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Lemma __spec_subst_left_depth :
  tm_subst (scons (TmNode TmLeaf TmLeaf) TmVar) (Solution.left_depth (TmVar 0)) =
  Solution.left_depth (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyPureTree (Solution.prune_right TmLeaf) TmLeaf) :=
  Solution.prune_right_leaf.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyPureTree
      (Solution.prune_right (TmNode (TmVar 0) (TmVar 1)))
      (TmNode (Solution.prune_right (TmVar 0)) TmLeaf)) :=
  Solution.prune_right_node.

Definition __spec_3 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.left_depth TmLeaf) TmZeroN1) :=
  Solution.left_depth_leaf.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1
      (Solution.left_depth (TmNode (TmVar 0) (TmVar 1)))
      (TmSucc (Solution.left_depth (TmVar 0)))) :=
  Solution.left_depth_node.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyPureTree]
    (FmEq TyPureTree
      (Solution.prune_right (Solution.prune_right (TmVar 0)))
      (Solution.prune_right (TmVar 0))) :=
  Solution.prune_right_idem.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyPureTree]
    (FmEq TyN1
      (Solution.left_depth (Solution.prune_right (TmVar 0)))
      (Solution.left_depth (TmVar 0))) :=
  Solution.left_depth_prune.

Definition __spec_all :=
  (__spec_subst_prune_right, __spec_subst_left_depth, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6).
Print Assumptions __spec_all.
""",
    "S2_3": ROCQ_PREAMBLE + """
Lemma __spec_subst_rep_add :
  tm_subst (scons (TmSucc TmZeroN1) (scons (TmSucc TmZeroN1) TmVar)) (Solution.rep_add (TmVar 0) (TmVar 1)) =
  Solution.rep_add (TmSucc TmZeroN1) (TmSucc TmZeroN1).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyN1 (Solution.rep_add (TmVar 0) TmZeroN1) TmZeroN1) :=
  Solution.rep_add_zero.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmEq TyN1
      (Solution.rep_add (TmVar 0) (TmSucc (TmVar 1)))
      (TmAdd (Solution.rep_add (TmVar 0) (TmVar 1)) (TmVar 0))) :=
  Solution.rep_add_succ.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmEq TyN1
      (Solution.rep_add (TmVar 0) (TmVar 1))
      (TmMul (TmVar 1) (TmVar 0))) :=
  Solution.rep_add_eq_mul.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (Solution.rep_add (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
      (TmAdd (Solution.rep_add (TmVar 0) (TmVar 1)) (Solution.rep_add (TmVar 0) (TmVar 2)))) :=
  Solution.rep_add_hom.

Definition __spec_all :=
  (__spec_subst_rep_add, __spec_1, __spec_2, __spec_3, __spec_4).
Print Assumptions __spec_all.
""",
    "S3_1": ROCQ_PREAMBLE + """
Lemma __spec_subst_zero_count :
  tm_subst (scons (TmCons TyTwo TmFF (TmNil TyTwo)) TmVar) (Solution.zero_count (TmVar 0)) =
  Solution.zero_count (TmCons TyTwo TmFF (TmNil TyTwo)).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.zero_count (TmNil TyTwo)) TmZeroN1) :=
  Solution.zero_count_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.zero_count (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0)
        (TmSucc (tm_shift (Solution.zero_count (TmVar 1))))
        (tm_shift (Solution.zero_count (TmVar 1))))) :=
  Solution.zero_count_cons.

Definition __spec_3 :
  fp_prv __spec_fp_pv [TyN1; TyW2]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (Solution.zero_count (TmVar 0)) (TmVar 2))
          (FmEq TyN1 (Solution.zero_count (TmVar 1)) (TmVar 2))))) :=
  Solution.zero_count_hit_kpt.

Definition __spec_all :=
  (__spec_subst_zero_count, __spec_1, __spec_2, __spec_3).
Print Assumptions __spec_all.
""",
    "S3_2": ROCQ_PREAMBLE + """
Lemma __spec_subst_right_height :
  tm_subst (scons (TmNode TmLeaf TmLeaf) TmVar) (Solution.right_height (TmVar 0)) =
  Solution.right_height (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.right_height TmLeaf) TmZeroN1) :=
  Solution.right_height_leaf.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1
      (Solution.right_height (TmNode (TmVar 0) (TmVar 1)))
      (TmSucc (Solution.right_height (TmVar 1)))) :=
  Solution.right_height_node.

Definition __spec_3 :
  fp_prv __spec_fp_pv [TyN1; TyPureTree]
    (FmExists TyPureTree
      (FmForall TyPureTree
        (FmImp
          (FmEq TyN1 (Solution.right_height (TmVar 0)) (TmSucc (TmVar 2)))
          (FmEq TyN1 (Solution.right_height (TmVar 1)) (TmSucc (TmVar 2)))))) :=
  Solution.right_height_hit_kpt.

Definition __spec_all :=
  (__spec_subst_right_height, __spec_1, __spec_2, __spec_3).
Print Assumptions __spec_all.
""",
    "S3_3": ROCQ_PREAMBLE + """
Lemma __spec_subst_poly_f :
  tm_subst (scons (TmSucc TmZeroN1) TmVar) (Solution.poly_f (TmVar 0)) =
  Solution.poly_f (TmSucc TmZeroN1).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.poly_f TmZeroN1) TmZeroN1) :=
  Solution.poly_f_zero.

Definition __spec_2 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.poly_f (TmSucc TmZeroN1)) (TmSucc (TmSucc TmZeroN1))) :=
  Solution.poly_f_one.

Definition __spec_3 :
  fp_prv __spec_fp_pv [TyN1; TyN1]
    (FmExists TyN1
      (FmForall TyN1
        (FmImp
          (FmEq TyN1 (Solution.poly_f (TmVar 0)) (TmVar 2))
          (FmEq TyN1 (Solution.poly_f (TmVar 1)) (TmVar 2))))) :=
  Solution.poly_root_kpt.

Definition __spec_all :=
  (__spec_subst_poly_f, __spec_1, __spec_2, __spec_3).
Print Assumptions __spec_all.
""",
    "S4_1": ROCQ_PREAMBLE + """
Lemma __spec_subst_triple :
  tm_subst (scons (TmSucc TmZeroN1) TmVar) (Solution.triple (TmVar 0)) =
  Solution.triple (TmSucc TmZeroN1).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyN1
      (Solution.triple (TmSucc (TmVar 0)))
      (TmSucc (TmSucc (TmSucc (Solution.triple (TmVar 0)))))) :=
  Solution.triple_succ.

Definition __spec_2 :
  fp_prv __spec_fp_is12 [TyN1]
    (FmBExistsPrec TyN1 (TmVar 0)
      (FmOr
        (FmEq TyN1 (TmVar 1) (Solution.triple (TmVar 0)))
        (FmOr
          (FmEq TyN1 (TmVar 1) (TmSucc (Solution.triple (TmVar 0))))
          (FmEq TyN1 (TmVar 1) (TmSucc (TmSucc (Solution.triple (TmVar 0)))))))) :=
  Solution.div3_exists.

Definition __spec_all :=
  (__spec_subst_triple, __spec_1, __spec_2).
Print Assumptions __spec_all.
""",
    "S4_2": ROCQ_PREAMBLE + """
Lemma __spec_subst_spine_len :
  tm_subst (scons (TmNode TmLeaf TmLeaf) TmVar) (Solution.spine_len (TmVar 0)) =
  Solution.spine_len (TmNode TmLeaf TmLeaf).
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv []
    (FmEq TyN1 (Solution.spine_len TmLeaf) TmZeroN1) :=
  Solution.spine_len_leaf.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyPureTree; TyPureTree]
    (FmEq TyN1
      (Solution.spine_len (TmNode (TmVar 0) (TmVar 1)))
      (TmSucc (Solution.spine_len (TmVar 1)))) :=
  Solution.spine_len_node.

Definition __spec_3 :
  fp_prv __spec_fp_is12 [TyN1]
    (FmBExistsPrec TyPureTree (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0))
      (FmEq TyN1 (Solution.spine_len (TmVar 0)) (TmVar 1))) :=
  Solution.tree_with_spine_exists.

Definition __spec_all :=
  (__spec_subst_spine_len, __spec_1, __spec_2, __spec_3).
Print Assumptions __spec_all.
""",
    "S4_3": ROCQ_PREAMBLE + """
Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1]
    (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0)) :=
  Solution.zero_sq_le.

Definition __spec_2 :
  fp_prv __spec_fp_s12 [TyN1]
    (FmBExistsPrec TyN1 (TmVar 0)
      (FmAnd
        (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1))
        (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1))))) :=
  Solution.isqrt_exists.

Definition __spec_all :=
  (__spec_1, __spec_2).
Print Assumptions __spec_all.
""",
}

LEAN_PREAMBLE = """import MuPVLean
import Solution

open MuPVLean

private def __specBNot (x : KTm) : KTm := .case x ktmTT ktmFF
private def __specBAnd (a b : KTm) : KTm := .case a ktmFF (ktmShift b)
private def __specBOr  (a b : KTm) : KTm := .case a (ktmShift b) ktmTT
private def __specBXor (a b : KTm) : KTm := .case a (ktmShift b) (ktmShift (__specBNot b))
"""

LEAN_SPEC = {
    "S1_1": LEAN_PREAMBLE + """
theorem __spec_subst_mux2 :
    ktmSubst (scons ktmTT (scons ktmFF (scons ktmTT KTm.var))) (mux2 (.var 0) (.var 1) (.var 2)) =
    mux2 ktmTT ktmFF ktmTT := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.eq tyTwo (mux2 ktmFF (.var 0) (.var 1)) (.var 0)) :=
  mux2_ff

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.eq tyTwo (mux2 ktmTT (.var 0) (.var 1)) (.var 1)) :=
  mux2_tt

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.eq tyTwo (mux2 (.var 0) (.var 1) (.var 1)) (.var 1)) :=
  mux2_idempotent

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo
        (mux2 (__specBNot (.var 0)) (.var 1) (.var 2))
        (mux2 (.var 0) (.var 2) (.var 1))) :=
  mux2_neg_sel

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.eq tyTwo
        (__specBNot (mux2 (.var 0) (.var 1) (.var 2)))
        (mux2 (.var 0) (__specBNot (.var 1)) (__specBNot (.var 2)))) :=
  mux2_distrib_not

def __spec_all :=
  (PLift.up __spec_subst_mux2, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4, PLift.up __spec_5)

#print axioms __spec_all
""",
    "S1_2": LEAN_PREAMBLE + """
theorem __spec_subst_fa_sum :
    ktmSubst (scons ktmTT (scons ktmFF (scons ktmTT KTm.var))) (fa_sum (.var 0) (.var 1) (.var 2)) =
    fa_sum ktmTT ktmFF ktmTT := rfl

theorem __spec_subst_fa_carry :
    ktmSubst (scons ktmTT (scons ktmFF (scons ktmTT KTm.var))) (fa_carry (.var 0) (.var 1) (.var 2)) =
    fa_carry ktmTT ktmFF ktmTT := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyTwo] []
      (.and (.eq tyTwo (fa_sum (.var 0) ktmFF ktmFF) (.var 0))
            (.eq tyTwo (fa_carry (.var 0) ktmFF ktmFF) ktmFF)) :=
  fa_zero_cin

theorem __spec_2 :
    NDPrv Footprint.muIPV [] []
      (.and (.eq tyTwo (fa_sum ktmTT ktmTT ktmTT) ktmTT)
            (.eq tyTwo (fa_carry ktmTT ktmTT ktmTT) ktmTT)) :=
  fa_all_tt

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.and (.eq tyTwo (fa_sum (.var 0) (.var 1) (.var 2))
                       (fa_sum (.var 1) (.var 0) (.var 2)))
            (.eq tyTwo (fa_carry (.var 0) (.var 1) (.var 2))
                       (fa_carry (.var 1) (.var 0) (.var 2)))) :=
  fa_comm_ab

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo] []
      (.and (.eq tyTwo (fa_sum (.var 0) (.var 0) (.var 1)) (.var 1))
            (.eq tyTwo (fa_carry (.var 0) (.var 0) (.var 1)) (.var 0))) :=
  fa_self_carry

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyTwo] []
      (.and
        (.eq tyTwo
          (fa_sum (__specBNot (.var 0)) (__specBNot (.var 1)) (__specBNot (.var 2)))
          (__specBNot (fa_sum (.var 0) (.var 1) (.var 2))))
        (.eq tyTwo
          (fa_carry (__specBNot (.var 0)) (__specBNot (.var 1)) (__specBNot (.var 2)))
          (__specBNot (fa_carry (.var 0) (.var 1) (.var 2))))) :=
  fa_invert_all

def __spec_all :=
  (PLift.up __spec_subst_fa_sum, PLift.up __spec_subst_fa_carry,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4, PLift.up __spec_5)

#print axioms __spec_all
""",
    "S1_3": LEAN_PREAMBLE + """
theorem __spec_subst_cond_swap :
    ktmSubst (scons ktmTT (scons (.pair ktmZeroN1 (ktmSucc ktmZeroN1)) KTm.var)) (cond_swap (.var 0) (.var 1)) =
    cond_swap ktmTT (.pair ktmZeroN1 (ktmSucc ktmZeroN1)) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [.prod tyN1 tyN1] []
      (.eq (.prod tyN1 tyN1) (cond_swap ktmFF (.var 0)) (.var 0)) :=
  cond_swap_ff

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq (.prod tyN1 tyN1)
        (cond_swap ktmTT (.pair (.var 0) (.var 1)))
        (.pair (.var 1) (.var 0))) :=
  cond_swap_tt

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyTwo, .prod tyN1 tyN1] []
      (.eq (.prod tyN1 tyN1)
        (cond_swap (.var 0) (cond_swap (.var 0) (.var 1)))
        (.var 1)) :=
  cond_swap_involutive

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] []
      (.sub tyN1 (.prod tyN1 tyN1)
        (.fst (cond_swap (.var 0) (.pair (.var 1) (.var 2))))
        (.pair (.var 1) (.var 2))) :=
  cond_swap_fst_sub

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyTwo, tyN1, tyN1] []
      (.eq tyN1
        (.norm (cond_swap (.var 0) (.pair (.var 1) (.var 2))))
        (.norm (.pair (.var 1) (.var 2)))) :=
  cond_swap_norm_eq

def __spec_all :=
  (PLift.up __spec_subst_cond_swap, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4, PLift.up __spec_5)

#print axioms __spec_all
""",
    "S2_1": LEAN_PREAMBLE + """
theorem __spec_subst_word_parity :
    ktmSubst (scons (ktmCons tyTwo ktmTT (ktmNil tyTwo)) KTm.var) (word_parity (.var 0)) =
    word_parity (ktmCons tyTwo ktmTT (ktmNil tyTwo)) := rfl

theorem __spec_subst_mask_bits :
    ktmSubst (scons ktmTT (scons (ktmCons tyTwo ktmFF (ktmNil tyTwo)) KTm.var)) (mask_bits (.var 0) (.var 1)) =
    mask_bits ktmTT (ktmCons tyTwo ktmFF (ktmNil tyTwo)) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyTwo (word_parity (ktmNil tyTwo)) ktmFF) :=
  word_parity_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo
        (word_parity (ktmCons tyTwo (.var 0) (.var 1)))
        (__specBXor (.var 0) (word_parity (.var 1)))) :=
  word_parity_cons

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyTwo] []
      (.eq tyW2 (mask_bits (.var 0) (ktmNil tyTwo)) (ktmNil tyTwo)) :=
  mask_bits_nil

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyTwo, tyTwo, tyW2] []
      (.eq tyW2
        (mask_bits (.var 0) (ktmCons tyTwo (.var 1) (.var 2)))
        (ktmCons tyTwo (__specBAnd (.var 0) (.var 1)) (mask_bits (.var 0) (.var 2)))) :=
  mask_bits_cons

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo
        (word_parity (mask_bits (.var 0) (.var 1)))
        (__specBAnd (.var 0) (word_parity (.var 1)))) :=
  word_parity_mask

def __spec_all :=
  (PLift.up __spec_subst_word_parity, PLift.up __spec_subst_mask_bits,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4, PLift.up __spec_5)

#print axioms __spec_all
""",
    "S2_2": LEAN_PREAMBLE + """
theorem __spec_subst_prune_right :
    ktmSubst (scons (ktmNode ktmLeaf ktmLeaf) KTm.var) (prune_right (.var 0)) =
    prune_right (ktmNode ktmLeaf ktmLeaf) := rfl

theorem __spec_subst_left_depth :
    ktmSubst (scons (ktmNode ktmLeaf ktmLeaf) KTm.var) (left_depth (.var 0)) =
    left_depth (ktmNode ktmLeaf ktmLeaf) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyPureTree (prune_right ktmLeaf) ktmLeaf) :=
  prune_right_leaf

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyPureTree
        (prune_right (ktmNode (.var 0) (.var 1)))
        (ktmNode (prune_right (.var 0)) ktmLeaf)) :=
  prune_right_node

theorem __spec_3 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (left_depth ktmLeaf) ktmZeroN1) :=
  left_depth_leaf

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyN1
        (left_depth (ktmNode (.var 0) (.var 1)))
        (ktmSucc (left_depth (.var 0)))) :=
  left_depth_node

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyPureTree] []
      (.eq tyPureTree
        (prune_right (prune_right (.var 0)))
        (prune_right (.var 0))) :=
  prune_right_idem

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyPureTree] []
      (.eq tyN1
        (left_depth (prune_right (.var 0)))
        (left_depth (.var 0))) :=
  left_depth_prune

def __spec_all :=
  (PLift.up __spec_subst_prune_right, PLift.up __spec_subst_left_depth,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4, PLift.up __spec_5, PLift.up __spec_6)

#print axioms __spec_all
""",
    "S2_3": LEAN_PREAMBLE + """
theorem __spec_subst_rep_add :
    ktmSubst (scons (ktmSucc ktmZeroN1) (scons (ktmSucc ktmZeroN1) KTm.var)) (rep_add (.var 0) (.var 1)) =
    rep_add (ktmSucc ktmZeroN1) (ktmSucc ktmZeroN1) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (rep_add (.var 0) ktmZeroN1) ktmZeroN1) :=
  rep_add_zero

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1
        (rep_add (.var 0) (ktmSucc (.var 1)))
        (.add (rep_add (.var 0) (.var 1)) (.var 0))) :=
  rep_add_succ

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1
        (rep_add (.var 0) (.var 1))
        (.mul (.var 1) (.var 0))) :=
  rep_add_eq_mul

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.eq tyN1
        (rep_add (.var 0) (.add (.var 1) (.var 2)))
        (.add (rep_add (.var 0) (.var 1)) (rep_add (.var 0) (.var 2)))) :=
  rep_add_hom

def __spec_all :=
  (PLift.up __spec_subst_rep_add, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4)

#print axioms __spec_all
""",
    "S3_1": LEAN_PREAMBLE + """
theorem __spec_subst_zero_count :
    ktmSubst (scons (ktmCons tyTwo ktmFF (ktmNil tyTwo)) KTm.var) (zero_count (.var 0)) =
    zero_count (ktmCons tyTwo ktmFF (ktmNil tyTwo)) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (zero_count (ktmNil tyTwo)) ktmZeroN1) :=
  zero_count_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1
        (zero_count (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0)
          (ktmSucc (ktmShift (zero_count (.var 1))))
          (ktmShift (zero_count (.var 1))))) :=
  zero_count_cons

theorem __spec_3 :
    NDPrv Footprint.muPV [tyN1, tyW2] []
      (.exists_ tyW2
        (.forall_ tyW2
          (.imp
            (.eq tyN1 (zero_count (.var 0)) (.var 2))
            (.eq tyN1 (zero_count (.var 1)) (.var 2))))) :=
  zero_count_hit_kpt

def __spec_all :=
  (PLift.up __spec_subst_zero_count, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3)

#print axioms __spec_all
""",
    "S3_2": LEAN_PREAMBLE + """
theorem __spec_subst_right_height :
    ktmSubst (scons (ktmNode ktmLeaf ktmLeaf) KTm.var) (right_height (.var 0)) =
    right_height (ktmNode ktmLeaf ktmLeaf) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (right_height ktmLeaf) ktmZeroN1) :=
  right_height_leaf

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyN1
        (right_height (ktmNode (.var 0) (.var 1)))
        (ktmSucc (right_height (.var 1)))) :=
  right_height_node

theorem __spec_3 :
    NDPrv Footprint.muPV [tyN1, tyPureTree] []
      (.exists_ tyPureTree
        (.forall_ tyPureTree
          (.imp
            (.eq tyN1 (right_height (.var 0)) (ktmSucc (.var 2)))
            (.eq tyN1 (right_height (.var 1)) (ktmSucc (.var 2)))))) :=
  right_height_hit_kpt

def __spec_all :=
  (PLift.up __spec_subst_right_height, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3)

#print axioms __spec_all
""",
    "S3_3": LEAN_PREAMBLE + """
theorem __spec_subst_poly_f :
    ktmSubst (scons (ktmSucc ktmZeroN1) KTm.var) (poly_f (.var 0)) =
    poly_f (ktmSucc ktmZeroN1) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (poly_f ktmZeroN1) ktmZeroN1) :=
  poly_f_zero

theorem __spec_2 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (poly_f (ktmSucc ktmZeroN1)) (ktmSucc (ktmSucc ktmZeroN1))) :=
  poly_f_one

theorem __spec_3 :
    NDPrv Footprint.muPV [tyN1, tyN1] []
      (.exists_ tyN1
        (.forall_ tyN1
          (.imp
            (.eq tyN1 (poly_f (.var 0)) (.var 2))
            (.eq tyN1 (poly_f (.var 1)) (.var 2))))) :=
  poly_root_kpt

def __spec_all :=
  (PLift.up __spec_subst_poly_f, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3)

#print axioms __spec_all
""",
    "S4_1": LEAN_PREAMBLE + """
theorem __spec_subst_triple :
    ktmSubst (scons (ktmSucc ktmZeroN1) KTm.var) (triple (.var 0)) =
    triple (ktmSucc ktmZeroN1) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1
        (triple (ktmSucc (.var 0)))
        (ktmSucc (ktmSucc (ktmSucc (triple (.var 0)))))) :=
  triple_succ

theorem __spec_2 :
    NDPrv (Footprint.muISi2 1) [tyN1] []
      (kfmBExistsPrec tyN1 (.var 0)
        (.or
          (.eq tyN1 (.var 1) (triple (.var 0)))
          (.or
            (.eq tyN1 (.var 1) (ktmSucc (triple (.var 0))))
            (.eq tyN1 (.var 1) (ktmSucc (ktmSucc (triple (.var 0)))))))) :=
  div3_exists

def __spec_all :=
  (PLift.up __spec_subst_triple, PLift.up __spec_1, PLift.up __spec_2)

#print axioms __spec_all
""",
    "S4_2": LEAN_PREAMBLE + """
theorem __spec_subst_spine_len :
    ktmSubst (scons (ktmNode ktmLeaf ktmLeaf) KTm.var) (spine_len (.var 0)) =
    spine_len (ktmNode ktmLeaf ktmLeaf) := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] []
      (.eq tyN1 (spine_len ktmLeaf) ktmZeroN1) :=
  spine_len_leaf

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyPureTree, tyPureTree] []
      (.eq tyN1
        (spine_len (ktmNode (.var 0) (.var 1)))
        (ktmSucc (spine_len (.var 1)))) :=
  spine_len_node

theorem __spec_3 :
    NDPrv (Footprint.muISi2 1) [tyN1] []
      (kfmBExistsPrec tyPureTree (.add (.add (.var 0) (.var 0)) (.var 0))
        (.eq tyN1 (spine_len (.var 0)) (.var 1))) :=
  tree_with_spine_exists

def __spec_all :=
  (PLift.up __spec_subst_spine_len, PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3)

#print axioms __spec_all
""",
    "S4_3": LEAN_PREAMBLE + """
theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1] []
      (.sub tyN1 tyN1 (.mul ktmZeroN1 ktmZeroN1) (.var 0)) :=
  zero_sq_le

theorem __spec_2 :
    NDPrv (Footprint.muSi2 1) [tyN1] []
      (kfmBExistsPrec tyN1 (.var 0)
        (.and
          (.sub tyN1 tyN1 (.mul (.var 0) (.var 0)) (.var 1))
          (kfmNot (.sub tyN1 tyN1 (.mul (ktmSucc (.var 0)) (ktmSucc (.var 0))) (.var 1))))) :=
  isqrt_exists

def __spec_all :=
  (PLift.up __spec_1, PLift.up __spec_2)

#print axioms __spec_all
""",
}


def classify_error(output: str) -> str:
    low = output.lower()
    if "anti-cheat" in low:
        return "anticheat_violation"
    if "physical ram limit" in low or ("exceeded" in low and "mib" in low):
        return "oom_limit_exceeded"
    if "hole" in low or "`?`" in low or "unsolved goal" in low:
        return "unsolved_hole"
    if "parse" in low or "syntax" in low or "expected `" in low or "unexpected" in low:
        return "syntax_parse_error"
    if (
        "de bruijn" in low
        or "checkkfm" in low
        or "inferktype" in low
        or "has_type" in low
        or "wf_fm" in low
        or ("rfl" in low and "__spec_subst" in low)
    ):
        return "debruijn_or_wf_error"
    if (
        "footprint" in low
        or "budget" in low
        or "delta0" in low
        or "delta^sub_0" in low
        or "sigmaprec" in low
        or "fp_le" in low
    ):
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
    timeout: float = 240.0,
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
            timeout=240,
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
            timeout=240,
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
            timeout=240,
            max_rss_mb=3500,
        )
        if res_elab.returncode != 0:
            audit_ms = (time.perf_counter() - t2) * 1000.0
            msg = (res_elab.stdout + "\n" + res_elab.stderr).strip()
            return False, t_spec_ms, audit_ms, classify_error(msg), f"polly elaborate failed:\n{msg}"

        res_sexpr_chk = run_pg_bounded(
            [str(POLLY_BIN), "check", str(sexpr_path)],
            cwd=tmp_dir,
            timeout=240,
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
            timeout=240,
            max_rss_mb=3500,
        )
        if res_exp.returncode != 0 or not exported_v.is_file():
            audit_ms = (time.perf_counter() - t2) * 1000.0
            msg = (res_exp.stdout + "\n" + res_exp.stderr).strip()
            return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"polly export-rocq failed:\n{msg}"

        exported_size = exported_v.stat().st_size
        if exported_size <= FULL_COQC_MAX_BYTES:
            res_rocq = run_pg_bounded(
                ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", str(exported_v)],
                cwd=tmp_dir,
                timeout=240,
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
                "__spec_1",
                "-o",
                str(slice_v),
            ],
            cwd=tmp_dir,
            timeout=240,
            max_rss_mb=3500,
        )
        slice_msg = ""
        if res_slice_exp.returncode == 0 and slice_v.is_file() and slice_v.stat().st_size <= FULL_COQC_MAX_BYTES:
            res_slice_coq = run_pg_bounded(
                ["coqc", "-Q", str(ROCQ_THEORIES), "MuPV", str(slice_v)],
                cwd=tmp_dir,
                timeout=240,
                max_rss_mb=3500,
            )
            out_slice = (res_slice_coq.stdout + "\n" + res_slice_coq.stderr).strip()
            if res_slice_coq.returncode != 0:
                audit_ms = (time.perf_counter() - t2) * 1000.0
                return False, t_spec_ms, audit_ms, "rocq_audit_failed", f"coqc slice audit failed:\n{out_slice}"
            if "Closed under the global context" not in out_slice or "Axioms:" in out_slice:
                audit_ms = (time.perf_counter() - t2) * 1000.0
                return False, t_spec_ms, audit_ms, "axiom_audit_failed", f"Slice assumption check failed:\n{out_slice}"
            slice_msg = f"; slice coqc check (__spec_1) passed:\n{out_slice}"

        audit_ms = (time.perf_counter() - t2) * 1000.0
        return (
            True,
            t_spec_ms,
            audit_ms,
            "none",
            f"Layer-1 Rust kernel + S-expr roundtrip verified; Rocq export generated ({exported_size} bytes > {FULL_COQC_MAX_BYTES} coqc threshold){slice_msg}",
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
            timeout=240,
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
            timeout=240,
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
            timeout=240,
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
            timeout=240,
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
        print("Usage: verify_exp2.py <trial_dir>", file=sys.stderr)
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
