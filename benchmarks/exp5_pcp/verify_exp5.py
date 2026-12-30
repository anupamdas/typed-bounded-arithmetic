#!/usr/bin/env python3
"""
Locked independent specification checker & telemetry logger for Experiment 5
(5-Pillar Mechanisation of Jan Pich's PCP-in-PV Formalisation across Polly,
 Direct Rocq, and Direct Lean 4).

Usage:
    verify_exp5.py <trial_dir>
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


def _resolve_repo_root() -> Path:
    if os.environ.get("POLLY_REPO_ROOT"):
        return Path(os.environ["POLLY_REPO_ROOT"])
    here = Path(__file__).resolve()
    cand = here.parent.parent.parent
    if (cand / "rocq/theories").is_dir() and (cand / "prover").is_dir():
        return cand
    return Path.cwd()


def _resolve_polly_bin(repo_root: Path) -> Path:
    if os.environ.get("POLLY_BIN"):
        return Path(os.environ["POLLY_BIN"])
    rel = repo_root / "prover/target/release/polly"
    return rel if rel.is_file() else repo_root / "prover/target/debug/polly"


def _resolve_lean_build_lib(repo_root: Path) -> Path:
    if os.environ.get("POLLY_LEAN_LIB"):
        return Path(os.environ["POLLY_LEAN_LIB"])
    return repo_root / "benchmarks/lean_env/.lake/build/lib/lean"


EXP5_DIR = Path(__file__).resolve().parent
REPO_ROOT = _resolve_repo_root()
POLLY_BIN = _resolve_polly_bin(REPO_ROOT)
ROCQ_THEORIES = REPO_ROOT / "rocq/theories"
_LEAN_PINNED = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"
LEAN_BIN = (
    _LEAN_PINNED
    if _LEAN_PINNED.is_file()
    else Path(shutil.which("lean") or (Path.home() / ".elan/bin/lean"))
)
LEAN_BUILD_LIB = _resolve_lean_build_lib(REPO_ROOT)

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
# Locked SpecCheck Templates (P1 .. P5)
# ---------------------------------------------------------------------------

POLLY_PREAMBLE = """
def __spec_bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def __spec_band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def __spec_bor  (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }
def __spec_bxor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => __spec_bnot(b) }
def __spec_beq  (a : Two) (b : Two) : Two := case a { inl u => __spec_bnot(b) | inr u => b }

def __spec_w2_head (w : W2) : Two := case out(w) { inl u => ff | inr p => fst(p) }
def __spec_w2_tail (w : W2) : W2 := case out(w) { inl u => nil[Two] | inr p => snd(p) }
def __spec_w2_drop (w : W2) (k : N1) : W2 :=
  iter[W2](k, z => case z { inl u => w | inr r => __spec_w2_tail(r) }, w)
def __spec_w2_nth (w : W2) (idx : N1) : Two := __spec_w2_head(__spec_w2_drop(w, idx))
"""

POLLY_SPEC = {
    "P1": POLLY_PREAMBLE + r"""
type __spec_Tbl2 := (Two * Two) * (Two * Two)
type __spec_Coin2 := (N1 * N1) * __spec_Tbl2
type __spec_PCPVerifier := List(__spec_Coin2)

def __spec_eval_tbl2 (tbl : __spec_Tbl2) (b1 : Two) (b2 : Two) : Two :=
  case b1 {
    inl u => case b2 { inl v => fst(fst(tbl)) | inr v => snd(fst(tbl)) }
  | inr u => case b2 { inl v => fst(snd(tbl)) | inr v => snd(snd(tbl)) }
  }
def __spec_eval_coin (pi : W2) (c : __spec_Coin2) : Two :=
  __spec_eval_tbl2(snd(c), __spec_w2_nth(pi, fst(fst(c))), __spec_w2_nth(pi, snd(fst(c))))

theorem [IPV] __spec_def_extract (pi : W2) (v : __spec_PCPVerifier) :
  extract_transcript(pi, v) = extract_transcript_at(|v|, pi, v) := by { refl }
theorem [IPV] __spec_def_coin_count (v : __spec_PCPVerifier) :
  coin_count(v) = coin_count_at(|v|, v) := by { refl }

theorem [IPV] __spec_1 (cap : N1) (pi : W2) :
  extract_transcript_at(cap, pi, nil[__spec_Coin2]) = nil[Two] := by {
  exact extract_transcript_at_nil(cap, pi)
}
theorem [IPV] __spec_2 (cap : N1) (pi : W2) (c : __spec_Coin2) (cs : __spec_PCPVerifier) :
  |cons(c, cs)| <= cap ->
  extract_transcript_at(cap, pi, cons(c, cs)) =
    cons(__spec_eval_coin(pi, c), extract_transcript_at(cap, pi, cs)) := by {
  exact extract_transcript_at_cons(cap, pi, c, cs)
}
theorem [IPV] __spec_3 (cap : N1) :
  coin_count_at(cap, nil[__spec_Coin2]) = 0 := by {
  exact coin_count_at_nil(cap)
}
theorem [IPV] __spec_4 (cap : N1) (c : __spec_Coin2) (cs : __spec_PCPVerifier) :
  |cons(c, cs)| <= cap ->
  coin_count_at(cap, cons(c, cs)) = succ(coin_count_at(cap, cs)) := by {
  exact coin_count_at_cons(cap, c, cs)
}
theorem [IPV] __spec_5 : check_transcript(nil[Two]) = tt := by {
  exact check_transcript_nil()
}
theorem [IPV] __spec_6 (b : Two) (bs : W2) :
  check_transcript(cons(b, bs)) = __spec_band(b, check_transcript(bs)) := by {
  exact check_transcript_cons(b, bs)
}
theorem [IPV] __spec_7 : w2_len(nil[Two]) = 0 := by { exact w2_len_nil() }
theorem [IPV] __spec_8 (b : Two) (bs : W2) :
  w2_len(cons(b, bs)) = succ(w2_len(bs)) := by {
  exact w2_len_cons(b, bs)
}
theorem [IPV] __spec_9 : count_tt(nil[Two]) = 0 := by { exact count_tt_nil() }
theorem [IPV] __spec_10 (b : Two) (bs : W2) :
  count_tt(cons(b, bs)) = case b { inl u => count_tt(bs) | inr u => succ(count_tt(bs)) } := by {
  exact count_tt_cons(b, bs)
}
theorem [IPV] __spec_11 (pi : W2) (v : __spec_PCPVerifier) :
  w2_len(extract_transcript(pi, v)) = coin_count(v) := by {
  exact transcript_len(pi, v)
}
theorem [IPV] __spec_12 (pi : W2) (v : __spec_PCPVerifier) :
  count_tt(extract_transcript(pi, v)) <= coin_count(v) := by {
  exact accept_le_coins(pi, v)
}
theorem [IPV] __spec_13 (pi : W2) (v : __spec_PCPVerifier) :
  (check_transcript(extract_transcript(pi, v)) = tt ->
     count_tt(extract_transcript(pi, v)) = coin_count(v)) /\
  (count_tt(extract_transcript(pi, v)) = coin_count(v) ->
     check_transcript(extract_transcript(pi, v)) = tt) := by {
  exact transcript_accepts_iff(pi, v)
}
theorem [IPV] __spec_14 (pi : W2) (c : __spec_Coin2) (cs : __spec_PCPVerifier) :
  count_tt(extract_transcript(pi, cons(c, cs))) + count_tt(extract_transcript(pi, cons(c, cs))) <= coin_count(cons(c, cs)) ->
  ~(check_transcript(extract_transcript(pi, cons(c, cs))) = tt) := by {
  exact pcp_soundness_rejects_np(pi, c, cs)
}
theorem [PV] __spec_15 (v : __spec_PCPVerifier) :
  exists (t : W2), forall (pi : W2),
    count_tt(extract_transcript(pi, v)) = coin_count(v) ->
    (w2_len(t) = coin_count(v) /\ check_transcript(t) = tt) := by {
  exact pcp_np_witness_kpt(v)
}
""",

    "P2": POLLY_PREAMBLE + """
type __spec_Lit := N1 * Two
type __spec_Clause3 := __spec_Lit * (__spec_Lit * __spec_Lit)
type __spec_IClause3 := N1 * __spec_Clause3
type __spec_CNF3 := List(__spec_IClause3)
type __spec_Sym8 := Two * (Two * Two)
type __spec_SuperAssign := List(__spec_Sym8)

def __spec_sym8_head (y : __spec_SuperAssign) : __spec_Sym8 :=
  case out(y) { inl u => (ff, (ff, ff)) | inr p => fst(p) }
def __spec_sym8_tail (y : __spec_SuperAssign) : __spec_SuperAssign :=
  case out(y) { inl u => nil[__spec_Sym8] | inr p => snd(p) }
def __spec_sym8_drop (y : __spec_SuperAssign) (k : N1) : __spec_SuperAssign :=
  iter[__spec_SuperAssign](k, z => case z { inl u => y | inr r => __spec_sym8_tail(r) }, y)
def __spec_sym8_nth (y : __spec_SuperAssign) (idx : N1) : __spec_Sym8 :=
  __spec_sym8_head(__spec_sym8_drop(y, idx))

def __spec_sym8_eq (a : __spec_Sym8) (b : __spec_Sym8) : Two :=
  __spec_band(
    __spec_beq(fst(a), fst(b)),
    __spec_band(__spec_beq(fst(snd(a)), fst(snd(b))), __spec_beq(snd(snd(a)), snd(snd(b))))
  )
def __spec_eval_clause_bits (signs : __spec_Sym8) (vals : __spec_Sym8) : Two :=
  __spec_bor(
    __spec_beq(fst(vals), fst(signs)),
    __spec_bor(
      __spec_beq(fst(snd(vals)), fst(snd(signs))),
      __spec_beq(snd(snd(vals)), snd(snd(signs)))
    )
  )
def __spec_clause_signs (c : __spec_Clause3) : __spec_Sym8 :=
  (snd(fst(c)), (snd(fst(snd(c))), snd(snd(snd(c)))))
def __spec_clause_tuple (u : W2) (c : __spec_Clause3) : __spec_Sym8 :=
  (__spec_w2_nth(u, fst(fst(c))),
   (__spec_w2_nth(u, fst(fst(snd(c)))), __spec_w2_nth(u, fst(snd(snd(c))))))
def __spec_eval_clause3 (u : W2) (c : __spec_Clause3) : Two :=
  __spec_eval_clause_bits(__spec_clause_signs(c), __spec_clause_tuple(u, c))
def __spec_eval_con1 (u : W2) (y : __spec_SuperAssign) (ic : __spec_IClause3) : Two :=
  __spec_band(
    __spec_eval_clause_bits(__spec_clause_signs(snd(ic)), __spec_sym8_nth(y, fst(ic))),
    __spec_beq(fst(__spec_sym8_nth(y, fst(ic))), __spec_w2_nth(u, fst(fst(snd(ic)))))
  )
def __spec_eval_con2 (u : W2) (y : __spec_SuperAssign) (ic : __spec_IClause3) : Two :=
  __spec_band(
    __spec_eval_clause_bits(__spec_clause_signs(snd(ic)), __spec_sym8_nth(y, fst(ic))),
    __spec_beq(fst(snd(__spec_sym8_nth(y, fst(ic)))), __spec_w2_nth(u, fst(fst(snd(snd(ic))))))
  )
def __spec_eval_con3 (u : W2) (y : __spec_SuperAssign) (ic : __spec_IClause3) : Two :=
  __spec_band(
    __spec_eval_clause_bits(__spec_clause_signs(snd(ic)), __spec_sym8_nth(y, fst(ic))),
    __spec_beq(snd(snd(__spec_sym8_nth(y, fst(ic)))), __spec_w2_nth(u, fst(snd(snd(snd(ic))))))
  )

theorem [IPV] __spec_def_eval3 (u : W2) (phi : __spec_CNF3) :
  eval_3cnf(u, phi) = eval_3cnf_at(|phi|, u, phi) := by { refl }
theorem [IPV] __spec_def_arity (u : W2) (y : __spec_SuperAssign) (phi : __spec_CNF3) :
  arity_red(u, y, phi) = arity_red_at(|phi|, u, y, phi) := by { refl }

theorem [IPV] __spec_1 (cap : N1) (u : W2) :
  eval_3cnf_at(cap, u, nil[__spec_IClause3]) = nil[Two] := by {
  exact eval_3cnf_at_nil(cap, u)
}
theorem [IPV] __spec_2 (cap : N1) (u : W2) (ic : __spec_IClause3) (rest : __spec_CNF3) :
  |cons(ic, rest)| <= cap ->
  eval_3cnf_at(cap, u, cons(ic, rest)) =
    cons(__spec_eval_clause3(u, snd(ic)), eval_3cnf_at(cap, u, rest)) := by {
  exact eval_3cnf_at_cons(cap, u, ic, rest)
}
theorem [IPV] __spec_3 (cap : N1) (u : W2) (y : __spec_SuperAssign) :
  arity_red_at(cap, u, y, nil[__spec_IClause3]) = nil[Two] := by {
  exact arity_red_at_nil(cap, u, y)
}
theorem [IPV] __spec_4 (cap : N1) (u : W2) (y : __spec_SuperAssign) (ic : __spec_IClause3) (rest : __spec_CNF3) :
  |cons(ic, rest)| <= cap ->
  arity_red_at(cap, u, y, cons(ic, rest)) =
    cons(__spec_eval_con1(u, y, ic),
      cons(__spec_eval_con2(u, y, ic),
        cons(__spec_eval_con3(u, y, ic), arity_red_at(cap, u, y, rest)))) := by {
  exact arity_red_at_cons(cap, u, y, ic, rest)
}
theorem [IPV] __spec_5 (u : W2) (y : __spec_SuperAssign) :
  super_consistent(u, y, nil[__spec_IClause3]) = tt := by {
  exact super_consistent_nil(u, y)
}
theorem [IPV] __spec_6 (u : W2) (y : __spec_SuperAssign) (ic : __spec_IClause3) (rest : __spec_CNF3) :
  super_consistent(u, y, cons(ic, rest)) =
    __spec_band(__spec_sym8_eq(__spec_sym8_nth(y, fst(ic)), __spec_clause_tuple(u, snd(ic))),
                super_consistent(u, y, rest)) := by {
  exact super_consistent_cons(u, y, ic, rest)
}
theorem [IPV] __spec_7 : w2_len(nil[Two]) = 0 := by { exact w2_len_nil() }
theorem [IPV] __spec_8 (b : Two) (bs : W2) : w2_len(cons(b, bs)) = succ(w2_len(bs)) := by {
  exact w2_len_cons(b, bs)
}
theorem [IPV] __spec_9 : count_ff(nil[Two]) = 0 := by { exact count_ff_nil() }
theorem [IPV] __spec_10 (b : Two) (bs : W2) :
  count_ff(cons(b, bs)) = case b { inl u => succ(count_ff(bs)) | inr u => count_ff(bs) } := by {
  exact count_ff_cons(b, bs)
}
theorem [IPV] __spec_11 (u : W2) (y : __spec_SuperAssign) (phi : __spec_CNF3) :
  w2_len(arity_red(u, y, phi)) = 3 * w2_len(eval_3cnf(u, phi)) := by {
  exact arity_red_count(u, y, phi)
}
theorem [IPV] __spec_12 (u : W2) (y : __spec_SuperAssign) (phi : __spec_CNF3) :
  count_ff(eval_3cnf(u, phi)) = 0 ->
  super_consistent(u, y, phi) = tt ->
  count_ff(arity_red(u, y, phi)) = 0 := by {
  exact arity_red_complete(u, y, phi)
}
theorem [IPV] __spec_13 (u : W2) (y : __spec_SuperAssign) (phi : __spec_CNF3) :
  count_ff(eval_3cnf(u, phi)) <= count_ff(arity_red(u, y, phi)) := by {
  exact arity_red_unsat_le(u, y, phi)
}
theorem [IPV] __spec_14 (a : N1) (b : N1) (u : W2) (y : __spec_SuperAssign) (phi : __spec_CNF3) :
  a * w2_len(eval_3cnf(u, phi)) <= b * count_ff(eval_3cnf(u, phi)) ->
  a * w2_len(arity_red(u, y, phi)) <= (3 * b) * count_ff(arity_red(u, y, phi)) := by {
  exact arity_red_gap_preserve(a, b, u, y, phi)
}
""",

    "P3": POLLY_PREAMBLE + r"""
type __spec_Sym4 := Two * Two
type __spec_WH4 := (Two * Two) * (Two * Two)
type __spec_Assign4 := List(__spec_Sym4)
type __spec_ProofWH := List(__spec_WH4)
type __spec_Con2_4 := (N1 * N1) * __spec_Sym4
type __spec_CSP2_4 := List(__spec_Con2_4)

def __spec_sym4_head (u : __spec_Assign4) : __spec_Sym4 :=
  case out(u) { inl v => (ff, ff) | inr p => fst(p) }
def __spec_sym4_tail (u : __spec_Assign4) : __spec_Assign4 :=
  case out(u) { inl v => nil[__spec_Sym4] | inr p => snd(p) }
def __spec_sym4_drop (u : __spec_Assign4) (k : N1) : __spec_Assign4 :=
  iter[__spec_Assign4](k, z => case z { inl v => u | inr r => __spec_sym4_tail(r) }, u)
def __spec_sym4_nth (u : __spec_Assign4) (idx : N1) : __spec_Sym4 :=
  __spec_sym4_head(__spec_sym4_drop(u, idx))

def __spec_wh4_head (p : __spec_ProofWH) : __spec_WH4 :=
  case out(p) { inl v => ((ff, ff), (ff, ff)) | inr q => fst(q) }
def __spec_wh4_tail (p : __spec_ProofWH) : __spec_ProofWH :=
  case out(p) { inl v => nil[__spec_WH4] | inr q => snd(q) }
def __spec_wh4_drop (p : __spec_ProofWH) (k : N1) : __spec_ProofWH :=
  iter[__spec_ProofWH](k, z => case z { inl v => p | inr r => __spec_wh4_tail(r) }, p)
def __spec_wh4_nth (p : __spec_ProofWH) (idx : N1) : __spec_WH4 :=
  __spec_wh4_head(__spec_wh4_drop(p, idx))

def __spec_wh_encode (a : __spec_Sym4) : __spec_WH4 :=
  ((ff, snd(a)), (fst(a), __spec_bxor(fst(a), snd(a))))
def __spec_wh_decode (t : __spec_WH4) : __spec_Sym4 := (fst(snd(t)), snd(fst(t)))
def __spec_wh_is_linear (t : __spec_WH4) : Two :=
  __spec_band(
    __spec_beq(fst(fst(t)), ff),
    __spec_beq(__spec_bxor(fst(snd(t)), snd(fst(t))), snd(snd(t)))
  )
def __spec_wh4_eq (a : __spec_WH4) (b : __spec_WH4) : Two :=
  __spec_band(
    __spec_band(__spec_beq(fst(fst(a)), fst(fst(b))), __spec_beq(snd(fst(a)), snd(fst(b)))),
    __spec_band(__spec_beq(fst(snd(a)), fst(snd(b))), __spec_beq(snd(snd(a)), snd(snd(b))))
  )
def __spec_eval_con2_4_vals (a : __spec_Sym4) (b : __spec_Sym4) (d : __spec_Sym4) : Two :=
  __spec_band(
    __spec_beq(__spec_bxor(fst(a), fst(b)), fst(d)),
    __spec_beq(__spec_bxor(snd(a), snd(b)), snd(d))
  )

def __spec_chk_blr0_i (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(fst(fst(__spec_wh4_nth(p, fst(fst(c))))), ff)
def __spec_chk_blr1_i (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(
    __spec_bxor(fst(snd(__spec_wh4_nth(p, fst(fst(c))))), snd(fst(__spec_wh4_nth(p, fst(fst(c)))))),
    snd(snd(__spec_wh4_nth(p, fst(fst(c)))))
  )
def __spec_chk_blr0_j (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(fst(fst(__spec_wh4_nth(p, snd(fst(c))))), ff)
def __spec_chk_blr1_j (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(
    __spec_bxor(fst(snd(__spec_wh4_nth(p, snd(fst(c))))), snd(fst(__spec_wh4_nth(p, snd(fst(c)))))),
    snd(snd(__spec_wh4_nth(p, snd(fst(c)))))
  )
def __spec_chk_xor_e1 (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(
    __spec_bxor(fst(snd(__spec_wh4_nth(p, fst(fst(c))))), fst(snd(__spec_wh4_nth(p, snd(fst(c)))))),
    fst(snd(c))
  )
def __spec_chk_xor_e12 (p : __spec_ProofWH) (c : __spec_Con2_4) : Two :=
  __spec_beq(
    __spec_bxor(snd(snd(__spec_wh4_nth(p, fst(fst(c))))), snd(snd(__spec_wh4_nth(p, snd(fst(c)))))),
    __spec_bxor(fst(snd(c)), snd(snd(c)))
  )

theorem [IPV] __spec_def_eval (u : __spec_Assign4) (phi : __spec_CSP2_4) :
  eval_2csp4(u, phi) = eval_2csp4_at(|phi|, u, phi) := by { refl }
theorem [IPV] __spec_def_eval_dec (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  eval_2csp4_dec(p, phi) = eval_2csp4_dec_at(|phi|, p, phi) := by { refl }
theorem [IPV] __spec_def_alpha (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  alpha_red(p, phi) = alpha_red_at(|phi| + |phi|, p, phi) := by { refl }

theorem [IPV] __spec_1 (cap : N1) (u : __spec_Assign4) :
  eval_2csp4_at(cap, u, nil[__spec_Con2_4]) = nil[Two] := by {
  exact eval_2csp4_at_nil(cap, u)
}
theorem [IPV] __spec_2 (cap : N1) (u : __spec_Assign4) (c : __spec_Con2_4) (rest : __spec_CSP2_4) :
  |cons(c, rest)| <= cap ->
  eval_2csp4_at(cap, u, cons(c, rest)) =
    cons(__spec_eval_con2_4_vals(__spec_sym4_nth(u, fst(fst(c))), __spec_sym4_nth(u, snd(fst(c))), snd(c)),
         eval_2csp4_at(cap, u, rest)) := by {
  exact eval_2csp4_at_cons(cap, u, c, rest)
}
theorem [IPV] __spec_3 (cap : N1) (p : __spec_ProofWH) :
  eval_2csp4_dec_at(cap, p, nil[__spec_Con2_4]) = nil[Two] := by {
  exact eval_2csp4_dec_at_nil(cap, p)
}
theorem [IPV] __spec_4 (cap : N1) (p : __spec_ProofWH) (c : __spec_Con2_4) (rest : __spec_CSP2_4) :
  |cons(c, rest)| <= cap ->
  eval_2csp4_dec_at(cap, p, cons(c, rest)) =
    cons(__spec_eval_con2_4_vals(
           __spec_wh_decode(__spec_wh4_nth(p, fst(fst(c)))),
           __spec_wh_decode(__spec_wh4_nth(p, snd(fst(c)))),
           snd(c)),
         eval_2csp4_dec_at(cap, p, rest)) := by {
  exact eval_2csp4_dec_at_cons(cap, p, c, rest)
}
theorem [IPV] __spec_5 (cap : N1) (p : __spec_ProofWH) :
  alpha_red_at(cap, p, nil[__spec_Con2_4]) = nil[Two] := by {
  exact alpha_red_at_nil(cap, p)
}
theorem [IPV] __spec_6 (cap : N1) (p : __spec_ProofWH) (c : __spec_Con2_4) (rest : __spec_CSP2_4) :
  |cons(c, rest)| + |cons(c, rest)| <= cap ->
  alpha_red_at(cap, p, cons(c, rest)) =
    cons(__spec_chk_blr0_i(p, c),
      cons(__spec_chk_blr1_i(p, c),
        cons(__spec_chk_blr0_j(p, c),
          cons(__spec_chk_blr1_j(p, c),
            cons(__spec_chk_xor_e1(p, c),
              cons(__spec_chk_xor_e12(p, c), alpha_red_at(cap, p, rest))))))) := by {
  exact alpha_red_at_cons(cap, p, c, rest)
}
theorem [IPV] __spec_7 (u : __spec_Assign4) (p : __spec_ProofWH) :
  wh_consistent(u, p, nil[__spec_Con2_4]) = tt := by {
  exact wh_consistent_nil(u, p)
}
theorem [IPV] __spec_8 (u : __spec_Assign4) (p : __spec_ProofWH) (c : __spec_Con2_4) (rest : __spec_CSP2_4) :
  wh_consistent(u, p, cons(c, rest)) =
    __spec_band(
      __spec_band(
        __spec_wh4_eq(__spec_wh4_nth(p, fst(fst(c))), __spec_wh_encode(__spec_sym4_nth(u, fst(fst(c))))),
        __spec_wh4_eq(__spec_wh4_nth(p, snd(fst(c))), __spec_wh_encode(__spec_sym4_nth(u, snd(fst(c)))))
      ),
      wh_consistent(u, p, rest)
    ) := by {
  exact wh_consistent_cons(u, p, c, rest)
}
theorem [IPV] __spec_9 : w2_len(nil[Two]) = 0 := by { exact w2_len_nil() }
theorem [IPV] __spec_10 (b : Two) (bs : W2) : w2_len(cons(b, bs)) = succ(w2_len(bs)) := by {
  exact w2_len_cons(b, bs)
}
theorem [IPV] __spec_11 : count_ff(nil[Two]) = 0 := by { exact count_ff_nil() }
theorem [IPV] __spec_12 (b : Two) (bs : W2) :
  count_ff(cons(b, bs)) = case b { inl u => succ(count_ff(bs)) | inr u => count_ff(bs) } := by {
  exact count_ff_cons(b, bs)
}
theorem [IPV] __spec_13 (t : __spec_WH4) :
  (__spec_wh_is_linear(t) = tt -> t = __spec_wh_encode(__spec_wh_decode(t))) /\
  (t = __spec_wh_encode(__spec_wh_decode(t)) -> __spec_wh_is_linear(t) = tt) := by {
  exact wh_blr_iff_codeword(t)
}
theorem [IPV] __spec_14 (u : __spec_Assign4) (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  w2_len(alpha_red(p, phi)) = 6 * w2_len(eval_2csp4(u, phi)) := by {
  exact alpha_red_count(u, p, phi)
}
theorem [IPV] __spec_15 (u : __spec_Assign4) (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  count_ff(eval_2csp4(u, phi)) = 0 ->
  wh_consistent(u, p, phi) = tt ->
  count_ff(alpha_red(p, phi)) = 0 := by {
  exact alpha_red_complete(u, p, phi)
}
theorem [IPV] __spec_16 (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  count_ff(eval_2csp4_dec(p, phi)) <= count_ff(alpha_red(p, phi)) := by {
  exact alpha_red_unsat_le(p, phi)
}
theorem [IPV] __spec_17 (a : N1) (b : N1) (u : __spec_Assign4) (p : __spec_ProofWH) (phi : __spec_CSP2_4) :
  a * w2_len(eval_2csp4(u, phi)) <= b * count_ff(eval_2csp4_dec(p, phi)) ->
  a * w2_len(alpha_red(p, phi)) <= (6 * b) * count_ff(alpha_red(p, phi)) := by {
  exact alpha_red_gap_preserve(a, b, u, p, phi)
}
""",

    "P4": POLLY_PREAMBLE + """
theorem [IPV] __spec_def_sum_sq (vs : List(N1)) :
  sum_sq_vals(vs) = sum_sq_at(sum_vals(vs) * sum_vals(vs), vs) := by { refl }

theorem [IPV] __spec_1 : sum_vals(nil[N1]) = 0 := by { exact sum_vals_nil() }
theorem [IPV] __spec_2 (v : N1) (rest : List(N1)) :
  sum_vals(cons(v, rest)) = v + sum_vals(rest) := by {
  exact sum_vals_cons(v, rest)
}
theorem [IPV] __spec_3 : count_pos(nil[N1]) = 0 := by { exact count_pos_nil() }
theorem [IPV] __spec_4 (v : N1) (rest : List(N1)) :
  count_pos(cons(v, rest)) = case out(v) { inl u => count_pos(rest) | inr k => succ(count_pos(rest)) } := by {
  exact count_pos_cons(v, rest)
}
theorem [IPV] __spec_5 (cap : N1) : sum_sq_at(cap, nil[N1]) = 0 := by {
  exact sum_sq_at_nil(cap)
}
theorem [IPV] __spec_6 (cap : N1) (v : N1) (rest : List(N1)) :
  sum_vals(cons(v, rest)) * sum_vals(cons(v, rest)) <= cap ->
  sum_sq_at(cap, cons(v, rest)) = (v * v) + sum_sq_at(cap, rest) := by {
  exact sum_sq_at_cons(cap, v, rest)
}
theorem [IPV] __spec_7 (a : N1) (b : N1) :
  (a * b) + (a * b) <= (a * a) + (b * b) := by {
  exact two_ab_le_sq_add_sq(a, b)
}
theorem [IPV] __spec_8 (vs : List(N1)) :
  sum_vals(vs) * sum_vals(vs) <= count_pos(vs) * sum_sq_vals(vs) := by {
  exact paley_zygmund_second_moment(vs)
}
theorem [IPV] __spec_9 (vs : List(N1)) (k : N1) :
  sum_sq_vals(vs) <= k * sum_vals(vs) ->
  sum_vals(vs) <= k * count_pos(vs) := by {
  exact dinur_walk_amplification(vs, k)
}
""",

    "P5": POLLY_PREAMBLE + """
theorem [IPV] __spec_1 (cap : N1) (u0 : N1) :
  u0 <= cap -> amp_unsat_at(cap, u0, 0) = u0 := by {
  exact amp_unsat_at_zero(cap, u0)
}
theorem [IPV] __spec_2 (cap : N1) (u0 : N1) (k : N1) :
  amp_unsat_at(cap, u0, k) + amp_unsat_at(cap, u0, k) <= cap ->
  amp_unsat_at(cap, u0, succ(k)) = amp_unsat_at(cap, u0, k) + amp_unsat_at(cap, u0, k) := by {
  exact amp_unsat_at_succ(cap, u0, k)
}
theorem [IPV] __spec_3 (cap : N1) (k : N1) :
  amp_unsat_at(cap, 0, k) = 0 := by {
  exact cl_amp_completeness(cap, k)
}
theorem [IPV] __spec_4 (cap : N1) (u0 : N1) (k : N1) :
  succ(0) <= u0 ->
  u0 <= cap ->
  (forall (j : N1 <= k), succ(j) <= k ->
    amp_unsat_at(cap, u0, j) + amp_unsat_at(cap, u0, j) <= cap) ->
  amp_unsat_at(cap, succ(0), k) * u0 = amp_unsat_at(cap, u0, k) := by {
  exact cl_amp_linear_factor(cap, u0, k)
}
theorem [IPV] __spec_5 (cap : N1) (m0 : N1) (u0 : N1) (k : N1) :
  succ(0) <= u0 ->
  u0 <= cap ->
  (forall (j : N1 <= k), succ(j) <= k ->
    amp_unsat_at(cap, u0, j) + amp_unsat_at(cap, u0, j) <= cap) ->
  m0 <= 3 * amp_unsat_at(cap, succ(0), k) ->
  m0 <= 3 * amp_unsat_at(cap, u0, k) := by {
  exact pcp_log_rounds_reach_cap(cap, m0, u0, k)
}
theorem [IPV] __spec_6 (acc : N1) (unsat : N1) (m : N1) :
  acc + unsat = m ->
  m <= 3 * unsat ->
  (acc * acc) + (acc * acc) <= m * m := by {
  exact pcp_rep2_soundness_half(acc, unsat, m)
}
theorem [PV] __spec_7 (cap : N1) (k : N1) (target : N1) :
  exists (u_wit : N1), forall (u : N1),
    amp_unsat_at(cap, u, k) = target -> amp_unsat_at(cap, u_wit, k) = target := by {
  exact pcp_gap_target_kpt(cap, k, target)
}
""",
}

ROCQ_PREAMBLE = """From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
From Trial Require Solution.

Definition __spec_fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __spec_fp_pv  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition __spec_bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __spec_band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __spec_bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __spec_bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__spec_bnot b)).
Definition __spec_beq  (a b : tm) : tm := TmCase a (tm_shift (__spec_bnot b)) (tm_shift b).

Definition __spec_list_head (elt : ty) (dflt xs : tm) : tm :=
  TmCase (TmOut xs) (tm_shift dflt) (TmFst (TmVar 0)).
Definition __spec_list_tail (elt : ty) (xs : tm) : tm :=
  TmCase (TmOut xs) (TmNil elt) (TmSnd (TmVar 0)).
Definition __spec_list_drop (elt : ty) (xs k : tm) : tm :=
  TmIter FN1 (TyList elt) k
    (TmCase (TmVar 0) (tm_shift (tm_shift xs)) (__spec_list_tail elt (TmVar 0)))
    xs.
Definition __spec_list_nth (elt : ty) (dflt xs idx : tm) : tm :=
  __spec_list_head elt dflt (__spec_list_drop elt xs idx).
Definition __spec_w2_nth (w idx : tm) : tm := __spec_list_nth TyTwo TmFF w idx.
"""

ROCQ_SPEC = {
    "P1": ROCQ_PREAMBLE + """
Definition __spec_TyTbl2 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition __spec_TyCoin2 : ty := TyProd (TyProd TyN1 TyN1) __spec_TyTbl2.
Definition __spec_TyPCPVerifier : ty := TyList __spec_TyCoin2.

Definition __spec_eval_tbl2 (tbl b1 b2 : tm) : tm :=
  TmCase b1
    (TmCase (tm_shift b2)
      (TmFst (TmFst (tm_shift (tm_shift tbl))))
      (TmSnd (TmFst (tm_shift (tm_shift tbl)))))
    (TmCase (tm_shift b2)
      (TmFst (TmSnd (tm_shift (tm_shift tbl))))
      (TmSnd (TmSnd (tm_shift (tm_shift tbl))))).

Definition __spec_eval_coin (pi c : tm) : tm :=
  __spec_eval_tbl2 (TmSnd c)
    (__spec_w2_nth pi (TmFst (TmFst c)))
    (__spec_w2_nth pi (TmSnd (TmFst c))).

Definition __spec_sample_coin : tm :=
  TmPair (TmPair TmZeroN1 (TmSucc TmZeroN1)) (TmPair (TmPair TmTT TmFF) (TmPair TmFF TmTT)).
Definition __spec_sample_v : tm :=
  TmCons __spec_TyCoin2 __spec_sample_coin (TmNil __spec_TyCoin2).
Definition __spec_sample_w : tm := TmCons TyTwo TmTT (TmNil TyTwo).

Lemma __spec_def_extract :
  Solution.extract_transcript (TmVar 0) (TmVar 1) =
  Solution.extract_transcript_at (TmNorm (TmVar 1)) (TmVar 0) (TmVar 1).
Proof. reflexivity. Qed.

Lemma __spec_def_coin_count :
  Solution.coin_count (TmVar 0) =
  Solution.coin_count_at (TmNorm (TmVar 0)) (TmVar 0).
Proof. reflexivity. Qed.

Lemma __spec_subst_extract_transcript_at :
  tm_subst (scons (TmNat 30) (scons __spec_sample_w (scons __spec_sample_v TmVar)))
    (Solution.extract_transcript_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.extract_transcript_at (TmNat 30) __spec_sample_w __spec_sample_v.
Proof. reflexivity. Qed.

Lemma __spec_subst_extract_transcript :
  tm_subst (scons __spec_sample_w (scons __spec_sample_v TmVar))
    (Solution.extract_transcript (TmVar 0) (TmVar 1)) =
  Solution.extract_transcript __spec_sample_w __spec_sample_v.
Proof. reflexivity. Qed.

Lemma __spec_subst_coin_count_at :
  tm_subst (scons (TmNat 30) (scons __spec_sample_v TmVar))
    (Solution.coin_count_at (TmVar 0) (TmVar 1)) =
  Solution.coin_count_at (TmNat 30) __spec_sample_v.
Proof. reflexivity. Qed.

Lemma __spec_subst_coin_count :
  tm_subst (scons __spec_sample_v TmVar) (Solution.coin_count (TmVar 0)) =
  Solution.coin_count __spec_sample_v.
Proof. reflexivity. Qed.

Lemma __spec_subst_check_transcript :
  tm_subst (scons __spec_sample_w TmVar) (Solution.check_transcript (TmVar 0)) =
  Solution.check_transcript __spec_sample_w.
Proof. reflexivity. Qed.

Lemma __spec_subst_w2_len :
  tm_subst (scons __spec_sample_w TmVar) (Solution.w2_len (TmVar 0)) =
  Solution.w2_len __spec_sample_w.
Proof. reflexivity. Qed.

Lemma __spec_subst_count_tt :
  tm_subst (scons __spec_sample_w TmVar) (Solution.count_tt (TmVar 0)) =
  Solution.count_tt __spec_sample_w.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1; TyW2]
    (FmEq TyW2 (Solution.extract_transcript_at (TmVar 0) (TmVar 1) (TmNil __spec_TyCoin2)) (TmNil TyTwo)) :=
  Solution.extract_transcript_at_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyW2; __spec_TyCoin2; __spec_TyPCPVerifier]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyCoin2 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (Solution.extract_transcript_at (TmVar 0) (TmVar 1) (TmCons __spec_TyCoin2 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo (__spec_eval_coin (TmVar 1) (TmVar 2)) (Solution.extract_transcript_at (TmVar 0) (TmVar 1) (TmVar 3))))) :=
  Solution.extract_transcript_at_cons.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyN1]
    (FmEq TyN1 (Solution.coin_count_at (TmVar 0) (TmNil __spec_TyCoin2)) TmZeroN1) :=
  Solution.coin_count_at_nil.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyCoin2; __spec_TyPCPVerifier]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2))) (TmVar 0))
      (FmEq TyN1
        (Solution.coin_count_at (TmVar 0) (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2)))
        (TmSucc (Solution.coin_count_at (TmVar 0) (TmVar 2))))) :=
  Solution.coin_count_at_cons.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [] (FmEq TyTwo (Solution.check_transcript (TmNil TyTwo)) TmTT) :=
  Solution.check_transcript_nil.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyTwo
      (Solution.check_transcript (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (__spec_band (TmVar 0) (Solution.check_transcript (TmVar 1)))) :=
  Solution.check_transcript_cons.

Definition __spec_7 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.w2_len (TmNil TyTwo)) TmZeroN1) :=
  Solution.w2_len_nil.

Definition __spec_8 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.w2_len (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmSucc (Solution.w2_len (TmVar 1)))) :=
  Solution.w2_len_cons.

Definition __spec_9 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.count_tt (TmNil TyTwo)) TmZeroN1) :=
  Solution.count_tt_nil.

Definition __spec_10 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.count_tt (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0) (tm_shift (Solution.count_tt (TmVar 1))) (TmSucc (tm_shift (Solution.count_tt (TmVar 1)))))) :=
  Solution.count_tt_cons.

Definition __spec_11 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TyPCPVerifier]
    (FmEq TyN1
      (Solution.w2_len (Solution.extract_transcript (TmVar 0) (TmVar 1)))
      (Solution.coin_count (TmVar 1))) :=
  Solution.transcript_len.

Definition __spec_12 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TyPCPVerifier]
    (FmSub TyN1 TyN1
      (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmVar 1)))
      (Solution.coin_count (TmVar 1))) :=
  Solution.accept_le_coins.

Definition __spec_13 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TyPCPVerifier]
    (FmAnd
      (FmImp
        (FmEq TyTwo (Solution.check_transcript (Solution.extract_transcript (TmVar 0) (TmVar 1))) TmTT)
        (FmEq TyN1 (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmVar 1))) (Solution.coin_count (TmVar 1))))
      (FmImp
        (FmEq TyN1 (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmVar 1))) (Solution.coin_count (TmVar 1)))
        (FmEq TyTwo (Solution.check_transcript (Solution.extract_transcript (TmVar 0) (TmVar 1))) TmTT))) :=
  Solution.transcript_accepts_iff.

Definition __spec_14 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TyCoin2; __spec_TyPCPVerifier]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd
          (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2))))
          (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2)))))
        (Solution.coin_count (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2))))
      (FmNot
        (FmEq TyTwo
          (Solution.check_transcript (Solution.extract_transcript (TmVar 0) (TmCons __spec_TyCoin2 (TmVar 1) (TmVar 2))))
          TmTT))) :=
  Solution.pcp_soundness_rejects_np.

Definition __spec_15 :
  fp_prv __spec_fp_pv [__spec_TyPCPVerifier]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1
            (Solution.count_tt (Solution.extract_transcript (TmVar 0) (TmVar 2)))
            (Solution.coin_count (TmVar 2)))
          (FmAnd
            (FmEq TyN1 (Solution.w2_len (TmVar 1)) (Solution.coin_count (TmVar 2)))
            (FmEq TyTwo (Solution.check_transcript (TmVar 1)) TmTT))))) :=
  Solution.pcp_np_witness_kpt.

Definition __spec_all :=
  (__spec_def_extract, __spec_def_coin_count,
   __spec_subst_extract_transcript_at, __spec_subst_extract_transcript,
   __spec_subst_coin_count_at, __spec_subst_coin_count,
   __spec_subst_check_transcript, __spec_subst_w2_len, __spec_subst_count_tt,
   __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6, __spec_7, __spec_8,
   __spec_9, __spec_10, __spec_11, __spec_12, __spec_13, __spec_14, __spec_15).
Print Assumptions __spec_all.
""",

    "P2": ROCQ_PREAMBLE + """
Definition __spec_TyLit : ty := TyProd TyN1 TyTwo.
Definition __spec_TyClause3 : ty := TyProd __spec_TyLit (TyProd __spec_TyLit __spec_TyLit).
Definition __spec_TyIClause3 : ty := TyProd TyN1 __spec_TyClause3.
Definition __spec_TyCNF3 : ty := TyList __spec_TyIClause3.
Definition __spec_TySym8 : ty := TyProd TyTwo (TyProd TyTwo TyTwo).
Definition __spec_TySuperAssign : ty := TyList __spec_TySym8.

Definition __spec_sym8_nth (y idx : tm) : tm :=
  __spec_list_nth __spec_TySym8 (TmPair TmFF (TmPair TmFF TmFF)) y idx.

Definition __spec_sym8_eq (a b : tm) : tm :=
  __spec_band
    (__spec_beq (TmFst a) (TmFst b))
    (__spec_band
      (__spec_beq (TmFst (TmSnd a)) (TmFst (TmSnd b)))
      (__spec_beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).

Definition __spec_eval_clause_bits (signs vals : tm) : tm :=
  __spec_bor
    (__spec_beq (TmFst vals) (TmFst signs))
    (__spec_bor
      (__spec_beq (TmFst (TmSnd vals)) (TmFst (TmSnd signs)))
      (__spec_beq (TmSnd (TmSnd vals)) (TmSnd (TmSnd signs)))).

Definition __spec_clause_signs (c : tm) : tm :=
  TmPair (TmSnd (TmFst c)) (TmPair (TmSnd (TmFst (TmSnd c))) (TmSnd (TmSnd (TmSnd c)))).

Definition __spec_clause_tuple (u c : tm) : tm :=
  TmPair (__spec_w2_nth u (TmFst (TmFst c)))
    (TmPair (__spec_w2_nth u (TmFst (TmFst (TmSnd c))))
            (__spec_w2_nth u (TmFst (TmSnd (TmSnd c))))).

Definition __spec_eval_clause3 (u c : tm) : tm :=
  __spec_eval_clause_bits (__spec_clause_signs c) (__spec_clause_tuple u c).

Definition __spec_eval_con1 (u y ic : tm) : tm :=
  __spec_band
    (__spec_eval_clause_bits (__spec_clause_signs (TmSnd ic)) (__spec_sym8_nth y (TmFst ic)))
    (__spec_beq (TmFst (__spec_sym8_nth y (TmFst ic))) (__spec_w2_nth u (TmFst (TmFst (TmSnd ic))))).

Definition __spec_eval_con2 (u y ic : tm) : tm :=
  __spec_band
    (__spec_eval_clause_bits (__spec_clause_signs (TmSnd ic)) (__spec_sym8_nth y (TmFst ic)))
    (__spec_beq (TmFst (TmSnd (__spec_sym8_nth y (TmFst ic)))) (__spec_w2_nth u (TmFst (TmFst (TmSnd (TmSnd ic)))))).

Definition __spec_eval_con3 (u y ic : tm) : tm :=
  __spec_band
    (__spec_eval_clause_bits (__spec_clause_signs (TmSnd ic)) (__spec_sym8_nth y (TmFst ic)))
    (__spec_beq (TmSnd (TmSnd (__spec_sym8_nth y (TmFst ic)))) (__spec_w2_nth u (TmFst (TmSnd (TmSnd (TmSnd ic)))))).

Definition __spec_sample_lit : tm := TmPair TmZeroN1 TmTT.
Definition __spec_sample_ic : tm :=
  TmPair TmZeroN1 (TmPair __spec_sample_lit (TmPair __spec_sample_lit __spec_sample_lit)).
Definition __spec_sample_u : tm := TmCons TyTwo TmTT (TmNil TyTwo).
Definition __spec_sample_y : tm :=
  TmCons __spec_TySym8 (TmPair TmTT (TmPair TmFF TmTT)) (TmNil __spec_TySym8).
Definition __spec_sample_phi : tm :=
  TmCons __spec_TyIClause3 __spec_sample_ic (TmNil __spec_TyIClause3).

Lemma __spec_def_eval3 :
  Solution.eval_3cnf (TmVar 0) (TmVar 1) =
  Solution.eval_3cnf_at (TmNorm (TmVar 1)) (TmVar 0) (TmVar 1).
Proof. reflexivity. Qed.

Lemma __spec_def_arity :
  Solution.arity_red (TmVar 0) (TmVar 1) (TmVar 2) =
  Solution.arity_red_at (TmNorm (TmVar 2)) (TmVar 0) (TmVar 1) (TmVar 2).
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_3cnf_at :
  tm_subst (scons (TmNat 40) (scons __spec_sample_u (scons __spec_sample_phi TmVar)))
    (Solution.eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.eval_3cnf_at (TmNat 40) __spec_sample_u __spec_sample_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_3cnf :
  tm_subst (scons __spec_sample_u (scons __spec_sample_phi TmVar))
    (Solution.eval_3cnf (TmVar 0) (TmVar 1)) =
  Solution.eval_3cnf __spec_sample_u __spec_sample_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_arity_red_at :
  tm_subst (scons (TmNat 40) (scons __spec_sample_u (scons __spec_sample_y (scons __spec_sample_phi TmVar))))
    (Solution.arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 3)) =
  Solution.arity_red_at (TmNat 40) __spec_sample_u __spec_sample_y __spec_sample_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_arity_red :
  tm_subst (scons __spec_sample_u (scons __spec_sample_y (scons __spec_sample_phi TmVar)))
    (Solution.arity_red (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.arity_red __spec_sample_u __spec_sample_y __spec_sample_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_super_consistent :
  tm_subst (scons __spec_sample_u (scons __spec_sample_y (scons __spec_sample_phi TmVar)))
    (Solution.super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.super_consistent __spec_sample_u __spec_sample_y __spec_sample_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_w2_len :
  tm_subst (scons __spec_sample_u TmVar) (Solution.w2_len (TmVar 0)) =
  Solution.w2_len __spec_sample_u.
Proof. reflexivity. Qed.

Lemma __spec_subst_count_ff :
  tm_subst (scons __spec_sample_u TmVar) (Solution.count_ff (TmVar 0)) =
  Solution.count_ff __spec_sample_u.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1; TyW2]
    (FmEq TyW2 (Solution.eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil __spec_TyIClause3)) (TmNil TyTwo)) :=
  Solution.eval_3cnf_at_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyW2; __spec_TyIClause3; __spec_TyCNF3]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyIClause3 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (Solution.eval_3cnf_at (TmVar 0) (TmVar 1) (TmCons __spec_TyIClause3 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo (__spec_eval_clause3 (TmVar 1) (TmSnd (TmVar 2)))
          (Solution.eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 3))))) :=
  Solution.eval_3cnf_at_cons.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyN1; TyW2; __spec_TySuperAssign]
    (FmEq TyW2 (Solution.arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil __spec_TyIClause3)) (TmNil TyTwo)) :=
  Solution.arity_red_at_nil.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; TyW2; __spec_TySuperAssign; __spec_TyIClause3; __spec_TyCNF3]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyIClause3 (TmVar 3) (TmVar 4))) (TmVar 0))
      (FmEq TyW2
        (Solution.arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmCons __spec_TyIClause3 (TmVar 3) (TmVar 4)))
        (TmCons TyTwo (__spec_eval_con1 (TmVar 1) (TmVar 2) (TmVar 3))
          (TmCons TyTwo (__spec_eval_con2 (TmVar 1) (TmVar 2) (TmVar 3))
            (TmCons TyTwo (__spec_eval_con3 (TmVar 1) (TmVar 2) (TmVar 3))
              (Solution.arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 4))))))) :=
  Solution.arity_red_at_cons.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TySuperAssign]
    (FmEq TyTwo (Solution.super_consistent (TmVar 0) (TmVar 1) (TmNil __spec_TyIClause3)) TmTT) :=
  Solution.super_consistent_nil.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TySuperAssign; __spec_TyIClause3; __spec_TyCNF3]
    (FmEq TyTwo
      (Solution.super_consistent (TmVar 0) (TmVar 1) (TmCons __spec_TyIClause3 (TmVar 2) (TmVar 3)))
      (__spec_band
        (__spec_sym8_eq (__spec_sym8_nth (TmVar 1) (TmFst (TmVar 2))) (__spec_clause_tuple (TmVar 0) (TmSnd (TmVar 2))))
        (Solution.super_consistent (TmVar 0) (TmVar 1) (TmVar 3)))) :=
  Solution.super_consistent_cons.

Definition __spec_7 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.w2_len (TmNil TyTwo)) TmZeroN1) :=
  Solution.w2_len_nil.

Definition __spec_8 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (Solution.w2_len (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmSucc (Solution.w2_len (TmVar 1)))) :=
  Solution.w2_len_cons.

Definition __spec_9 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.count_ff (TmNil TyTwo)) TmZeroN1) :=
  Solution.count_ff_nil.

Definition __spec_10 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.count_ff (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0) (TmSucc (tm_shift (Solution.count_ff (TmVar 1)))) (tm_shift (Solution.count_ff (TmVar 1))))) :=
  Solution.count_ff_cons.

Definition __spec_11 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TySuperAssign; __spec_TyCNF3]
    (FmEq TyN1
      (Solution.w2_len (Solution.arity_red (TmVar 0) (TmVar 1) (TmVar 2)))
      (TmMul (TmNat 3) (Solution.w2_len (Solution.eval_3cnf (TmVar 0) (TmVar 2))))) :=
  Solution.arity_red_count.

Definition __spec_12 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TySuperAssign; __spec_TyCNF3]
    (FmImp
      (FmEq TyN1 (Solution.count_ff (Solution.eval_3cnf (TmVar 0) (TmVar 2))) TmZeroN1)
      (FmImp
        (FmEq TyTwo (Solution.super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
        (FmEq TyN1 (Solution.count_ff (Solution.arity_red (TmVar 0) (TmVar 1) (TmVar 2))) TmZeroN1))) :=
  Solution.arity_red_complete.

Definition __spec_13 :
  fp_prv __spec_fp_ipv [TyW2; __spec_TySuperAssign; __spec_TyCNF3]
    (FmSub TyN1 TyN1
      (Solution.count_ff (Solution.eval_3cnf (TmVar 0) (TmVar 2)))
      (Solution.count_ff (Solution.arity_red (TmVar 0) (TmVar 1) (TmVar 2)))) :=
  Solution.arity_red_unsat_le.

Definition __spec_14 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyW2; __spec_TySuperAssign; __spec_TyCNF3]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (Solution.w2_len (Solution.eval_3cnf (TmVar 2) (TmVar 4))))
        (TmMul (TmVar 1) (Solution.count_ff (Solution.eval_3cnf (TmVar 2) (TmVar 4)))))
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (Solution.w2_len (Solution.arity_red (TmVar 2) (TmVar 3) (TmVar 4))))
        (TmMul (TmMul (TmNat 3) (TmVar 1))
          (Solution.count_ff (Solution.arity_red (TmVar 2) (TmVar 3) (TmVar 4)))))) :=
  Solution.arity_red_gap_preserve.

Definition __spec_all :=
  (__spec_def_eval3, __spec_def_arity,
   __spec_subst_eval_3cnf_at, __spec_subst_eval_3cnf,
   __spec_subst_arity_red_at, __spec_subst_arity_red,
   __spec_subst_super_consistent, __spec_subst_w2_len, __spec_subst_count_ff,
   __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6, __spec_7,
   __spec_8, __spec_9, __spec_10, __spec_11, __spec_12, __spec_13, __spec_14).
Print Assumptions __spec_all.
""",

    "P3": ROCQ_PREAMBLE + """
Definition __spec_TySym4 : ty := TyProd TyTwo TyTwo.
Definition __spec_TyWH4 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition __spec_TyAssign4 : ty := TyList __spec_TySym4.
Definition __spec_TyProofWH : ty := TyList __spec_TyWH4.
Definition __spec_TyCon2_4 : ty := TyProd (TyProd TyN1 TyN1) __spec_TySym4.
Definition __spec_TyCSP2_4 : ty := TyList __spec_TyCon2_4.

Definition __spec_sym4_nth (u idx : tm) : tm :=
  __spec_list_nth __spec_TySym4 (TmPair TmFF TmFF) u idx.
Definition __spec_wh4_nth (p idx : tm) : tm :=
  __spec_list_nth __spec_TyWH4 (TmPair (TmPair TmFF TmFF) (TmPair TmFF TmFF)) p idx.

Definition __spec_wh_encode (a : tm) : tm :=
  TmPair (TmPair TmFF (TmSnd a)) (TmPair (TmFst a) (__spec_bxor (TmFst a) (TmSnd a))).
Definition __spec_wh_decode (t : tm) : tm :=
  TmPair (TmFst (TmSnd t)) (TmSnd (TmFst t)).
Definition __spec_wh_is_linear (t : tm) : tm :=
  __spec_band
    (__spec_beq (TmFst (TmFst t)) TmFF)
    (__spec_beq (__spec_bxor (TmFst (TmSnd t)) (TmSnd (TmFst t))) (TmSnd (TmSnd t))).

Definition __spec_wh4_eq (a b : tm) : tm :=
  __spec_band
    (__spec_band (__spec_beq (TmFst (TmFst a)) (TmFst (TmFst b)))
                 (__spec_beq (TmSnd (TmFst a)) (TmSnd (TmFst b))))
    (__spec_band (__spec_beq (TmFst (TmSnd a)) (TmFst (TmSnd b)))
                 (__spec_beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).

Definition __spec_eval_con2_4_vals (a b d : tm) : tm :=
  __spec_band
    (__spec_beq (__spec_bxor (TmFst a) (TmFst b)) (TmFst d))
    (__spec_beq (__spec_bxor (TmSnd a) (TmSnd b)) (TmSnd d)).

Definition __spec_chk_blr0_i (p c : tm) : tm :=
  __spec_beq (TmFst (TmFst (__spec_wh4_nth p (TmFst (TmFst c))))) TmFF.
Definition __spec_chk_blr1_i (p c : tm) : tm :=
  __spec_beq
    (__spec_bxor (TmFst (TmSnd (__spec_wh4_nth p (TmFst (TmFst c)))))
                 (TmSnd (TmFst (__spec_wh4_nth p (TmFst (TmFst c))))))
    (TmSnd (TmSnd (__spec_wh4_nth p (TmFst (TmFst c))))).
Definition __spec_chk_blr0_j (p c : tm) : tm :=
  __spec_beq (TmFst (TmFst (__spec_wh4_nth p (TmSnd (TmFst c))))) TmFF.
Definition __spec_chk_blr1_j (p c : tm) : tm :=
  __spec_beq
    (__spec_bxor (TmFst (TmSnd (__spec_wh4_nth p (TmSnd (TmFst c)))))
                 (TmSnd (TmFst (__spec_wh4_nth p (TmSnd (TmFst c))))))
    (TmSnd (TmSnd (__spec_wh4_nth p (TmSnd (TmFst c))))).
Definition __spec_chk_xor_e1 (p c : tm) : tm :=
  __spec_beq
    (__spec_bxor (TmFst (TmSnd (__spec_wh4_nth p (TmFst (TmFst c)))))
                 (TmFst (TmSnd (__spec_wh4_nth p (TmSnd (TmFst c))))))
    (TmFst (TmSnd c)).
Definition __spec_chk_xor_e12 (p c : tm) : tm :=
  __spec_beq
    (__spec_bxor (TmSnd (TmSnd (__spec_wh4_nth p (TmFst (TmFst c)))))
                 (TmSnd (TmSnd (__spec_wh4_nth p (TmSnd (TmFst c))))))
    (__spec_bxor (TmFst (TmSnd c)) (TmSnd (TmSnd c))).

Definition __spec_s_u : tm := TmCons __spec_TySym4 (TmPair TmTT TmFF) (TmNil __spec_TySym4).
Definition __spec_s_p : tm :=
  TmCons __spec_TyWH4 (__spec_wh_encode (TmPair TmTT TmFF)) (TmNil __spec_TyWH4).
Definition __spec_s_c : tm := TmPair (TmPair TmZeroN1 (TmSucc TmZeroN1)) (TmPair TmTT TmFF).
Definition __spec_s_phi : tm := TmCons __spec_TyCon2_4 __spec_s_c (TmNil __spec_TyCon2_4).
Definition __spec_s_w : tm := TmCons TyTwo TmTT (TmNil TyTwo).

Lemma __spec_def_eval :
  Solution.eval_2csp4 (TmVar 0) (TmVar 1) =
  Solution.eval_2csp4_at (TmNorm (TmVar 1)) (TmVar 0) (TmVar 1).
Proof. reflexivity. Qed.

Lemma __spec_def_eval_dec :
  Solution.eval_2csp4_dec (TmVar 0) (TmVar 1) =
  Solution.eval_2csp4_dec_at (TmNorm (TmVar 1)) (TmVar 0) (TmVar 1).
Proof. reflexivity. Qed.

Lemma __spec_def_alpha :
  Solution.alpha_red (TmVar 0) (TmVar 1) =
  Solution.alpha_red_at (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 1))) (TmVar 0) (TmVar 1).
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_2csp4_at :
  tm_subst (scons (TmNat 30) (scons __spec_s_u (scons __spec_s_phi TmVar)))
    (Solution.eval_2csp4_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.eval_2csp4_at (TmNat 30) __spec_s_u __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_2csp4 :
  tm_subst (scons __spec_s_u (scons __spec_s_phi TmVar))
    (Solution.eval_2csp4 (TmVar 0) (TmVar 1)) =
  Solution.eval_2csp4 __spec_s_u __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_2csp4_dec_at :
  tm_subst (scons (TmNat 30) (scons __spec_s_p (scons __spec_s_phi TmVar)))
    (Solution.eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.eval_2csp4_dec_at (TmNat 30) __spec_s_p __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_eval_2csp4_dec :
  tm_subst (scons __spec_s_p (scons __spec_s_phi TmVar))
    (Solution.eval_2csp4_dec (TmVar 0) (TmVar 1)) =
  Solution.eval_2csp4_dec __spec_s_p __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_alpha_red_at :
  tm_subst (scons (TmNat 60) (scons __spec_s_p (scons __spec_s_phi TmVar)))
    (Solution.alpha_red_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.alpha_red_at (TmNat 60) __spec_s_p __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_alpha_red :
  tm_subst (scons __spec_s_p (scons __spec_s_phi TmVar))
    (Solution.alpha_red (TmVar 0) (TmVar 1)) =
  Solution.alpha_red __spec_s_p __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_wh_consistent :
  tm_subst (scons __spec_s_u (scons __spec_s_p (scons __spec_s_phi TmVar)))
    (Solution.wh_consistent (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.wh_consistent __spec_s_u __spec_s_p __spec_s_phi.
Proof. reflexivity. Qed.

Lemma __spec_subst_w2_len :
  tm_subst (scons __spec_s_w TmVar) (Solution.w2_len (TmVar 0)) =
  Solution.w2_len __spec_s_w.
Proof. reflexivity. Qed.

Lemma __spec_subst_count_ff :
  tm_subst (scons __spec_s_w TmVar) (Solution.count_ff (TmVar 0)) =
  Solution.count_ff __spec_s_w.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyAssign4]
    (FmEq TyW2 (Solution.eval_2csp4_at (TmVar 0) (TmVar 1) (TmNil __spec_TyCon2_4)) (TmNil TyTwo)) :=
  Solution.eval_2csp4_at_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyAssign4; __spec_TyCon2_4; __spec_TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (Solution.eval_2csp4_at (TmVar 0) (TmVar 1) (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo
          (__spec_eval_con2_4_vals (__spec_sym4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                                   (__spec_sym4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                                   (TmSnd (TmVar 2)))
          (Solution.eval_2csp4_at (TmVar 0) (TmVar 1) (TmVar 3))))) :=
  Solution.eval_2csp4_at_cons.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyProofWH]
    (FmEq TyW2 (Solution.eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmNil __spec_TyCon2_4)) (TmNil TyTwo)) :=
  Solution.eval_2csp4_dec_at_nil.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyProofWH; __spec_TyCon2_4; __spec_TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1 (TmNorm (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3))) (TmVar 0))
      (FmEq TyW2
        (Solution.eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo
          (__spec_eval_con2_4_vals
            (__spec_wh_decode (__spec_wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2)))))
            (__spec_wh_decode (__spec_wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2)))))
            (TmSnd (TmVar 2)))
          (Solution.eval_2csp4_dec_at (TmVar 0) (TmVar 1) (TmVar 3))))) :=
  Solution.eval_2csp4_dec_at_cons.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyProofWH]
    (FmEq TyW2 (Solution.alpha_red_at (TmVar 0) (TmVar 1) (TmNil __spec_TyCon2_4)) (TmNil TyTwo)) :=
  Solution.alpha_red_at_nil.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyN1; __spec_TyProofWH; __spec_TyCon2_4; __spec_TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd (TmNorm (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3)))
               (TmNorm (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3))))
        (TmVar 0))
      (FmEq TyW2
        (Solution.alpha_red_at (TmVar 0) (TmVar 1) (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3)))
        (TmCons TyTwo (__spec_chk_blr0_i (TmVar 1) (TmVar 2))
          (TmCons TyTwo (__spec_chk_blr1_i (TmVar 1) (TmVar 2))
            (TmCons TyTwo (__spec_chk_blr0_j (TmVar 1) (TmVar 2))
              (TmCons TyTwo (__spec_chk_blr1_j (TmVar 1) (TmVar 2))
                (TmCons TyTwo (__spec_chk_xor_e1 (TmVar 1) (TmVar 2))
                  (TmCons TyTwo (__spec_chk_xor_e12 (TmVar 1) (TmVar 2))
                    (Solution.alpha_red_at (TmVar 0) (TmVar 1) (TmVar 3)))))))))) :=
  Solution.alpha_red_at_cons.

Definition __spec_7 :
  fp_prv __spec_fp_ipv [__spec_TyAssign4; __spec_TyProofWH]
    (FmEq TyTwo (Solution.wh_consistent (TmVar 0) (TmVar 1) (TmNil __spec_TyCon2_4)) TmTT) :=
  Solution.wh_consistent_nil.

Definition __spec_8 :
  fp_prv __spec_fp_ipv [__spec_TyAssign4; __spec_TyProofWH; __spec_TyCon2_4; __spec_TyCSP2_4]
    (FmEq TyTwo
      (Solution.wh_consistent (TmVar 0) (TmVar 1) (TmCons __spec_TyCon2_4 (TmVar 2) (TmVar 3)))
      (__spec_band
        (__spec_band
          (__spec_wh4_eq (__spec_wh4_nth (TmVar 1) (TmFst (TmFst (TmVar 2))))
                         (__spec_wh_encode (__spec_sym4_nth (TmVar 0) (TmFst (TmFst (TmVar 2))))))
          (__spec_wh4_eq (__spec_wh4_nth (TmVar 1) (TmSnd (TmFst (TmVar 2))))
                         (__spec_wh_encode (__spec_sym4_nth (TmVar 0) (TmSnd (TmFst (TmVar 2)))))))
        (Solution.wh_consistent (TmVar 0) (TmVar 1) (TmVar 3)))) :=
  Solution.wh_consistent_cons.

Definition __spec_9 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.w2_len (TmNil TyTwo)) TmZeroN1) :=
  Solution.w2_len_nil.

Definition __spec_10 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1 (Solution.w2_len (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmSucc (Solution.w2_len (TmVar 1)))) :=
  Solution.w2_len_cons.

Definition __spec_11 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.count_ff (TmNil TyTwo)) TmZeroN1) :=
  Solution.count_ff_nil.

Definition __spec_12 :
  fp_prv __spec_fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (Solution.count_ff (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0) (TmSucc (tm_shift (Solution.count_ff (TmVar 1)))) (tm_shift (Solution.count_ff (TmVar 1))))) :=
  Solution.count_ff_cons.

Definition __spec_13 :
  fp_prv __spec_fp_ipv [__spec_TyWH4]
    (FmAnd
      (FmImp
        (FmEq TyTwo (__spec_wh_is_linear (TmVar 0)) TmTT)
        (FmEq __spec_TyWH4 (TmVar 0) (__spec_wh_encode (__spec_wh_decode (TmVar 0)))))
      (FmImp
        (FmEq __spec_TyWH4 (TmVar 0) (__spec_wh_encode (__spec_wh_decode (TmVar 0))))
        (FmEq TyTwo (__spec_wh_is_linear (TmVar 0)) TmTT))) :=
  Solution.wh_blr_iff_codeword.

Definition __spec_14 :
  fp_prv __spec_fp_ipv [__spec_TyAssign4; __spec_TyProofWH; __spec_TyCSP2_4]
    (FmEq TyN1
      (Solution.w2_len (Solution.alpha_red (TmVar 1) (TmVar 2)))
      (TmMul (TmNat 6) (Solution.w2_len (Solution.eval_2csp4 (TmVar 0) (TmVar 2))))) :=
  Solution.alpha_red_count.

Definition __spec_15 :
  fp_prv __spec_fp_ipv [__spec_TyAssign4; __spec_TyProofWH; __spec_TyCSP2_4]
    (FmImp
      (FmEq TyN1 (Solution.count_ff (Solution.eval_2csp4 (TmVar 0) (TmVar 2))) TmZeroN1)
      (FmImp
        (FmEq TyTwo (Solution.wh_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT)
        (FmEq TyN1 (Solution.count_ff (Solution.alpha_red (TmVar 1) (TmVar 2))) TmZeroN1))) :=
  Solution.alpha_red_complete.

Definition __spec_16 :
  fp_prv __spec_fp_ipv [__spec_TyProofWH; __spec_TyCSP2_4]
    (FmSub TyN1 TyN1
      (Solution.count_ff (Solution.eval_2csp4_dec (TmVar 0) (TmVar 1)))
      (Solution.count_ff (Solution.alpha_red (TmVar 0) (TmVar 1)))) :=
  Solution.alpha_red_unsat_le.

Definition __spec_17 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; __spec_TyAssign4; __spec_TyProofWH; __spec_TyCSP2_4]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (Solution.w2_len (Solution.eval_2csp4 (TmVar 2) (TmVar 4))))
        (TmMul (TmVar 1) (Solution.count_ff (Solution.eval_2csp4_dec (TmVar 3) (TmVar 4)))))
      (FmSub TyN1 TyN1
        (TmMul (TmVar 0) (Solution.w2_len (Solution.alpha_red (TmVar 3) (TmVar 4))))
        (TmMul (TmMul (TmNat 6) (TmVar 1))
          (Solution.count_ff (Solution.alpha_red (TmVar 3) (TmVar 4)))))) :=
  Solution.alpha_red_gap_preserve.

Definition __spec_all :=
  (__spec_def_eval, __spec_def_eval_dec, __spec_def_alpha,
   __spec_subst_eval_2csp4_at, __spec_subst_eval_2csp4,
   __spec_subst_eval_2csp4_dec_at, __spec_subst_eval_2csp4_dec,
   __spec_subst_alpha_red_at, __spec_subst_alpha_red,
   __spec_subst_wh_consistent, __spec_subst_w2_len, __spec_subst_count_ff,
   __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6, __spec_7, __spec_8,
   __spec_9, __spec_10, __spec_11, __spec_12, __spec_13, __spec_14, __spec_15,
   __spec_16, __spec_17).
Print Assumptions __spec_all.
""",

    "P4": ROCQ_PREAMBLE + """
Definition __spec_sample_vs : tm := TmCons TyN1 (TmSucc TmZeroN1) (TmNil TyN1).

Lemma __spec_def_sum_sq :
  Solution.sum_sq_vals (TmVar 0) =
  Solution.sum_sq_at (TmMul (Solution.sum_vals (TmVar 0)) (Solution.sum_vals (TmVar 0))) (TmVar 0).
Proof. reflexivity. Qed.

Lemma __spec_subst_sum_vals :
  tm_subst (scons __spec_sample_vs TmVar) (Solution.sum_vals (TmVar 0)) =
  Solution.sum_vals __spec_sample_vs.
Proof. reflexivity. Qed.

Lemma __spec_subst_count_pos :
  tm_subst (scons __spec_sample_vs TmVar) (Solution.count_pos (TmVar 0)) =
  Solution.count_pos __spec_sample_vs.
Proof. reflexivity. Qed.

Lemma __spec_subst_sum_sq_at :
  tm_subst (scons (TmNat 10) (scons __spec_sample_vs TmVar))
    (Solution.sum_sq_at (TmVar 0) (TmVar 1)) =
  Solution.sum_sq_at (TmNat 10) __spec_sample_vs.
Proof. reflexivity. Qed.

Lemma __spec_subst_sum_sq_vals :
  tm_subst (scons __spec_sample_vs TmVar) (Solution.sum_sq_vals (TmVar 0)) =
  Solution.sum_sq_vals __spec_sample_vs.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.sum_vals (TmNil TyN1)) TmZeroN1) :=
  Solution.sum_vals_nil.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyList TyN1]
    (FmEq TyN1
      (Solution.sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1)))
      (TmAdd (TmVar 0) (Solution.sum_vals (TmVar 1)))) :=
  Solution.sum_vals_cons.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [] (FmEq TyN1 (Solution.count_pos (TmNil TyN1)) TmZeroN1) :=
  Solution.count_pos_nil.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; TyList TyN1]
    (FmEq TyN1
      (Solution.count_pos (TmCons TyN1 (TmVar 0) (TmVar 1)))
      (TmCase (TmOut (TmVar 0))
        (tm_shift (Solution.count_pos (TmVar 1)))
        (TmSucc (tm_shift (Solution.count_pos (TmVar 1)))))) :=
  Solution.count_pos_cons.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyN1] (FmEq TyN1 (Solution.sum_sq_at (TmVar 0) (TmNil TyN1)) TmZeroN1) :=
  Solution.sum_sq_at_nil.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyList TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (TmMul (Solution.sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2)))
               (Solution.sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2))))
        (TmVar 0))
      (FmEq TyN1
        (Solution.sum_sq_at (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 2)))
        (TmAdd (TmMul (TmVar 1) (TmVar 1)) (Solution.sum_sq_at (TmVar 0) (TmVar 2))))) :=
  Solution.sum_sq_at_cons.

Definition __spec_7 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmSub TyN1 TyN1
      (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1)))
      (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1)))) :=
  Solution.two_ab_le_sq_add_sq.

Definition __spec_8 :
  fp_prv __spec_fp_ipv [TyList TyN1]
    (FmSub TyN1 TyN1
      (TmMul (Solution.sum_vals (TmVar 0)) (Solution.sum_vals (TmVar 0)))
      (TmMul (Solution.count_pos (TmVar 0)) (Solution.sum_sq_vals (TmVar 0)))) :=
  Solution.paley_zygmund_second_moment.

Definition __spec_9 :
  fp_prv __spec_fp_ipv [TyList TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (Solution.sum_sq_vals (TmVar 0))
        (TmMul (TmVar 1) (Solution.sum_vals (TmVar 0))))
      (FmSub TyN1 TyN1
        (Solution.sum_vals (TmVar 0))
        (TmMul (TmVar 1) (Solution.count_pos (TmVar 0))))) :=
  Solution.dinur_walk_amplification.

Definition __spec_all :=
  (__spec_def_sum_sq,
   __spec_subst_sum_vals, __spec_subst_count_pos,
   __spec_subst_sum_sq_at, __spec_subst_sum_sq_vals,
   __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6, __spec_7, __spec_8, __spec_9).
Print Assumptions __spec_all.
""",

    "P5": ROCQ_PREAMBLE + """
Lemma __spec_subst_amp_unsat_at :
  tm_subst (scons (TmNat 4) (scons (TmSucc TmZeroN1) (scons TmZeroN1 TmVar)))
    (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)) =
  Solution.amp_unsat_at (TmNat 4) (TmSucc TmZeroN1) TmZeroN1.
Proof. reflexivity. Qed.

Definition __spec_1 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
      (FmEq TyN1 (Solution.amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1) (TmVar 1))) :=
  Solution.amp_unsat_at_zero.

Definition __spec_2 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1
        (TmAdd (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))
               (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))
        (TmVar 0))
      (FmEq TyN1
        (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmSucc (TmVar 2)))
        (TmAdd (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))
               (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))))) :=
  Solution.amp_unsat_at_succ.

Definition __spec_3 :
  fp_prv __spec_fp_ipv [TyN1; TyN1]
    (FmEq TyN1 (Solution.amp_unsat_at (TmVar 0) TmZeroN1 (TmVar 1)) TmZeroN1) :=
  Solution.cl_amp_completeness.

Definition __spec_4 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 1))
      (FmImp
        (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
        (FmImp
          (FmBForallSub TyN1 TyN1 (TmVar 2)
            (FmImp
              (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3))
              (FmSub TyN1 TyN1
                (TmAdd (Solution.amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0))
                       (Solution.amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)))
                (TmVar 1))))
          (FmEq TyN1
            (TmMul (Solution.amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 2)) (TmVar 1))
            (Solution.amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))))) :=
  Solution.cl_amp_linear_factor.

Definition __spec_5 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyN1; TyN1]
    (FmImp
      (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2))
      (FmImp
        (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))
        (FmImp
          (FmBForallSub TyN1 TyN1 (TmVar 3)
            (FmImp
              (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 4))
              (FmSub TyN1 TyN1
                (TmAdd (Solution.amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0))
                       (Solution.amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0)))
                (TmVar 1))))
          (FmImp
            (FmSub TyN1 TyN1
              (TmVar 1)
              (TmMul (TmNat 3) (Solution.amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 3))))
            (FmSub TyN1 TyN1
              (TmVar 1)
              (TmMul (TmNat 3) (Solution.amp_unsat_at (TmVar 0) (TmVar 2) (TmVar 3)))))))) :=
  Solution.pcp_log_rounds_reach_cap.

Definition __spec_6 :
  fp_prv __spec_fp_ipv [TyN1; TyN1; TyN1]
    (FmImp
      (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
      (FmImp
        (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmNat 3) (TmVar 1)))
        (FmSub TyN1 TyN1
          (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 0) (TmVar 0)))
          (TmMul (TmVar 2) (TmVar 2))))) :=
  Solution.pcp_rep2_soundness_half.

Definition __spec_7 :
  fp_prv __spec_fp_pv [TyN1; TyN1; TyN1]
    (FmExists TyN1
      (FmForall TyN1
        (FmImp
          (FmEq TyN1 (Solution.amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4))
          (FmEq TyN1 (Solution.amp_unsat_at (TmVar 2) (TmVar 1) (TmVar 3)) (TmVar 4))))) :=
  Solution.pcp_gap_target_kpt.

Definition __spec_all :=
  (__spec_subst_amp_unsat_at, __spec_1, __spec_2, __spec_3, __spec_4, __spec_5, __spec_6, __spec_7).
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
private def __specBEq  (a b : KTm) : KTm := .case a (ktmShift (__specBNot b)) (ktmShift b)

private def __specListHead (elt : Ty) (dflt xs : KTm) : KTm :=
  .case (.out xs) (ktmShift dflt) (.fst (.var 0))
private def __specListTail (elt : Ty) (xs : KTm) : KTm :=
  .case (.out xs) (ktmNil elt) (.snd (.var 0))
private def __specListDrop (elt : Ty) (xs k : KTm) : KTm :=
  .iter fN1 (tyList elt) k
    (.case (.var 0) (ktmShift (ktmShift xs)) (__specListTail elt (.var 0)))
    xs
private def __specListNth (elt : Ty) (dflt xs idx : KTm) : KTm :=
  __specListHead elt dflt (__specListDrop elt xs idx)
private def __specW2Nth (w idx : KTm) : KTm := __specListNth tyTwo ktmFF w idx
"""

LEAN_SPEC = {
    "P1": LEAN_PREAMBLE + """
private def __specTyTbl2 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def __specTyCoin2 : Ty := .prod (.prod tyN1 tyN1) __specTyTbl2
private def __specTyPCPVerifier : Ty := tyList __specTyCoin2

private def __specEvalTbl2 (tbl b1 b2 : KTm) : KTm :=
  .case b1
    (.case (ktmShift b2)
      (.fst (.fst (ktmShift (ktmShift tbl))))
      (.snd (.fst (ktmShift (ktmShift tbl)))))
    (.case (ktmShift b2)
      (.fst (.snd (ktmShift (ktmShift tbl))))
      (.snd (.snd (ktmShift (ktmShift tbl)))))

private def __specEvalCoin (pi c : KTm) : KTm :=
  __specEvalTbl2 (.snd c)
    (__specW2Nth pi (.fst (.fst c)))
    (__specW2Nth pi (.snd (.fst c)))

private def __specSampleCoin : KTm :=
  .pair (.pair ktmZeroN1 (ktmSucc ktmZeroN1)) (.pair (.pair ktmTT ktmFF) (.pair ktmFF ktmTT))
private def __specSampleV : KTm :=
  ktmCons __specTyCoin2 __specSampleCoin (ktmNil __specTyCoin2)
private def __specSampleW : KTm :=
  ktmCons tyTwo ktmTT (ktmNil tyTwo)

theorem __spec_def_extract :
    extract_transcript (.var 0) (.var 1) =
    extract_transcript_at (.norm (.var 1)) (.var 0) (.var 1) := rfl

theorem __spec_def_coin_count :
    coin_count (.var 0) =
    coin_count_at (.norm (.var 0)) (.var 0) := rfl

theorem __spec_subst_extract_transcript_at :
    ktmSubst (scons (ktmNat 30) (scons __specSampleW (scons __specSampleV KTm.var)))
      (extract_transcript_at (.var 0) (.var 1) (.var 2)) =
    extract_transcript_at (ktmNat 30) __specSampleW __specSampleV := rfl

theorem __spec_subst_extract_transcript :
    ktmSubst (scons __specSampleW (scons __specSampleV KTm.var))
      (extract_transcript (.var 0) (.var 1)) =
    extract_transcript __specSampleW __specSampleV := rfl

theorem __spec_subst_coin_count_at :
    ktmSubst (scons (ktmNat 30) (scons __specSampleV KTm.var))
      (coin_count_at (.var 0) (.var 1)) =
    coin_count_at (ktmNat 30) __specSampleV := rfl

theorem __spec_subst_coin_count :
    ktmSubst (scons __specSampleV KTm.var) (coin_count (.var 0)) =
    coin_count __specSampleV := rfl

theorem __spec_subst_check_transcript :
    ktmSubst (scons __specSampleW KTm.var) (check_transcript (.var 0)) =
    check_transcript __specSampleW := rfl

theorem __spec_subst_w2_len :
    ktmSubst (scons __specSampleW KTm.var) (w2_len (.var 0)) =
    w2_len __specSampleW := rfl

theorem __spec_subst_count_tt :
    ktmSubst (scons __specSampleW KTm.var) (count_tt (.var 0)) =
    count_tt __specSampleW := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1, tyW2] []
      (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil __specTyCoin2)) (ktmNil tyTwo)) :=
  extract_transcript_at_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyW2, __specTyCoin2, __specTyPCPVerifier] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyCoin2 (.var 2) (.var 3))) (.var 0))
        (.eq tyW2
          (extract_transcript_at (.var 0) (.var 1) (ktmCons __specTyCoin2 (.var 2) (.var 3)))
          (ktmCons tyTwo (__specEvalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3))))) :=
  extract_transcript_at_cons

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (coin_count_at (.var 0) (ktmNil __specTyCoin2)) ktmZeroN1) :=
  coin_count_at_nil

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, __specTyCoin2, __specTyPCPVerifier] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyCoin2 (.var 1) (.var 2))) (.var 0))
        (.eq tyN1
          (coin_count_at (.var 0) (ktmCons __specTyCoin2 (.var 1) (.var 2)))
          (ktmSucc (coin_count_at (.var 0) (.var 2))))) :=
  coin_count_at_cons

theorem __spec_5 :
    NDPrv Footprint.muIPV [] []
      (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT) :=
  check_transcript_nil

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyTwo
        (check_transcript (ktmCons tyTwo (.var 0) (.var 1)))
        (__specBAnd (.var 0) (check_transcript (.var 1)))) :=
  check_transcript_cons

theorem __spec_7 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  w2_len_nil

theorem __spec_8 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  w2_len_cons

theorem __spec_9 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1) :=
  count_tt_nil

theorem __spec_10 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1
        (count_tt (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1)))))) :=
  count_tt_cons

theorem __spec_11 :
    NDPrv Footprint.muIPV [tyW2, __specTyPCPVerifier] []
      (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  transcript_len

theorem __spec_12 :
    NDPrv Footprint.muIPV [tyW2, __specTyPCPVerifier] []
      (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) :=
  accept_le_coins

theorem __spec_13 :
    NDPrv Footprint.muIPV [tyW2, __specTyPCPVerifier] []
      (.and
        (.imp
          (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)
          (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))))
        (.imp
          (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))
          (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT))) :=
  transcript_accepts_iff

theorem __spec_14 :
    NDPrv Footprint.muIPV [tyW2, __specTyCoin2, __specTyPCPVerifier] []
      (.imp
        (.sub tyN1 tyN1
          (.add
            (count_tt (extract_transcript (.var 0) (ktmCons __specTyCoin2 (.var 1) (.var 2))))
            (count_tt (extract_transcript (.var 0) (ktmCons __specTyCoin2 (.var 1) (.var 2)))))
          (coin_count (ktmCons __specTyCoin2 (.var 1) (.var 2))))
        (kfmNot
          (.eq tyTwo
            (check_transcript (extract_transcript (.var 0) (ktmCons __specTyCoin2 (.var 1) (.var 2))))
            ktmTT))) :=
  pcp_soundness_rejects_np

theorem __spec_15 :
    NDPrv Footprint.muPV [__specTyPCPVerifier] []
      (.exists_ tyW2
        (.forall_ tyW2
          (.imp
            (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2)))
            (.and
              (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2)))
              (.eq tyTwo (check_transcript (.var 1)) ktmTT))))) :=
  pcp_np_witness_kpt

def __spec_all :=
  (PLift.up __spec_def_extract, PLift.up __spec_def_coin_count,
   PLift.up __spec_subst_extract_transcript_at, PLift.up __spec_subst_extract_transcript,
   PLift.up __spec_subst_coin_count_at, PLift.up __spec_subst_coin_count,
   PLift.up __spec_subst_check_transcript, PLift.up __spec_subst_w2_len, PLift.up __spec_subst_count_tt,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4,
   PLift.up __spec_5, PLift.up __spec_6, PLift.up __spec_7, PLift.up __spec_8,
   PLift.up __spec_9, PLift.up __spec_10, PLift.up __spec_11, PLift.up __spec_12,
   PLift.up __spec_13, PLift.up __spec_14, PLift.up __spec_15)

#print axioms __spec_all
""",

    "P2": LEAN_PREAMBLE + """
private def __specTyLit : Ty := .prod tyN1 tyTwo
private def __specTyClause3 : Ty := .prod __specTyLit (.prod __specTyLit __specTyLit)
private def __specTyIClause3 : Ty := .prod tyN1 __specTyClause3
private def __specTyCNF3 : Ty := tyList __specTyIClause3
private def __specTySym8 : Ty := .prod tyTwo (.prod tyTwo tyTwo)
private def __specTySuperAssign : Ty := tyList __specTySym8

private def __specSym8Nth (y idx : KTm) : KTm :=
  __specListNth __specTySym8 (.pair ktmFF (.pair ktmFF ktmFF)) y idx

private def __specSym8Eq (a b : KTm) : KTm :=
  __specBAnd
    (__specBEq (.fst a) (.fst b))
    (__specBAnd
      (__specBEq (.fst (.snd a)) (.fst (.snd b)))
      (__specBEq (.snd (.snd a)) (.snd (.snd b))))

private def __specEvalClauseBits (signs vals : KTm) : KTm :=
  __specBOr
    (__specBEq (.fst vals) (.fst signs))
    (__specBOr
      (__specBEq (.fst (.snd vals)) (.fst (.snd signs)))
      (__specBEq (.snd (.snd vals)) (.snd (.snd signs))))

private def __specClauseSigns (c : KTm) : KTm :=
  .pair (.snd (.fst c)) (.pair (.snd (.fst (.snd c))) (.snd (.snd (.snd c))))

private def __specClauseTuple (u c : KTm) : KTm :=
  .pair (__specW2Nth u (.fst (.fst c)))
    (.pair (__specW2Nth u (.fst (.fst (.snd c))))
           (__specW2Nth u (.fst (.snd (.snd c)))))

private def __specEvalClause3 (u c : KTm) : KTm :=
  __specEvalClauseBits (__specClauseSigns c) (__specClauseTuple u c)

private def __specEvalCon1 (u y ic : KTm) : KTm :=
  __specBAnd
    (__specEvalClauseBits (__specClauseSigns (.snd ic)) (__specSym8Nth y (.fst ic)))
    (__specBEq (.fst (__specSym8Nth y (.fst ic))) (__specW2Nth u (.fst (.fst (.snd ic)))))

private def __specEvalCon2 (u y ic : KTm) : KTm :=
  __specBAnd
    (__specEvalClauseBits (__specClauseSigns (.snd ic)) (__specSym8Nth y (.fst ic)))
    (__specBEq (.fst (.snd (__specSym8Nth y (.fst ic)))) (__specW2Nth u (.fst (.fst (.snd (.snd ic))))))

private def __specEvalCon3 (u y ic : KTm) : KTm :=
  __specBAnd
    (__specEvalClauseBits (__specClauseSigns (.snd ic)) (__specSym8Nth y (.fst ic)))
    (__specBEq (.snd (.snd (__specSym8Nth y (.fst ic)))) (__specW2Nth u (.fst (.snd (.snd (.snd ic))))))

private def __specSampleLit : KTm := .pair ktmZeroN1 ktmTT
private def __specSampleIC : KTm :=
  .pair ktmZeroN1 (.pair __specSampleLit (.pair __specSampleLit __specSampleLit))
private def __specSampleU : KTm := ktmCons tyTwo ktmTT (ktmNil tyTwo)
private def __specSampleY : KTm :=
  ktmCons __specTySym8 (.pair ktmTT (.pair ktmFF ktmTT)) (ktmNil __specTySym8)
private def __specSamplePhi : KTm :=
  ktmCons __specTyIClause3 __specSampleIC (ktmNil __specTyIClause3)

theorem __spec_def_eval3 :
    eval_3cnf (.var 0) (.var 1) =
    eval_3cnf_at (.norm (.var 1)) (.var 0) (.var 1) := rfl

theorem __spec_def_arity :
    arity_red (.var 0) (.var 1) (.var 2) =
    arity_red_at (.norm (.var 2)) (.var 0) (.var 1) (.var 2) := rfl

theorem __spec_subst_eval_3cnf_at :
    ktmSubst (scons (ktmNat 40) (scons __specSampleU (scons __specSamplePhi KTm.var)))
      (eval_3cnf_at (.var 0) (.var 1) (.var 2)) =
    eval_3cnf_at (ktmNat 40) __specSampleU __specSamplePhi := rfl

theorem __spec_subst_eval_3cnf :
    ktmSubst (scons __specSampleU (scons __specSamplePhi KTm.var))
      (eval_3cnf (.var 0) (.var 1)) =
    eval_3cnf __specSampleU __specSamplePhi := rfl

theorem __spec_subst_arity_red_at :
    ktmSubst (scons (ktmNat 40) (scons __specSampleU (scons __specSampleY (scons __specSamplePhi KTm.var))))
      (arity_red_at (.var 0) (.var 1) (.var 2) (.var 3)) =
    arity_red_at (ktmNat 40) __specSampleU __specSampleY __specSamplePhi := rfl

theorem __spec_subst_arity_red :
    ktmSubst (scons __specSampleU (scons __specSampleY (scons __specSamplePhi KTm.var)))
      (arity_red (.var 0) (.var 1) (.var 2)) =
    arity_red __specSampleU __specSampleY __specSamplePhi := rfl

theorem __spec_subst_super_consistent :
    ktmSubst (scons __specSampleU (scons __specSampleY (scons __specSamplePhi KTm.var)))
      (super_consistent (.var 0) (.var 1) (.var 2)) =
    super_consistent __specSampleU __specSampleY __specSamplePhi := rfl

theorem __spec_subst_w2_len :
    ktmSubst (scons __specSampleU KTm.var) (w2_len (.var 0)) =
    w2_len __specSampleU := rfl

theorem __spec_subst_count_ff :
    ktmSubst (scons __specSampleU KTm.var) (count_ff (.var 0)) =
    count_ff __specSampleU := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1, tyW2] []
      (.eq tyW2 (eval_3cnf_at (.var 0) (.var 1) (ktmNil __specTyIClause3)) (ktmNil tyTwo)) :=
  eval_3cnf_at_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyW2, __specTyIClause3, __specTyCNF3] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyIClause3 (.var 2) (.var 3))) (.var 0))
        (.eq tyW2
          (eval_3cnf_at (.var 0) (.var 1) (ktmCons __specTyIClause3 (.var 2) (.var 3)))
          (ktmCons tyTwo (__specEvalClause3 (.var 1) (.snd (.var 2)))
            (eval_3cnf_at (.var 0) (.var 1) (.var 3))))) :=
  eval_3cnf_at_cons

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyN1, tyW2, __specTySuperAssign] []
      (.eq tyW2 (arity_red_at (.var 0) (.var 1) (.var 2) (ktmNil __specTyIClause3)) (ktmNil tyTwo)) :=
  arity_red_at_nil

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, tyW2, __specTySuperAssign, __specTyIClause3, __specTyCNF3] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyIClause3 (.var 3) (.var 4))) (.var 0))
        (.eq tyW2
          (arity_red_at (.var 0) (.var 1) (.var 2) (ktmCons __specTyIClause3 (.var 3) (.var 4)))
          (ktmCons tyTwo (__specEvalCon1 (.var 1) (.var 2) (.var 3))
            (ktmCons tyTwo (__specEvalCon2 (.var 1) (.var 2) (.var 3))
              (ktmCons tyTwo (__specEvalCon3 (.var 1) (.var 2) (.var 3))
                (arity_red_at (.var 0) (.var 1) (.var 2) (.var 4))))))) :=
  arity_red_at_cons

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyW2, __specTySuperAssign] []
      (.eq tyTwo (super_consistent (.var 0) (.var 1) (ktmNil __specTyIClause3)) ktmTT) :=
  super_consistent_nil

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyW2, __specTySuperAssign, __specTyIClause3, __specTyCNF3] []
      (.eq tyTwo
        (super_consistent (.var 0) (.var 1) (ktmCons __specTyIClause3 (.var 2) (.var 3)))
        (__specBAnd
          (__specSym8Eq (__specSym8Nth (.var 1) (.fst (.var 2))) (__specClauseTuple (.var 0) (.snd (.var 2))))
          (super_consistent (.var 0) (.var 1) (.var 3)))) :=
  super_consistent_cons

theorem __spec_7 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  w2_len_nil

theorem __spec_8 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  w2_len_cons

theorem __spec_9 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  count_ff_nil

theorem __spec_10 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1
        (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  count_ff_cons

theorem __spec_11 :
    NDPrv Footprint.muIPV [tyW2, __specTySuperAssign, __specTyCNF3] []
      (.eq tyN1
        (w2_len (arity_red (.var 0) (.var 1) (.var 2)))
        (.mul (ktmNat 3) (w2_len (eval_3cnf (.var 0) (.var 2))))) :=
  arity_red_count

theorem __spec_12 :
    NDPrv Footprint.muIPV [tyW2, __specTySuperAssign, __specTyCNF3] []
      (.imp
        (.eq tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) ktmZeroN1)
        (.imp
          (.eq tyTwo (super_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
          (.eq tyN1 (count_ff (arity_red (.var 0) (.var 1) (.var 2))) ktmZeroN1))) :=
  arity_red_complete

theorem __spec_13 :
    NDPrv Footprint.muIPV [tyW2, __specTySuperAssign, __specTyCNF3] []
      (.sub tyN1 tyN1
        (count_ff (eval_3cnf (.var 0) (.var 2)))
        (count_ff (arity_red (.var 0) (.var 1) (.var 2)))) :=
  arity_red_unsat_le

theorem __spec_14 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyW2, __specTySuperAssign, __specTyCNF3] []
      (.imp
        (.sub tyN1 tyN1
          (.mul (.var 0) (w2_len (eval_3cnf (.var 2) (.var 4))))
          (.mul (.var 1) (count_ff (eval_3cnf (.var 2) (.var 4)))))
        (.sub tyN1 tyN1
          (.mul (.var 0) (w2_len (arity_red (.var 2) (.var 3) (.var 4))))
          (.mul (.mul (ktmNat 3) (.var 1))
            (count_ff (arity_red (.var 2) (.var 3) (.var 4)))))) :=
  arity_red_gap_preserve

def __spec_all :=
  (PLift.up __spec_def_eval3, PLift.up __spec_def_arity,
   PLift.up __spec_subst_eval_3cnf_at, PLift.up __spec_subst_eval_3cnf,
   PLift.up __spec_subst_arity_red_at, PLift.up __spec_subst_arity_red,
   PLift.up __spec_subst_super_consistent, PLift.up __spec_subst_w2_len, PLift.up __spec_subst_count_ff,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4,
   PLift.up __spec_5, PLift.up __spec_6, PLift.up __spec_7, PLift.up __spec_8,
   PLift.up __spec_9, PLift.up __spec_10, PLift.up __spec_11, PLift.up __spec_12,
   PLift.up __spec_13, PLift.up __spec_14)

#print axioms __spec_all
""",

    "P3": LEAN_PREAMBLE + """
private def __specTySym4 : Ty := .prod tyTwo tyTwo
private def __specTyWH4 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def __specTyAssign4 : Ty := tyList __specTySym4
private def __specTyProofWH : Ty := tyList __specTyWH4
private def __specTyCon2_4 : Ty := .prod (.prod tyN1 tyN1) __specTySym4
private def __specTyCSP2_4 : Ty := tyList __specTyCon2_4

private def __specSym4Nth (u idx : KTm) : KTm :=
  __specListNth __specTySym4 (.pair ktmFF ktmFF) u idx
private def __specWH4Nth (p idx : KTm) : KTm :=
  __specListNth __specTyWH4 (.pair (.pair ktmFF ktmFF) (.pair ktmFF ktmFF)) p idx

private def __specWHEncode (a : KTm) : KTm :=
  .pair (.pair ktmFF (.snd a)) (.pair (.fst a) (__specBXor (.fst a) (.snd a)))
private def __specWHDecode (t : KTm) : KTm :=
  .pair (.fst (.snd t)) (.snd (.fst t))
private def __specWHIsLinear (t : KTm) : KTm :=
  __specBAnd
    (__specBEq (.fst (.fst t)) ktmFF)
    (__specBEq (__specBXor (.fst (.snd t)) (.snd (.fst t))) (.snd (.snd t)))

private def __specWH4Eq (a b : KTm) : KTm :=
  __specBAnd
    (__specBAnd (__specBEq (.fst (.fst a)) (.fst (.fst b)))
                (__specBEq (.snd (.fst a)) (.snd (.fst b))))
    (__specBAnd (__specBEq (.fst (.snd a)) (.fst (.snd b)))
                (__specBEq (.snd (.snd a)) (.snd (.snd b))))

private def __specEvalCon2_4Vals (a b d : KTm) : KTm :=
  __specBAnd
    (__specBEq (__specBXor (.fst a) (.fst b)) (.fst d))
    (__specBEq (__specBXor (.snd a) (.snd b)) (.snd d))

private def __specChkBLR0I (p c : KTm) : KTm :=
  __specBEq (.fst (.fst (__specWH4Nth p (.fst (.fst c))))) ktmFF
private def __specChkBLR1I (p c : KTm) : KTm :=
  __specBEq
    (__specBXor (.fst (.snd (__specWH4Nth p (.fst (.fst c)))))
                (.snd (.fst (__specWH4Nth p (.fst (.fst c))))))
    (.snd (.snd (__specWH4Nth p (.fst (.fst c)))))
private def __specChkBLR0J (p c : KTm) : KTm :=
  __specBEq (.fst (.fst (__specWH4Nth p (.snd (.fst c))))) ktmFF
private def __specChkBLR1J (p c : KTm) : KTm :=
  __specBEq
    (__specBXor (.fst (.snd (__specWH4Nth p (.snd (.fst c)))))
                (.snd (.fst (__specWH4Nth p (.snd (.fst c))))))
    (.snd (.snd (__specWH4Nth p (.snd (.fst c)))))
private def __specChkXorE1 (p c : KTm) : KTm :=
  __specBEq
    (__specBXor (.fst (.snd (__specWH4Nth p (.fst (.fst c)))))
                (.fst (.snd (__specWH4Nth p (.snd (.fst c))))))
    (.fst (.snd c))
private def __specChkXorE12 (p c : KTm) : KTm :=
  __specBEq
    (__specBXor (.snd (.snd (__specWH4Nth p (.fst (.fst c)))))
                (.snd (.snd (__specWH4Nth p (.snd (.fst c))))))
    (__specBXor (.fst (.snd c)) (.snd (.snd c)))

private def __specSU : KTm := ktmCons __specTySym4 (.pair ktmTT ktmFF) (ktmNil __specTySym4)
private def __specSP : KTm :=
  ktmCons __specTyWH4 (__specWHEncode (.pair ktmTT ktmFF)) (ktmNil __specTyWH4)
private def __specSC : KTm := .pair (.pair ktmZeroN1 (ktmSucc ktmZeroN1)) (.pair ktmTT ktmFF)
private def __specSPhi : KTm := ktmCons __specTyCon2_4 __specSC (ktmNil __specTyCon2_4)
private def __specSW : KTm := ktmCons tyTwo ktmTT (ktmNil tyTwo)

theorem __spec_def_eval :
    eval_2csp4 (.var 0) (.var 1) =
    eval_2csp4_at (.norm (.var 1)) (.var 0) (.var 1) := rfl

theorem __spec_def_eval_dec :
    eval_2csp4_dec (.var 0) (.var 1) =
    eval_2csp4_dec_at (.norm (.var 1)) (.var 0) (.var 1) := rfl

theorem __spec_def_alpha :
    alpha_red (.var 0) (.var 1) =
    alpha_red_at (.add (.norm (.var 1)) (.norm (.var 1))) (.var 0) (.var 1) := rfl

theorem __spec_subst_eval_2csp4_at :
    ktmSubst (scons (ktmNat 30) (scons __specSU (scons __specSPhi KTm.var)))
      (eval_2csp4_at (.var 0) (.var 1) (.var 2)) =
    eval_2csp4_at (ktmNat 30) __specSU __specSPhi := rfl

theorem __spec_subst_eval_2csp4 :
    ktmSubst (scons __specSU (scons __specSPhi KTm.var))
      (eval_2csp4 (.var 0) (.var 1)) =
    eval_2csp4 __specSU __specSPhi := rfl

theorem __spec_subst_eval_2csp4_dec_at :
    ktmSubst (scons (ktmNat 30) (scons __specSP (scons __specSPhi KTm.var)))
      (eval_2csp4_dec_at (.var 0) (.var 1) (.var 2)) =
    eval_2csp4_dec_at (ktmNat 30) __specSP __specSPhi := rfl

theorem __spec_subst_eval_2csp4_dec :
    ktmSubst (scons __specSP (scons __specSPhi KTm.var))
      (eval_2csp4_dec (.var 0) (.var 1)) =
    eval_2csp4_dec __specSP __specSPhi := rfl

theorem __spec_subst_alpha_red_at :
    ktmSubst (scons (ktmNat 60) (scons __specSP (scons __specSPhi KTm.var)))
      (alpha_red_at (.var 0) (.var 1) (.var 2)) =
    alpha_red_at (ktmNat 60) __specSP __specSPhi := rfl

theorem __spec_subst_alpha_red :
    ktmSubst (scons __specSP (scons __specSPhi KTm.var))
      (alpha_red (.var 0) (.var 1)) =
    alpha_red __specSP __specSPhi := rfl

theorem __spec_subst_wh_consistent :
    ktmSubst (scons __specSU (scons __specSP (scons __specSPhi KTm.var)))
      (wh_consistent (.var 0) (.var 1) (.var 2)) =
    wh_consistent __specSU __specSP __specSPhi := rfl

theorem __spec_subst_w2_len :
    ktmSubst (scons __specSW KTm.var) (w2_len (.var 0)) =
    w2_len __specSW := rfl

theorem __spec_subst_count_ff :
    ktmSubst (scons __specSW KTm.var) (count_ff (.var 0)) =
    count_ff __specSW := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1, __specTyAssign4] []
      (.eq tyW2 (eval_2csp4_at (.var 0) (.var 1) (ktmNil __specTyCon2_4)) (ktmNil tyTwo)) :=
  eval_2csp4_at_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, __specTyAssign4, __specTyCon2_4, __specTyCSP2_4] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyCon2_4 (.var 2) (.var 3))) (.var 0))
        (.eq tyW2
          (eval_2csp4_at (.var 0) (.var 1) (ktmCons __specTyCon2_4 (.var 2) (.var 3)))
          (ktmCons tyTwo
            (__specEvalCon2_4Vals (__specSym4Nth (.var 1) (.fst (.fst (.var 2))))
                                  (__specSym4Nth (.var 1) (.snd (.fst (.var 2))))
                                  (.snd (.var 2)))
            (eval_2csp4_at (.var 0) (.var 1) (.var 3))))) :=
  eval_2csp4_at_cons

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyN1, __specTyProofWH] []
      (.eq tyW2 (eval_2csp4_dec_at (.var 0) (.var 1) (ktmNil __specTyCon2_4)) (ktmNil tyTwo)) :=
  eval_2csp4_dec_at_nil

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, __specTyProofWH, __specTyCon2_4, __specTyCSP2_4] []
      (.imp
        (.sub tyN1 tyN1 (.norm (ktmCons __specTyCon2_4 (.var 2) (.var 3))) (.var 0))
        (.eq tyW2
          (eval_2csp4_dec_at (.var 0) (.var 1) (ktmCons __specTyCon2_4 (.var 2) (.var 3)))
          (ktmCons tyTwo
            (__specEvalCon2_4Vals
              (__specWHDecode (__specWH4Nth (.var 1) (.fst (.fst (.var 2)))))
              (__specWHDecode (__specWH4Nth (.var 1) (.snd (.fst (.var 2)))))
              (.snd (.var 2)))
            (eval_2csp4_dec_at (.var 0) (.var 1) (.var 3))))) :=
  eval_2csp4_dec_at_cons

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyN1, __specTyProofWH] []
      (.eq tyW2 (alpha_red_at (.var 0) (.var 1) (ktmNil __specTyCon2_4)) (ktmNil tyTwo)) :=
  alpha_red_at_nil

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyN1, __specTyProofWH, __specTyCon2_4, __specTyCSP2_4] []
      (.imp
        (.sub tyN1 tyN1
          (.add (.norm (ktmCons __specTyCon2_4 (.var 2) (.var 3)))
                (.norm (ktmCons __specTyCon2_4 (.var 2) (.var 3))))
          (.var 0))
        (.eq tyW2
          (alpha_red_at (.var 0) (.var 1) (ktmCons __specTyCon2_4 (.var 2) (.var 3)))
          (ktmCons tyTwo (__specChkBLR0I (.var 1) (.var 2))
            (ktmCons tyTwo (__specChkBLR1I (.var 1) (.var 2))
              (ktmCons tyTwo (__specChkBLR0J (.var 1) (.var 2))
                (ktmCons tyTwo (__specChkBLR1J (.var 1) (.var 2))
                  (ktmCons tyTwo (__specChkXorE1 (.var 1) (.var 2))
                    (ktmCons tyTwo (__specChkXorE12 (.var 1) (.var 2))
                      (alpha_red_at (.var 0) (.var 1) (.var 3)))))))))) :=
  alpha_red_at_cons

theorem __spec_7 :
    NDPrv Footprint.muIPV [__specTyAssign4, __specTyProofWH] []
      (.eq tyTwo (wh_consistent (.var 0) (.var 1) (ktmNil __specTyCon2_4)) ktmTT) :=
  wh_consistent_nil

theorem __spec_8 :
    NDPrv Footprint.muIPV [__specTyAssign4, __specTyProofWH, __specTyCon2_4, __specTyCSP2_4] []
      (.eq tyTwo
        (wh_consistent (.var 0) (.var 1) (ktmCons __specTyCon2_4 (.var 2) (.var 3)))
        (__specBAnd
          (__specBAnd
            (__specWH4Eq (__specWH4Nth (.var 1) (.fst (.fst (.var 2))))
                         (__specWHEncode (__specSym4Nth (.var 0) (.fst (.fst (.var 2))))))
            (__specWH4Eq (__specWH4Nth (.var 1) (.snd (.fst (.var 2))))
                         (__specWHEncode (__specSym4Nth (.var 0) (.snd (.fst (.var 2)))))))
          (wh_consistent (.var 0) (.var 1) (.var 3)))) :=
  wh_consistent_cons

theorem __spec_9 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1) :=
  w2_len_nil

theorem __spec_10 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1)))) :=
  w2_len_cons

theorem __spec_11 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_ff (ktmNil tyTwo)) ktmZeroN1) :=
  count_ff_nil

theorem __spec_12 :
    NDPrv Footprint.muIPV [tyTwo, tyW2] []
      (.eq tyN1
        (count_ff (ktmCons tyTwo (.var 0) (.var 1)))
        (.case (.var 0) (ktmSucc (ktmShift (count_ff (.var 1)))) (ktmShift (count_ff (.var 1))))) :=
  count_ff_cons

theorem __spec_13 :
    NDPrv Footprint.muIPV [__specTyWH4] []
      (.and
        (.imp
          (.eq tyTwo (__specWHIsLinear (.var 0)) ktmTT)
          (.eq __specTyWH4 (.var 0) (__specWHEncode (__specWHDecode (.var 0)))))
        (.imp
          (.eq __specTyWH4 (.var 0) (__specWHEncode (__specWHDecode (.var 0))))
          (.eq tyTwo (__specWHIsLinear (.var 0)) ktmTT))) :=
  wh_blr_iff_codeword

theorem __spec_14 :
    NDPrv Footprint.muIPV [__specTyAssign4, __specTyProofWH, __specTyCSP2_4] []
      (.eq tyN1
        (w2_len (alpha_red (.var 1) (.var 2)))
        (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2))))) :=
  alpha_red_count

theorem __spec_15 :
    NDPrv Footprint.muIPV [__specTyAssign4, __specTyProofWH, __specTyCSP2_4] []
      (.imp
        (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1)
        (.imp
          (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT)
          (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1))) :=
  alpha_red_complete

theorem __spec_16 :
    NDPrv Footprint.muIPV [__specTyProofWH, __specTyCSP2_4] []
      (.sub tyN1 tyN1
        (count_ff (eval_2csp4_dec (.var 0) (.var 1)))
        (count_ff (alpha_red (.var 0) (.var 1)))) :=
  alpha_red_unsat_le

theorem __spec_17 :
    NDPrv Footprint.muIPV [tyN1, tyN1, __specTyAssign4, __specTyProofWH, __specTyCSP2_4] []
      (.imp
        (.sub tyN1 tyN1
          (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4))))
          (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4)))))
        (.sub tyN1 tyN1
          (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4))))
          (.mul (.mul (ktmNat 6) (.var 1))
            (count_ff (alpha_red (.var 3) (.var 4)))))) :=
  alpha_red_gap_preserve

def __spec_all :=
  (PLift.up __spec_def_eval, PLift.up __spec_def_eval_dec, PLift.up __spec_def_alpha,
   PLift.up __spec_subst_eval_2csp4_at, PLift.up __spec_subst_eval_2csp4,
   PLift.up __spec_subst_eval_2csp4_dec_at, PLift.up __spec_subst_eval_2csp4_dec,
   PLift.up __spec_subst_alpha_red_at, PLift.up __spec_subst_alpha_red,
   PLift.up __spec_subst_wh_consistent, PLift.up __spec_subst_w2_len, PLift.up __spec_subst_count_ff,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4,
   PLift.up __spec_5, PLift.up __spec_6, PLift.up __spec_7, PLift.up __spec_8,
   PLift.up __spec_9, PLift.up __spec_10, PLift.up __spec_11, PLift.up __spec_12,
   PLift.up __spec_13, PLift.up __spec_14, PLift.up __spec_15, PLift.up __spec_16,
   PLift.up __spec_17)

#print axioms __spec_all
""",

    "P4": LEAN_PREAMBLE + """
private def __specSampleVS : KTm := ktmCons tyN1 (ktmSucc ktmZeroN1) (ktmNil tyN1)

theorem __spec_def_sum_sq :
    sum_sq_vals (.var 0) =
    sum_sq_at (.mul (sum_vals (.var 0)) (sum_vals (.var 0))) (.var 0) := rfl

theorem __spec_subst_sum_vals :
    ktmSubst (scons __specSampleVS KTm.var) (sum_vals (.var 0)) =
    sum_vals __specSampleVS := rfl

theorem __spec_subst_count_pos :
    ktmSubst (scons __specSampleVS KTm.var) (count_pos (.var 0)) =
    count_pos __specSampleVS := rfl

theorem __spec_subst_sum_sq_at :
    ktmSubst (scons (ktmNat 10) (scons __specSampleVS KTm.var))
      (sum_sq_at (.var 0) (.var 1)) =
    sum_sq_at (ktmNat 10) __specSampleVS := rfl

theorem __spec_subst_sum_sq_vals :
    ktmSubst (scons __specSampleVS KTm.var) (sum_sq_vals (.var 0)) =
    sum_sq_vals __specSampleVS := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (sum_vals (ktmNil tyN1)) ktmZeroN1) :=
  sum_vals_nil

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyList tyN1] []
      (.eq tyN1
        (sum_vals (ktmCons tyN1 (.var 0) (.var 1)))
        (.add (.var 0) (sum_vals (.var 1)))) :=
  sum_vals_cons

theorem __spec_3 :
    NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_pos (ktmNil tyN1)) ktmZeroN1) :=
  count_pos_nil

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, tyList tyN1] []
      (.eq tyN1
        (count_pos (ktmCons tyN1 (.var 0) (.var 1)))
        (.case (.out (.var 0))
          (ktmShift (count_pos (.var 1)))
          (ktmSucc (ktmShift (count_pos (.var 1)))))) :=
  count_pos_cons

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyN1] []
      (.eq tyN1 (sum_sq_at (.var 0) (ktmNil tyN1)) ktmZeroN1) :=
  sum_sq_at_nil

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyList tyN1] []
      (.imp
        (.sub tyN1 tyN1
          (.mul (sum_vals (ktmCons tyN1 (.var 1) (.var 2)))
                (sum_vals (ktmCons tyN1 (.var 1) (.var 2))))
          (.var 0))
        (.eq tyN1
          (sum_sq_at (.var 0) (ktmCons tyN1 (.var 1) (.var 2)))
          (.add (.mul (.var 1) (.var 1)) (sum_sq_at (.var 0) (.var 2))))) :=
  sum_sq_at_cons

theorem __spec_7 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.sub tyN1 tyN1
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) :=
  two_ab_le_sq_add_sq

theorem __spec_8 :
    NDPrv Footprint.muIPV [tyList tyN1] []
      (.sub tyN1 tyN1
        (.mul (sum_vals (.var 0)) (sum_vals (.var 0)))
        (.mul (count_pos (.var 0)) (sum_sq_vals (.var 0)))) :=
  paley_zygmund_second_moment

theorem __spec_9 :
    NDPrv Footprint.muIPV [tyList tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1
          (sum_sq_vals (.var 0))
          (.mul (.var 1) (sum_vals (.var 0))))
        (.sub tyN1 tyN1
          (sum_vals (.var 0))
          (.mul (.var 1) (count_pos (.var 0))))) :=
  dinur_walk_amplification

def __spec_all :=
  (PLift.up __spec_def_sum_sq,
   PLift.up __spec_subst_sum_vals, PLift.up __spec_subst_count_pos,
   PLift.up __spec_subst_sum_sq_at, PLift.up __spec_subst_sum_sq_vals,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4,
   PLift.up __spec_5, PLift.up __spec_6, PLift.up __spec_7, PLift.up __spec_8,
   PLift.up __spec_9)

#print axioms __spec_all
""",

    "P5": LEAN_PREAMBLE + """
theorem __spec_subst_amp_unsat_at :
    ktmSubst (scons (ktmNat 4) (scons (ktmSucc ktmZeroN1) (scons ktmZeroN1 KTm.var)))
      (amp_unsat_at (.var 0) (.var 1) (.var 2)) =
    amp_unsat_at (ktmNat 4) (ktmSucc ktmZeroN1) ktmZeroN1 := rfl

theorem __spec_1 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1 (.var 1) (.var 0))
        (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) ktmZeroN1) (.var 1))) :=
  amp_unsat_at_zero

theorem __spec_2 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1
          (.add (amp_unsat_at (.var 0) (.var 1) (.var 2))
                (amp_unsat_at (.var 0) (.var 1) (.var 2)))
          (.var 0))
        (.eq tyN1
          (amp_unsat_at (.var 0) (.var 1) (ktmSucc (.var 2)))
          (.add (amp_unsat_at (.var 0) (.var 1) (.var 2))
                (amp_unsat_at (.var 0) (.var 1) (.var 2))))) :=
  amp_unsat_at_succ

theorem __spec_3 :
    NDPrv Footprint.muIPV [tyN1, tyN1] []
      (.eq tyN1 (amp_unsat_at (.var 0) ktmZeroN1 (.var 1)) ktmZeroN1) :=
  cl_amp_completeness

theorem __spec_4 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 1))
        (.imp
          (.sub tyN1 tyN1 (.var 1) (.var 0))
          (.imp
            (kfmBForallSub tyN1 tyN1 (.var 2)
              (.imp
                (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 3))
                (.sub tyN1 tyN1
                  (.add (amp_unsat_at (.var 1) (.var 2) (.var 0))
                        (amp_unsat_at (.var 1) (.var 2) (.var 0)))
                  (.var 1))))
            (.eq tyN1
              (.mul (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 2)) (.var 1))
              (amp_unsat_at (.var 0) (.var 1) (.var 2)))))) :=
  cl_amp_linear_factor

theorem __spec_5 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] []
      (.imp
        (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 2))
        (.imp
          (.sub tyN1 tyN1 (.var 2) (.var 0))
          (.imp
            (kfmBForallSub tyN1 tyN1 (.var 3)
              (.imp
                (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 4))
                (.sub tyN1 tyN1
                  (.add (amp_unsat_at (.var 1) (.var 3) (.var 0))
                        (amp_unsat_at (.var 1) (.var 3) (.var 0)))
                  (.var 1))))
            (.imp
              (.sub tyN1 tyN1
                (.var 1)
                (.mul (ktmNat 3) (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 3))))
              (.sub tyN1 tyN1
                (.var 1)
                (.mul (ktmNat 3) (amp_unsat_at (.var 0) (.var 2) (.var 3)))))))) :=
  pcp_log_rounds_reach_cap

theorem __spec_6 :
    NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] []
      (.imp
        (.eq tyN1 (.add (.var 0) (.var 1)) (.var 2))
        (.imp
          (.sub tyN1 tyN1 (.var 2) (.mul (ktmNat 3) (.var 1)))
          (.sub tyN1 tyN1
            (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
            (.mul (.var 2) (.var 2))))) :=
  pcp_rep2_soundness_half

theorem __spec_7 :
    NDPrv Footprint.muPV [tyN1, tyN1, tyN1] []
      (.exists_ tyN1
        (.forall_ tyN1
          (.imp
            (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4))
            (.eq tyN1 (amp_unsat_at (.var 2) (.var 1) (.var 3)) (.var 4))))) :=
  pcp_gap_target_kpt

def __spec_all :=
  (PLift.up __spec_subst_amp_unsat_at,
   PLift.up __spec_1, PLift.up __spec_2, PLift.up __spec_3, PLift.up __spec_4,
   PLift.up __spec_5, PLift.up __spec_6, PLift.up __spec_7)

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
        print("Usage: verify_exp5.py <trial_dir>", file=sys.stderr)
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
