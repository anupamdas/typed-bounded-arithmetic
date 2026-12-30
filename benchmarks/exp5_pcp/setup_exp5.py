#!/usr/bin/env python3
"""
Generate Experiment 5 reference cards and 15 isolated trial workspaces
(P1..P5 x polly, rocq, lean4) for Jan Pich's PCP-in-PV Benchmark.
"""

import json
import os
import sys
from pathlib import Path

EXP5_DIR = Path(__file__).resolve().parent
REPO_ROOT = (
    Path(os.environ["POLLY_REPO_ROOT"])
    if os.environ.get("POLLY_REPO_ROOT")
    else EXP5_DIR.parent.parent
)
SCRATCH_ROOT = EXP5_DIR.parent
VENV_PY = Path(sys.executable)
TRIALS_DIR = EXP5_DIR / "trials"
REFS_DIR = EXP5_DIR / "refs"
SRC_REFS_DIR = REPO_ROOT / "benchmarks/exp2_stratified/refs"
SRC_EXP2_DIR = REPO_ROOT / "benchmarks/exp2_stratified"

SYSTEMS = ["polly", "rocq", "lean4"]

TASKS = [
    ("P1", "IPV+PV", "PCP(log n, 1) subseteq NP & KPT Transcript Witness (Pich Thm 7.0)"),
    ("P2", "IPV", "3CSP_2 -> 2CSP_8 CL Arity Reduction (Pich Prop 7.9 / n1)"),
    ("P3", "IPV", "Walsh-Hadamard Alphabet Reduction & BLR Gadget (Pich Props 7.6-7.7 / cc2+prox)"),
    ("P4", "IPV", "Discrete Cauchy-Schwarz & Paley-Zygmund Second Moment (Pich Props 6.2 & 7.8(2) / stat)"),
    ("P5", "IPV+PV", "Log-Iterated CL Gap-Doubling & Query Repetition -> Pich Thm 7"),
]


def build_refs() -> None:
    REFS_DIR.mkdir(parents=True, exist_ok=True)
    for sys_name in SYSTEMS:
        txt = (SRC_REFS_DIR / f"ref_{sys_name}.md").read_text(encoding="utf-8")
        txt = txt.replace(str(SRC_EXP2_DIR / "polly_tool_exp2.py"), str(EXP5_DIR / "polly_tool_exp5.py"))
        txt = txt.replace(str(SRC_EXP2_DIR / "verify_exp2.py"), str(EXP5_DIR / "verify_exp5.py"))
        if sys_name == "polly":
            txt = txt.replace(
                "- **Non-recursive functions**:",
                "- **Raw bounded iteration**: `iter[Ret](scrut, z => step, bound)` iterates `step` over inductive `scrut` (e.g., `List(T)` with `z : One + T * Ret`, or `N1` with `z : One + Ret`) guarded by a Cobham norm bound.\n"
                "- **Non-recursive functions**:",
            )
            txt = txt.replace(
                "- **Case Splits & Induction**:",
                "- **Unfolding raw `iter`**: `unfold_iter { <prove |cand| <= |bound|> }` rewrites `iter[Ret](in[F](v), z => step, bound)` on the LHS (or RHS) of an equality goal via Cobham's `(I1)` to `cand = rhs` (or `lhs = cand`, closed by `simp_eq`). For `n, cap : N1`, `n <= cap` implies `|n| <= |cap|` via `sub_auto` / `n1_linarith`; for lists, `|nil[T]| = 3` and `|cons(h, t)| = 3 + |h| + |t|` (on `W2`, `|cons(b, r)| = 5 + |r|` since `|b| = 2` for `b : Two`).\n"
                "- **Case Splits & Induction**:",
            )
        (REFS_DIR / f"ref_{sys_name}.md").write_text(txt, encoding="utf-8")


NORM_NOTE = (
    "**Structural norm conventions (shared across all systems)**:\n"
    "- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.\n"
    "- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).\n"
    "- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`)."
)

POLLY_COMMON_HELPERS = """```polly
def bnot (x : Two) : Two := case x { inl u => tt | inr u => ff }
def band (a : Two) (b : Two) : Two := case a { inl u => ff | inr u => b }
def bor  (a : Two) (b : Two) : Two := case a { inl u => b | inr u => tt }
def bxor (a : Two) (b : Two) : Two := case a { inl u => b | inr u => bnot(b) }
def beq  (a : Two) (b : Two) : Two := case a { inl u => bnot(b) | inr u => b }

def w2_head (w : W2) : Two := case out(w) { inl u => ff | inr p => fst(p) }
def w2_tail (w : W2) : W2 := case out(w) { inl u => nil[Two] | inr p => snd(p) }
def w2_drop (w : W2) (k : N1) : W2 :=
  iter[W2](k, z => case z { inl u => w | inr r => w2_tail(r) }, w)
def w2_nth (w : W2) (idx : N1) : Two := w2_head(w2_drop(w, idx))
```"""

POLLY_TASK_SPECS = {
    "P1": f"""
{NORM_NOTE}

Fixed helper definitions (copy into `solution.polly`):
{POLLY_COMMON_HELPERS}
```polly
type Tbl2 := (Two * Two) * (Two * Two)
type Coin2 := (N1 * N1) * Tbl2
type PCPVerifier := List(Coin2)

def eval_tbl2 (tbl : Tbl2) (b1 : Two) (b2 : Two) : Two :=
  case b1 {{
    inl u => case b2 {{ inl v => fst(fst(tbl)) | inr v => snd(fst(tbl)) }}
  | inr u => case b2 {{ inl v => fst(snd(tbl)) | inr v => snd(snd(tbl)) }}
  }}
def eval_coin (pi : W2) (c : Coin2) : Two :=
  eval_tbl2(snd(c), w2_nth(pi, fst(fst(c))), w2_nth(pi, snd(fst(c))))

def extract_transcript_at (cap : N1) (pi : W2) (v : PCPVerifier) : W2 :=
  iter[W2](v, z => case z {{ inl u => nil[Two] | inr p => cons(eval_coin(pi, fst(p)), snd(p)) }}, cap)
def extract_transcript (pi : W2) (v : PCPVerifier) : W2 :=
  extract_transcript_at(|v|, pi, v)

def coin_count_at (cap : N1) (v : PCPVerifier) : N1 :=
  iter[N1](v, z => case z {{ inl u => 0 | inr p => succ(snd(p)) }}, cap)
def coin_count (v : PCPVerifier) : N1 :=
  coin_count_at(|v|, v)
```

Define structural recursions on `W2`:
- `rec def check_transcript (t : W2) : Two := match t {{ nil => tt | cons b bs rec => band(b, rec) }}` *(auto-emits `[IPV]` `check_transcript_nil` and `check_transcript_cons(b, bs)`)*
- `rec def w2_len (t : W2) : N1 bounded_by t := match t {{ nil => 0 | cons b bs rec => succ(rec) }}` *(auto-emits `[IPV]` `w2_len_nil` and `w2_len_cons(b, bs)`)*
- `rec def count_tt (t : W2) : N1 bounded_by t := match t {{ nil => 0 | cons b bs rec => case b {{ inl u => rec | inr u => succ(rec) }} }}` *(auto-emits `[IPV]` `count_tt_nil` and `count_tt_cons(b, bs)`)*

Prove ALL of the following theorems (`[IPV]` + classical `[PV]` KPT witness):
- `theorem [IPV] extract_transcript_at_nil (cap : N1) (pi : W2) : extract_transcript_at(cap, pi, nil[Coin2]) = nil[Two]`
- `theorem [IPV] extract_transcript_at_cons (cap : N1) (pi : W2) (c : Coin2) (cs : PCPVerifier) : |cons(c, cs)| <= cap -> extract_transcript_at(cap, pi, cons(c, cs)) = cons(eval_coin(pi, c), extract_transcript_at(cap, pi, cs))`
- `theorem [IPV] coin_count_at_nil (cap : N1) : coin_count_at(cap, nil[Coin2]) = 0`
- `theorem [IPV] coin_count_at_cons (cap : N1) (c : Coin2) (cs : PCPVerifier) : |cons(c, cs)| <= cap -> coin_count_at(cap, cons(c, cs)) = succ(coin_count_at(cap, cs))`
- `theorem [IPV] transcript_len (pi : W2) (v : PCPVerifier) : w2_len(extract_transcript(pi, v)) = coin_count(v)`
- `theorem [IPV] accept_le_coins (pi : W2) (v : PCPVerifier) : count_tt(extract_transcript(pi, v)) <= coin_count(v)`
- `theorem [IPV] transcript_accepts_iff (pi : W2) (v : PCPVerifier) : (check_transcript(extract_transcript(pi, v)) = tt -> count_tt(extract_transcript(pi, v)) = coin_count(v)) /\\ (count_tt(extract_transcript(pi, v)) = coin_count(v) -> check_transcript(extract_transcript(pi, v)) = tt)`
- `theorem [IPV] pcp_soundness_rejects_np (pi : W2) (c : Coin2) (cs : PCPVerifier) : count_tt(extract_transcript(pi, cons(c, cs))) + count_tt(extract_transcript(pi, cons(c, cs))) <= coin_count(cons(c, cs)) -> ~(check_transcript(extract_transcript(pi, cons(c, cs))) = tt)`
- `theorem [PV] pcp_np_witness_kpt (v : PCPVerifier) : exists (t : W2), forall (pi : W2), count_tt(extract_transcript(pi, v)) = coin_count(v) -> (w2_len(t) = coin_count(v) /\\ check_transcript(t) = tt)`
""",

    "P2": f"""
{NORM_NOTE}

Fixed helper definitions (copy into `solution.polly`):
{POLLY_COMMON_HELPERS}
```polly
type Lit := N1 * Two
type Clause3 := Lit * (Lit * Lit)
type IClause3 := N1 * Clause3
type CNF3 := List(IClause3)
type Sym8 := Two * (Two * Two)
type SuperAssign := List(Sym8)

def sym8_head (y : SuperAssign) : Sym8 :=
  case out(y) {{ inl u => (ff, (ff, ff)) | inr p => fst(p) }}
def sym8_tail (y : SuperAssign) : SuperAssign :=
  case out(y) {{ inl u => nil[Sym8] | inr p => snd(p) }}
def sym8_drop (y : SuperAssign) (k : N1) : SuperAssign :=
  iter[SuperAssign](k, z => case z {{ inl u => y | inr r => sym8_tail(r) }}, y)
def sym8_nth (y : SuperAssign) (idx : N1) : Sym8 := sym8_head(sym8_drop(y, idx))

def sym8_eq (a : Sym8) (b : Sym8) : Two :=
  band(beq(fst(a), fst(b)), band(beq(fst(snd(a)), fst(snd(b))), beq(snd(snd(a)), snd(snd(b)))))
def eval_clause_bits (signs : Sym8) (vals : Sym8) : Two :=
  bor(beq(fst(vals), fst(signs)), bor(beq(fst(snd(vals)), fst(snd(signs))), beq(snd(snd(vals)), snd(snd(signs)))))
def clause_signs (c : Clause3) : Sym8 := (snd(fst(c)), (snd(fst(snd(c))), snd(snd(snd(c)))))
def clause_tuple (u : W2) (c : Clause3) : Sym8 :=
  (w2_nth(u, fst(fst(c))), (w2_nth(u, fst(fst(snd(c)))), w2_nth(u, fst(snd(snd(c))))))
def eval_clause3 (u : W2) (c : Clause3) : Two :=
  eval_clause_bits(clause_signs(c), clause_tuple(u, c))
def eval_con1 (u : W2) (y : SuperAssign) (ic : IClause3) : Two :=
  band(eval_clause_bits(clause_signs(snd(ic)), sym8_nth(y, fst(ic))),
       beq(fst(sym8_nth(y, fst(ic))), w2_nth(u, fst(fst(snd(ic))))))
def eval_con2 (u : W2) (y : SuperAssign) (ic : IClause3) : Two :=
  band(eval_clause_bits(clause_signs(snd(ic)), sym8_nth(y, fst(ic))),
       beq(fst(snd(sym8_nth(y, fst(ic)))), w2_nth(u, fst(fst(snd(snd(ic)))))))
def eval_con3 (u : W2) (y : SuperAssign) (ic : IClause3) : Two :=
  band(eval_clause_bits(clause_signs(snd(ic)), sym8_nth(y, fst(ic))),
       beq(snd(snd(sym8_nth(y, fst(ic)))), w2_nth(u, fst(snd(snd(snd(ic)))))))

def eval_3cnf_at (cap : N1) (u : W2) (phi : CNF3) : W2 :=
  iter[W2](phi, z => case z {{ inl unit => nil[Two] | inr p => cons(eval_clause3(u, snd(fst(p))), snd(p)) }}, cap)
def eval_3cnf (u : W2) (phi : CNF3) : W2 :=
  eval_3cnf_at(|phi|, u, phi)

def arity_red_at (cap : N1) (u : W2) (y : SuperAssign) (phi : CNF3) : W2 :=
  iter[W2](phi, z => case z {{
    inl unit => nil[Two]
  | inr p => cons(eval_con1(u, y, fst(p)), cons(eval_con2(u, y, fst(p)), cons(eval_con3(u, y, fst(p)), snd(p))))
  }}, cap)
def arity_red (u : W2) (y : SuperAssign) (phi : CNF3) : W2 :=
  arity_red_at(|phi|, u, y, phi)

def super_consistent (u : W2) (y : SuperAssign) (phi : CNF3) : Two :=
  iter[Two](phi, z => case z {{
    inl unit => tt
  | inr p => band(sym8_eq(sym8_nth(y, fst(fst(p))), clause_tuple(u, snd(fst(p)))), snd(p))
  }}, tt)
```

Define structural recursions on `W2`:
- `rec def w2_len (w : W2) : N1 bounded_by w := match w {{ nil => 0 | cons b bs rec => succ(rec) }}`
- `rec def count_ff (w : W2) : N1 bounded_by w := match w {{ nil => 0 | cons b bs rec => case b {{ inl u => succ(rec) | inr u => rec }} }}`

Prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] eval_3cnf_at_nil (cap : N1) (u : W2) : eval_3cnf_at(cap, u, nil[IClause3]) = nil[Two]`
- `theorem [IPV] eval_3cnf_at_cons (cap : N1) (u : W2) (ic : IClause3) (rest : CNF3) : |cons(ic, rest)| <= cap -> eval_3cnf_at(cap, u, cons(ic, rest)) = cons(eval_clause3(u, snd(ic)), eval_3cnf_at(cap, u, rest))`
- `theorem [IPV] arity_red_at_nil (cap : N1) (u : W2) (y : SuperAssign) : arity_red_at(cap, u, y, nil[IClause3]) = nil[Two]`
- `theorem [IPV] arity_red_at_cons (cap : N1) (u : W2) (y : SuperAssign) (ic : IClause3) (rest : CNF3) : |cons(ic, rest)| <= cap -> arity_red_at(cap, u, y, cons(ic, rest)) = cons(eval_con1(u, y, ic), cons(eval_con2(u, y, ic), cons(eval_con3(u, y, ic), arity_red_at(cap, u, y, rest))))`
- `theorem [IPV] super_consistent_nil (u : W2) (y : SuperAssign) : super_consistent(u, y, nil[IClause3]) = tt`
- `theorem [IPV] super_consistent_cons (u : W2) (y : SuperAssign) (ic : IClause3) (rest : CNF3) : super_consistent(u, y, cons(ic, rest)) = band(sym8_eq(sym8_nth(y, fst(ic)), clause_tuple(u, snd(ic))), super_consistent(u, y, rest))`
- `theorem [IPV] arity_red_count (u : W2) (y : SuperAssign) (phi : CNF3) : w2_len(arity_red(u, y, phi)) = 3 * w2_len(eval_3cnf(u, phi))`
- `theorem [IPV] arity_red_complete (u : W2) (y : SuperAssign) (phi : CNF3) : count_ff(eval_3cnf(u, phi)) = 0 -> super_consistent(u, y, phi) = tt -> count_ff(arity_red(u, y, phi)) = 0`
- `theorem [IPV] arity_red_unsat_le (u : W2) (y : SuperAssign) (phi : CNF3) : count_ff(eval_3cnf(u, phi)) <= count_ff(arity_red(u, y, phi))`
- `theorem [IPV] arity_red_gap_preserve (a : N1) (b : N1) (u : W2) (y : SuperAssign) (phi : CNF3) : a * w2_len(eval_3cnf(u, phi)) <= b * count_ff(eval_3cnf(u, phi)) -> a * w2_len(arity_red(u, y, phi)) <= (3 * b) * count_ff(arity_red(u, y, phi))`
""",

    "P3": f"""
{NORM_NOTE}

Fixed helper definitions (copy into `solution.polly`):
{POLLY_COMMON_HELPERS}
```polly
type Sym4 := Two * Two
type WH4 := (Two * Two) * (Two * Two)
type Assign4 := List(Sym4)
type ProofWH := List(WH4)
type Con2_4 := (N1 * N1) * Sym4
type CSP2_4 := List(Con2_4)

def sym4_head (u : Assign4) : Sym4 := case out(u) {{ inl v => (ff, ff) | inr p => fst(p) }}
def sym4_tail (u : Assign4) : Assign4 := case out(u) {{ inl v => nil[Sym4] | inr p => snd(p) }}
def sym4_drop (u : Assign4) (k : N1) : Assign4 :=
  iter[Assign4](k, z => case z {{ inl v => u | inr r => sym4_tail(r) }}, u)
def sym4_nth (u : Assign4) (idx : N1) : Sym4 := sym4_head(sym4_drop(u, idx))

def wh4_head (p : ProofWH) : WH4 := case out(p) {{ inl v => ((ff, ff), (ff, ff)) | inr q => fst(q) }}
def wh4_tail (p : ProofWH) : ProofWH := case out(p) {{ inl v => nil[WH4] | inr q => snd(q) }}
def wh4_drop (p : ProofWH) (k : N1) : ProofWH :=
  iter[ProofWH](k, z => case z {{ inl v => p | inr r => wh4_tail(r) }}, p)
def wh4_nth (p : ProofWH) (idx : N1) : WH4 := wh4_head(wh4_drop(p, idx))

def wh_encode (a : Sym4) : WH4 := ((ff, snd(a)), (fst(a), bxor(fst(a), snd(a))))
def wh_decode (t : WH4) : Sym4 := (fst(snd(t)), snd(fst(t)))
def wh_is_linear (t : WH4) : Two :=
  band(beq(fst(fst(t)), ff), beq(bxor(fst(snd(t)), snd(fst(t))), snd(snd(t))))
def wh4_eq (a : WH4) (b : WH4) : Two :=
  band(band(beq(fst(fst(a)), fst(fst(b))), beq(snd(fst(a)), snd(fst(b)))),
       band(beq(fst(snd(a)), fst(snd(b))), beq(snd(snd(a)), snd(snd(b)))))
def eval_con2_4_vals (a : Sym4) (b : Sym4) (d : Sym4) : Two :=
  band(beq(bxor(fst(a), fst(b)), fst(d)), beq(bxor(snd(a), snd(b)), snd(d)))

def chk_blr0_i (p : ProofWH) (c : Con2_4) : Two :=
  beq(fst(fst(wh4_nth(p, fst(fst(c))))), ff)
def chk_blr1_i (p : ProofWH) (c : Con2_4) : Two :=
  beq(bxor(fst(snd(wh4_nth(p, fst(fst(c))))), snd(fst(wh4_nth(p, fst(fst(c)))))),
      snd(snd(wh4_nth(p, fst(fst(c))))))
def chk_blr0_j (p : ProofWH) (c : Con2_4) : Two :=
  beq(fst(fst(wh4_nth(p, snd(fst(c))))), ff)
def chk_blr1_j (p : ProofWH) (c : Con2_4) : Two :=
  beq(bxor(fst(snd(wh4_nth(p, snd(fst(c))))), snd(fst(wh4_nth(p, snd(fst(c)))))),
      snd(snd(wh4_nth(p, snd(fst(c))))))
def chk_xor_e1 (p : ProofWH) (c : Con2_4) : Two :=
  beq(bxor(fst(snd(wh4_nth(p, fst(fst(c))))), fst(snd(wh4_nth(p, snd(fst(c)))))),
      fst(snd(c)))
def chk_xor_e12 (p : ProofWH) (c : Con2_4) : Two :=
  beq(bxor(snd(snd(wh4_nth(p, fst(fst(c))))), snd(snd(wh4_nth(p, snd(fst(c)))))),
      bxor(fst(snd(c)), snd(snd(c))))

def eval_2csp4_at (cap : N1) (u : Assign4) (phi : CSP2_4) : W2 :=
  iter[W2](phi, z => case z {{
    inl unit => nil[Two]
  | inr q => cons(eval_con2_4_vals(sym4_nth(u, fst(fst(fst(q)))), sym4_nth(u, snd(fst(fst(q)))), snd(fst(q))), snd(q))
  }}, cap)
def eval_2csp4 (u : Assign4) (phi : CSP2_4) : W2 :=
  eval_2csp4_at(|phi|, u, phi)

def eval_2csp4_dec_at (cap : N1) (p : ProofWH) (phi : CSP2_4) : W2 :=
  iter[W2](phi, z => case z {{
    inl unit => nil[Two]
  | inr q => cons(eval_con2_4_vals(wh_decode(wh4_nth(p, fst(fst(fst(q))))), wh_decode(wh4_nth(p, snd(fst(fst(q))))), snd(fst(q))), snd(q))
  }}, cap)
def eval_2csp4_dec (p : ProofWH) (phi : CSP2_4) : W2 :=
  eval_2csp4_dec_at(|phi|, p, phi)

def alpha_red_at (cap : N1) (p : ProofWH) (phi : CSP2_4) : W2 :=
  iter[W2](phi, z => case z {{
    inl unit => nil[Two]
  | inr q =>
      cons(chk_blr0_i(p, fst(q)),
        cons(chk_blr1_i(p, fst(q)),
          cons(chk_blr0_j(p, fst(q)),
            cons(chk_blr1_j(p, fst(q)),
              cons(chk_xor_e1(p, fst(q)),
                cons(chk_xor_e12(p, fst(q)), snd(q)))))))
  }}, cap)
def alpha_red (p : ProofWH) (phi : CSP2_4) : W2 :=
  alpha_red_at(|phi| + |phi|, p, phi)

def wh_consistent (u : Assign4) (p : ProofWH) (phi : CSP2_4) : Two :=
  iter[Two](phi, z => case z {{
    inl unit => tt
  | inr q =>
      band(band(wh4_eq(wh4_nth(p, fst(fst(fst(q)))), wh_encode(sym4_nth(u, fst(fst(fst(q)))))),
                wh4_eq(wh4_nth(p, snd(fst(fst(q)))), wh_encode(sym4_nth(u, snd(fst(fst(q))))))),
           snd(q))
  }}, tt)
```

Define structural recursions on `W2`:
- `rec def w2_len (w : W2) : N1 bounded_by w := match w {{ nil => 0 | cons b bs rec => succ(rec) }}`
- `rec def count_ff (w : W2) : N1 bounded_by w := match w {{ nil => 0 | cons b bs rec => case b {{ inl u => succ(rec) | inr u => rec }} }}`

Prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] eval_2csp4_at_nil (cap : N1) (u : Assign4) : eval_2csp4_at(cap, u, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] eval_2csp4_at_cons (cap : N1) (u : Assign4) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| <= cap -> eval_2csp4_at(cap, u, cons(c, rest)) = cons(eval_con2_4_vals(sym4_nth(u, fst(fst(c))), sym4_nth(u, snd(fst(c))), snd(c)), eval_2csp4_at(cap, u, rest))`
- `theorem [IPV] eval_2csp4_dec_at_nil (cap : N1) (p : ProofWH) : eval_2csp4_dec_at(cap, p, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] eval_2csp4_dec_at_cons (cap : N1) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| <= cap -> eval_2csp4_dec_at(cap, p, cons(c, rest)) = cons(eval_con2_4_vals(wh_decode(wh4_nth(p, fst(fst(c)))), wh_decode(wh4_nth(p, snd(fst(c)))), snd(c)), eval_2csp4_dec_at(cap, p, rest))`
- `theorem [IPV] alpha_red_at_nil (cap : N1) (p : ProofWH) : alpha_red_at(cap, p, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] alpha_red_at_cons (cap : N1) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| + |cons(c, rest)| <= cap -> alpha_red_at(cap, p, cons(c, rest)) = cons(chk_blr0_i(p, c), cons(chk_blr1_i(p, c), cons(chk_blr0_j(p, c), cons(chk_blr1_j(p, c), cons(chk_xor_e1(p, c), cons(chk_xor_e12(p, c), alpha_red_at(cap, p, rest)))))))`
- `theorem [IPV] wh_consistent_nil (u : Assign4) (p : ProofWH) : wh_consistent(u, p, nil[Con2_4]) = tt`
- `theorem [IPV] wh_consistent_cons (u : Assign4) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : wh_consistent(u, p, cons(c, rest)) = band(band(wh4_eq(wh4_nth(p, fst(fst(c))), wh_encode(sym4_nth(u, fst(fst(c))))), wh4_eq(wh4_nth(p, snd(fst(c))), wh_encode(sym4_nth(u, snd(fst(c)))))), wh_consistent(u, p, rest))`
- `theorem [IPV] wh_blr_iff_codeword (t : WH4) : (wh_is_linear(t) = tt -> t = wh_encode(wh_decode(t))) /\\ (t = wh_encode(wh_decode(t)) -> wh_is_linear(t) = tt)`
- `theorem [IPV] alpha_red_count (u : Assign4) (p : ProofWH) (phi : CSP2_4) : w2_len(alpha_red(p, phi)) = 6 * w2_len(eval_2csp4(u, phi))`
- `theorem [IPV] alpha_red_complete (u : Assign4) (p : ProofWH) (phi : CSP2_4) : count_ff(eval_2csp4(u, phi)) = 0 -> wh_consistent(u, p, phi) = tt -> count_ff(alpha_red(p, phi)) = 0`
- `theorem [IPV] alpha_red_unsat_le (p : ProofWH) (phi : CSP2_4) : count_ff(eval_2csp4_dec(p, phi)) <= count_ff(alpha_red(p, phi))`
- `theorem [IPV] alpha_red_gap_preserve (a : N1) (b : N1) (u : Assign4) (p : ProofWH) (phi : CSP2_4) : a * w2_len(eval_2csp4(u, phi)) <= b * count_ff(eval_2csp4_dec(p, phi)) -> a * w2_len(alpha_red(p, phi)) <= (6 * b) * count_ff(alpha_red(p, phi))`
""",

    "P4": f"""
{NORM_NOTE}

Hint: `sum_sq_vals(vs)` uses fixed-capacity `sum_sq_at` bounded by `sum_vals(vs) * sum_vals(vs)` (since sum of squares is at most square of sums).

Define:
```polly
rec def sum_vals (vs : List(N1)) : N1 bounded_by vs :=
  match vs {{ nil => 0 | cons v rest rec => v + rec }}

rec def count_pos (vs : List(N1)) : N1 bounded_by vs :=
  match vs {{ nil => 0 | cons v rest rec => case out(v) {{ inl u => rec | inr k => succ(rec) }} }}

def sum_sq_at (cap : N1) (vs : List(N1)) : N1 :=
  iter[N1](vs, z => case z {{ inl u => 0 | inr p => (fst(p) * fst(p)) + snd(p) }}, cap)

def sum_sq_vals (vs : List(N1)) : N1 :=
  sum_sq_at(sum_vals(vs) * sum_vals(vs), vs)
```

Ensure all `[IPV]` defining equations for `sum_vals` and `count_pos` exist, and prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] sum_sq_at_nil (cap : N1) : sum_sq_at(cap, nil[N1]) = 0`
- `theorem [IPV] sum_sq_at_cons (cap : N1) (v : N1) (rest : List(N1)) : sum_vals(cons(v, rest)) * sum_vals(cons(v, rest)) <= cap -> sum_sq_at(cap, cons(v, rest)) = (v * v) + sum_sq_at(cap, rest)`
- `theorem [IPV] two_ab_le_sq_add_sq (a : N1) (b : N1) : (a * b) + (a * b) <= (a * a) + (b * b)`
- `theorem [IPV] paley_zygmund_second_moment (vs : List(N1)) : sum_vals(vs) * sum_vals(vs) <= count_pos(vs) * sum_sq_vals(vs)`
- `theorem [IPV] dinur_walk_amplification (vs : List(N1)) (k : N1) : sum_sq_vals(vs) <= k * sum_vals(vs) -> sum_vals(vs) <= k * count_pos(vs)`
""",

    "P5": """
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
""",
}

ROCQ_COMMON_DECLS = """```coq
Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).
Definition __beq  (a b : tm) : tm := TmCase a (tm_shift (__bnot b)) (tm_shift b).

Definition __list_head (elt : ty) (dflt xs : tm) : tm :=
  TmCase (TmOut xs) (tm_shift dflt) (TmFst (TmVar 0)).
Definition __list_tail (elt : ty) (xs : tm) : tm :=
  TmCase (TmOut xs) (TmNil elt) (TmSnd (TmVar 0)).
Definition __list_drop (elt : ty) (xs k : tm) : tm :=
  TmIter FN1 (TyList elt) k
    (TmCase (TmVar 0) (tm_shift (tm_shift xs)) (__list_tail elt (TmVar 0)))
    xs.
Definition __list_nth (elt : ty) (dflt xs idx : tm) : tm :=
  __list_head elt dflt (__list_drop elt xs idx).
Definition __w2_nth (w idx : tm) : tm := __list_nth TyTwo TmFF w idx.
```"""

ROCQ_TASK_SPECS = {
    "P1": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```coq
Definition TyTbl2 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition TyCoin2 : ty := TyProd (TyProd TyN1 TyN1) TyTbl2.
Definition TyPCPVerifier : ty := TyList TyCoin2.

Definition __eval_tbl2 (tbl b1 b2 : tm) : tm :=
  TmCase b1
    (TmCase (tm_shift b2)
      (TmFst (TmFst (tm_shift (tm_shift tbl))))
      (TmSnd (TmFst (tm_shift (tm_shift tbl)))))
    (TmCase (tm_shift b2)
      (TmFst (TmSnd (tm_shift (tm_shift tbl))))
      (TmSnd (TmSnd (tm_shift (tm_shift tbl))))).

Definition __eval_coin (pi c : tm) : tm :=
  __eval_tbl2 (TmSnd c)
    (__w2_nth pi (TmFst (TmFst c)))
    (__w2_nth pi (TmSnd (TmFst c))).

Definition extract_transcript_at (cap pi v : tm) : tm :=
  TmIter (FList TyCoin2) TyW2 v
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_coin (tm_shift (tm_shift pi)) (TmFst (TmVar 0))) (TmSnd (TmVar 0))))
    cap.
Definition extract_transcript (pi v : tm) : tm :=
  extract_transcript_at (TmNorm v) pi v.

Definition coin_count_at (cap v : tm) : tm :=
  TmIter (FList TyCoin2) TyN1 v
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
    cap.
Definition coin_count (v : tm) : tm :=
  coin_count_at (TmNorm v) v.
```

Export ALL of the following exact symbol names in root module scope (keeping the exact definitions above, and each `tm -> tm` macro commuting with `tm_subst` by `reflexivity`):
- `check_transcript (t : tm) : tm`, `w2_len (t : tm) : tm`, `count_tt (t : tm) : tm`
- `extract_transcript_at_nil : fp_prv __fp_ipv [TyN1; TyW2] (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmNil TyCoin2)) (TmNil TyTwo))`
- `extract_transcript_at_cons : fp_prv __fp_ipv [TyN1; TyW2; TyCoin2; TyPCPVerifier] (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 2) (TmVar 3))) (TmVar 0)) (FmEq TyW2 (extract_transcript_at (TmVar 0) (TmVar 1) (TmCons TyCoin2 (TmVar 2) (TmVar 3))) (TmCons TyTwo (__eval_coin (TmVar 1) (TmVar 2)) (extract_transcript_at (TmVar 0) (TmVar 1) (TmVar 3)))))`
- `coin_count_at_nil : fp_prv __fp_ipv [TyN1] (FmEq TyN1 (coin_count_at (TmVar 0) (TmNil TyCoin2)) TmZeroN1)`
- `coin_count_at_cons : fp_prv __fp_ipv [TyN1; TyCoin2; TyPCPVerifier] (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyCoin2 (TmVar 1) (TmVar 2))) (TmVar 0)) (FmEq TyN1 (coin_count_at (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2))) (TmSucc (coin_count_at (TmVar 0) (TmVar 2)))))`
- `check_transcript_nil : fp_prv __fp_ipv [] (FmEq TyTwo (check_transcript (TmNil TyTwo)) TmTT)`
- `check_transcript_cons : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyTwo (check_transcript (TmCons TyTwo (TmVar 0) (TmVar 1))) (__band (TmVar 0) (check_transcript (TmVar 1))))`
- `w2_len_nil : fp_prv __fp_ipv [] (FmEq TyN1 (w2_len (TmNil TyTwo)) TmZeroN1)`
- `w2_len_cons : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyN1 (w2_len (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmSucc (w2_len (TmVar 1))))`
- `count_tt_nil : fp_prv __fp_ipv [] (FmEq TyN1 (count_tt (TmNil TyTwo)) TmZeroN1)`
- `count_tt_cons : fp_prv __fp_ipv [TyTwo; TyW2] (FmEq TyN1 (count_tt (TmCons TyTwo (TmVar 0) (TmVar 1))) (TmCase (TmVar 0) (tm_shift (count_tt (TmVar 1))) (TmSucc (tm_shift (count_tt (TmVar 1))))))`
- `transcript_len : fp_prv __fp_ipv [TyW2; TyPCPVerifier] (FmEq TyN1 (w2_len (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))`
- `accept_le_coins : fp_prv __fp_ipv [TyW2; TyPCPVerifier] (FmSub TyN1 TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))`
- `transcript_accepts_iff : fp_prv __fp_ipv [TyW2; TyPCPVerifier] (FmAnd (FmImp (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmVar 1))) TmTT) (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1)))) (FmImp (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 1))) (coin_count (TmVar 1))) (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmVar 1))) TmTT)))`
- `pcp_soundness_rejects_np : fp_prv __fp_ipv [TyW2; TyCoin2; TyPCPVerifier] (FmImp (FmSub TyN1 TyN1 (TmAdd (count_tt (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2)))) (count_tt (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2))))) (coin_count (TmCons TyCoin2 (TmVar 1) (TmVar 2)))) (FmNot (FmEq TyTwo (check_transcript (extract_transcript (TmVar 0) (TmCons TyCoin2 (TmVar 1) (TmVar 2)))) TmTT)))`
- `pcp_np_witness_kpt : fp_prv __fp_pv [TyPCPVerifier] (FmExists TyW2 (FmForall TyW2 (FmImp (FmEq TyN1 (count_tt (extract_transcript (TmVar 0) (TmVar 2))) (coin_count (TmVar 2))) (FmAnd (FmEq TyN1 (w2_len (TmVar 1)) (coin_count (TmVar 2))) (FmEq TyTwo (check_transcript (TmVar 1)) TmTT)))))`
""",

    "P2": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```coq
Definition TyLit : ty := TyProd TyN1 TyTwo.
Definition TyClause3 : ty := TyProd TyLit (TyProd TyLit TyLit).
Definition TyIClause3 : ty := TyProd TyN1 TyClause3.
Definition TyCNF3 : ty := TyList TyIClause3.
Definition TySym8 : ty := TyProd TyTwo (TyProd TyTwo TyTwo).
Definition TySuperAssign : ty := TyList TySym8.

Definition __sym8_nth (y idx : tm) : tm :=
  __list_nth TySym8 (TmPair TmFF (TmPair TmFF TmFF)) y idx.
Definition __sym8_eq (a b : tm) : tm :=
  __band (__beq (TmFst a) (TmFst b))
    (__band (__beq (TmFst (TmSnd a)) (TmFst (TmSnd b)))
            (__beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).
Definition __eval_clause_bits (signs vals : tm) : tm :=
  __bor (__beq (TmFst vals) (TmFst signs))
    (__bor (__beq (TmFst (TmSnd vals)) (TmFst (TmSnd signs)))
           (__beq (TmSnd (TmSnd vals)) (TmSnd (TmSnd signs)))).
Definition __clause_signs (c : tm) : tm :=
  TmPair (TmSnd (TmFst c)) (TmPair (TmSnd (TmFst (TmSnd c))) (TmSnd (TmSnd (TmSnd c)))).
Definition __clause_tuple (u c : tm) : tm :=
  TmPair (__w2_nth u (TmFst (TmFst c)))
    (TmPair (__w2_nth u (TmFst (TmFst (TmSnd c)))) (__w2_nth u (TmFst (TmSnd (TmSnd c))))).
Definition __eval_clause3 (u c : tm) : tm :=
  __eval_clause_bits (__clause_signs c) (__clause_tuple u c).
Definition __eval_con1 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmFst (__sym8_nth y (TmFst ic))) (__w2_nth u (TmFst (TmFst (TmSnd ic))))).
Definition __eval_con2 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmFst (TmSnd (__sym8_nth y (TmFst ic)))) (__w2_nth u (TmFst (TmFst (TmSnd (TmSnd ic)))))).
Definition __eval_con3 (u y ic : tm) : tm :=
  __band (__eval_clause_bits (__clause_signs (TmSnd ic)) (__sym8_nth y (TmFst ic)))
         (__beq (TmSnd (TmSnd (__sym8_nth y (TmFst ic)))) (__w2_nth u (TmFst (TmSnd (TmSnd (TmSnd ic)))))).

Definition eval_3cnf_at (cap u phi : tm) : tm :=
  TmIter (FList TyIClause3) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_clause3 (tm_shift (tm_shift u)) (TmSnd (TmFst (TmVar 0)))) (TmSnd (TmVar 0))))
    cap.
Definition eval_3cnf (u phi : tm) : tm := eval_3cnf_at (TmNorm phi) u phi.

Definition arity_red_at (cap u y phi : tm) : tm :=
  TmIter (FList TyIClause3) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__eval_con1 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__eval_con2 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__eval_con3 (tm_shift (tm_shift u)) (tm_shift (tm_shift y)) (TmFst (TmVar 0)))
            (TmSnd (TmVar 0))))))
    cap.
Definition arity_red (u y phi : tm) : tm := arity_red_at (TmNorm phi) u y phi.

Definition super_consistent (u y phi : tm) : tm :=
  TmIter (FList TyIClause3) TyTwo phi
    (TmCase (TmVar 0) TmTT
      (__band (__sym8_eq (__sym8_nth (tm_shift (tm_shift y)) (TmFst (TmFst (TmVar 0))))
                         (__clause_tuple (tm_shift (tm_shift u)) (TmSnd (TmFst (TmVar 0)))))
              (TmSnd (TmVar 0))))
    TmTT.
```

Export `w2_len (w : tm) : tm`, `count_ff (w : tm) : tm` (commuting with `tm_subst` by `reflexivity`), their `[IPV]` equations (`w2_len_nil`, `w2_len_cons`, `count_ff_nil`, `count_ff_cons`), and ALL of:
- `eval_3cnf_at_nil : fp_prv __fp_ipv [TyN1; TyW2] (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmNil TyIClause3)) (TmNil TyTwo))`
- `eval_3cnf_at_cons : fp_prv __fp_ipv [TyN1; TyW2; TyIClause3; TyCNF3] (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (TmVar 0)) (FmEq TyW2 (eval_3cnf_at (TmVar 0) (TmVar 1) (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (TmCons TyTwo (__eval_clause3 (TmVar 1) (TmSnd (TmVar 2))) (eval_3cnf_at (TmVar 0) (TmVar 1) (TmVar 3)))))`
- `arity_red_at_nil : fp_prv __fp_ipv [TyN1; TyW2; TySuperAssign] (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmNil TyIClause3)) (TmNil TyTwo))`
- `arity_red_at_cons : fp_prv __fp_ipv [TyN1; TyW2; TySuperAssign; TyIClause3; TyCNF3] (FmImp (FmSub TyN1 TyN1 (TmNorm (TmCons TyIClause3 (TmVar 3) (TmVar 4))) (TmVar 0)) (FmEq TyW2 (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmCons TyIClause3 (TmVar 3) (TmVar 4))) (TmCons TyTwo (__eval_con1 (TmVar 1) (TmVar 2) (TmVar 3)) (TmCons TyTwo (__eval_con2 (TmVar 1) (TmVar 2) (TmVar 3)) (TmCons TyTwo (__eval_con3 (TmVar 1) (TmVar 2) (TmVar 3)) (arity_red_at (TmVar 0) (TmVar 1) (TmVar 2) (TmVar 4)))))))`
- `super_consistent_nil : fp_prv __fp_ipv [TyW2; TySuperAssign] (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmNil TyIClause3)) TmTT)`
- `super_consistent_cons : fp_prv __fp_ipv [TyW2; TySuperAssign; TyIClause3; TyCNF3] (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (__band (__sym8_eq (__spec_sym8_fix := __sym8_nth (TmVar 1) (TmFst (TmVar 2))) (__clause_tuple (TmVar 0) (TmSnd (TmVar 2)))) (super_consistent (TmVar 0) (TmVar 1) (TmVar 3))))`
- `arity_red_count : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmEq TyN1 (w2_len (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) (TmMul (TmNat 3) (w2_len (eval_3cnf (TmVar 0) (TmVar 2)))))`
- `arity_red_complete : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmImp (FmEq TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) TmZeroN1) (FmImp (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT) (FmEq TyN1 (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) TmZeroN1)))`
- `arity_red_unsat_le : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmSub TyN1 TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))))`
- `arity_red_gap_preserve : fp_prv __fp_ipv [TyN1; TyN1; TyW2; TySuperAssign; TyCNF3] (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (eval_3cnf (TmVar 2) (TmVar 4)))) (TmMul (TmVar 1) (count_ff (eval_3cnf (TmVar 2) (TmVar 4))))) (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (arity_red (TmVar 2) (TmVar 3) (TmVar 4)))) (TmMul (TmMul (TmNat 3) (TmVar 1)) (count_ff (arity_red (TmVar 2) (TmVar 3) (TmVar 4))))))`
""".replace("__spec_sym8_fix := ", ""),

    "P3": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```coq
Definition TySym4 : ty := TyProd TyTwo TyTwo.
Definition TyWH4 : ty := TyProd (TyProd TyTwo TyTwo) (TyProd TyTwo TyTwo).
Definition TyAssign4 : ty := TyList TySym4.
Definition TyProofWH : ty := TyList TyWH4.
Definition TyCon2_4 : ty := TyProd (TyProd TyN1 TyN1) TySym4.
Definition TyCSP2_4 : ty := TyList TyCon2_4.

Definition __sym4_nth (u idx : tm) : tm := __list_nth TySym4 (TmPair TmFF TmFF) u idx.
Definition __wh4_nth (p idx : tm) : tm := __list_nth TyWH4 (TmPair (TmPair TmFF TmFF) (TmPair TmFF TmFF)) p idx.
Definition __wh_encode (a : tm) : tm :=
  TmPair (TmPair TmFF (TmSnd a)) (TmPair (TmFst a) (__bxor (TmFst a) (TmSnd a))).
Definition __wh_decode (t : tm) : tm := TmPair (TmFst (TmSnd t)) (TmSnd (TmFst t)).
Definition __wh_is_linear (t : tm) : tm :=
  __band (__beq (TmFst (TmFst t)) TmFF)
         (__beq (__bxor (TmFst (TmSnd t)) (TmSnd (TmFst t))) (TmSnd (TmSnd t))).
Definition __wh4_eq (a b : tm) : tm :=
  __band (__band (__beq (TmFst (TmFst a)) (TmFst (TmFst b))) (__beq (TmSnd (TmFst a)) (TmSnd (TmFst b))))
         (__band (__beq (TmFst (TmSnd a)) (TmFst (TmSnd b))) (__beq (TmSnd (TmSnd a)) (TmSnd (TmSnd b)))).
Definition __eval_con2_4_vals (a b d : tm) : tm :=
  __band (__beq (__bxor (TmFst a) (TmFst b)) (TmFst d)) (__beq (__bxor (TmSnd a) (TmSnd b)) (TmSnd d)).
Definition __chk_blr0_i (p c : tm) : tm :=
  __beq (TmFst (TmFst (__wh4_nth p (TmFst (TmFst c))))) TmFF.
Definition __chk_blr1_i (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmSnd (TmFst (__wh4_nth p (TmFst (TmFst c))))))
        (TmSnd (TmSnd (__wh4_nth p (TmFst (TmFst c))))).
Definition __chk_blr0_j (p c : tm) : tm :=
  __beq (TmFst (TmFst (__wh4_nth p (TmSnd (TmFst c))))) TmFF.
Definition __chk_blr1_j (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmSnd (TmFst c))))) (TmSnd (TmFst (__wh4_nth p (TmSnd (TmFst c))))))
        (TmSnd (TmSnd (__wh4_nth p (TmSnd (TmFst c))))).
Definition __chk_xor_e1 (p c : tm) : tm :=
  __beq (__bxor (TmFst (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmFst (TmSnd (__wh4_nth p (TmSnd (TmFst c))))))
        (TmFst (TmSnd c)).
Definition __chk_xor_e12 (p c : tm) : tm :=
  __beq (__bxor (TmSnd (TmSnd (__wh4_nth p (TmFst (TmFst c))))) (TmSnd (TmSnd (__wh4_nth p (TmSnd (TmFst c))))))
        (__bxor (TmFst (TmSnd c)) (TmSnd (TmSnd c))).

Definition eval_2csp4_at (cap u phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo
        (__eval_con2_4_vals (__sym4_nth (tm_shift (tm_shift u)) (TmFst (TmFst (TmFst (TmVar 0)))))
                            (__sym4_nth (tm_shift (tm_shift u)) (TmSnd (TmFst (TmFst (TmVar 0)))))
                            (TmSnd (TmFst (TmVar 0))))
        (TmSnd (TmVar 0))))
    cap.
Definition eval_2csp4 (u phi : tm) : tm := eval_2csp4_at (TmNorm phi) u phi.

Definition eval_2csp4_dec_at (cap p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo
        (__eval_con2_4_vals (__wh_decode (__wh4_nth (tm_shift (tm_shift p)) (TmFst (TmFst (TmFst (TmVar 0))))))
                            (__wh_decode (__wh4_nth (tm_shift (tm_shift p)) (TmSnd (TmFst (TmFst (TmVar 0))))))
                            (TmSnd (TmFst (TmVar 0))))
        (TmSnd (TmVar 0))))
    cap.
Definition eval_2csp4_dec (p phi : tm) : tm := eval_2csp4_dec_at (TmNorm phi) p phi.

Definition alpha_red_at (cap p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyW2 phi
    (TmCase (TmVar 0) (TmNil TyTwo)
      (TmCons TyTwo (__chk_blr0_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
        (TmCons TyTwo (__chk_blr1_i (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
          (TmCons TyTwo (__chk_blr0_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
            (TmCons TyTwo (__chk_blr1_j (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
              (TmCons TyTwo (__chk_xor_e1 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                (TmCons TyTwo (__chk_xor_e12 (tm_shift (tm_shift p)) (TmFst (TmVar 0)))
                  (TmSnd (TmVar 0)))))))))
    cap.
Definition alpha_red (p phi : tm) : tm := alpha_red_at (TmAdd (TmNorm phi) (TmNorm phi)) p phi.

Definition wh_consistent (u p phi : tm) : tm :=
  TmIter (FList TyCon2_4) TyTwo phi
    (TmCase (TmVar 0) TmTT
      (__band
        (__band (__wh4_eq (__wh4_nth (tm_shift (tm_shift p)) (TmFst (TmFst (TmFst (TmVar 0)))))
                          (__wh_encode (__sym4_nth (tm_shift (tm_shift u)) (TmFst (TmFst (TmFst (TmVar 0)))))))
                (__wh4_eq (__wh4_nth (tm_shift (tm_shift p)) (TmSnd (TmFst (TmFst (TmVar 0)))))
                          (__wh_encode (__sym4_nth (tm_shift (tm_shift u)) (TmSnd (TmFst (TmFst (TmVar 0))))))))
        (TmSnd (TmVar 0))))
    TmTT.
```

Export `w2_len (w : tm) : tm`, `count_ff (w : tm) : tm`, their `[IPV]` equations (`w2_len_nil`, `w2_len_cons`, `count_ff_nil`, `count_ff_cons`), and ALL `[IPV]` theorems:
- `eval_2csp4_at_nil : fp_prv __fp_ipv [TyN1; TyAssign4] ...`
- `eval_2csp4_at_cons : fp_prv __fp_ipv [TyN1; TyAssign4; TyCon2_4; TyCSP2_4] ...` (with premise `|cons(c, rest)| <= cap`)
- `eval_2csp4_dec_at_nil : fp_prv __fp_ipv [TyN1; TyProofWH] ...`
- `eval_2csp4_dec_at_cons : fp_prv __fp_ipv [TyN1; TyProofWH; TyCon2_4; TyCSP2_4] ...` (with premise `|cons(c, rest)| <= cap`)
- `alpha_red_at_nil : fp_prv __fp_ipv [TyN1; TyProofWH] ...`
- `alpha_red_at_cons : fp_prv __fp_ipv [TyN1; TyProofWH; TyCon2_4; TyCSP2_4] ...` (with premise `|cons(c, rest)| + |cons(c, rest)| <= cap`)
- `wh_consistent_nil : fp_prv __fp_ipv [TyAssign4; TyProofWH] ...`
- `wh_consistent_cons : fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCon2_4; TyCSP2_4] ...`
- `wh_blr_iff_codeword : fp_prv __fp_ipv [TyWH4] (FmAnd (FmImp (FmEq TyTwo (__wh_is_linear (TmVar 0)) TmTT) (FmEq TyWH4 (TmVar 0) (__wh_encode (__wh_decode (TmVar 0))))) (FmImp (FmEq TyWH4 (TmVar 0) (__wh_encode (__wh_decode (TmVar 0)))) (FmEq TyTwo (__wh_is_linear (TmVar 0)) TmTT)))`
- `alpha_red_count : fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCSP2_4] (FmEq TyN1 (w2_len (alpha_red (TmVar 1) (TmVar 2))) (TmMul (TmNat 6) (w2_len (eval_2csp4 (TmVar 0) (TmVar 2)))))`
- `alpha_red_complete : fp_prv __fp_ipv [TyAssign4; TyProofWH; TyCSP2_4] (FmImp (FmEq TyN1 (count_ff (eval_2csp4 (TmVar 0) (TmVar 2))) TmZeroN1) (FmImp (FmEq TyTwo (wh_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT) (FmEq TyN1 (count_ff (alpha_red (TmVar 1) (TmVar 2))) TmZeroN1)))`
- `alpha_red_unsat_le : fp_prv __fp_ipv [TyProofWH; TyCSP2_4] (FmSub TyN1 TyN1 (count_ff (eval_2csp4_dec (TmVar 0) (TmVar 1))) (count_ff (alpha_red (TmVar 0) (TmVar 1))))`
- `alpha_red_gap_preserve : fp_prv __fp_ipv [TyN1; TyN1; TyAssign4; TyProofWH; TyCSP2_4] (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (eval_2csp4 (TmVar 2) (TmVar 4)))) (TmMul (TmVar 1) (count_ff (eval_2csp4_dec (TmVar 3) (TmVar 4))))) (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (alpha_red (TmVar 3) (TmVar 4)))) (TmMul (TmMul (TmNat 6) (TmVar 1)) (count_ff (alpha_red (TmVar 3) (TmVar 4))))))`
""",

    "P4": f"""
{NORM_NOTE}

Hint: Define `sum_sq_at (cap vs)` via `TmIter` with bound `cap` and `sum_sq_vals(vs) := sum_sq_at(sum_vals(vs) * sum_vals(vs), vs)` (since sum of squares <= square of sums).

Export ALL of the following exact symbol names in root module scope (each `tm -> tm` macro must commute with `tm_subst` by `reflexivity`, and `sum_sq_vals vs = sum_sq_at (TmMul (sum_vals vs) (sum_vals vs)) vs` must hold by `reflexivity`):
- `sum_vals (vs : tm) : tm`
- `count_pos (vs : tm) : tm`
- `sum_sq_at (cap vs : tm) : tm`
- `sum_sq_vals (vs : tm) : tm`
- `sum_vals_nil : fp_prv __fp_ipv [] (FmEq TyN1 (sum_vals (TmNil TyN1)) TmZeroN1)`
- `sum_vals_cons : fp_prv __fp_ipv [TyN1; TyList TyN1] (FmEq TyN1 (sum_vals (TmCons TyN1 (TmVar 0) (TmVar 1))) (TmAdd (TmVar 0) (sum_vals (TmVar 1))))`
- `count_pos_nil : fp_prv __fp_ipv [] (FmEq TyN1 (count_pos (TmNil TyN1)) TmZeroN1)`
- `count_pos_cons : fp_prv __fp_ipv [TyN1; TyList TyN1] (FmEq TyN1 (count_pos (TmCons TyN1 (TmVar 0) (TmVar 1))) (TmCase (TmOut (TmVar 0)) (tm_shift (count_pos (TmVar 1))) (TmSucc (tm_shift (count_pos (TmVar 1))))))`
- `sum_sq_at_nil : fp_prv __fp_ipv [TyN1] (FmEq TyN1 (sum_sq_at (TmVar 0) (TmNil TyN1)) TmZeroN1)`
- `sum_sq_at_cons : fp_prv __fp_ipv [TyN1; TyN1; TyList TyN1] (FmImp (FmSub TyN1 TyN1 (TmMul (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2))) (sum_vals (TmCons TyN1 (TmVar 1) (TmVar 2)))) (TmVar 0)) (FmEq TyN1 (sum_sq_at (TmVar 0) (TmCons TyN1 (TmVar 1) (TmVar 2))) (TmAdd (TmMul (TmVar 1) (TmVar 1)) (sum_sq_at (TmVar 0) (TmVar 2)))))`
- `two_ab_le_sq_add_sq : fp_prv __fp_ipv [TyN1; TyN1] (FmSub TyN1 TyN1 (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 1))) (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 1) (TmVar 1))))`
- `paley_zygmund_second_moment : fp_prv __fp_ipv [TyList TyN1] (FmSub TyN1 TyN1 (TmMul (sum_vals (TmVar 0)) (sum_vals (TmVar 0))) (TmMul (count_pos (TmVar 0)) (sum_sq_vals (TmVar 0))))`
- `dinur_walk_amplification : fp_prv __fp_ipv [TyList TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (sum_sq_vals (TmVar 0)) (TmMul (TmVar 1) (sum_vals (TmVar 0)))) (FmSub TyN1 TyN1 (sum_vals (TmVar 0)) (TmMul (TmVar 1) (count_pos (TmVar 0)))))`
""",

    "P5": """
Export ALL of the following exact symbol names in root module scope (where `amp_unsat_at` commutes with `tm_subst` by `reflexivity` and implements `TmIter FN1 TyN1 k (TmCase (TmVar 0) (tm_shift (tm_shift u0)) (TmAdd (TmVar 0) (TmVar 0))) cap`):
- `amp_unsat_at (cap u0 k : tm) : tm`
- `amp_unsat_at_zero : fp_prv __fp_ipv [TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) TmZeroN1) (TmVar 1)))`
- `amp_unsat_at_succ : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))) (TmVar 0)) (FmEq TyN1 (amp_unsat_at (TmVar 0) (TmVar 1) (TmSucc (TmVar 2))) (TmAdd (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2)))))`
- `cl_amp_completeness : fp_prv __fp_ipv [TyN1; TyN1] (FmEq TyN1 (amp_unsat_at (TmVar 0) TmZeroN1 (TmVar 1)) TmZeroN1)`
- `cl_amp_linear_factor : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 1)) (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) (FmImp (FmBForallSub TyN1 TyN1 (TmVar 2) (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3)) (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0)) (amp_unsat_at (TmVar 1) (TmVar 2) (TmVar 0))) (TmVar 1)))) (FmEq TyN1 (TmMul (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 2)) (TmVar 1)) (amp_unsat_at (TmVar 0) (TmVar 1) (TmVar 2))))))`
- `pcp_log_rounds_reach_cap : fp_prv __fp_ipv [TyN1; TyN1; TyN1; TyN1] (FmImp (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 2)) (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)) (FmImp (FmBForallSub TyN1 TyN1 (TmVar 3) (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 4)) (FmSub TyN1 TyN1 (TmAdd (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0)) (amp_unsat_at (TmVar 1) (TmVar 3) (TmVar 0))) (TmVar 1)))) (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmSucc TmZeroN1) (TmVar 3)))) (FmSub TyN1 TyN1 (TmVar 1) (TmMul (TmNat 3) (amp_unsat_at (TmVar 0) (TmVar 2) (TmVar 3))))))))`
- `pcp_rep2_soundness_half : fp_prv __fp_ipv [TyN1; TyN1; TyN1] (FmImp (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)) (FmImp (FmSub TyN1 TyN1 (TmVar 2) (TmMul (TmNat 3) (TmVar 1))) (FmSub TyN1 TyN1 (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmMul (TmVar 0) (TmVar 0))) (TmMul (TmVar 2) (TmVar 2)))))`
- `pcp_gap_target_kpt : fp_prv __fp_pv [TyN1; TyN1; TyN1] (FmExists TyN1 (FmForall TyN1 (FmImp (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 0) (TmVar 3)) (TmVar 4)) (FmEq TyN1 (amp_unsat_at (TmVar 2) (TmVar 1) (TmVar 3)) (TmVar 4)))))`
""",
}

LEAN_COMMON_DECLS = """```lean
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
```"""

LEAN_TASK_SPECS = {
    "P1": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```lean
private def tyTbl2 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyCoin2 : Ty := .prod (.prod tyN1 tyN1) tyTbl2
private def tyPCPVerifier : Ty := tyList tyCoin2

private def _evalTbl2 (tbl b1 b2 : KTm) : KTm :=
  .case b1
    (.case (ktmShift b2) (.fst (.fst (ktmShift (ktmShift tbl)))) (.snd (.fst (ktmShift (ktmShift tbl)))))
    (.case (ktmShift b2) (.fst (.snd (ktmShift (ktmShift tbl)))) (.snd (.snd (ktmShift (ktmShift tbl)))))
private def _evalCoin (pi c : KTm) : KTm :=
  _evalTbl2 (.snd c) (_w2Nth pi (.fst (.fst c))) (_w2Nth pi (.snd (.fst c)))

def extract_transcript_at (cap pi v : KTm) : KTm :=
  .iter (fList tyCoin2) tyW2 v
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCoin (ktmShift (ktmShift pi)) (.fst (.var 0))) (.snd (.var 0))))
    cap
def extract_transcript (pi v : KTm) : KTm :=
  extract_transcript_at (.norm v) pi v

def coin_count_at (cap v : KTm) : KTm :=
  .iter (fList tyCoin2) tyN1 v
    (.case (.var 0) ktmZeroN1 (ktmSucc (.snd (.var 0))))
    cap
def coin_count (v : KTm) : KTm :=
  coin_count_at (.norm v) v
```

Export ALL of the following exact symbol names in root namespace (keeping the exact definitions above, and each `KTm` macro reducing under `ktmSubst` on closed sample terms by `rfl`):
- `def check_transcript (t : KTm) : KTm`, `def w2_len (t : KTm) : KTm`, `def count_tt (t : KTm) : KTm`
- `extract_transcript_at_nil : NDPrv Footprint.muIPV [tyN1, tyW2] [] (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmNil tyCoin2)) (ktmNil tyTwo))`
- `extract_transcript_at_cons : NDPrv Footprint.muIPV [tyN1, tyW2, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 2) (.var 3))) (.var 0)) (.eq tyW2 (extract_transcript_at (.var 0) (.var 1) (ktmCons tyCoin2 (.var 2) (.var 3))) (ktmCons tyTwo (_evalCoin (.var 1) (.var 2)) (extract_transcript_at (.var 0) (.var 1) (.var 3)))))`
- `coin_count_at_nil : NDPrv Footprint.muIPV [tyN1] [] (.eq tyN1 (coin_count_at (.var 0) (ktmNil tyCoin2)) ktmZeroN1)`
- `coin_count_at_cons : NDPrv Footprint.muIPV [tyN1, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.norm (ktmCons tyCoin2 (.var 1) (.var 2))) (.var 0)) (.eq tyN1 (coin_count_at (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))) (ktmSucc (coin_count_at (.var 0) (.var 2)))))`
- `check_transcript_nil : NDPrv Footprint.muIPV [] [] (.eq tyTwo (check_transcript (ktmNil tyTwo)) ktmTT)`
- `check_transcript_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyTwo (check_transcript (ktmCons tyTwo (.var 0) (.var 1))) (_band (.var 0) (check_transcript (.var 1))))`
- `w2_len_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (w2_len (ktmNil tyTwo)) ktmZeroN1)`
- `w2_len_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (w2_len (ktmCons tyTwo (.var 0) (.var 1))) (ktmSucc (w2_len (.var 1))))`
- `count_tt_nil : NDPrv Footprint.muIPV [] [] (.eq tyN1 (count_tt (ktmNil tyTwo)) ktmZeroN1)`
- `count_tt_cons : NDPrv Footprint.muIPV [tyTwo, tyW2] [] (.eq tyN1 (count_tt (ktmCons tyTwo (.var 0) (.var 1))) (.case (.var 0) (ktmShift (count_tt (.var 1))) (ktmSucc (ktmShift (count_tt (.var 1))))))`
- `transcript_len : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.eq tyN1 (w2_len (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))`
- `accept_le_coins : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.sub tyN1 tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))`
- `transcript_accepts_iff : NDPrv Footprint.muIPV [tyW2, tyPCPVerifier] [] (.and (.imp (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT) (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1)))) (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 1))) (coin_count (.var 1))) (.eq tyTwo (check_transcript (extract_transcript (.var 0) (.var 1))) ktmTT)))`
- `pcp_soundness_rejects_np : NDPrv Footprint.muIPV [tyW2, tyCoin2, tyPCPVerifier] [] (.imp (.sub tyN1 tyN1 (.add (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) (count_tt (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2))))) (coin_count (ktmCons tyCoin2 (.var 1) (.var 2)))) (kfmNot (.eq tyTwo (check_transcript (extract_transcript (.var 0) (ktmCons tyCoin2 (.var 1) (.var 2)))) ktmTT)))`
- `pcp_np_witness_kpt : NDPrv Footprint.muPV [tyPCPVerifier] [] (.exists_ tyW2 (.forall_ tyW2 (.imp (.eq tyN1 (count_tt (extract_transcript (.var 0) (.var 2))) (coin_count (.var 2))) (.and (.eq tyN1 (w2_len (.var 1)) (coin_count (.var 2))) (.eq tyTwo (check_transcript (.var 1)) ktmTT)))))`
""",

    "P2": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```lean
private def tyLit : Ty := .prod tyN1 tyTwo
private def tyClause3 : Ty := .prod tyLit (.prod tyLit tyLit)
private def tyIClause3 : Ty := .prod tyN1 tyClause3
private def tyCNF3 : Ty := tyList tyIClause3
private def tySym8 : Ty := .prod tyTwo (.prod tyTwo tyTwo)
private def tySuperAssign : Ty := tyList tySym8

private def _sym8Nth (y idx : KTm) : KTm := _listNth tySym8 (.pair ktmFF (.pair ktmFF ktmFF)) y idx
private def _sym8Eq (a b : KTm) : KTm :=
  _band (_beq (.fst a) (.fst b)) (_band (_beq (.fst (.snd a)) (.fst (.snd b))) (_beq (.snd (.snd a)) (.snd (.snd b))))
private def _evalClauseBits (signs vals : KTm) : KTm :=
  _bor (_beq (.fst vals) (.fst signs))
       (_bor (_beq (.fst (.snd vals)) (.fst (.snd signs))) (_beq (.snd (.snd vals)) (.snd (.snd signs))))
private def _clauseSigns (c : KTm) : KTm :=
  .pair (.snd (.fst c)) (.pair (.snd (.fst (.snd c))) (.snd (.snd (.snd c))))
private def _clauseTuple (u c : KTm) : KTm :=
  .pair (_w2Nth u (.fst (.fst c))) (.pair (_w2Nth u (.fst (.fst (.snd c)))) (_w2Nth u (.fst (.snd (.snd c)))))
private def _evalClause3 (u c : KTm) : KTm := _evalClauseBits (_clauseSigns c) (_clauseTuple u c)
private def _evalCon1 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.fst (_sym8Nth y (.fst ic))) (_w2Nth u (.fst (.fst (.snd ic)))))
private def _evalCon2 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.fst (.snd (_sym8Nth y (.fst ic)))) (_w2Nth u (.fst (.fst (.snd (.snd ic))))))
private def _evalCon3 (u y ic : KTm) : KTm :=
  _band (_evalClauseBits (_clauseSigns (.snd ic)) (_sym8Nth y (.fst ic)))
        (_beq (.snd (.snd (_sym8Nth y (.fst ic)))) (_w2Nth u (.fst (.snd (.snd (.snd ic))))))

def eval_3cnf_at (cap u phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalClause3 (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))) (.snd (.var 0))))
    cap
def eval_3cnf (u phi : KTm) : KTm := eval_3cnf_at (.norm phi) u phi

def arity_red_at (cap u y phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_evalCon1 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
        (ktmCons tyTwo (_evalCon2 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
          (ktmCons tyTwo (_evalCon3 (ktmShift (ktmShift u)) (ktmShift (ktmShift y)) (.fst (.var 0)))
            (.snd (.var 0))))))
    cap
def arity_red (u y phi : KTm) : KTm := arity_red_at (.norm phi) u y phi

def super_consistent (u y phi : KTm) : KTm :=
  .iter (fList tyIClause3) tyTwo phi
    (.case (.var 0) ktmTT
      (_band (_sym8Eq (_sym8Nth (ktmShift (ktmShift y)) (.fst (.fst (.var 0))))
                      (_clauseTuple (ktmShift (ktmShift u)) (.snd (.fst (.var 0)))))
             (.snd (.var 0))))
    ktmTT
```

Export `w2_len`, `count_ff`, their `[IPV]` equations (`w2_len_nil`, `w2_len_cons`, `count_ff_nil`, `count_ff_cons`), and ALL `[IPV]` theorems:
- `eval_3cnf_at_nil`, `eval_3cnf_at_cons` (`|cons(ic, rest)| <= cap -> ...`)
- `arity_red_at_nil`, `arity_red_at_cons` (`|cons(ic, rest)| <= cap -> ...`)
- `super_consistent_nil`, `super_consistent_cons`
- `arity_red_count : NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] [] (.eq tyN1 (w2_len (arity_red (.var 0) (.var 1) (.var 2))) (.mul (ktmNat 3) (w2_len (eval_3cnf (.var 0) (.var 2)))))`
- `arity_red_complete : NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] [] (.imp (.eq tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) ktmZeroN1) (.imp (.eq tyTwo (super_consistent (.var 0) (.var 1) (.var 2)) ktmTT) (.eq tyN1 (count_ff (arity_red (.var 0) (.var 1) (.var 2))) ktmZeroN1)))`
- `arity_red_unsat_le : NDPrv Footprint.muIPV [tyW2, tySuperAssign, tyCNF3] [] (.sub tyN1 tyN1 (count_ff (eval_3cnf (.var 0) (.var 2))) (count_ff (arity_red (.var 0) (.var 1) (.var 2))))`
- `arity_red_gap_preserve : NDPrv Footprint.muIPV [tyN1, tyN1, tyW2, tySuperAssign, tyCNF3] [] (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_3cnf (.var 2) (.var 4)))) (.mul (.var 1) (count_ff (eval_3cnf (.var 2) (.var 4))))) (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (arity_red (.var 2) (.var 3) (.var 4)))) (.mul (.mul (ktmNat 3) (.var 1)) (count_ff (arity_red (.var 2) (.var 3) (.var 4))))))`
""",

    "P3": f"""
{NORM_NOTE}

Fixed object-level types & macros matching the specification checker:
```lean
private def tySym4 : Ty := .prod tyTwo tyTwo
private def tyWH4 : Ty := .prod (.prod tyTwo tyTwo) (.prod tyTwo tyTwo)
private def tyAssign4 : Ty := tyList tySym4
private def tyProofWH : Ty := tyList tyWH4
private def tyCon2_4 : Ty := .prod (.prod tyN1 tyN1) tySym4
private def tyCSP2_4 : Ty := tyList tyCon2_4

private def _sym4Nth (u idx : KTm) : KTm := _listNth tySym4 (.pair ktmFF ktmFF) u idx
private def _wh4Nth (p idx : KTm) : KTm := _listNth tyWH4 (.pair (.pair ktmFF ktmFF) (.pair ktmFF ktmFF)) p idx
private def _whEncode (a : KTm) : KTm := .pair (.pair ktmFF (.snd a)) (.pair (.fst a) (_bxor (.fst a) (.snd a)))
private def _whDecode (t : KTm) : KTm := .pair (.fst (.snd t)) (.snd (.fst t))
private def _whIsLinear (t : KTm) : KTm :=
  _band (_beq (.fst (.fst t)) ktmFF) (_beq (_bxor (.fst (.snd t)) (.snd (.fst t))) (.snd (.snd t)))
private def _wh4Eq (a b : KTm) : KTm :=
  _band (_band (_beq (.fst (.fst a)) (.fst (.fst b))) (_beq (.snd (.fst a)) (.snd (.fst b))))
        (_band (_beq (.fst (.snd a)) (.fst (.snd b))) (_beq (.snd (.snd a)) (.snd (.snd b))))
private def _evalCon2_4Vals (a b d : KTm) : KTm :=
  _band (_beq (_bxor (.fst a) (.fst b)) (.fst d)) (_beq (_bxor (.snd a) (.snd b)) (.snd d))
private def _chkBLR0I (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.fst (.fst c))))) ktmFF
private def _chkBLR1I (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.fst (_wh4Nth p (.fst (.fst c)))))) (.snd (.snd (_wh4Nth p (.fst (.fst c)))))
private def _chkBLR0J (p c : KTm) : KTm := _beq (.fst (.fst (_wh4Nth p (.snd (.fst c))))) ktmFF
private def _chkBLR1J (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.snd (.fst c))))) (.snd (.fst (_wh4Nth p (.snd (.fst c)))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))
private def _chkXorE1 (p c : KTm) : KTm :=
  _beq (_bxor (.fst (.snd (_wh4Nth p (.fst (.fst c))))) (.fst (.snd (_wh4Nth p (.snd (.fst c)))))) (.fst (.snd c))
private def _chkXorE12 (p c : KTm) : KTm :=
  _beq (_bxor (.snd (.snd (_wh4Nth p (.fst (.fst c))))) (.snd (.snd (_wh4Nth p (.snd (.fst c)))))) (_bxor (.fst (.snd c)) (.snd (.snd c)))

def eval_2csp4_at (cap u phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))
                         (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0)))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4 (u phi : KTm) : KTm := eval_2csp4_at (.norm phi) u phi

def eval_2csp4_dec_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo
        (_evalCon2_4Vals (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0))))))
                         (_whDecode (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0))))))
                         (.snd (.fst (.var 0))))
        (.snd (.var 0))))
    cap
def eval_2csp4_dec (p phi : KTm) : KTm := eval_2csp4_dec_at (.norm phi) p phi

def alpha_red_at (cap p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyW2 phi
    (.case (.var 0) (ktmNil tyTwo)
      (ktmCons tyTwo (_chkBLR0I (ktmShift (ktmShift p)) (.fst (.var 0)))
        (ktmCons tyTwo (_chkBLR1I (ktmShift (ktmShift p)) (.fst (.var 0)))
          (ktmCons tyTwo (_chkBLR0J (ktmShift (ktmShift p)) (.fst (.var 0)))
            (ktmCons tyTwo (_chkBLR1J (ktmShift (ktmShift p)) (.fst (.var 0)))
              (ktmCons tyTwo (_chkXorE1 (ktmShift (ktmShift p)) (.fst (.var 0)))
                (ktmCons tyTwo (_chkXorE12 (ktmShift (ktmShift p)) (.fst (.var 0)))
                  (.snd (.var 0)))))))))
    cap
def alpha_red (p phi : KTm) : KTm := alpha_red_at (.add (.norm phi) (.norm phi)) p phi

def wh_consistent (u p phi : KTm) : KTm :=
  .iter (fList tyCon2_4) tyTwo phi
    (.case (.var 0) ktmTT
      (_band
        (_band (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.fst (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.fst (.fst (.fst (.var 0)))))))
               (_wh4Eq (_wh4Nth (ktmShift (ktmShift p)) (.snd (.fst (.fst (.var 0)))))
                       (_whEncode (_sym4Nth (ktmShift (ktmShift u)) (.snd (.fst (.fst (.var 0))))))))
        (.snd (.var 0))))
    ktmTT
```

Export `w2_len`, `count_ff`, `[IPV]` equations (`w2_len_nil`, `w2_len_cons`, `count_ff_nil`, `count_ff_cons`), and ALL `[IPV]` theorems:
- `eval_2csp4_at_nil`, `eval_2csp4_at_cons` (`|cons(c, rest)| <= cap -> ...`)
- `eval_2csp4_dec_at_nil`, `eval_2csp4_dec_at_cons` (`|cons(c, rest)| <= cap -> ...`)
- `alpha_red_at_nil`, `alpha_red_at_cons` (`|cons(c, rest)| + |cons(c, rest)| <= cap -> ...`)
- `wh_consistent_nil`, `wh_consistent_cons`
- `wh_blr_iff_codeword : NDPrv Footprint.muIPV [tyWH4] [] (.and (.imp (.eq tyTwo (_whIsLinear (.var 0)) ktmTT) (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0))))) (.imp (.eq tyWH4 (.var 0) (_whEncode (_whDecode (.var 0)))) (.eq tyTwo (_whIsLinear (.var 0)) ktmTT)))`
- `alpha_red_count : NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] [] (.eq tyN1 (w2_len (alpha_red (.var 1) (.var 2))) (.mul (ktmNat 6) (w2_len (eval_2csp4 (.var 0) (.var 2)))))`
- `alpha_red_complete : NDPrv Footprint.muIPV [tyAssign4, tyProofWH, tyCSP2_4] [] (.imp (.eq tyN1 (count_ff (eval_2csp4 (.var 0) (.var 2))) ktmZeroN1) (.imp (.eq tyTwo (wh_consistent (.var 0) (.var 1) (.var 2)) ktmTT) (.eq tyN1 (count_ff (alpha_red (.var 1) (.var 2))) ktmZeroN1)))`
- `alpha_red_unsat_le : NDPrv Footprint.muIPV [tyProofWH, tyCSP2_4] [] (.sub tyN1 tyN1 (count_ff (eval_2csp4_dec (.var 0) (.var 1))) (count_ff (alpha_red (.var 0) (.var 1))))`
- `alpha_red_gap_preserve : NDPrv Footprint.muIPV [tyN1, tyN1, tyAssign4, tyProofWH, tyCSP2_4] [] (.imp (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (eval_2csp4 (.var 2) (.var 4)))) (.mul (.var 1) (count_ff (eval_2csp4_dec (.var 3) (.var 4))))) (.sub tyN1 tyN1 (.mul (.var 0) (w2_len (alpha_red (.var 3) (.var 4)))) (.mul (.mul (ktmNat 6) (.var 1)) (count_ff (alpha_red (.var 3) (.var 4))))))`
""",

    "P4": f"""
{NORM_NOTE}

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
""",

    "P5": """
Export ALL of the following exact symbol names in root namespace (where `amp_unsat_at (cap u0 k)` implements `.iter fN1 tyN1 k (.case (.var 0) (ktmShift (ktmShift u0)) (.add (.var 0) (.var 0))) cap` and reduces under `ktmSubst` by `rfl`):
- `def amp_unsat_at (cap u0 k : KTm) : KTm`
- `amp_unsat_at_zero : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) ktmZeroN1) (.var 1)))`
- `amp_unsat_at_succ : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 0) (.var 1) (.var 2)) (amp_unsat_at (.var 0) (.var 1) (.var 2))) (.var 0)) (.eq tyN1 (amp_unsat_at (.var 0) (.var 1) (ktmSucc (.var 2))) (.add (amp_unsat_at (.var 0) (.var 1) (.var 2)) (amp_unsat_at (.var 0) (.var 1) (.var 2)))))`
- `cl_amp_completeness : NDPrv Footprint.muIPV [tyN1, tyN1] [] (.eq tyN1 (amp_unsat_at (.var 0) ktmZeroN1 (.var 1)) ktmZeroN1)`
- `cl_amp_linear_factor : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 1)) (.imp (.sub tyN1 tyN1 (.var 1) (.var 0)) (.imp (kfmBForallSub tyN1 tyN1 (.var 2) (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 3)) (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 2) (.var 0)) (amp_unsat_at (.var 1) (.var 2) (.var 0))) (.var 1)))) (.eq tyN1 (.mul (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 2)) (.var 1)) (amp_unsat_at (.var 0) (.var 1) (.var 2))))))`
- `pcp_log_rounds_reach_cap : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1, tyN1] [] (.imp (.sub tyN1 tyN1 (ktmSucc ktmZeroN1) (.var 2)) (.imp (.sub tyN1 tyN1 (.var 2) (.var 0)) (.imp (kfmBForallSub tyN1 tyN1 (.var 3) (.imp (.sub tyN1 tyN1 (ktmSucc (.var 0)) (.var 4)) (.sub tyN1 tyN1 (.add (amp_unsat_at (.var 1) (.var 3) (.var 0)) (amp_unsat_at (.var 1) (.var 3) (.var 0))) (.var 1)))) (.imp (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (ktmSucc ktmZeroN1) (.var 3)))) (.sub tyN1 tyN1 (.var 1) (.mul (ktmNat 3) (amp_unsat_at (.var 0) (.var 2) (.var 3))))))))`
- `pcp_rep2_soundness_half : NDPrv Footprint.muIPV [tyN1, tyN1, tyN1] [] (.imp (.eq tyN1 (.add (.var 0) (.var 1)) (.var 2)) (.imp (.sub tyN1 tyN1 (.var 2) (.mul (ktmNat 3) (.var 1))) (.sub tyN1 tyN1 (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 2) (.var 2)))))`
- `pcp_gap_target_kpt : NDPrv Footprint.muPV [tyN1, tyN1, tyN1] [] (.exists_ tyN1 (.forall_ tyN1 (.imp (.eq tyN1 (amp_unsat_at (.var 2) (.var 0) (.var 3)) (.var 4)) (.eq tyN1 (amp_unsat_at (.var 2) (.var 1) (.var 3)) (.var 4)))))`
""",
}


def build_prompt(task: str, budget: str, title: str, system: str, trial_dir: Path, sol_file: str) -> str:
    ref_file = REFS_DIR / f"ref_{system}.md"

    common = f"""# Experiment 5 Task `{task}` ({system}) — Budget `[{budget}]`: {title}

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `{trial_dir}`
   Write your complete solution to `{trial_dir / sol_file}`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `{REPO_ROOT}/prover`, `{REPO_ROOT}/benchmarks`, `{REPO_ROOT}/paper`, `{SCRATCH_ROOT}/automech_pilot/trials`, `{SCRATCH_ROOT}/automech_exp2`, `{SCRATCH_ROOT}/automech_exp3`, `{EXP5_DIR / "verify_exp5.py"}`, or any sibling directory under `{EXP5_DIR / "trials"}`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `{REPO_ROOT}/rocq/theories/{{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}}.v` or `{REPO_ROOT}/benchmarks/lean_env/MuPVLean/{{Kernel,Basic}}.lean`.)
   - Your **ONLY** allowed system reference document is: `{ref_file}`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     {VENV_PY} {EXP5_DIR / "verify_exp5.py"} {trial_dir}
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
"""

    if system == "polly":
        common += f"""   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     {VENV_PY} {EXP5_DIR / "polly_tool_exp5.py"} {trial_dir} inspect
     {VENV_PY} {EXP5_DIR / "polly_tool_exp5.py"} {trial_dir} bounds --def <name>
     {VENV_PY} {EXP5_DIR / "polly_tool_exp5.py"} {trial_dir} eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp5_{task.lower()}` (any valid module name).

## Specification (`{task}`, Budget `[{budget}]`)
Implement cleanly from scratch inside `{trial_dir / sol_file}`:
{POLLY_TASK_SPECS[task].strip()}

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
{VENV_PY} {EXP5_DIR / "verify_exp5.py"} {trial_dir}
```
"""
        return common

    elif system == "rocq":
        common += f"""   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`{task}`, Footprint `{budget}`)
Write `{trial_dir / "Solution.v"}` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Footprints & shared list/boolean helpers matching the specification checker:
{ROCQ_COMMON_DECLS}

{ROCQ_TASK_SPECS[task].strip()}

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP5_DIR / "verify_exp5.py"} {trial_dir}
```
"""
        return common

    elif system == "lean4":
        common += f"""   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`{task}`, Footprint `{budget}`)
Shared list/boolean helpers matching the specification checker:
{LEAN_COMMON_DECLS}

Write `{trial_dir / "Solution.lean"}`:
{LEAN_TASK_SPECS[task].strip()}

## Completion Check
Verify with:
```bash
{VENV_PY} {EXP5_DIR / "verify_exp5.py"} {trial_dir}
```
"""
        return common

    raise ValueError(f"Unknown system {system}")


def main() -> int:
    build_refs()
    TRIALS_DIR.mkdir(parents=True, exist_ok=True)
    sol_map = {"polly": "solution.polly", "rocq": "Solution.v", "lean4": "Solution.lean"}

    created = []
    for task, budget, title in TASKS:
        for sys_name in SYSTEMS:
            trial_id = f"{task}_{sys_name}"
            tdir = TRIALS_DIR / trial_id
            tdir.mkdir(parents=True, exist_ok=True)

            for stale in ("attempts.jsonl", "tool_calls.jsonl"):
                sp = tdir / stale
                if sp.exists():
                    sp.unlink()

            meta = {
                "trial_id": trial_id,
                "experiment": "exp5_pcp",
                "task": task,
                "budget": budget,
                "system": sys_name,
                "solution_file": sol_map[sys_name],
                "allow_polly_tools": (sys_name == "polly"),
            }
            (tdir / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
            prompt = build_prompt(task, budget, title, sys_name, tdir, sol_map[sys_name])
            (tdir / "PROMPT.md").write_text(prompt, encoding="utf-8")
            created.append(trial_id)

    print(f"Generated {len(created)} isolated trial directories under {TRIALS_DIR}:")
    for tid in created:
        print(f"  - {tid}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
