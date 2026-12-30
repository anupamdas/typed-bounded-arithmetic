# Experiment 5 Task `P1` (polly) — Budget `[IPV+PV]`: PCP(log n, 1) subseteq NP & KPT Transcript Witness (Pich Thm 7.0)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly/solution.polly`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_polly.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly inspect
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly bounds --def <name>
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp5_p1` (any valid module name).

## Specification (`P1`, Budget `[IPV+PV]`)
Implement cleanly from scratch inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly/solution.polly`:
**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

Fixed helper definitions (copy into `solution.polly`):
```polly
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
```
```polly
type Tbl2 := (Two * Two) * (Two * Two)
type Coin2 := (N1 * N1) * Tbl2
type PCPVerifier := List(Coin2)

def eval_tbl2 (tbl : Tbl2) (b1 : Two) (b2 : Two) : Two :=
  case b1 {
    inl u => case b2 { inl v => fst(fst(tbl)) | inr v => snd(fst(tbl)) }
  | inr u => case b2 { inl v => fst(snd(tbl)) | inr v => snd(snd(tbl)) }
  }
def eval_coin (pi : W2) (c : Coin2) : Two :=
  eval_tbl2(snd(c), w2_nth(pi, fst(fst(c))), w2_nth(pi, snd(fst(c))))

def extract_transcript_at (cap : N1) (pi : W2) (v : PCPVerifier) : W2 :=
  iter[W2](v, z => case z { inl u => nil[Two] | inr p => cons(eval_coin(pi, fst(p)), snd(p)) }, cap)
def extract_transcript (pi : W2) (v : PCPVerifier) : W2 :=
  extract_transcript_at(|v|, pi, v)

def coin_count_at (cap : N1) (v : PCPVerifier) : N1 :=
  iter[N1](v, z => case z { inl u => 0 | inr p => succ(snd(p)) }, cap)
def coin_count (v : PCPVerifier) : N1 :=
  coin_count_at(|v|, v)
```

Define structural recursions on `W2`:
- `rec def check_transcript (t : W2) : Two := match t { nil => tt | cons b bs rec => band(b, rec) }` *(auto-emits `[IPV]` `check_transcript_nil` and `check_transcript_cons(b, bs)`)*
- `rec def w2_len (t : W2) : N1 bounded_by t := match t { nil => 0 | cons b bs rec => succ(rec) }` *(auto-emits `[IPV]` `w2_len_nil` and `w2_len_cons(b, bs)`)*
- `rec def count_tt (t : W2) : N1 bounded_by t := match t { nil => 0 | cons b bs rec => case b { inl u => rec | inr u => succ(rec) } }` *(auto-emits `[IPV]` `count_tt_nil` and `count_tt_cons(b, bs)`)*

Prove ALL of the following theorems (`[IPV]` + classical `[PV]` KPT witness):
- `theorem [IPV] extract_transcript_at_nil (cap : N1) (pi : W2) : extract_transcript_at(cap, pi, nil[Coin2]) = nil[Two]`
- `theorem [IPV] extract_transcript_at_cons (cap : N1) (pi : W2) (c : Coin2) (cs : PCPVerifier) : |cons(c, cs)| <= cap -> extract_transcript_at(cap, pi, cons(c, cs)) = cons(eval_coin(pi, c), extract_transcript_at(cap, pi, cs))`
- `theorem [IPV] coin_count_at_nil (cap : N1) : coin_count_at(cap, nil[Coin2]) = 0`
- `theorem [IPV] coin_count_at_cons (cap : N1) (c : Coin2) (cs : PCPVerifier) : |cons(c, cs)| <= cap -> coin_count_at(cap, cons(c, cs)) = succ(coin_count_at(cap, cs))`
- `theorem [IPV] transcript_len (pi : W2) (v : PCPVerifier) : w2_len(extract_transcript(pi, v)) = coin_count(v)`
- `theorem [IPV] accept_le_coins (pi : W2) (v : PCPVerifier) : count_tt(extract_transcript(pi, v)) <= coin_count(v)`
- `theorem [IPV] transcript_accepts_iff (pi : W2) (v : PCPVerifier) : (check_transcript(extract_transcript(pi, v)) = tt -> count_tt(extract_transcript(pi, v)) = coin_count(v)) /\ (count_tt(extract_transcript(pi, v)) = coin_count(v) -> check_transcript(extract_transcript(pi, v)) = tt)`
- `theorem [IPV] pcp_soundness_rejects_np (pi : W2) (c : Coin2) (cs : PCPVerifier) : count_tt(extract_transcript(pi, cons(c, cs))) + count_tt(extract_transcript(pi, cons(c, cs))) <= coin_count(cons(c, cs)) -> ~(check_transcript(extract_transcript(pi, cons(c, cs))) = tt)`
- `theorem [PV] pcp_np_witness_kpt (v : PCPVerifier) : exists (t : W2), forall (pi : W2), count_tt(extract_transcript(pi, v)) = coin_count(v) -> (w2_len(t) = coin_count(v) /\ check_transcript(t) = tt)`

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_polly
```
