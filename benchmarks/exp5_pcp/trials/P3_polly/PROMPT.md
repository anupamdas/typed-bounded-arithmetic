# Experiment 5 Task `P3` (polly) — Budget `[IPV]`: Walsh-Hadamard Alphabet Reduction & BLR Gadget (Pich Props 7.6-7.7 / cc2+prox)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly/solution.polly`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_polly.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly inspect
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly bounds --def <name>
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp5_p3` (any valid module name).

## Specification (`P3`, Budget `[IPV]`)
Implement cleanly from scratch inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly/solution.polly`:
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
type Sym4 := Two * Two
type WH4 := (Two * Two) * (Two * Two)
type Assign4 := List(Sym4)
type ProofWH := List(WH4)
type Con2_4 := (N1 * N1) * Sym4
type CSP2_4 := List(Con2_4)

def sym4_head (u : Assign4) : Sym4 := case out(u) { inl v => (ff, ff) | inr p => fst(p) }
def sym4_tail (u : Assign4) : Assign4 := case out(u) { inl v => nil[Sym4] | inr p => snd(p) }
def sym4_drop (u : Assign4) (k : N1) : Assign4 :=
  iter[Assign4](k, z => case z { inl v => u | inr r => sym4_tail(r) }, u)
def sym4_nth (u : Assign4) (idx : N1) : Sym4 := sym4_head(sym4_drop(u, idx))

def wh4_head (p : ProofWH) : WH4 := case out(p) { inl v => ((ff, ff), (ff, ff)) | inr q => fst(q) }
def wh4_tail (p : ProofWH) : ProofWH := case out(p) { inl v => nil[WH4] | inr q => snd(q) }
def wh4_drop (p : ProofWH) (k : N1) : ProofWH :=
  iter[ProofWH](k, z => case z { inl v => p | inr r => wh4_tail(r) }, p)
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
  iter[W2](phi, z => case z {
    inl unit => nil[Two]
  | inr q => cons(eval_con2_4_vals(sym4_nth(u, fst(fst(fst(q)))), sym4_nth(u, snd(fst(fst(q)))), snd(fst(q))), snd(q))
  }, cap)
def eval_2csp4 (u : Assign4) (phi : CSP2_4) : W2 :=
  eval_2csp4_at(|phi|, u, phi)

def eval_2csp4_dec_at (cap : N1) (p : ProofWH) (phi : CSP2_4) : W2 :=
  iter[W2](phi, z => case z {
    inl unit => nil[Two]
  | inr q => cons(eval_con2_4_vals(wh_decode(wh4_nth(p, fst(fst(fst(q))))), wh_decode(wh4_nth(p, snd(fst(fst(q))))), snd(fst(q))), snd(q))
  }, cap)
def eval_2csp4_dec (p : ProofWH) (phi : CSP2_4) : W2 :=
  eval_2csp4_dec_at(|phi|, p, phi)

def alpha_red_at (cap : N1) (p : ProofWH) (phi : CSP2_4) : W2 :=
  iter[W2](phi, z => case z {
    inl unit => nil[Two]
  | inr q =>
      cons(chk_blr0_i(p, fst(q)),
        cons(chk_blr1_i(p, fst(q)),
          cons(chk_blr0_j(p, fst(q)),
            cons(chk_blr1_j(p, fst(q)),
              cons(chk_xor_e1(p, fst(q)),
                cons(chk_xor_e12(p, fst(q)), snd(q)))))))
  }, cap)
def alpha_red (p : ProofWH) (phi : CSP2_4) : W2 :=
  alpha_red_at(|phi| + |phi|, p, phi)

def wh_consistent (u : Assign4) (p : ProofWH) (phi : CSP2_4) : Two :=
  iter[Two](phi, z => case z {
    inl unit => tt
  | inr q =>
      band(band(wh4_eq(wh4_nth(p, fst(fst(fst(q)))), wh_encode(sym4_nth(u, fst(fst(fst(q)))))),
                wh4_eq(wh4_nth(p, snd(fst(fst(q)))), wh_encode(sym4_nth(u, snd(fst(fst(q))))))),
           snd(q))
  }, tt)
```

Define structural recursions on `W2`:
- `rec def w2_len (w : W2) : N1 bounded_by w := match w { nil => 0 | cons b bs rec => succ(rec) }`
- `rec def count_ff (w : W2) : N1 bounded_by w := match w { nil => 0 | cons b bs rec => case b { inl u => succ(rec) | inr u => rec } }`

Prove ALL of the following `[IPV]` theorems:
- `theorem [IPV] eval_2csp4_at_nil (cap : N1) (u : Assign4) : eval_2csp4_at(cap, u, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] eval_2csp4_at_cons (cap : N1) (u : Assign4) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| <= cap -> eval_2csp4_at(cap, u, cons(c, rest)) = cons(eval_con2_4_vals(sym4_nth(u, fst(fst(c))), sym4_nth(u, snd(fst(c))), snd(c)), eval_2csp4_at(cap, u, rest))`
- `theorem [IPV] eval_2csp4_dec_at_nil (cap : N1) (p : ProofWH) : eval_2csp4_dec_at(cap, p, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] eval_2csp4_dec_at_cons (cap : N1) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| <= cap -> eval_2csp4_dec_at(cap, p, cons(c, rest)) = cons(eval_con2_4_vals(wh_decode(wh4_nth(p, fst(fst(c)))), wh_decode(wh4_nth(p, snd(fst(c)))), snd(c)), eval_2csp4_dec_at(cap, p, rest))`
- `theorem [IPV] alpha_red_at_nil (cap : N1) (p : ProofWH) : alpha_red_at(cap, p, nil[Con2_4]) = nil[Two]`
- `theorem [IPV] alpha_red_at_cons (cap : N1) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : |cons(c, rest)| + |cons(c, rest)| <= cap -> alpha_red_at(cap, p, cons(c, rest)) = cons(chk_blr0_i(p, c), cons(chk_blr1_i(p, c), cons(chk_blr0_j(p, c), cons(chk_blr1_j(p, c), cons(chk_xor_e1(p, c), cons(chk_xor_e12(p, c), alpha_red_at(cap, p, rest)))))))`
- `theorem [IPV] wh_consistent_nil (u : Assign4) (p : ProofWH) : wh_consistent(u, p, nil[Con2_4]) = tt`
- `theorem [IPV] wh_consistent_cons (u : Assign4) (p : ProofWH) (c : Con2_4) (rest : CSP2_4) : wh_consistent(u, p, cons(c, rest)) = band(band(wh4_eq(wh4_nth(p, fst(fst(c))), wh_encode(sym4_nth(u, fst(fst(c))))), wh4_eq(wh4_nth(p, snd(fst(c))), wh_encode(sym4_nth(u, snd(fst(c)))))), wh_consistent(u, p, rest))`
- `theorem [IPV] wh_blr_iff_codeword (t : WH4) : (wh_is_linear(t) = tt -> t = wh_encode(wh_decode(t))) /\ (t = wh_encode(wh_decode(t)) -> wh_is_linear(t) = tt)`
- `theorem [IPV] alpha_red_count (u : Assign4) (p : ProofWH) (phi : CSP2_4) : w2_len(alpha_red(p, phi)) = 6 * w2_len(eval_2csp4(u, phi))`
- `theorem [IPV] alpha_red_complete (u : Assign4) (p : ProofWH) (phi : CSP2_4) : count_ff(eval_2csp4(u, phi)) = 0 -> wh_consistent(u, p, phi) = tt -> count_ff(alpha_red(p, phi)) = 0`
- `theorem [IPV] alpha_red_unsat_le (p : ProofWH) (phi : CSP2_4) : count_ff(eval_2csp4_dec(p, phi)) <= count_ff(alpha_red(p, phi))`
- `theorem [IPV] alpha_red_gap_preserve (a : N1) (b : N1) (u : Assign4) (p : ProofWH) (phi : CSP2_4) : a * w2_len(eval_2csp4(u, phi)) <= b * count_ff(eval_2csp4_dec(p, phi)) -> a * w2_len(alpha_red(p, phi)) <= (6 * b) * count_ff(alpha_red(p, phi))`

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_polly
```
