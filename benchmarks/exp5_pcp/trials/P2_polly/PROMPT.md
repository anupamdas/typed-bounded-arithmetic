# Experiment 5 Task `P2` (polly) — Budget `[IPV]`: 3CSP_2 -> 2CSP_8 CL Arity Reduction (Pich Prop 7.9 / n1)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly/solution.polly`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_polly.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - **Interactive Polly tools allowed & logged**: you may call `inspect`, `bounds`, and `eval` at any time via:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly inspect
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly bounds --def <name>
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/polly_tool_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly eval --expr "<expr>"
     ```
   - **No `import` statements** are permitted in `solution.polly`.
   - Start your file with `module exp5_p2` (any valid module name).

## Specification (`P2`, Budget `[IPV]`)
Implement cleanly from scratch inside `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly/solution.polly`:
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
type Lit := N1 * Two
type Clause3 := Lit * (Lit * Lit)
type IClause3 := N1 * Clause3
type CNF3 := List(IClause3)
type Sym8 := Two * (Two * Two)
type SuperAssign := List(Sym8)

def sym8_head (y : SuperAssign) : Sym8 :=
  case out(y) { inl u => (ff, (ff, ff)) | inr p => fst(p) }
def sym8_tail (y : SuperAssign) : SuperAssign :=
  case out(y) { inl u => nil[Sym8] | inr p => snd(p) }
def sym8_drop (y : SuperAssign) (k : N1) : SuperAssign :=
  iter[SuperAssign](k, z => case z { inl u => y | inr r => sym8_tail(r) }, y)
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
  iter[W2](phi, z => case z { inl unit => nil[Two] | inr p => cons(eval_clause3(u, snd(fst(p))), snd(p)) }, cap)
def eval_3cnf (u : W2) (phi : CNF3) : W2 :=
  eval_3cnf_at(|phi|, u, phi)

def arity_red_at (cap : N1) (u : W2) (y : SuperAssign) (phi : CNF3) : W2 :=
  iter[W2](phi, z => case z {
    inl unit => nil[Two]
  | inr p => cons(eval_con1(u, y, fst(p)), cons(eval_con2(u, y, fst(p)), cons(eval_con3(u, y, fst(p)), snd(p))))
  }, cap)
def arity_red (u : W2) (y : SuperAssign) (phi : CNF3) : W2 :=
  arity_red_at(|phi|, u, y, phi)

def super_consistent (u : W2) (y : SuperAssign) (phi : CNF3) : Two :=
  iter[Two](phi, z => case z {
    inl unit => tt
  | inr p => band(sym8_eq(sym8_nth(y, fst(fst(p))), clause_tuple(u, snd(fst(p)))), snd(p))
  }, tt)
```

Define structural recursions on `W2`:
- `rec def w2_len (w : W2) : N1 bounded_by w := match w { nil => 0 | cons b bs rec => succ(rec) }`
- `rec def count_ff (w : W2) : N1 bounded_by w := match w { nil => 0 | cons b bs rec => case b { inl u => succ(rec) | inr u => rec } }`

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

## Completion Check
Remove all `?hole` placeholders and verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_polly
```
