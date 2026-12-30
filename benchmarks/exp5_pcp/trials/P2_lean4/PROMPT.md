# Experiment 5 Task `P2` (lean4) — Budget `[IPV]`: 3CSP_2 -> 2CSP_8 CL Arity Reduction (Pich Prop 7.9 / n1)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_lean4`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_lean4/Solution.lean`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_lean4.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_lean4
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Start `Solution.lean` with `import MuPVLean` and `open MuPVLean`. Put all exported symbols in the **root namespace** (do NOT wrap in `namespace Solution`).
   - Zero `sorry` / `admit` / `axiom` / `constant` / `opaque` / `unsafe` / `partial` / `@[extern]` / `implemented_by` / `native_decide` / `ofReduceBool`.

## Specification (`P2`, Footprint `IPV`)
Shared list/boolean helpers matching the specification checker:
```lean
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
```

Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_lean4/Solution.lean`:
**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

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

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_lean4
```
