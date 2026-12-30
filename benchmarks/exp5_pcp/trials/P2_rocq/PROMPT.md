# Experiment 5 Task `P2` (rocq) — Budget `[IPV]`: 3CSP_2 -> 2CSP_8 CL Arity Reduction (Pich Prop 7.9 / n1)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`P2`, Footprint `IPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_rocq/Solution.v` using:
```coq
From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.
```
Footprints & shared list/boolean helpers matching the specification checker:
```coq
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
```

**Structural norm conventions (shared across all systems)**:
- `|unit| = 1`, `|ff| = |tt| = 2`, `|inl(x)| = |inr(x)| = 1 + |x|`, `|(a, b)| = 1 + |a| + |b|`, `|in[F](x)| = 1 + |x|`.
- Lists: `|nil[T]| = 3`, `|cons(h, t)| = 3 + |h| + |t|` (so on `W2 = List(Two)`, `|cons(b, r)| = 5 + |r|`).
- Tally `N1`: `|n| = 2 * n + 3 >= n + 3`, and `a <= b` (`N1`) implies `|a| <= |b|` (`FmSub TyN1 TyN1 (TmNorm a) (TmNorm b)`).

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
- `super_consistent_cons : fp_prv __fp_ipv [TyW2; TySuperAssign; TyIClause3; TyCNF3] (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmCons TyIClause3 (TmVar 2) (TmVar 3))) (__band (__sym8_eq (__sym8_nth (TmVar 1) (TmFst (TmVar 2))) (__clause_tuple (TmVar 0) (TmSnd (TmVar 2)))) (super_consistent (TmVar 0) (TmVar 1) (TmVar 3))))`
- `arity_red_count : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmEq TyN1 (w2_len (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) (TmMul (TmNat 3) (w2_len (eval_3cnf (TmVar 0) (TmVar 2)))))`
- `arity_red_complete : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmImp (FmEq TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) TmZeroN1) (FmImp (FmEq TyTwo (super_consistent (TmVar 0) (TmVar 1) (TmVar 2)) TmTT) (FmEq TyN1 (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))) TmZeroN1)))`
- `arity_red_unsat_le : fp_prv __fp_ipv [TyW2; TySuperAssign; TyCNF3] (FmSub TyN1 TyN1 (count_ff (eval_3cnf (TmVar 0) (TmVar 2))) (count_ff (arity_red (TmVar 0) (TmVar 1) (TmVar 2))))`
- `arity_red_gap_preserve : fp_prv __fp_ipv [TyN1; TyN1; TyW2; TySuperAssign; TyCNF3] (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (eval_3cnf (TmVar 2) (TmVar 4)))) (TmMul (TmVar 1) (count_ff (eval_3cnf (TmVar 2) (TmVar 4))))) (FmSub TyN1 TyN1 (TmMul (TmVar 0) (w2_len (arity_red (TmVar 2) (TmVar 3) (TmVar 4)))) (TmMul (TmMul (TmNat 3) (TmVar 1)) (count_ff (arity_red (TmVar 2) (TmVar 3) (TmVar 4))))))`

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P2_rocq
```
