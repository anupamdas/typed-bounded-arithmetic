# Experiment 5 Task `P3` (rocq) — Budget `[IPV]`: Walsh-Hadamard Alphabet Reduction & BLR Gadget (Pich Props 7.6-7.7 / cc2+prox)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`P3`, Footprint `IPV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_rocq/Solution.v` using:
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

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P3_rocq
```
