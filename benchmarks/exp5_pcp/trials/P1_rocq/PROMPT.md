# Experiment 5 Task `P1` (rocq) — Budget `[IPV+PV]`: PCP(log n, 1) subseteq NP & KPT Transcript Witness (Pich Thm 7.0)

You are participating in a controlled, blinded automechanization benchmark formalizing Ján Pich's PCP-in-PV proof (`arXiv:1412.3246`).

## Strict Experimental Rules
1. **Work ONLY inside your trial directory**: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_rocq`
   Write your complete solution to `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_rocq/Solution.v`.
2. **Blinding & Isolation (DO NOT VIOLATE)**:
   - You MUST NOT inspect `/home/antigravity/anupamdas/typed-bounded-arithmetic/prover`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks`, `/home/antigravity/anupamdas/typed-bounded-arithmetic/paper`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/trials`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp2`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp3`, `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py`, or any sibling directory under `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials`.
   - (For Lean 4 / Rocq object syntax references only, if needed you may read `/home/antigravity/anupamdas/typed-bounded-arithmetic/rocq/theories/{Types,Terms,Formulas,ProofSystems,BasicTheory,KernelChecker}.v` or `/home/antigravity/anupamdas/typed-bounded-arithmetic/benchmarks/lean_env/MuPVLean/{Kernel,Basic}.lean`.)
   - Your **ONLY** allowed system reference document is: `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/refs/ref_rocq.md`. Read it in full before coding.
3. **Verification Budget**:
   - Maximum **15** verification attempts via the locked checker:
     ```bash
     /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_rocq
     ```
   - Every invocation logs an attempt. Do NOT run bare `polly`, `coqc`, or `lean` manually outside the allowed scripts.
   - Zero axioms/admits allowed (`Admitted`, `admit`, `Axiom`, `Parameter`, `Variable`, `Hypothesis`, `Context`, `Section`, `Conjecture` are forbidden). Do NOT import `Delta0Decidability`, `ConservativityPV`, `FPCompleteness`, `PropReflection`, `Witnessing`, `Summary`, `BoundedHierarchy`, `BH*`, `ExamplesFP`, `SerializationFP`, `CookLevin`, `KarpLipton`, or `PKFrege`.

## Specification (`P1`, Footprint `IPV+PV`)
Write `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_rocq/Solution.v` using:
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

## Completion Check
Verify with:
```bash
/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_pilot/.venv/bin/python3 /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/verify_exp5.py /home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/9eb19689-207d-485a-80d6-5a6c75a34fca/scratch/automech_exp5/trials/P1_rocq
```
