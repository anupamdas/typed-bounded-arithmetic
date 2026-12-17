From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Local Definition fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Definition poly_f (x : tm) : tm := TmAdd (TmMul x x) x.

Print check_module_go.
About Ax_N1_AddZero.
About Ax_N1_AddSucc.
About Ax_N1_MulZero.
About Ax_N1_MulSucc.
Print hilbert_prv.

Local Definition kzero : ktm := KTmIn FN1 (KTmInl TyOne TyN1 KTmUnit).
Local Definition ksucc (n : ktm) : ktm := KTmIn FN1 (KTmInr TyOne TyN1 n).
Local Definition kpoly_f (x : ktm) : ktm := KTmAdd (KTmMul x x) x.

Local Definition k_goal_zero : kfm :=
  KFmEq TyN1 (kpoly_f kzero) kzero.

Local Definition k_prf_zero : kproof :=
  KP_EqE
    (KFmEq TyN1 (KTmAdd (KTmVar 0) kzero) kzero)
    (KP_Ax (KAx_N1_MulZero kzero))
    (KP_Ax (KAx_N1_AddZero kzero)).

Local Definition test_mod : list kthm_entry :=
  [ {| kthm_ctx := [];
       kthm_goal := k_goal_zero;
       kthm_budget := Some fp_ipv;
       kthm_proof := k_prf_zero |} ].

Lemma test_mod_valid : module_valid test_mod.
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.
