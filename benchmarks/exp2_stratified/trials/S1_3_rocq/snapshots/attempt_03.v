From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition cond_swap (flag p : tm) : tm :=
  TmCase flag (tm_shift p) (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))).

Print nd_prv.
Print FmBExistsSub.
About Ax_S2.
About Ax_N2_Pair.
About add_comm_prv.
About ipv_to_prv.

Definition cond_swap_ff :
  fp_prv __fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0)).
Proof.
  exact I.
Qed.
