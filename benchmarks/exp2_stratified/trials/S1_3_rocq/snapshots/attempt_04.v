From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition cond_swap (flag p : tm) : tm :=
  TmCase flag (tm_shift p) (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))).

About ND_ExistsE.
About ND_EqI.
About ND_EqE.
About Ax_D3_Exhaust.
About sub_refl_nd.
About nd_iff_r.
About prv_to_ipv.
About muPV_axiom_wf.
Print fm_subst0.

Definition cond_swap_ff :
  fp_prv __fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0)).
Proof.
  exact I.
Qed.
