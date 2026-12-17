From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition spine_len (t : tm) : tm :=
  TmIter FPureTree TyN1 t
    (TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))))
    (TmNorm t).

Print muISi2_sub_axiom.
Print nd_prv.
Print hilbert_prv.

Goal True.
  let t1 := type of Ax_ISi2Sub_Ind in
  let t2 := type of is_SigmaPrecPos in
  let t3 := type of hilbert_lift_ax in
  let t4 := type of prv_to_ipv in
  let t5 := type of ipv_to_prv in
  let t6 := type of nd_to_hilbert in
  let t7 := type of prop_A_2_hilbert_nd_nil in
  fail 0
    "Ax_ISi2Sub_Ind:" t1
    "|is_SigmaPrecPos:" t2
    "|hilbert_lift_ax:" t3
    "|prv_to_ipv:" t4
    "|ipv_to_prv:" t5
    "|nd_to_hilbert:" t6
    "|prop_A_2:" t7.
Qed.
