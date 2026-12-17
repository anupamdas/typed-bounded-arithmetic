From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.

Print kproof.
About check_module_sound.
Print list_ind_fm.
Print n1_ind_fm.
About n1_ind_apply.
About sub_refl_nd.
About nd_cut.
About nd_eq_sym.
About ipv_eq_trans.
About le_add_r_prv.
About add_le_mono_l_prv.

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 TmZeroN1 TmZeroN1).
Proof.
  exact I.
Qed.
