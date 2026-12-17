From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    w.

Check @ND_EqI.
Check @ND_EqE.
Check @ND_ExistsE.
Check @ND_WeakHyp.
Print list_ind_step_fm.
Check @prv_to_ipv.
Check @nd_eq_sym.
Check @ipv_eq_trans.
Check @nd_cut.
Check @nd_weaken1.
Check @nd_from_nil.
Check @sub_refl_nd.
Check @sub_refl_gen_nd.
Check @le_add_l_prv.
Check @le_add_r_prv.
Check @add_le_mono_l_prv.
Check @add_le_mono_r_prv.
Print has_type.

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
Qed.
