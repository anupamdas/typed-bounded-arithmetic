From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition zero_count_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSucc (TmSnd (TmVar 1)))
      (TmSnd (TmVar 1))).

Definition zero_count (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step (TmNorm w).

Lemma zero_count_subst_ok :
  forall sigma w, tm_subst sigma (zero_count w) = zero_count (tm_subst sigma w).
Proof.
  intros sigma w. reflexivity.
Qed.

About fp_prv.
About muIPV_prv.
About muPV_prv.
About muIPV_nd.
About nd_prv.
About hilbert_prv.
About muPV_axiom.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About n1_ind_prv.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About sub_refl_nd.
About sub_refl_gen_nd.
About le_add_l_prv.
About le_add_r_prv.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
About ipv_to_prv.
About prv_to_ipv.
About nd_cut.
About nd_eq_sym.
About ipv_eq_trans.
About check_module_sound.
Print kproof.
Print kaxiom.
Print ktm.
Print kfm.
Print kthm_entry.
Print FList.
Print iter_step_cand.
Print TmMap.

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (zero_count (TmNil TyTwo)) TmZeroN1).
Proof.
  exact I.
Qed.
