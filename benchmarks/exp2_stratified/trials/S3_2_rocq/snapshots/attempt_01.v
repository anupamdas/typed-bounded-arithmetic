From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Print TmNorm.
Print FmEq.
Print FPureTree.
Print TmLeaf.
Print TmNode.
Print FN1.
Print TmZeroN1.
Print TmSucc.
Print iter_step_cand.
Print fp_prv.
Print muIPV_prv.
Print muPV_prv.
Print muIPV_nd.
Print muPV_axiom.
Print hilbert_prv.
Print kthm_entry.
Print ktm.
Print kfm.
Print kproof.
Print kaxiom.
About check_module_sound.
About entry_valid.
About prv_to_ipv.
About ipv_to_prv.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
About lemma_3_8_c_tree_ind.
About sub_refl_nd.
About sub_refl_gen_nd.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About add_zero_r_prv.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
Search TmIter.
Search TmNorm.
Search FPureTree.
Search TyPureTree.
Search TmLeaf.
Search TmNode.

Goal False.
  let t1 := type of lemma_3_8_c_tree_ind in
  let t2 := type of prv_to_ipv in
  let t3 := type of ipv_to_prv in
  let t4 := type of prop_A_2_hilbert_nd_nil in
  fail 0 "PROBE" t1 t2 t3 t4.
Qed.
