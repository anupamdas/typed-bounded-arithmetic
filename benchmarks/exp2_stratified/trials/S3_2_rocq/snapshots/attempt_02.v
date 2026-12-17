From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print muPV_axiom.
Print nd_prv.
Print tree_ind_fm.
About nd_to_hilbert.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About add_zero_r_prv.
About add_succ_r_prv.

Goal False.
  fail 0 "PROBE2".
Qed.
