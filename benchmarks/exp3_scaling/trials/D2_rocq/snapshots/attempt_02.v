From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print fp_prv.
Print kfootprint.
Print TyW2.
Print FList.
Print TmNil.
Print TmCons.
Check prv_to_ipv.
Check ipv_to_prv.
Check lemma_3_8_b_list_ind.
Check gen_list_ind_nd.
Check norm_ZeroN1_eq_Nil_nd.
Check norm_Succ_eq_nd.
Check norm_Cons_eq_nd.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check add_zero_r_prv.
Check add_succ_r_prv.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.
Check add_le_mono_r_prv.
Print kaxiom.
Print muIPV_nd.

Definition _probe_stop : nat := _missing_probe_symbol.
