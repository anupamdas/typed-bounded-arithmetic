From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print ty.
Print tm.
Print fm.
Print iter_step_cand.
Print muPV_axiom.
Print hilbert_prv.
Print muIPV_nd.
Print kfootprint.
Print fp_prv.
Print TyW2.
Print FList.
Print TmNil.
Print TmCons.
Print TmZeroN1.
Print TmSucc.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About sub_refl_nd.
About sub_refl_gen_nd.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About add_zero_r_prv.
About add_succ_r_prv.
About le_add_l_prv.
About le_add_r_prv.
About add_le_mono_l_prv.
About add_le_mono_r_prv.
Print ktm.
Print kfm.
Print kaxiom.
Print kproof.
Print kthm_entry.
About check_module_sound.
About entry_valid.

Definition _probe_stop : nat := _missing_probe_symbol.
