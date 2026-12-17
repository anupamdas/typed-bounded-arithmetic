From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print ty.
Print tyF.
Print FN1.
Print FList.
Print tm.
Print iter_step_cand.
Print TmZeroN1.
Print TmSucc.
Print TmNil.
Print TmCons.
Print fm.
Print FmPrec.
Print muIPV_prv.
Print muIPV_nd.
Print muPV_axiom.
Print hilbert_prv.
Print kfootprint.
Print fp_prv.
Print ktm.
Print kfm.
Print kaxiom.
Print kproof.
Print kthm_entry.
About check_module_sound.
About entry_valid.
About prv_to_ipv.
About ipv_to_prv.
About n1_ind_prv.
About n1_ind_apply.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About add_zero_r_prv.
About add_succ_r_prv.
About add_comm_prv.
About add_assoc_prv.

Definition __probe_stop : False := I.
