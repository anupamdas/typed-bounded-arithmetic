From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print muPV_axiom.
Print muISi2_sub_axiom.
Print hilbert_prv.
Print muIPV_nd.
Print fp_prv.
Check Ax_ISi2Sub_Ind.
Check is_SigmaPrecPos.
Check prv_to_ipv.
Check ipv_to_prv.
Check nd_to_hilbert.
Check prop_A_2_hilbert_nd_nil.
Check hilbert_lift_ax.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Check n1_ind_prv.
Check n1_ind_apply.
Check lemma_3_8_b_list_ind.
Check gen_list_ind_nd.
Check add_zero_r_prv.
Check add_succ_r_prv.
Check add_comm_prv.
Check add_assoc_prv.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.
Check add_le_mono_r_prv.

Definition _probe_fail : False := I.
