From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 160.
Print cobham_Psi.
Print ind_hyp_ante.
Print muIPV_nd.
About prv_to_ipv.
About ipv_to_prv.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About nd_from_nil.
About sub_refl_nd.
About sub_refl_gen_nd.
About n1_ind_prv.
About n1_ind_apply.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
Definition __probe_fail : nat := true.
