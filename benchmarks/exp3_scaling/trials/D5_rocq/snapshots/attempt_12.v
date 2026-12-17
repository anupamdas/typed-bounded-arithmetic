From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Check le_add_l_prv.
Check le_add_r_prv.
Check add_le_mono_l_prv.
Check add_le_mono_r_prv.
Check lemma_3_8_b_list_ind.
Check gen_list_ind_nd.
Search TmIter.
Search TmMap.
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).
Search (muIPV_nd _ _ (FmSub TyN1 TyN1 _ _)).

Definition __probe_stop : False := I.
