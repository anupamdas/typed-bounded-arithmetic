From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Set Printing Width 120.
Set Printing Depth 100.

Print nd_prv.
Print tree_ind_fm.
Print SubInd_fm.
Check nd_to_hilbert.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check nd_iff_intro.
Check nd_iff_l.
Check nd_iff_r.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Check n1_ind_prv.
Check n1_ind_apply.
Check norm_Cons_eq_nd.
Check add_comm_prv.
Check add_assoc_prv.

Goal False.
  fail 0 "PROBE3".
Qed.
