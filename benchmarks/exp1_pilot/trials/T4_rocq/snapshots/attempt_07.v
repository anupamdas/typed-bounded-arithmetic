From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print is_SigmaPrecPos.
Print hilbert_prv.
Check Ax_D5_One.
Check Ax_S1.
Check Ax_S2.
Check Ax_S3_L.
Check Ax_S3_R.
Check Ax_S4.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Search n1_ind_fm.
Search wf_fm muPV_axiom.

Definition _probe_fail : False := I.
