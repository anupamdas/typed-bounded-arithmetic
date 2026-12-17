From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check wf_fm.
Check has_type.
Print has_type_branches.
Print is_Delta0.
Check Ax_D5_One.
Check Ax_S3_R.
Check nd_eq_sym.
Check ipv_eq_trans.
Check nd_cut.
Check nd_weaken1.
Check nd_from_nil.
Check sub_refl_nd.
Check sub_refl_gen_nd.
Check H_MP.

Definition _probe_fail : False := I.
