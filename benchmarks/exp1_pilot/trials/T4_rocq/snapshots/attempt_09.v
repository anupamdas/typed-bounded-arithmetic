From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print wf_fm.
Print is_Delta0.
Check Ax_D5_One.
Check nd_iff_intro.
Check nd_iff_l.
Check nd_iff_r.
Search concl:(wf_fm _ _) muPV_axiom.
Search concl:(wf_fm _ _) muISi2_sub_axiom.
Search SubInd_fm.
Search n1_ind_fm.

Definition _probe_fail : False := I.
