From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Check Ax_D5_One.
Check nd_iff_intro.
Check nd_iff_l.
Check nd_iff_r.
Search has_type_branches.
Search "wf" muPV_axiom.
Search "wf" muISi2_sub_axiom.
Search "n1_ind".
Search "SubInd".

Definition _probe_fail : False := I.
