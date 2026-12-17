From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print nd_prv.
Print fp_prv.
Print SubInd_fm.
Print n1_ind_fm.
Print list_ind_fm.

Definition _probe_fail : False := I.
