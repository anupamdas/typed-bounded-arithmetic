From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print nd_prv.

Goal True.
  let t1 := type of lemma_3_8_c_tree_ind in
  let t2 := type of n1_ind_prv in
  let t3 := type of n1_ind_apply in
  fail 0
    "tree_ind:" t1
    "|n1_ind_prv:" t2
    "|n1_ind_apply:" t3.
Qed.
