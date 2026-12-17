From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print tree_ind_fm.

Goal True.
  let t1 := type of ND_ExistsI in
  let t2 := type of ND_ExistsE in
  let t3 := type of ND_EqI in
  let t4 := type of ND_EqE in
  let t5 := type of Ax_S2 in
  let t6 := type of Ax_S3_L in
  let t7 := type of Ax_S3_R in
  let t8 := type of Ax_D4_Eta in
  let t9 := type of Ax_D5_One in
  let t10 := type of Ax_D5_Prod in
  let t11 := type of Ax_D5_SumL in
  let t12 := type of Ax_D5_SumR in
  fail 0
    "ExI:" t1
    "|ExE:" t2
    "|EqI:" t3
    "|EqE:" t4
    "|S2:" t5
    "|S3L:" t6
    "|S3R:" t7
    "|D4E:" t8
    "|D5O:" t9
    "|D5P:" t10
    "|D5L:" t11
    "|D5R:" t12.
Qed.
