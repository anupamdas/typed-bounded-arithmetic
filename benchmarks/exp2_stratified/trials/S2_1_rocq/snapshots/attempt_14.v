From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Goal False.
  let t1 := type of Ax_D3_Exhaust in
  let t2 := type of Ax_D4_Beta in
  let t3 := type of Ax_D4_Eta in
  let t4 := type of Ax_D5_Var in
  let t5 := type of Ax_D5_One in
  let t6 := type of Ax_D5_Prod in
  let t7 := type of Ax_D5_SumL in
  let t8 := type of Ax_D5_SumR in
  let t9 := type of Ax_D5_Mu in
  let t10 := type of Ax_S1 in
  let t11 := type of Ax_S2 in
  let t12 := type of Ax_S3_L in
  let t13 := type of Ax_S3_R in
  let t14 := type of Ax_S4 in
  let t15 := type of Ax_S5_Trans in
  let t16 := type of Ax_S5_NormMono in
  let t17 := type of Ax_N2_Unit in
  let t18 := type of Ax_N2_Pair in
  let t19 := type of Ax_N2_Inl in
  let t20 := type of Ax_N2_Inr in
  let d0 := eval cbv delta [is_Delta0] in is_Delta0 in
  fail 0
    "D3E=" t1
    "D4B=" t2
    "D4E=" t3
    "D5V=" t4
    "D5O=" t5
    "D5P=" t6
    "D5SL=" t7
    "D5SR=" t8
    "D5M=" t9
    "S1=" t10
    "S2=" t11
    "S3L=" t12
    "S3R=" t13
    "S4=" t14
    "S5T=" t15
    "S5N=" t16
    "N2U=" t17
    "N2P=" t18
    "N2L=" t19
    "N2R=" t20
    "D0=" d0.
Qed.
