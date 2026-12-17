From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print ind_hyp_ante.
Print FmBForallSub.
Print FmBExistsPrec.

Goal True.
  let t1 := type of Ax_N2_Unit in
  let t2 := type of Ax_N2_Pair in
  let t3 := type of Ax_N2_Inl in
  let t4 := type of Ax_N2_Inr in
  let t5 := type of Ax_N2_In in
  let t6 := type of Ax_S1 in
  let t7 := type of Ax_S4 in
  let t8 := type of Ax_S5_Trans in
  let t9 := type of Ax_S5_NormMono in
  let t10 := type of norm_ZeroN1_eq_Nil_nd in
  let t11 := type of norm_Succ_eq_nd in
  let t12 := type of norm_Cons_eq_nd in
  fail 0
    "N2_U:" t1
    "|N2_P:" t2
    "|N2_L:" t3
    "|N2_R:" t4
    "|N2_I:" t5
    "|S1:" t6
    "|S4:" t7
    "|S5T:" t8
    "|S5M:" t9
    "|n0:" t10
    "|nS:" t11
    "|nC:" t12.
Qed.
