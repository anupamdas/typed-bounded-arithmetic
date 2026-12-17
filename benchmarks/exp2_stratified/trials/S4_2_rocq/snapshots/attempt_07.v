From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print tree_ind_step_fm.
Print is_SigmaPrecPos.
Print is_Delta0.

Goal True.
  let t1 := type of Ax_D5_Var in
  let t2 := type of Ax_I1 in
  let t3 := type of add_zero_r_prv in
  let t4 := type of add_succ_r_prv in
  let t5 := type of add_comm_prv in
  let t6 := type of add_assoc_prv in
  let t7 := type of nd_iff_l in
  let t8 := type of nd_iff_r in
  let t9 := type of nd_iff_intro in
  fail 0
    "D5V:" t1
    "|I1:" t2
    "|azr:" t3
    "|asr:" t4
    "|acom:" t5
    "|aass:" t6
    "|iffl:" t7
    "|iffr:" t8
    "|iffi:" t9.
Qed.
