From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print cobham_Psi.
Print cobham_cand_out_w.
Print cobham_iter_w.
Print ind_hyp_ante.
Search (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).
Search "sub_trans".
Search "two" "nd".
Search "FmSub" "Cons".

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 TmZeroN1 TmZeroN1).
Proof.
  exact I.
Qed.
