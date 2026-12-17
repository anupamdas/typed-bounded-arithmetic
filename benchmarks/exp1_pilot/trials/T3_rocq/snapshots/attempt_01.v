From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition bor (a b : tm) : tm := TmCase a (tm_shift b) TmTT.

Definition has_tt (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (bor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

About TmIter.
About iter_step_cand.
Print muPV_axiom.
Print nd_prv.
Print kaxiom.
Print kproof.
Print kthm_entry.
About check_module_sound.
About entry_valid.
About fp_muIPV.
About fp_muPV.
About ipv_to_prv.
About prv_to_ipv.
About nd_to_hilbert.
About prop_A_2_hilbert_nd_nil.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.

Theorem has_tt_nil : muIPV_prv [] (FmEq TyTwo (has_tt (TmNil TyTwo)) TmFF).
Proof.
  Fail exact I.
Qed.
