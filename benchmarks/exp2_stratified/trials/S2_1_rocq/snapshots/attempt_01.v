From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FList.
Print TmNil.
Print TmCons.
Print iter_step_cand.
Print has_type.
Print kproof.
Print kaxiom.
Print fp_prv.
About muIPV_prv.
About muIPV_nd.
About prv_to_ipv.
About ipv_to_prv.
About lemma_3_8_b_list_ind.
About gen_list_ind_nd.
About norm_ZeroN1_eq_Nil_nd.
About norm_Succ_eq_nd.
About norm_Cons_eq_nd.
About sub_refl_nd.
About check_module_sound.
About entry_valid.

Local Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Local Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Local Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Local Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition word_parity (w : tm) : tm :=
  TmIter (FList TyTwo) TyTwo w
    (TmCase (TmVar 0) TmFF (__bxor (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
    TmTT.

Definition mask_bits (m w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (__band (tm_shift (tm_shift m)) (TmFst (TmVar 0))) (TmSnd (TmVar 0))))
    w.
