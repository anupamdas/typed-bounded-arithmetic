From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition neg_bits (w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w
    (TmCase (TmVar 0)
      (TmNil TyTwo)
      (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))))
    w.

Print wf_fm.
Print is_Delta0.
Print FmGuardEq.
Search list_ind_fm.
Search (FmSub TyN1 TyN1 (TmSucc _) (TmSucc _)).
Search TmMap.
Search has_type bool.

Ltac solve_ht :=
  repeat (
    first [
      reflexivity
    | apply T_Unit; reflexivity
    | apply T_Var; [reflexivity | reflexivity]
    | apply T_Pair
    | apply T_Inl; [reflexivity | ]
    | apply T_Inr; [reflexivity | ]
    | apply T_In; [reflexivity | ]
    | eapply T_In; [reflexivity | ]
    | eapply T_Inl; [reflexivity | ]
    | eapply T_Inr; [reflexivity | ]
    | apply T_Add
    | apply T_Mul
    | eapply T_Norm
    | eapply T_Fst
    | eapply T_Snd
    | eapply T_Case
    | eapply T_Iter; [reflexivity | | | ]
    ]
  ).

Lemma neg_bits_nil : fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv.
  set (step := TmCase (TmVar 0) (TmNil TyTwo)
                 (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0)))).
  set (v0 := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (b0 := TmNil TyTwo).
  set (cand0 := iter_step_cand (FList TyTwo) TyW2 v0 step b0).
  set (iter_br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b0)).
  set (M0 := TmMap (FList TyTwo) v0 [iter_br]).
  assert (Hstep_ty : has_type [ty_subst0 TyW2 (FList TyTwo)] step TyW2).
  { unfold step. unfold TmNil, TmCons, TmTT, TmFF.
    eapply T_Case; [apply T_Var; reflexivity | solve_ht | ].
    eapply T_In; [reflexivity | eapply T_Inr; [reflexivity | ]].
    eapply T_Pair.
    - eapply T_Case; [eapply T_Fst; apply T_Var; reflexivity | solve_ht | solve_ht].
    - eapply T_Snd; apply T_Var; reflexivity. }
  assert (Hbr_ty : has_type [TyW2] iter_br TyW2).
  { unfold iter_br, step, b0. simpl. eapply T_Iter; [reflexivity | solve_ht | | solve_ht].
    eapply T_Case; [apply T_Var; reflexivity | solve_ht | ].
    eapply T_In; [reflexivity | eapply T_Inr; [reflexivity | ]].
    eapply T_Pair.
    - eapply T_Case; [eapply T_Fst; apply T_Var; reflexivity | solve_ht | solve_ht].
    - eapply T_Snd; apply T_Var; reflexivity. }
  assert (HM0 : muIPV_nd [] [] (FmEq (TySum TyOne (TyProd TyTwo TyW2)) M0 v0)).
  { assert (Hsum : muIPV_nd [] [] (FmEq (TySum TyOne (TyProd TyTwo TyW2))
                     M0 (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [iter_br])))).
    { apply ND_Ax; [constructor | ].
      eapply (Ax_D5_SumL Intuitionistic [] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [iter_br] TmUnit);
        try reflexivity.
      - constructor; [exact Hbr_ty | constructor].
      - solve_ht. }
    assert (Hone : muIPV_nd [] [] (FmEq TyOne (TmMap TyOne TmUnit [iter_br]) TmUnit)).
    { apply ND_Ax; [constructor | ].
      eapply (Ax_D5_One Intuitionistic [] [TyW2] [TyW2] [iter_br]); try reflexivity.
      constructor; [exact Hbr_ty | constructor]. }
    eapply ND_EqE with (sigma := TyOne) (s := TmMap TyOne TmUnit [iter_br]) (t := TmUnit)
      (phi := FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift M0) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
Qed.
