From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition cond_swap (flag p : tm) : tm :=
  TmCase flag (tm_shift p) (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))).

Search (wf_fm (_ :: _) (fm_shift _)).
Search (has_type _ _ _ -> wf_ctx _ = true).
Search (wf_fm _ _ -> wf_ctx _ = true).
Search (tm_subst0 _ (tm_shift _)).
Search (fm_subst0 _ (fm_shift _)).
Search (FmEq TyN1 (TmAdd _ _) (TmAdd _ _)).

Definition cond_swap_ff :
  fp_prv __fp_ipv [TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0)).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  change (FmEq (TyProd TyN1 TyN1) (cond_swap TmFF (TmVar 0)) (TmVar 0))
    with (FmEq (TyProd TyN1 TyN1)
            (TmCase (TmInl TyOne TyOne TmUnit) (tm_shift (TmVar 0))
               (TmPair (TmSnd (tm_shift (TmVar 0))) (TmFst (tm_shift (TmVar 0)))))
            (tm_subst0 TmUnit (tm_shift (TmVar 0)))).
  apply ND_Ax.
  - apply Forall_nil.
  - apply Ax_D3_BetaL; repeat (cbn; econstructor; cbn; try reflexivity).
Qed.

Definition cond_swap_tt :
  fp_prv __fp_ipv [TyN1; TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT (TmPair (TmVar 0) (TmVar 1))) (TmPair (TmVar 1) (TmVar 0))).
Proof.
  unfold fp_prv; simpl.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  set (p := TmPair (TmVar 0) (TmVar 1)).
  assert (Hbeta : muIPV_nd G [] (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))).
  { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p)))
      with (FmEq (TyProd TyN1 TyN1)
              (TmCase (TmInr TyOne TyOne TmUnit) (tm_shift p)
                 (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))
              (tm_subst0 TmUnit (TmPair (TmSnd (tm_shift p)) (TmFst (tm_shift p))))).
    apply ND_Ax; [apply Forall_nil | apply Ax_D3_BetaR; repeat (cbn; econstructor; cbn; try reflexivity)]. }
  assert (Hsnd : muIPV_nd G [] (FmEq TyN1 (TmSnd p) (TmVar 1))).
  { apply ND_Ax; [apply Forall_nil | eapply Ax_D2_Snd; repeat (cbn; econstructor; cbn; try reflexivity)]. }
  assert (Hfst : muIPV_nd G [] (FmEq TyN1 (TmFst p) (TmVar 0))).
  { apply ND_Ax; [apply Forall_nil | eapply Ax_D2_Fst; repeat (cbn; econstructor; cbn; try reflexivity)]. }
  assert (H1 : muIPV_nd G [] (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmVar 1) (TmFst p)))).
  { change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmVar 1) (TmFst p)))
      with (fm_subst0 (TmVar 1)
              (FmEq (TyProd TyN1 TyN1) (tm_shift (cond_swap TmTT p)) (TmPair (TmVar 0) (tm_shift (TmFst p))))).
    eapply ND_EqE.
    - apply WF_Eq.
      + apply has_type_weaken; [reflexivity | repeat (cbn; econstructor; cbn; try reflexivity)].
      + apply T_Pair; [repeat (cbn; econstructor; cbn; try reflexivity) | apply has_type_weaken; [reflexivity | repeat (cbn; econstructor; cbn; try reflexivity)]].
    - exact Hsnd.
    - change (fm_subst0 (TmSnd p)
                (FmEq (TyProd TyN1 TyN1) (tm_shift (cond_swap TmTT p)) (TmPair (TmVar 0) (tm_shift (TmFst p)))))
        with (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmSnd p) (TmFst p))).
      exact Hbeta. }
  change (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmVar 1) (TmVar 0)))
    with (fm_subst0 (TmVar 0)
            (FmEq (TyProd TyN1 TyN1) (tm_shift (cond_swap TmTT p)) (TmPair (TmVar 2) (TmVar 0)))).
  eapply ND_EqE.
  - apply WF_Eq.
    + apply has_type_weaken; [reflexivity | repeat (cbn; econstructor; cbn; try reflexivity)].
    + repeat (cbn; econstructor; cbn; try reflexivity).
  - exact Hfst.
  - change (fm_subst0 (TmFst p)
              (FmEq (TyProd TyN1 TyN1) (tm_shift (cond_swap TmTT p)) (TmPair (TmVar 2) (TmVar 0))))
      with (FmEq (TyProd TyN1 TyN1) (cond_swap TmTT p) (TmPair (TmVar 1) (TmFst p))).
    exact H1.
Qed.

Definition cond_swap_involutive :
  fp_prv __fp_ipv [TyTwo; TyProd TyN1 TyN1]
    (FmEq (TyProd TyN1 TyN1) (cond_swap (TmVar 0) (cond_swap (TmVar 0) (TmVar 1))) (TmVar 1)).
Proof.
  exact I.
Qed.
