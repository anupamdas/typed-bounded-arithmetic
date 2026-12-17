From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Definition __bnot (x : tm) : tm := TmCase x TmTT TmFF.
Definition __band (a b : tm) : tm := TmCase a TmFF (tm_shift b).
Definition __bor  (a b : tm) : tm := TmCase a (tm_shift b) TmTT.
Definition __bxor (a b : tm) : tm := TmCase a (tm_shift b) (tm_shift (__bnot b)).

Definition triple (q : tm) : tm := TmAdd (TmAdd q q) q.

Definition div3_body : fm :=
  FmOr (FmEq TyN1 (TmVar 1) (triple (TmVar 0)))
       (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (triple (TmVar 0))))
             (FmEq TyN1 (TmVar 1) (TmSucc (TmSucc (triple (TmVar 0)))))).

Definition div3_fm : fm :=
  FmBExistsPrec TyN1 (TmVar 0) div3_body.

Definition div3_at (n : tm) : fm :=
  FmBExistsPrec TyN1 n
    (FmOr (FmEq TyN1 (tm_shift n) (triple (TmVar 0)))
          (FmOr (FmEq TyN1 (tm_shift n) (TmSucc (triple (TmVar 0))))
                (FmEq TyN1 (tm_shift n) (TmSucc (TmSucc (triple (TmVar 0))))))).

Ltac prove_ht :=
  repeat match goal with
  | |- has_type _ (TmVar _) _ => apply T_Var; reflexivity
  | |- has_type _ TmUnit _ => apply T_Unit; reflexivity
  | |- has_type _ (TmPair _ _) _ => apply T_Pair
  | |- has_type _ (TmFst _) _ => eapply T_Fst
  | |- has_type _ (TmSnd _) _ => eapply T_Snd
  | |- has_type _ (TmInl _ _ _) _ => apply T_Inl; [reflexivity | ]
  | |- has_type _ (TmInr _ _ _) _ => apply T_Inr; [reflexivity | ]
  | |- has_type _ (TmIn _ _) _ => apply T_In; [reflexivity | ]
  | |- has_type _ (TmOut _) _ => apply T_Out
  | |- has_type _ (TmNorm _) _ => eapply T_Norm
  | |- has_type _ (TmAdd _ _) _ => apply T_Add
  | |- has_type _ (TmMul _ _) _ => apply T_Mul
  end.

Ltac unfold_macros :=
  unfold div3_fm, div3_at, div3_body, triple,
         FmBExistsPrec, FmBForallSub, FmPrec, FmNot,
         TmZeroN1, TmSucc, FN1 in *;
  try change (unfold_mu (TySum TyOne (TyVar 0))) with (TySum TyOne TyN1) in *.

Ltac prove_wf :=
  unfold_macros;
  repeat match goal with
  | |- wf_fm _ FmBot => apply WF_Bot; reflexivity
  | |- wf_fm _ FmTop => apply WF_Top; reflexivity
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq; prove_ht
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub; prove_ht
  | |- wf_fm _ (FmAnd _ _) => apply WF_And
  | |- wf_fm _ (FmOr _ _) => apply WF_Or
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [reflexivity | ]
  | |- wf_fm _ (FmExists _ _) => apply WF_Exists; [reflexivity | ]
  end.

Ltac prove_delta :=
  repeat constructor; prove_wf.

Lemma add_zero_r_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply prv_to_ipv; [constructor | exact add_zero_r_prv].
Qed.

Lemma add_succ_r_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmForall TyN1
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply ND_ForallI; [reflexivity | constructor | ].
  apply prv_to_ipv; [constructor | exact add_succ_r_prv].
Qed.

Lemma add_comm_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmForall TyN1
    (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply ND_ForallI; [reflexivity | constructor | ].
  apply prv_to_ipv; [constructor | exact add_comm_prv].
Qed.

Lemma le_add_r_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmForall TyN1
    (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))))).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply ND_ForallI; [reflexivity | constructor | ].
  apply prv_to_ipv; [constructor | exact le_add_r_prv].
Qed.

Lemma nd_weak_closed : forall m Ax G rho phi,
  is_closed rho = true ->
  fm_shift phi = phi ->
  nd_prv m Ax G [] phi ->
  nd_prv m Ax (rho :: G) [] phi.
Proof.
  intros m Ax G rho phi Hcl Hsh H.
  rewrite <- Hsh.
  change (@nil fm) with (map fm_shift (@nil fm)).
  apply ND_Weak; assumption.
Qed.

Lemma nd_lift_closed_ctx : forall m Ax G Delta phi,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  fm_shift phi = phi ->
  nd_prv m Ax [] [] phi ->
  nd_prv m Ax G Delta phi.
Proof.
  intros m Ax G Delta phi Hwf HDel Hsh H.
  apply ND_WeakHyp with (Delta1 := []); [assumption | intros ? Hin; inversion Hin | ].
  induction G as [| r G' IH].
  - exact H.
  - apply nd_weak_closed; [| exact Hsh | apply IH].
    + simpl in Hwf. apply Bool.andb_true_iff in Hwf. destruct Hwf; assumption.
    + simpl in Hwf. apply Bool.andb_true_iff in Hwf. destruct Hwf; assumption.
Qed.

Ltac get_inst1 G Delta H a Hname :=
  let Hw := fresh "Hw" in
  pose proof (nd_lift_closed_ctx _ _ G Delta _ ltac:(reflexivity) ltac:(prove_delta) ltac:(vm_compute; reflexivity) H) as Hw;
  pose proof (ND_ForallE _ _ G Delta TyN1 _ a ltac:(prove_ht) Hw) as Hname;
  clear Hw.

Ltac get_inst2 G Delta H a b Hname :=
  let Hw := fresh "Hw" in
  let H1 := fresh "H1" in
  pose proof (nd_lift_closed_ctx _ _ G Delta _ ltac:(reflexivity) ltac:(prove_delta) ltac:(vm_compute; reflexivity) H) as Hw;
  pose proof (ND_ForallE _ _ G Delta TyN1 _ b ltac:(prove_ht) Hw) as H1;
  clear Hw;
  simpl in H1;
  pose proof (ND_ForallE _ _ G Delta TyN1 _ a ltac:(prove_ht) H1) as Hname;
  clear H1.

Ltac eq_sym_conc H Hname :=
  match type of H with
  | muIPV_nd ?G ?Delta (FmEq ?sigma ?s ?t) =>
      assert (Hname : muIPV_nd G Delta (FmEq sigma t s));
      [ replace (FmEq sigma t s) with (fm_subst0 t (FmEq sigma (TmVar 0) (tm_shift s))) by (vm_compute; reflexivity);
        eapply ND_EqE;
        [ prove_wf
        | exact H
        | replace (fm_subst0 s _) with (FmEq sigma s s) by (vm_compute; reflexivity);
          apply ND_EqI; [prove_delta | prove_ht]
        ]
      | ]
  end.

Ltac cong_succ H Hname :=
  match type of H with
  | muIPV_nd ?G ?Delta (FmEq TyN1 ?s ?t) =>
      assert (Hname : muIPV_nd G Delta (FmEq TyN1 (TmSucc s) (TmSucc t)));
      [ replace (FmEq TyN1 (TmSucc s) (TmSucc t)) with
          (fm_subst0 t (FmEq TyN1 (TmSucc (tm_shift s)) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity);
        eapply ND_EqE;
        [ prove_wf
        | exact H
        | replace (fm_subst0 s _) with (FmEq TyN1 (TmSucc s) (TmSucc s)) by (vm_compute; reflexivity);
          apply ND_EqI; [prove_delta | prove_ht]
        ]
      | ]
  end.

Lemma triple_succ_nd :
  muIPV_nd [TyN1] [] (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0)))))).
Proof.
  get_inst2 [TyN1] (@nil fm) add_comm_closed (TmSucc (TmVar 0)) (TmVar 0) E1.
  assert (E1' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 0)) (TmAdd (TmVar 0) (TmSucc (TmVar 0))))).
  { replace (FmEq TyN1 _ _) with (fm_subst0 (TmSucc (TmVar 0)) (fm_subst0 (TmVar 0) (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))) by (vm_compute; reflexivity).
    exact E1. }
  clear E1.

  get_inst2 [TyN1] (@nil fm) add_succ_r_closed (TmVar 0) (TmVar 0) E2.
  assert (E2' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 0))) (TmSucc (TmAdd (TmVar 0) (TmVar 0))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmVar 0) (fm_subst0 (TmVar 0) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact E2. }
  clear E2.

  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ E1' E2') as E3.
  cong_succ E3 E3s.

  get_inst2 [TyN1] (@nil fm) add_succ_r_closed (TmSucc (TmVar 0)) (TmVar 0) E4.
  assert (E4' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmAdd (TmSucc (TmVar 0)) (TmVar 0))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmSucc (TmVar 0)) (fm_subst0 (TmVar 0) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact E4. }
  clear E4.

  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ E4' E3s) as E_2x.

  assert (E5 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0))) (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmSucc (TmVar 0))))).
  { replace (FmEq TyN1 _ _) with (fm_subst0 (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0))))
      (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 1))) (TmSucc (TmVar 1)))
                 (TmAdd (TmVar 0) (TmSucc (TmVar 1))))) by (vm_compute; reflexivity).
    eapply ND_EqE; [prove_wf | exact E_2x | ].
    replace (fm_subst0 _ _) with (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0))) (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity).
    apply ND_EqI; [prove_delta | prove_ht]. }

  get_inst2 [TyN1] (@nil fm) add_succ_r_closed (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmVar 0) E6.
  assert (E6' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmSucc (TmVar 0))) (TmSucc (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmVar 0))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (fm_subst0 (TmVar 0) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact E6. }
  clear E6.

  get_inst2 [TyN1] (@nil fm) add_comm_closed (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmVar 0) E7.
  assert (E7' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmVar 0)) (TmAdd (TmVar 0) (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0))))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (fm_subst0 (TmVar 0) (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))) by (vm_compute; reflexivity).
    exact E7. }
  clear E7.

  get_inst2 [TyN1] (@nil fm) add_succ_r_closed (TmVar 0) (TmSucc (TmAdd (TmVar 0) (TmVar 0))) E8.
  assert (E8' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 0))))) (TmSucc (TmAdd (TmVar 0) (TmSucc (TmAdd (TmVar 0) (TmVar 0))))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmVar 0) (fm_subst0 (TmSucc (TmAdd (TmVar 0) (TmVar 0))) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact E8. }
  clear E8.

  get_inst2 [TyN1] (@nil fm) add_succ_r_closed (TmVar 0) (TmAdd (TmVar 0) (TmVar 0)) E9.
  assert (E9' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmAdd (TmVar 0) (TmVar 0)))) (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 0) (TmVar 0)))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmVar 0) (fm_subst0 (TmAdd (TmVar 0) (TmVar 0)) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact E9. }
  clear E9.
  cong_succ E9' E9s.

  get_inst2 [TyN1] (@nil fm) add_comm_closed (TmVar 0) (TmAdd (TmVar 0) (TmVar 0)) E10.
  assert (E10' : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) (TmAdd (TmVar 0) (TmVar 0))) (TmAdd (TmAdd (TmVar 0) (TmVar 0)) (TmVar 0)))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmVar 0) (fm_subst0 (TmAdd (TmVar 0) (TmVar 0)) (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))) by (vm_compute; reflexivity).
    exact E10. }
  clear E10.
  cong_succ E10' E10s.
  cong_succ E10s E10ss.

  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ E7' E8') as C1.
  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ C1 E9s) as C2.
  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ C2 E10ss) as C3.
  cong_succ C3 C3s.
  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ E5 E6') as D1.
  pose proof (ipv_eq_trans [TyN1] [] TyN1 _ _ _ D1 C3s) as D2.
  exact D2.
Qed.

Lemma triple_succ :
  fp_prv __fp_ipv [TyN1]
    (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0)))))).
Proof.
  apply ipv_to_prv.
  exact triple_succ_nd.
Qed.

Lemma triple_succ_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0))))))).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  exact triple_succ_nd.
Qed.

Lemma div3_zero_nd : muIPV_nd [] [] (div3_at TmZeroN1).
Proof.
  unfold div3_at, FmBExistsPrec.
  eapply ND_ExistsI with (t := TmZeroN1); [prove_wf | prove_ht | ].
  replace (fm_subst0 TmZeroN1 _) with
    (FmAnd (FmPrec TmZeroN1 TmZeroN1)
           (FmOr (FmEq TyN1 TmZeroN1 (triple TmZeroN1))
                 (FmOr (FmEq TyN1 TmZeroN1 (TmSucc (triple TmZeroN1)))
                       (FmEq TyN1 TmZeroN1 (TmSucc (TmSucc (triple TmZeroN1)))))))
    by (vm_compute; reflexivity).
  apply ND_AndI.
  - unfold FmPrec. apply sub_refl_nd; [reflexivity | constructor | prove_ht].
  - apply ND_OrI1; [prove_wf | ].
    get_inst1 (@nil ty) (@nil fm) add_zero_r_closed TmZeroN1 H00.
    assert (H00' : muIPV_nd [] [] (FmEq TyN1 (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)).
    { replace (FmEq _ _ _) with (fm_subst0 TmZeroN1 (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))) by (vm_compute; reflexivity).
      exact H00. }
    assert (H000 : muIPV_nd [] [] (FmEq TyN1 (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) (TmAdd TmZeroN1 TmZeroN1))).
    { replace (FmEq _ _ _) with (fm_subst0 TmZeroN1 (FmEq TyN1 (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) (TmAdd (TmVar 0) TmZeroN1))) by (vm_compute; reflexivity).
      eapply ND_EqE; [prove_wf | exact H00' | ].
      replace (fm_subst0 _ _) with (FmEq TyN1 (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1) (TmAdd (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)) by (vm_compute; reflexivity).
      apply ND_EqI; [constructor | prove_ht]. }
    pose proof (ipv_eq_trans [] [] TyN1 _ _ _ H000 H00') as H30.
    eq_sym_conc H30 H30s.
    exact H30s.
Qed.

Lemma prec_step_3_imp :
  muIPV_nd [TyN1; TyN1; TyN1] []
    (FmImp (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1)))
           (FmImp (FmPrec (TmVar 0) (TmVar 1)) (FmPrec (TmVar 0) (TmVar 2)))).
Proof.
  apply ND_ImpI; [prove_wf | ].
  apply ND_ImpI; [prove_wf | ].
  set (G := [TyN1; TyN1; TyN1]).
  set (D := [FmPrec (TmVar 0) (TmVar 1); FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1))]).
  assert (HwfD : Forall (wf_fm G) D) by prove_delta.
  pose proof (ND_Hyp _ _ G D (FmPrec (TmVar 0) (TmVar 1)) eq_refl HwfD (or_introl eq_refl)) as H_pqy.
  pose proof (ND_Hyp _ _ G D (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1))) eq_refl HwfD (or_intror (or_introl eq_refl))) as H_xy.
  pose proof (norm_Succ_eq_nd G D (TmVar 1) HwfD ltac:(prove_ht)) as H_ns.
  assert (H_nx : muIPV_nd G D (FmEq TyN1 (TmNorm (TmVar 2)) (TmNorm (TmSucc (TmVar 1))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmSucc (TmVar 1)) (FmEq TyN1 (TmNorm (TmVar 3)) (TmNorm (TmVar 0)))) by (vm_compute; reflexivity).
    eapply ND_EqE; [prove_wf | exact H_xy | ].
    replace (fm_subst0 _ _) with (FmEq TyN1 (TmNorm (TmVar 2)) (TmNorm (TmVar 2))) by (vm_compute; reflexivity).
    apply ND_EqI; [exact HwfD | prove_ht]. }
  pose proof (ipv_eq_trans G D TyN1 _ _ _ H_nx H_ns) as H_nx2.
  get_inst2 G D le_add_r_closed (TmNorm (TmVar 1)) (TmSucc (TmSucc TmZeroN1)) Hle.
  assert (Hle' : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmAdd (TmNorm (TmVar 1)) (TmSucc (TmSucc TmZeroN1))))).
  { replace (FmSub _ _ _ _) with (fm_subst0 (TmNorm (TmVar 1)) (fm_subst0 (TmSucc (TmSucc TmZeroN1)) (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))))) by (vm_compute; reflexivity).
    exact Hle. }
  get_inst2 G D add_succ_r_closed (TmNorm (TmVar 1)) (TmSucc TmZeroN1) Ha1.
  assert (Ha1' : muIPV_nd G D (FmEq TyN1 (TmAdd (TmNorm (TmVar 1)) (TmSucc (TmSucc TmZeroN1))) (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmSucc TmZeroN1))))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmNorm (TmVar 1)) (fm_subst0 (TmSucc TmZeroN1) (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact Ha1. }
  get_inst2 G D add_succ_r_closed (TmNorm (TmVar 1)) TmZeroN1 Ha2.
  assert (Ha2' : muIPV_nd G D (FmEq TyN1 (TmAdd (TmNorm (TmVar 1)) (TmSucc TmZeroN1)) (TmSucc (TmAdd (TmNorm (TmVar 1)) TmZeroN1)))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmNorm (TmVar 1)) (fm_subst0 TmZeroN1 (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))) by (vm_compute; reflexivity).
    exact Ha2. }
  cong_succ Ha2' Ha2s.
  get_inst1 G D add_zero_r_closed (TmNorm (TmVar 1)) Ha3.
  assert (Ha3' : muIPV_nd G D (FmEq TyN1 (TmAdd (TmNorm (TmVar 1)) TmZeroN1) (TmNorm (TmVar 1)))).
  { replace (FmEq _ _ _) with (fm_subst0 (TmNorm (TmVar 1)) (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))) by (vm_compute; reflexivity).
    exact Ha3. }
  cong_succ Ha3' Ha3s.
  cong_succ Ha3s Ha3ss.
  pose proof (ipv_eq_trans G D TyN1 _ _ _ Ha1' Ha2s) as Hb1.
  pose proof (ipv_eq_trans G D TyN1 _ _ _ Hb1 Ha3ss) as Hb2.
  eq_sym_conc H_nx2 H_nx2s.
  pose proof (ipv_eq_trans G D TyN1 _ _ _ Hb2 H_nx2s) as H_add_nx.
  assert (H_ny_nx : muIPV_nd G D (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))).
  { replace (FmSub _ _ _ _) with (fm_subst0 (TmNorm (TmVar 2)) (FmSub TyN1 TyN1 (TmNorm (TmVar 2)) (TmVar 0))) by (vm_compute; reflexivity).
    eapply ND_EqE; [prove_wf | exact H_add_nx | ].
    replace (fm_subst0 _ _) with (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmAdd (TmNorm (TmVar 1)) (TmSucc (TmSucc TmZeroN1)))) by (vm_compute; reflexivity).
    exact Hle'. }
  pose proof (ND_Ax _ _ G D _ HwfD (Ax_S5_Trans Intuitionistic G TyN1 TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)) (TmNorm (TmVar 2)) ltac:(prove_ht) ltac:(prove_ht) ltac:(prove_ht))) as Htr.
  eapply ND_ImpE; [exact Htr | ].
  apply ND_AndI; [exact H_pqy | exact H_ny_nx].
Qed.

Lemma div3_step_nd :
  muIPV_nd [TyN1] [ind_hyp_ante Intuitionistic TyN1 div3_fm] div3_fm.
Proof.
  set (IH := ind_hyp_ante Intuitionistic TyN1 div3_fm).
  set (G0 := [TyN1]).
  set (D0 := [IH]).
  assert (HwfD0 : Forall (wf_fm G0) D0) by prove_delta.
  pose proof (ND_Ax _ _ G0 D0 _ HwfD0 (Ax_D3_Exhaust Intuitionistic G0 TyOne TyN1 (TmOut (TmVar 0)) ltac:(prove_ht))) as Hexh.
  eapply ND_OrE; [exact Hexh | | ].
  - (* Case 1: TmOut x = Inl u *)
    eapply ND_ExistsE; [prove_wf | apply ND_Hyp; [reflexivity | prove_delta | left; reflexivity] | ].
    set (G1 := [TyOne; TyN1]).
    match goal with
    | |- muIPV_nd _ ?D _ => set (D1 := D)
    end.
    assert (HwfD1 : Forall (wf_fm G1) D1) by prove_delta.
    pose proof (ND_AndE2 _ _ G1 D1 _ _ (ND_Hyp _ _ G1 D1 _ eq_refl HwfD1 (or_introl eq_refl))) as H_out_inl.
    simpl in H_out_inl.
    pose proof (ND_Ax _ _ G1 D1 _ HwfD1 (Ax_D1_One Intuitionistic G1 (TmVar 0) ltac:(prove_ht))) as H_u_unit.
    assert (H_out_unit : muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 TmUnit))).
    { replace (FmEq _ _ _) with (fm_subst0 TmUnit (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInl TyOne TyN1 (TmVar 0)))) by (vm_compute; reflexivity).
      eapply ND_EqE; [prove_wf | exact H_u_unit | ].
      replace (fm_subst0 _ _) with (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))) by (vm_compute; reflexivity).
      exact H_out_inl. }
    assert (H_in_zero : muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) TmZeroN1)).
    { replace (FmEq _ _ _) with (fm_subst0 (TmInl TyOne TyN1 TmUnit) (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 2))) (TmIn FN1 (TmVar 0)))) by (vm_compute; reflexivity).
      eapply ND_EqE; [prove_wf | exact H_out_unit | ].
      replace (fm_subst0 _ _) with (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmIn FN1 (TmOut (TmVar 1)))) by (vm_compute; reflexivity).
      apply ND_EqI; [exact HwfD1 | prove_ht]. }
    pose proof (ND_Ax _ _ G1 D1 _ HwfD1 (Ax_D4_Eta Intuitionistic G1 FN1 (TmVar 1) ltac:(prove_ht))) as H_eta.
    eq_sym_conc H_in_zero H_zero_in.
    pose proof (ipv_eq_trans G1 D1 TyN1 _ _ _ H_zero_in H_eta) as H_zero_x.
    pose proof (nd_lift_closed_ctx _ _ G1 D1 _ eq_refl HwfD1 ltac:(vm_compute; reflexivity) div3_zero_nd) as H_dz.
    replace (fm_shift div3_fm) with (fm_subst0 (TmVar 1) (fm_ren (up_ren (fun k => S (S k))) div3_fm)) by (vm_compute; reflexivity).
    eapply ND_EqE; [prove_wf | exact H_zero_x | ].
    replace (fm_subst0 TmZeroN1 _) with (div3_at TmZeroN1) by (vm_compute; reflexivity).
    exact H_dz.
  - (* Case 2: TmOut x = Inr y *)
    eapply ND_ExistsE; [prove_wf | apply ND_Hyp; [reflexivity | prove_delta | left; reflexivity] | ].
    set (G1 := [TyN1; TyN1]).
    match goal with
    | |- muIPV_nd _ ?D _ => set (D1 := D)
    end.
    assert (HwfD1 : Forall (wf_fm G1) D1) by prove_delta.
    pose proof (ND_AndE1 _ _ G1 D1 _ _ (ND_Hyp _ _ G1 D1 _ eq_refl HwfD1 (or_introl eq_refl))) as H_sub_y.
    pose proof (ND_AndE2 _ _ G1 D1 _ _ (ND_Hyp _ _ G1 D1 _ eq_refl HwfD1 (or_introl eq_refl))) as H_out_inr.
    simpl in H_sub_y, H_out_inr.
    assert (H_in_succ : muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmSucc (TmVar 0)))).
    { replace (FmEq _ _ _) with (fm_subst0 (TmInr TyOne TyN1 (TmVar 0)) (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 2))) (TmIn FN1 (TmVar 0)))) by (vm_compute; reflexivity).
      eapply ND_EqE; [prove_wf | exact H_out_inr | ].
      replace (fm_subst0 _ _) with (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmIn FN1 (TmOut (TmVar 1)))) by (vm_compute; reflexivity).
      apply ND_EqI; [exact HwfD1 | prove_ht]. }
    pose proof (ND_Ax _ _ G1 D1 _ HwfD1 (Ax_D4_Eta Intuitionistic G1 FN1 (TmVar 1) ltac:(prove_ht))) as H_eta.
    eq_sym_conc H_eta H_eta_sym.
    pose proof (ipv_eq_trans G1 D1 TyN1 _ _ _ H_eta_sym H_in_succ) as H_xy.
    pose proof (ND_Hyp _ _ G1 D1 (fm_shift IH) eq_refl HwfD1 (or_intror (or_introl eq_refl))) as H_ih.
    assert (H_ih' : muIPV_nd G1 D1 (FmBForallSub TyN1 (unfold_mu FN1) (TmOut (TmVar 1)) (fm_ren (up_ren S) div3_fm))).
    { replace (FmBForallSub _ _ _ _) with (fm_shift IH) by (vm_compute; reflexivity). exact H_ih. }
    pose proof (ND_ForallE _ _ G1 D1 TyN1 _ (TmVar 0) ltac:(prove_ht) H_ih') as H_ih_y.
    assert (H_ih_y' : muIPV_nd G1 D1 (FmImp (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1))) div3_fm)).
    { replace (FmImp _ _) with (fm_subst0 (TmVar 0) _) by (vm_compute; reflexivity). exact H_ih_y. }
    pose proof (ND_ImpE _ _ G1 D1 _ _ H_ih_y' H_sub_y) as H_div3_y.

    eapply ND_ImpE; [apply ND_ImpI; [prove_wf | ] | exact H_xy].
    eapply ND_ExistsE; [prove_wf | | ].
    { apply ND_WeakHyp with (Delta1 := D1); [prove_delta | intros ? Hin; right; exact Hin | exact H_div3_y]. }
    set (G2 := [TyN1; TyN1; TyN1]).
    match goal with
    | |- muIPV_nd _ ?D _ => set (D2 := D)
    end.
    assert (HwfD2 : Forall (wf_fm G2) D2) by prove_delta.
    pose proof (ND_AndE1 _ _ G2 D2 _ _ (ND_Hyp _ _ G2 D2 _ eq_refl HwfD2 (or_introl eq_refl))) as H_pqy.
    pose proof (ND_AndE2 _ _ G2 D2 _ _ (ND_Hyp _ _ G2 D2 _ eq_refl HwfD2 (or_introl eq_refl))) as H_cases.
    pose proof (ND_Hyp _ _ G2 D2 (fm_shift (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))) eq_refl HwfD2 (or_intror (or_introl eq_refl))) as H_xy2_raw.
    assert (H_xy2 : muIPV_nd G2 D2 (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1)))).
    { replace (FmEq _ _ _) with (fm_shift (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity). exact H_xy2_raw. }
    simpl in H_pqy, H_cases.

    pose proof (ND_WeakHyp _ _ G2 [] D2 _ HwfD2 (fun _ Hin => match Hin with end) prec_step_3_imp) as H_pstep_w.
    pose proof (ND_ImpE _ _ G2 D2 _ _ (ND_ImpE _ _ G2 D2 _ _ H_pstep_w H_xy2) H_pqy) as H_pqx.

    eapply ND_OrE; [exact H_cases | | ].
    + (* Subcase 2a: y = 3q *)
      match goal with
      | |- muIPV_nd _ ?D _ => set (D3 := D)
      end.
      assert (HwfD3 : Forall (wf_fm G2) D3) by prove_delta.
      replace (fm_shift (fm_shift div3_fm)) with (div3_at (TmVar 2)) by (vm_compute; reflexivity).
      unfold div3_at, FmBExistsPrec.
      eapply ND_ExistsI with (t := TmVar 0); [prove_wf | prove_ht | ].
      replace (fm_subst0 (TmVar 0) _) with
        (FmAnd (FmPrec (TmVar 0) (TmVar 2))
               (FmOr (FmEq TyN1 (TmVar 2) (triple (TmVar 0)))
                     (FmOr (FmEq TyN1 (TmVar 2) (TmSucc (triple (TmVar 0))))
                           (FmEq TyN1 (TmVar 2) (TmSucc (TmSucc (triple (TmVar 0))))))))
        by (vm_compute; reflexivity).
      apply ND_AndI.
      * apply ND_WeakHyp with (Delta1 := D2); [exact HwfD3 | intros ? Hin; right; exact Hin | exact H_pqx].
      * apply ND_OrI2; [prove_wf | ].
        apply ND_OrI1; [prove_wf | ].
        pose proof (ND_Hyp _ _ G2 D3 _ eq_refl HwfD3 (or_introl eq_refl)) as H_eq0.
        pose proof (ND_WeakHyp _ _ G2 D2 D3 _ HwfD3 (fun _ Hin => or_intror Hin) H_xy2) as H_xy3.
        replace (FmEq _ _ _) with (fm_subst0 (triple (TmVar 0)) (FmEq TyN1 (TmVar 3) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity).
        eapply ND_EqE; [prove_wf | exact H_eq0 | ].
        replace (fm_subst0 _ _) with (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1))) by (vm_compute; reflexivity).
        exact H_xy3.
    + pose proof (ND_Hyp _ _ G2 _ _ eq_refl ltac:(prove_delta) (or_introl eq_refl)) as H_cases2.
      eapply ND_OrE; [exact H_cases2 | | ].
      * (* Subcase 2b: y = S(3q) *)
        match goal with
        | |- muIPV_nd _ ?D _ => set (D3 := D)
        end.
        assert (HwfD3 : Forall (wf_fm G2) D3) by prove_delta.
        replace (fm_shift (fm_shift div3_fm)) with (div3_at (TmVar 2)) by (vm_compute; reflexivity).
        unfold div3_at, FmBExistsPrec.
        eapply ND_ExistsI with (t := TmVar 0); [prove_wf | prove_ht | ].
        replace (fm_subst0 (TmVar 0) _) with
          (FmAnd (FmPrec (TmVar 0) (TmVar 2))
                 (FmOr (FmEq TyN1 (TmVar 2) (triple (TmVar 0)))
                       (FmOr (FmEq TyN1 (TmVar 2) (TmSucc (triple (TmVar 0))))
                             (FmEq TyN1 (TmVar 2) (TmSucc (TmSucc (triple (TmVar 0))))))))
          by (vm_compute; reflexivity).
        apply ND_AndI.
        -- apply ND_WeakHyp with (Delta1 := D2); [exact HwfD3 | intros ? Hin; right; right; exact Hin | exact H_pqx].
        -- apply ND_OrI2; [prove_wf | ].
           apply ND_OrI2; [prove_wf | ].
           pose proof (ND_Hyp _ _ G2 D3 _ eq_refl HwfD3 (or_introl eq_refl)) as H_eq1.
           pose proof (ND_WeakHyp _ _ G2 D2 D3 _ HwfD3 (fun _ Hin => or_intror (or_intror Hin)) H_xy2) as H_xy3.
           replace (FmEq _ _ _) with (fm_subst0 (TmSucc (triple (TmVar 0))) (FmEq TyN1 (TmVar 3) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity).
           eapply ND_EqE; [prove_wf | exact H_eq1 | ].
           replace (fm_subst0 _ _) with (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1))) by (vm_compute; reflexivity).
           exact H_xy3.
      * (* Subcase 2c: y = S(S(3q)) *)
        match goal with
        | |- muIPV_nd _ ?D _ => set (D3 := D)
        end.
        assert (HwfD3 : Forall (wf_fm G2) D3) by prove_delta.
        replace (fm_shift (fm_shift div3_fm)) with (div3_at (TmVar 2)) by (vm_compute; reflexivity).
        unfold div3_at, FmBExistsPrec.
        eapply ND_ExistsI with (t := TmSucc (TmVar 0)); [prove_wf | prove_ht | ].
        replace (fm_subst0 (TmSucc (TmVar 0)) _) with
          (FmAnd (FmPrec (TmSucc (TmVar 0)) (TmVar 2))
                 (FmOr (FmEq TyN1 (TmVar 2) (triple (TmSucc (TmVar 0))))
                       (FmOr (FmEq TyN1 (TmVar 2) (TmSucc (triple (TmSucc (TmVar 0)))))
                             (FmEq TyN1 (TmVar 2) (TmSucc (TmSucc (triple (TmSucc (TmVar 0)))))))))
          by (vm_compute; reflexivity).
        (* Prove H_x_3Sq : TmVar 2 = triple (TmSucc (TmVar 0)) *)
        pose proof (ND_Hyp _ _ G2 D3 _ eq_refl HwfD3 (or_introl eq_refl)) as H_eq2.
        pose proof (ND_WeakHyp _ _ G2 D2 D3 _ HwfD3 (fun _ Hin => or_intror (or_intror Hin)) H_xy2) as H_xy3.
        assert (H_x_sss : muIPV_nd G2 D3 (FmEq TyN1 (TmVar 2) (TmSucc (TmSucc (TmSucc (triple (TmVar 0))))))).
        { replace (FmEq _ _ _) with (fm_subst0 (TmSucc (TmSucc (triple (TmVar 0)))) (FmEq TyN1 (TmVar 3) (TmSucc (TmVar 0)))) by (vm_compute; reflexivity).
          eapply ND_EqE; [prove_wf | exact H_eq2 | ].
          replace (fm_subst0 _ _) with (FmEq TyN1 (TmVar 2) (TmSucc (TmVar 1))) by (vm_compute; reflexivity).
          exact H_xy3. }
        get_inst1 G2 D3 triple_succ_closed (TmVar 0) H_ts.
        assert (H_ts' : muIPV_nd G2 D3 (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0))))))).
        { replace (FmEq _ _ _) with (fm_subst0 (TmVar 0) (FmEq TyN1 (triple (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmSucc (triple (TmVar 0))))))) by (vm_compute; reflexivity).
          exact H_ts. }
        eq_sym_conc H_ts' H_ts_sym.
        pose proof (ipv_eq_trans G2 D3 TyN1 _ _ _ H_x_sss H_ts_sym) as H_x_3Sq.
        apply ND_AndI.
        -- (* FmPrec (TmSucc (TmVar 0)) (TmVar 2) *)
           get_inst2 G2 D3 le_add_r_closed (TmSucc (TmVar 0)) (TmSucc (TmVar 0)) H_le1.
           assert (H_le1' : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))).
           { replace (FmSub _ _ _ _) with (fm_subst0 (TmSucc (TmVar 0)) (fm_subst0 (TmSucc (TmVar 0)) (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))))) by (vm_compute; reflexivity).
             exact H_le1. }
           get_inst2 G2 D3 le_add_r_closed (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 0)) H_le2.
           assert (H_le2' : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (triple (TmSucc (TmVar 0))))).
           { replace (FmSub _ _ _ _) with (fm_subst0 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (fm_subst0 (TmSucc (TmVar 0)) (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))))) by (vm_compute; reflexivity).
             exact H_le2. }
           pose proof (ND_Ax _ _ G2 D3 _ HwfD3 (Ax_S5_Trans Intuitionistic G2 TyN1 TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (triple (TmSucc (TmVar 0))) ltac:(prove_ht) ltac:(prove_ht) ltac:(prove_ht))) as H_tr.
           pose proof (ND_ImpE _ _ G2 D3 _ _ H_tr (ND_AndI _ _ G2 D3 _ _ H_le1' H_le2')) as H_sub_3Sq.
           eq_sym_conc H_x_3Sq H_3Sq_x.
           assert (H_sub_x : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2))).
           { replace (FmSub _ _ _ _) with (fm_subst0 (TmVar 2) (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))) by (vm_compute; reflexivity).
             eapply ND_EqE; [prove_wf | exact H_3Sq_x | ].
             replace (fm_subst0 _ _) with (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (triple (TmSucc (TmVar 0)))) by (vm_compute; reflexivity).
             exact H_sub_3Sq. }
           pose proof (ND_Ax _ _ G2 D3 _ HwfD3 (Ax_S5_NormMono Intuitionistic G2 TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2) ltac:(prove_ht) ltac:(prove_ht))) as H_nm.
           exact (ND_ImpE _ _ G2 D3 _ _ H_nm H_sub_x).
        -- apply ND_OrI1; [prove_wf | exact H_x_3Sq].
Qed.

Lemma div3_step_closed :
  muIPV_nd [] [] (FmForall TyN1 (FmImp (ind_hyp_ante Intuitionistic TyN1 div3_fm) div3_fm)).
Proof.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply ND_ImpI; [prove_wf | ].
  exact div3_step_nd.
Qed.

Lemma div3_ind_prem_prv :
  muIPV_prv [TyN1] (FmBForallSub TyN1 TyN1 (TmVar 0) (FmImp (ind_hyp_ante Intuitionistic TyN1 div3_fm) div3_fm)).
Proof.
  apply ipv_to_prv.
  unfold FmBForallSub.
  apply ND_ForallI; [reflexivity | constructor | ].
  apply ND_ImpI; [prove_wf | ].
  pose proof (nd_lift_closed_ctx _ _ [TyN1; TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)] _ eq_refl ltac:(prove_delta) ltac:(vm_compute; reflexivity) div3_step_closed) as Hc.
  pose proof (ND_ForallE _ _ [TyN1; TyN1] [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)] TyN1 _ (TmVar 0) ltac:(prove_ht) Hc) as Hres.
  replace (fm_subst0 (TmVar 0) _) with (FmImp (ind_hyp_ante Intuitionistic TyN1 div3_fm) div3_fm) in Hres by (vm_compute; reflexivity).
  exact Hres.
Qed.

Lemma div3_exists :
  fp_prv __fp_is12 [TyN1]
    (FmBExistsPrec TyN1 (TmVar 0)
      (FmOr (FmEq TyN1 (TmVar 1) (triple (TmVar 0)))
            (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (triple (TmVar 0))))
                  (FmEq TyN1 (TmVar 1) (TmSucc (TmSucc (triple (TmVar 0)))))))).
Proof.
  change (hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1] div3_fm).
  assert (Hprem : hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1]
                    (FmBForallSub TyN1 TyN1 (TmVar 0) (FmImp (ind_hyp_ante Intuitionistic TyN1 div3_fm) div3_fm))).
  { eapply hilbert_lift_ax.
    - intros G0 psi Hax. apply Ax_ISi2Sub_Base. exact Hax.
    - exact div3_ind_prem_prv. }
  assert (Hind : hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1]
                   (SubInd_fm Intuitionistic TyN1 TyN1 (TmVar 0) div3_fm)).
  { apply H_Ax.
    apply Ax_ISi2Sub_Ind; [reflexivity | prove_ht | prove_wf | ].
    unfold div3_fm.
    apply SPP_BExistsPrec.
    apply SPP_FromPrevSigma.
    apply SPP_Zero.
    unfold div3_body, triple, TmSucc, FN1.
    repeat (constructor; try prove_ht). }
  unfold SubInd_fm in Hind.
  pose proof (H_MP _ _ _ _ _ Hprem Hind) as Hball.
  unfold FmBForallSub in Hball.
  assert (Helem : hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1]
                    (FmImp (FmForall TyN1 (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) div3_fm))
                           (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0)) div3_fm))).
  { replace (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0)) div3_fm)
      with (fm_subst0 (TmVar 0) (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) div3_fm))
      by (vm_compute; reflexivity).
    apply H_ForallElim; [prove_wf | prove_ht]. }
  assert (Hball' : hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1]
                     (FmForall TyN1 (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) div3_fm))).
  { replace (TmVar 1) with (tm_shift (TmVar 0)) by (vm_compute; reflexivity). exact Hball. }
  pose proof (H_MP _ _ _ _ _ Hball' Helem) as Himp.
  assert (Hrefl : hilbert_prv Intuitionistic (muISi2_sub_axiom 1) [TyN1]
                    (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
  { eapply hilbert_lift_ax.
    - intros G0 psi Hax. apply Ax_ISi2Sub_Base. exact Hax.
    - apply ipv_to_prv. apply sub_refl_nd; [reflexivity | constructor | prove_ht]. }
  exact (H_MP _ _ _ _ _ Hrefl Himp).
Qed.
