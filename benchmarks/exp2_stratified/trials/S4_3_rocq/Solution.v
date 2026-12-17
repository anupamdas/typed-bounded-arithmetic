From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp_ipv  : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.
Definition __fp_pv   : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Delta0 |}.
Definition __fp_is12 : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Si2 1  |}.
Definition __fp_s12  : kfootprint := {| kfp_mode := Classical;      kfp_tier := Tier_Si2 1  |}.

Lemma ht_zero_n1 : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G HG. unfold TmZeroN1. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inl; [reflexivity | apply T_Unit; exact HG].
Qed.

Lemma ht_succ_n1 : forall G t, has_type G t TyN1 -> has_type G (TmSucc t) TyN1.
Proof.
  intros G t Ht. unfold TmSucc. apply T_In; [reflexivity|].
  change (unfold_mu FN1) with (TySum TyOne TyN1).
  apply T_Inr; [reflexivity | exact Ht].
Qed.

Lemma wf_ctx_cons : forall a G, is_closed a = true -> wf_ctx G = true -> wf_ctx (a :: G) = true.
Proof.
  intros a G Ha HG. unfold wf_ctx in *; simpl in *; rewrite Ha, HG; reflexivity.
Qed.

Ltac solve_wf_ctx :=
  repeat (apply wf_ctx_cons; [reflexivity|]); (reflexivity || assumption).

Ltac solve_ht :=
  try (cbv [tm_subst0 tm_subst tm_shift tm_ren scons up_tm TmZeroN1 TmSucc]; simpl);
  repeat match goal with
  | |- is_closed _ = true => reflexivity
  | |- wf_ctx _ = true => solve_wf_ctx
  | |- nth_error _ _ = Some _ => reflexivity
  | |- has_type _ (TmVar _) _ => apply T_Var; [solve_wf_ctx | reflexivity]
  | |- has_type _ TmZeroN1 TyN1 => apply ht_zero_n1; solve_wf_ctx
  | |- has_type _ (TmSucc _) TyN1 => apply ht_succ_n1
  | |- has_type _ (TmAdd _ _) TyN1 => apply T_Add
  | |- has_type _ (TmMul _ _) TyN1 => apply T_Mul
  | |- has_type _ (TmNorm _) TyN1 => apply T_Norm
  | |- has_type _ TmUnit TyOne => apply T_Unit; solve_wf_ctx
  | |- has_type _ (TmInl _ _ _) (TySum _ _) => apply T_Inl; [reflexivity|]
  | |- has_type _ (TmInr _ _ _) (TySum _ _) => apply T_Inr; [reflexivity|]
  | |- has_type _ (TmOut _) (TySum TyOne TyN1) =>
         change (TySum TyOne TyN1) with (unfold_mu FN1); apply T_Out
  | |- has_type _ (TmIn FN1 _) TyN1 =>
         apply T_In; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1)]
  end.

Ltac solve_wf :=
  repeat match goal with x := _ |- _ => progress (unfold x) end;
  cbv [FmBExistsPrec FmBForallSub FmBForallStrictSub FmBExistsSub FmStrictSub FmPrec FmNot FmIff FmGuardEq ind_hyp_ante SubInd_fm];
  simpl;
  repeat match goal with
  | |- Forall _ _ => constructor
  | |- wf_fm _ FmBot => apply WF_Bot; solve_wf_ctx
  | |- wf_fm _ FmTop => apply WF_Top; solve_wf_ctx
  | |- wf_fm _ (FmEq _ _ _) => apply WF_Eq
  | |- wf_fm _ (FmSub _ _ _ _) => apply WF_Sub
  | |- wf_fm _ (FmAnd _ _) => apply WF_And
  | |- wf_fm _ (FmOr _ _) => apply WF_Or
  | |- wf_fm _ (FmImp _ _) => apply WF_Imp
  | |- wf_fm _ (FmForall _ _) => apply WF_Forall; [reflexivity|]
  | |- wf_fm _ (FmExists _ _) => apply WF_Exists; [reflexivity|]
  | |- has_type _ _ _ => solve_ht
  end.

(* ------------------------------------------------------------------ *)
(* Part 1: zero_sq_le in __fp_ipv                                      *)
(* ------------------------------------------------------------------ *)

Lemma ipv_n1_le_succ_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hle_add : muIPV_nd [TyN1] []
                      (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmSucc TmZeroN1) (TmVar 0)))).
  { refine (@ipv_inst2 [TyN1] [] TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 0)
              (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))
              (Forall_nil _) _ _ le_add_l_prv); solve_ht. }
  assert (Heq1 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                              (TmSucc (TmAdd TmZeroN1 (TmVar 0))))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddSucc; solve_ht. }
  assert (Heq2 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddZero; solve_ht. }
  assert (Heq3 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
              (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
              (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 0)))
              _ Heq2 Heq1).
    solve_wf. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0))
            (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
            _ Heq3 Hle_add).
  solve_wf.
Qed.

Lemma zero_le_n1_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  - solve_wf.
  - apply D0_Sub.
  - simpl. apply sub_refl_nd; [reflexivity | constructor | solve_ht].
  - simpl.
    assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]) by solve_wf.
    assert (H0 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (H1 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
    { apply prv_to_ipv; [exact HwfD | exact ipv_n1_le_succ_prv]. }
    refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ H0 H1)).
    apply ND_Ax; [exact HwfD|].
    apply Ax_S5_Trans; solve_ht.
Qed.

Definition zero_sq_le :
  fp_prv __fp_ipv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0)).
Proof.
  change (muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0))).
  apply ipv_to_prv.
  assert (H0 : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  { apply prv_to_ipv; [constructor | exact zero_le_n1_prv]. }
  assert (Heq : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1)).
  { apply ND_Ax; [constructor | apply Ax_N1_MulZero; solve_ht]. }
  assert (Heqs : muIPV_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 TmZeroN1))).
  { apply (nd_eq_sym Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)).
    - solve_ht.
    - solve_ht.
    - exact Heq. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            TmZeroN1 (TmMul TmZeroN1 TmZeroN1)
            (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
            _ Heqs H0).
  solve_wf.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2: Classical [S12] helpers & N1 induction                      *)
(* ------------------------------------------------------------------ *)

Definition si2_nd := nd_prv Classical (muSi2_axiom 1).

Lemma si2_ax_base : forall G Delta phi,
  Forall (wf_fm G) Delta -> muPV_axiom Classical G phi -> si2_nd G Delta phi.
Proof.
  intros G Delta phi HDelta Hax.
  apply ND_Ax; [exact HDelta | apply Ax_Si2_Base; exact Hax].
Qed.

Lemma cl_inst1 : forall G Delta s0 a phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  si2_nd [s0] [] phi ->
  si2_nd G Delta (fm_subst (scons a TmVar) phi).
Proof.
  intros G Delta s0 a phi HDelta Ha Hprv.
  apply (nd_from_nil Classical (muSi2_axiom 1) (muSi2_axiom_wf 1) G Delta _ HDelta).
  refine (@nd_subst Classical (muSi2_axiom 1) (muSi2_axiom_wf 1)
            [s0] G (scons a TmVar) [] phi Hprv (has_type_wf_ctx _ _ _ Ha) _).
  intros [|x] a0; simpl; intros Hnth; [inversion Hnth; subst; exact Ha | destruct x; discriminate].
Qed.

Lemma cl_inst2 : forall G Delta s0 s1 a b phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  si2_nd [s0; s1] [] phi ->
  si2_nd G Delta (fm_subst (scons a (scons b TmVar)) phi).
Proof.
  intros G Delta s0 s1 a b phi HDelta Ha Hb Hprv.
  apply (nd_from_nil Classical (muSi2_axiom 1) (muSi2_axiom_wf 1) G Delta _ HDelta).
  refine (@nd_subst Classical (muSi2_axiom 1) (muSi2_axiom_wf 1)
            [s0; s1] G (scons a (scons b TmVar)) [] phi Hprv (has_type_wf_ctx _ _ _ Ha) _).
  intros [|[|x]] a0; simpl; intros Hnth;
    [inversion Hnth; subst; exact Ha | inversion Hnth; subst; exact Hb | destruct x; discriminate].
Qed.

Lemma cl_inst3 : forall G Delta s0 s1 s2 a b c phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  has_type G c s2 ->
  si2_nd [s0; s1; s2] [] phi ->
  si2_nd G Delta (fm_subst (scons a (scons b (scons c TmVar))) phi).
Proof.
  intros G Delta s0 s1 s2 a b c phi HDelta Ha Hb Hc Hprv.
  apply (nd_from_nil Classical (muSi2_axiom 1) (muSi2_axiom_wf 1) G Delta _ HDelta).
  refine (@nd_subst Classical (muSi2_axiom 1) (muSi2_axiom_wf 1)
            [s0; s1; s2] G (scons a (scons b (scons c TmVar))) [] phi Hprv (has_type_wf_ctx _ _ _ Ha) _).
  intros [|[|[|x]]] a0; simpl; intros Hnth;
    [inversion Hnth; subst; exact Ha
    | inversion Hnth; subst; exact Hb
    | inversion Hnth; subst; exact Hc
    | destruct x; discriminate].
Qed.

Lemma cl_eq_trans_schema : forall sigma, is_closed sigma = true ->
  si2_nd [sigma; sigma; sigma] []
    (FmImp (FmEq sigma (TmVar 0) (TmVar 1))
           (FmImp (FmEq sigma (TmVar 1) (TmVar 2))
                  (FmEq sigma (TmVar 0) (TmVar 2)))).
Proof.
  intros sigma Hc.
  assert (Hwfctx : wf_ctx [sigma; sigma; sigma] = true)
    by (repeat (apply wf_ctx_cons; [exact Hc|]); reflexivity).
  assert (Hwf01 : wf_fm [sigma; sigma; sigma] (FmEq sigma (TmVar 0) (TmVar 1)))
    by (apply WF_Eq; apply T_Var; [exact Hwfctx | reflexivity]).
  assert (Hwf12 : wf_fm [sigma; sigma; sigma] (FmEq sigma (TmVar 1) (TmVar 2)))
    by (apply WF_Eq; apply T_Var; [exact Hwfctx | reflexivity]).
  apply ND_ImpI; [exact Hwf01|].
  apply ND_ImpI; [exact Hwf12|].
  set (Delta := [FmEq sigma (TmVar 1) (TmVar 2); FmEq sigma (TmVar 0) (TmVar 1)]).
  assert (HwfD : Forall (wf_fm [sigma; sigma; sigma]) Delta) by (constructor; assumption).
  refine (ND_EqE Classical (muSi2_axiom 1) [sigma; sigma; sigma] Delta sigma
            (TmVar 1) (TmVar 2) (FmEq sigma (TmVar 1) (TmVar 0)) _ _ _).
  - apply WF_Eq; apply T_Var; [exact Hwfctx | reflexivity].
  - apply ND_Hyp; [exact Hwfctx | exact HwfD | left; reflexivity].
  - apply ND_Hyp; [exact Hwfctx | exact HwfD | right; left; reflexivity].
Qed.

Lemma cl_eq_trans : forall G Delta sigma s t u,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G s sigma ->
  has_type G t sigma ->
  has_type G u sigma ->
  si2_nd G Delta (FmEq sigma s t) ->
  si2_nd G Delta (FmEq sigma t u) ->
  si2_nd G Delta (FmEq sigma s u).
Proof.
  intros G Delta sigma s t u Hc HDelta Hs Ht Hu Hst Htu.
  pose proof (@cl_inst3 G Delta sigma sigma sigma s t u
                (FmImp (FmEq sigma (TmVar 0) (TmVar 1))
                       (FmImp (FmEq sigma (TmVar 1) (TmVar 2))
                              (FmEq sigma (TmVar 0) (TmVar 2))))
                HDelta Hs Ht Hu (cl_eq_trans_schema sigma Hc)) as Hinst.
  simpl in Hinst.
  exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst Hst) Htu).
Qed.

Lemma cl_n1_ind_apply :
  forall G phi,
    wf_ctx G = true ->
    wf_fm (TyN1 :: G) phi ->
    wf_fm (TyN1 :: TyN1 :: G) (fm_ren (up_ren S) phi) ->
    is_SigmaPrec 1 (fm_ren (up_ren S) phi) ->
    wf_fm (TyN1 :: TyN1 :: G) (ind_hyp_ante Classical TyN1 (fm_ren (up_ren S) phi)) ->
    wf_fm (TyOne :: TyN1 :: TyN1 :: G) (fm_shift (ind_hyp_ante Classical TyN1 (fm_ren (up_ren S) phi))) ->
    wf_fm (TyN1 :: TyN1 :: TyN1 :: G) (fm_shift (ind_hyp_ante Classical TyN1 (fm_ren (up_ren S) phi))) ->
    wf_fm (TyN1 :: TyN1 :: TyN1 :: G) (fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i))) phi) ->
    wf_fm (TyN1 :: TyOne :: TyN1 :: TyN1 :: G)
      (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi) ->
    wf_fm (TyN1 :: TyN1 :: TyN1 :: TyN1 :: G)
      (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi) ->
    fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi) = phi ->
    fm_subst (fun i => TmVar (3 + i)) (fm_subst0 TmZeroN1 phi) =
      fm_subst0 TmZeroN1 (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi) ->
    fm_subst0 (TmVar 1) (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi) =
      fm_shift (fm_ren (up_ren S) phi) ->
    fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i))) phi =
      fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) (fm_ren (up_ren S) phi))) ->
    fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i)))
      (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi) =
      fm_subst0 (TmSucc (TmVar 0)) (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi) ->
    si2_nd G [] (fm_subst0 TmZeroN1 phi) ->
    si2_nd (TyN1 :: G) [phi]
      (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi) ->
    si2_nd (TyN1 :: G) [] phi.
Proof.
  intros G phi HG Hwf Hwf_ind Hsp_ind Hwf_ih Hwf_ih_b Hwf_ih_s Hwf_step_a Hwf_t0 Hwf_t1
         Heq_concl Heq_base Heq_target Heq_step_ante Heq_step_lhs Hbase Hstep.
  set (phi_ind := fm_ren (up_ren S) phi).
  set (G1 := TyN1 :: G).
  assert (HG1 : wf_ctx G1 = true) by (unfold G1; apply wf_ctx_cons; [reflexivity | exact HG]).
  assert (Hax_spec : muSi2_axiom 1 G1 (SubInd_fm Classical TyN1 TyN1 (TmVar 0) phi_ind)).
  { apply Ax_Si2_Ind; [reflexivity | apply T_Var; [exact HG1 | reflexivity] | exact Hwf_ind | exact Hsp_ind]. }
  set (G2 := TyN1 :: G1).
  assert (HG2 : wf_ctx G2 = true) by (unfold G2; apply wf_ctx_cons; [reflexivity | exact HG1]).
  assert (Hant : si2_nd G1 []
                   (FmBForallSub TyN1 TyN1 (TmVar 0) (FmImp (ind_hyp_ante Classical TyN1 phi_ind) phi_ind))).
  { unfold FmBForallSub.
    apply ND_ForallI; [reflexivity | exact HG1 | constructor|].
    assert (Hwf_le : wf_fm G2 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
      by (apply WF_Sub; apply T_Var; [exact HG2 | reflexivity]).
    apply ND_ImpI; [exact Hwf_le|].
    apply ND_ImpI; [exact Hwf_ih|].
    set (Delta2 := [ind_hyp_ante Classical TyN1 phi_ind; FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HwfD2 : Forall (wf_fm G2) Delta2) by (constructor; [exact Hwf_ih | constructor; [exact Hwf_le | constructor]]).
    assert (Hexh : si2_nd G2 Delta2
                     (FmOr
                        (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))))
                        (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))))).
    { apply si2_ax_base; [exact HwfD2|].
      change (TmOut (TmVar 1)) with (tm_shift (TmOut (TmVar 0))).
      apply Ax_D3_Exhaust. solve_ht. }
    refine (ND_OrE _ _ _ _ _ _ _ Hexh _ _).
    - set (b1 := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                   (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0)))).
      assert (Hwf_b1 : wf_fm G2 b1).
      { unfold b1, FmBExistsSub. apply WF_Exists; [reflexivity|].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht. }
      refine (ND_ExistsE _ _ G2 (b1 :: Delta2) TyOne _ phi_ind Hwf_ind _ _).
      { apply ND_Hyp; [exact HG2 | constructor; assumption | left; reflexivity]. }
      set (G3 := TyOne :: G2).
      assert (HG3 : wf_ctx G3 = true) by (unfold G3; apply wf_ctx_cons; [reflexivity | exact HG2]).
      set (Delta3 := FmAnd (FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0)))
                     :: map fm_shift (b1 :: Delta2)).
      assert (Hwf_b1_s : wf_fm G3 (fm_shift b1)).
      { unfold b1, FmBExistsSub. simpl. apply WF_Exists; [reflexivity|].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht. }
      assert (Hwf_le_s : wf_fm G3 (fm_shift (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))).
      { simpl. apply WF_Sub; solve_ht. }
      assert (HwfD3 : Forall (wf_fm G3) Delta3).
      { unfold Delta3. constructor.
        - apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht.
        - simpl. constructor; [exact Hwf_b1_s | constructor; [exact Hwf_ih_b | constructor; [exact Hwf_le_s | constructor]]]. }
      assert (Heq_out : si2_nd G3 Delta3 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG3 | exact HwfD3 | left; reflexivity]. }
      assert (Heq_u : si2_nd G3 Delta3 (FmEq TyOne (TmVar 0) TmUnit)).
      { apply si2_ax_base; [exact HwfD3 | apply Ax_D1_One; solve_ht]. }
      assert (Heq_out_unit : si2_nd G3 Delta3 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 TmUnit))).
      { refine (ND_EqE _ _ G3 Delta3 TyOne (TmVar 0) TmUnit
                  (FmEq (TySum TyOne TyN1) (TmOut (TmVar 2)) (TmInl TyOne TyN1 (TmVar 0)))
                  _ Heq_u Heq_out).
        apply WF_Eq; solve_ht. }
      assert (Heq_in : si2_nd G3 Delta3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) TmZeroN1)).
      { refine (ND_EqE _ _ G3 Delta3 (TySum TyOne TyN1)
                  (TmOut (TmVar 1)) (TmInl TyOne TyN1 TmUnit)
                  (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 2))) (TmIn FN1 (TmVar 0)))
                  _ Heq_out_unit _).
        - apply WF_Eq; solve_ht.
        - apply ND_EqI; [exact HwfD3 | solve_ht]. }
      assert (Heq_eta : si2_nd G3 Delta3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1))).
      { apply si2_ax_base; [exact HwfD3 | apply Ax_D4_Eta; solve_ht]. }
      assert (Heq_eta_s : si2_nd G3 Delta3 (FmEq TyN1 (TmVar 1) (TmIn FN1 (TmOut (TmVar 1))))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq_eta]. }
      assert (Heq_x0 : si2_nd G3 Delta3 (FmEq TyN1 (TmVar 1) TmZeroN1)).
      { refine (cl_eq_trans G3 Delta3 TyN1 _ _ _ eq_refl HwfD3 _ _ _ Heq_eta_s Heq_in); solve_ht. }
      assert (Heq_0x : si2_nd G3 Delta3 (FmEq TyN1 TmZeroN1 (TmVar 1))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq_x0]. }
      assert (Hbase_G3 : si2_nd G3 Delta3
                           (fm_subst (fun i => TmVar (3 + i)) (fm_subst0 TmZeroN1 phi))).
      { apply (nd_from_nil _ _ (muSi2_axiom_wf 1) G3 Delta3 _ HwfD3).
        refine (@nd_subst Classical (muSi2_axiom 1) (muSi2_axiom_wf 1)
                  G G3 (fun i => TmVar (3 + i)) [] (fm_subst0 TmZeroN1 phi) Hbase HG3 _).
        intros x a Hnth. apply T_Var; [exact HG3 | simpl; exact Hnth]. }
      rewrite Heq_base in Hbase_G3.
      assert (Hres : si2_nd G3 Delta3
                       (fm_subst0 (TmVar 1) (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi))).
      { refine (ND_EqE _ _ G3 Delta3 TyN1 TmZeroN1 (TmVar 1) _ Hwf_t0 Heq_0x Hbase_G3). }
      rewrite Heq_target in Hres. exact Hres.
    - set (b2 := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                   (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))).
      assert (Hwf_b2 : wf_fm G2 b2).
      { unfold b2, FmBExistsSub. apply WF_Exists; [reflexivity|].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht. }
      refine (ND_ExistsE _ _ G2 (b2 :: Delta2) TyN1 _ phi_ind Hwf_ind _ _).
      { apply ND_Hyp; [exact HG2 | constructor; assumption | left; reflexivity]. }
      set (G3 := TyN1 :: G2).
      assert (HG3 : wf_ctx G3 = true) by (unfold G3; apply wf_ctx_cons; [reflexivity | exact HG2]).
      set (Delta3 := FmAnd (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1)))
                           (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))
                     :: map fm_shift (b2 :: Delta2)).
      assert (Hwf_b2_s : wf_fm G3 (fm_shift b2)).
      { unfold b2, FmBExistsSub. simpl. apply WF_Exists; [reflexivity|].
        apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht. }
      assert (Hwf_le_s : wf_fm G3 (fm_shift (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))).
      { simpl. apply WF_Sub; solve_ht. }
      assert (HwfD3 : Forall (wf_fm G3) Delta3).
      { unfold Delta3. constructor.
        - apply WF_And; [apply WF_Sub | apply WF_Eq]; solve_ht.
        - simpl. constructor; [exact Hwf_b2_s | constructor; [exact Hwf_ih_s | constructor; [exact Hwf_le_s | constructor]]]. }
      assert (Heq_out : si2_nd G3 Delta3 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [exact HG3 | exact HwfD3 | left; reflexivity]. }
      assert (Heq_in : si2_nd G3 Delta3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmSucc (TmVar 0)))).
      { refine (ND_EqE _ _ G3 Delta3 (TySum TyOne TyN1)
                  (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))
                  (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 2))) (TmIn FN1 (TmVar 0)))
                  _ Heq_out _).
        - apply WF_Eq; solve_ht.
        - apply ND_EqI; [exact HwfD3 | solve_ht]. }
      assert (Heq_eta : si2_nd G3 Delta3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1))).
      { apply si2_ax_base; [exact HwfD3 | apply Ax_D4_Eta; solve_ht]. }
      assert (Heq_eta_s : si2_nd G3 Delta3 (FmEq TyN1 (TmVar 1) (TmIn FN1 (TmOut (TmVar 1))))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq_eta]. }
      assert (Heq_xsm : si2_nd G3 Delta3 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
      { refine (cl_eq_trans G3 Delta3 TyN1 _ _ _ eq_refl HwfD3 _ _ _ Heq_eta_s Heq_in); solve_ht. }
      assert (Heq_smx : si2_nd G3 Delta3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq_xsm]. }
      assert (Hm_le_x : si2_nd G3 Delta3 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
      { assert (Hm_le_sm : si2_nd G3 Delta3 (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
        { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD3 | solve_ht]. }
        refine (ND_EqE _ _ G3 Delta3 TyN1 (TmSucc (TmVar 0)) (TmVar 1)
                  (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) _ Heq_smx Hm_le_sm).
        apply WF_Sub; solve_ht. }
      assert (Hm_neq_x : si2_nd G3 Delta3 (FmNot (FmEq TyN1 (TmVar 0) (TmVar 1)))).
      { assert (Hm_neq_sm : si2_nd G3 Delta3 (FmNot (FmEq TyN1 (TmVar 0) (TmSucc (TmVar 0))))).
        { apply cl_ax_parity_neq_succ; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD3 | solve_ht]. }
        refine (ND_EqE _ _ G3 Delta3 TyN1 (TmSucc (TmVar 0)) (TmVar 1)
                  (FmNot (FmEq TyN1 (TmVar 1) (TmVar 0))) _ Heq_smx Hm_neq_sm).
        unfold FmNot; apply WF_Imp; [apply WF_Eq; solve_ht | apply WF_Bot; solve_wf_ctx]. }
      assert (Hstrict : si2_nd G3 Delta3
                          (FmAnd (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                                 (FmNot (FmEq TyN1 (TmVar 0) (TmVar 1))))).
      { apply ND_AndI; assumption. }
      assert (Hih_hyp : si2_nd G3 Delta3 (fm_shift (ind_hyp_ante Classical TyN1 phi_ind))).
      { apply ND_Hyp; [exact HG3 | exact HwfD3 | simpl; right; right; left; reflexivity]. }
      unfold ind_hyp_ante, FmBForallStrictSub in Hih_hyp.
      simpl in Hih_hyp.
      pose proof (ND_ForallE _ _ G3 Delta3 TyN1
                    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2))
                                  (FmNot (FmEq TyN1 (TmVar 0) (TmVar 2))))
                           (fm_ren (up_ren S) (fm_ren (up_ren S) phi_ind)))
                    (TmVar 0) ltac:(solve_ht) Hih_hyp) as Hih_inst.
      simpl in Hih_inst.
      assert (Hphi_m : si2_nd G3 Delta3
                         (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) (fm_ren (up_ren S) phi))))).
      { refine (ND_ImpE _ _ _ _ _ _ Hih_inst Hstrict). }
      rewrite <- Heq_step_ante in Hphi_m.
      pose proof (@nd_subst Classical (muSi2_axiom 1) (muSi2_axiom_wf 1)
                    G1 G3 (scons (TmVar 0) (fun i => TmVar (3 + i)))
                    [phi] (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)
                    Hstep HG3) as Hstep_sub.
      assert (Hstep_G3 : si2_nd G3 [fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i))) phi]
                           (fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i)))
                              (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi))).
      { apply Hstep_sub.
        intros [|x] a Hnth; simpl in Hnth.
        - inversion Hnth; subst. solve_ht.
        - apply T_Var; [exact HG3 | simpl; exact Hnth]. }
      assert (Hstep_D3 : si2_nd G3 (fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i))) phi :: Delta3)
                           (fm_subst (scons (TmVar 0) (fun i => TmVar (3 + i)))
                              (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi))).
      { refine (ND_WeakHyp _ _ G3 _ _ _ _ _ Hstep_G3).
        - constructor; assumption.
        - intros psi [<- | []]; left; reflexivity. }
      pose proof (nd_cut _ _ (muSi2_axiom_wf 1) G3 Delta3 _ _ Hphi_m Hstep_D3) as Hphi_sm.
      rewrite Heq_step_lhs in Hphi_sm.
      assert (Hres : si2_nd G3 Delta3
                       (fm_subst0 (TmVar 1) (fm_ren (fun i => match i with 0 => 0 | S k => 4 + k end) phi))).
      { refine (ND_EqE _ _ G3 Delta3 TyN1 (TmSucc (TmVar 0)) (TmVar 1) _ Hwf_t1 Heq_smx Hphi_sm). }
      rewrite Heq_target in Hres. exact Hres. }
  assert (Hall_sub : si2_nd G1 [] (FmBForallSub TyN1 TyN1 (TmVar 0) phi_ind)).
  { exact (ND_ImpE _ _ _ _ _ _ (ND_Ax _ _ _ (Forall_nil _) Hax_spec) Hant). }
  unfold FmBForallSub in Hall_sub.
  pose proof (ND_ForallE _ _ G1 [] TyN1
                (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)) phi_ind)
                (TmVar 0) ltac:(solve_ht) Hall_sub) as Hinst.
  simpl in Hinst.
  assert (Hrefl : si2_nd G1 [] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
  { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hrefl) as Hconcl.
  rewrite Heq_concl in Hconcl. exact Hconcl.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3: N1 arithmetic and substructure lemmas in si2_nd             *)
(* ------------------------------------------------------------------ *)

Lemma cl_add_zero_r_prv :
  si2_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)).
Proof.
  apply (cl_n1_ind_apply [] (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)));
    try reflexivity; try solve [solve_wf];
    try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
  - simpl. apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht].
  - simpl.
    set (Delta := [FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)]).
    assert (HwfD : Forall (wf_fm [TyN1]) Delta) by solve_wf.
    assert (He1 : si2_nd [TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) TmZeroN1)
                               (TmSucc (TmAdd (TmVar 0) TmZeroN1)))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (Hih : si2_nd [TyN1] Delta (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    refine (ND_EqE _ _ [TyN1] Delta TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)
              (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) TmZeroN1) (TmSucc (TmVar 0)))
              _ Hih He1).
    solve_wf.
Qed.

Lemma cl_add_succ_r_prv :
  si2_nd [TyN1; TyN1] []
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
               (TmSucc (TmAdd (TmVar 0) (TmVar 1)))).
Proof.
  apply (cl_n1_ind_apply [TyN1]
           (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                      (TmSucc (TmAdd (TmVar 0) (TmVar 1)))));
    try reflexivity; try solve [solve_wf];
    try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
  - simpl.
    assert (H1 : si2_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))).
    { apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (H2 : si2_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
    { apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (H2s : si2_nd [TyN1] [] (FmEq TyN1 (TmVar 0) (TmAdd TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact H2]. }
    refine (ND_EqE _ _ [TyN1] [] TyN1 (TmVar 0) (TmAdd TmZeroN1 (TmVar 0))
              (FmEq TyN1 (TmAdd TmZeroN1 (TmSucc (TmVar 1))) (TmSucc (TmVar 0)))
              _ H2s H1).
    solve_wf.
  - simpl.
    set (Delta := [FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))]).
    assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
    assert (He1 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                               (TmSucc (TmAdd (TmVar 0) (TmSucc (TmVar 1)))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (Hih : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (He2 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                               (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 2))) (TmSucc (TmVar 0)))
                _ Hih He1).
      solve_wf. }
    assert (He3 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (He3s : si2_nd [TyN1; TyN1] Delta
                     (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                                (TmAdd (TmSucc (TmVar 0)) (TmVar 1)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact He3]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
              (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
              (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
              (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmSucc (TmVar 2))) (TmSucc (TmVar 0)))
              _ He3s He2).
    solve_wf.
Qed.

Lemma cl_add_assoc_prv :
  si2_nd [TyN1; TyN1; TyN1] []
    (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))).
Proof.
  apply (cl_n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))));
    try reflexivity; try solve [solve_wf];
    try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
  - simpl.
    assert (H1 : si2_nd [TyN1; TyN1] []
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
    { apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (H1s : si2_nd [TyN1; TyN1] []
                    (FmEq TyN1 (TmVar 0) (TmAdd TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact H1]. }
    assert (H2 : si2_nd [TyN1; TyN1] []
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmAdd (TmVar 0) (TmVar 1)))
                              (TmAdd (TmVar 0) (TmVar 1)))).
    { apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (H2s : si2_nd [TyN1; TyN1] []
                    (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1))
                               (TmAdd TmZeroN1 (TmAdd (TmVar 0) (TmVar 1))))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact H2]. }
    refine (ND_EqE _ _ [TyN1; TyN1] [] TyN1
              (TmVar 0) (TmAdd TmZeroN1 (TmVar 0))
              (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 2))
                         (TmAdd TmZeroN1 (TmAdd (TmVar 1) (TmVar 2))))
              _ H1s _).
    + solve_wf.
    + exact H2s.
  - simpl.
    set (Delta := [FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                             (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))]).
    assert (HwfD : Forall (wf_fm [TyN1; TyN1; TyN1]) Delta) by solve_wf.
    assert (He1 : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                               (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (He2 : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                               (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (He1s : si2_nd [TyN1; TyN1; TyN1] Delta
                     (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                                (TmAdd (TmSucc (TmVar 0)) (TmVar 1)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact He1]. }
    assert (He3 : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmVar 2))
                               (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))))).
    { refine (ND_EqE _ _ [TyN1; TyN1; TyN1] Delta TyN1
                (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 3))
                           (TmSucc (TmAdd (TmAdd (TmVar 1) (TmVar 2)) (TmVar 3))))
                _ He1s He2).
      solve_wf. }
    assert (Hih : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                               (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (He4 : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmVar 2))
                               (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))))).
    { refine (ND_EqE _ _ [TyN1; TyN1; TyN1] Delta TyN1
                (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
                (FmEq TyN1 (TmAdd (TmAdd (TmSucc (TmVar 1)) (TmVar 2)) (TmVar 3))
                           (TmSucc (TmVar 0)))
                _ Hih He3).
      solve_wf. }
    assert (He5 : si2_nd [TyN1; TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmVar 2)))
                               (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (He5s : si2_nd [TyN1; TyN1; TyN1] Delta
                     (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))
                                (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmVar 2))))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact He5]. }
    refine (cl_eq_trans _ Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He4 He5s); solve_ht.
Qed.

Lemma cl_le_add_r_prv :
  si2_nd [TyN1; TyN1] []
    (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))).
Proof.
  assert (Hswapped : si2_nd [TyN1; TyN1] []
                       (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 1) (TmVar 0)))).
  { apply (cl_n1_ind_apply [TyN1]
             (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 1) (TmVar 0))));
      try reflexivity; try solve [solve_wf];
      try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
    - simpl.
      assert (Heq : si2_nd [TyN1] [] (FmEq TyN1 (TmVar 0) (TmAdd (TmVar 0) TmZeroN1))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact cl_add_zero_r_prv]. }
      assert (Hrefl : si2_nd [TyN1] [] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
      { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht]. }
      refine (ND_EqE _ _ [TyN1] [] TyN1 (TmVar 0) (TmAdd (TmVar 0) TmZeroN1)
                (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) _ Heq Hrefl).
      solve_wf.
    - simpl.
      set (Delta := [FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 1) (TmVar 0))]).
      assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
      assert (Hih : si2_nd [TyN1; TyN1] Delta (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 1) (TmVar 0)))).
      { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
      assert (Hsucc : si2_nd [TyN1; TyN1] Delta
                        (FmSub TyN1 TyN1 (TmAdd (TmVar 1) (TmVar 0))
                                         (TmSucc (TmAdd (TmVar 1) (TmVar 0))))).
      { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD | solve_ht]. }
      assert (Htr : si2_nd [TyN1; TyN1] Delta
                      (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmAdd (TmVar 1) (TmVar 0))))).
      { refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hih Hsucc)).
        apply si2_ax_base; [exact HwfD | apply Ax_S5_Trans; solve_ht]. }
      assert (Heq : si2_nd [TyN1; TyN1] Delta
                      (FmEq TyN1 (TmSucc (TmAdd (TmVar 1) (TmVar 0)))
                                 (TmAdd (TmVar 1) (TmSucc (TmVar 0))))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht|].
        refine (@cl_inst2 [TyN1; TyN1] Delta TyN1 TyN1 (TmVar 1) (TmVar 0)
                  (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                             (TmSucc (TmAdd (TmVar 0) (TmVar 1))))
                  HwfD ltac:(solve_ht) ltac:(solve_ht) cl_add_succ_r_prv). }
      refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmSucc (TmAdd (TmVar 1) (TmVar 0)))
                (TmAdd (TmVar 1) (TmSucc (TmVar 0)))
                (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)) _ Heq Htr).
      solve_wf. }
  refine (@cl_inst2 [TyN1; TyN1] [] TyN1 TyN1 (TmVar 1) (TmVar 0)
            (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 1) (TmVar 0)))
            (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) Hswapped).
Qed.

Lemma cl_le_add_l_prv :
  si2_nd [TyN1; TyN1] []
    (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))).
Proof.
  apply (cl_n1_ind_apply [TyN1]
           (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))));
    try reflexivity; try solve [solve_wf];
    try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
  - simpl.
    assert (Heq : si2_nd [TyN1] [] (FmEq TyN1 (TmVar 0) (TmAdd TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht|].
      apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (Hrefl : si2_nd [TyN1] [] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
    { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht]. }
    refine (ND_EqE _ _ [TyN1] [] TyN1 (TmVar 0) (TmAdd TmZeroN1 (TmVar 0))
              (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) _ Heq Hrefl).
    solve_wf.
  - simpl.
    set (Delta := [FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))]).
    assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
    assert (Hih : si2_nd [TyN1; TyN1] Delta (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (Hsucc : si2_nd [TyN1; TyN1] Delta
                      (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1))
                                       (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD | solve_ht]. }
    assert (Htr : si2_nd [TyN1; TyN1] Delta
                    (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hih Hsucc)).
      apply si2_ax_base; [exact HwfD | apply Ax_S5_Trans; solve_ht]. }
    assert (Heq : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
                               (TmAdd (TmSucc (TmVar 0)) (TmVar 1)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht|].
      apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
              (TmSucc (TmAdd (TmVar 0) (TmVar 1)))
              (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
              (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)) _ Heq Htr).
    solve_wf.
Qed.

Lemma cl_succ_le_succ_prv :
  si2_nd [TyN1; TyN1] []
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  assert (Hswapped : si2_nd [TyN1; TyN1] []
                       (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                              (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))))).
  { apply (cl_n1_ind_apply [TyN1]
             (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                    (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0)))));
      try reflexivity; try solve [solve_wf];
      try (apply SP_FromPrevSigma; apply SP_Zero; simpl; repeat constructor).
    - simpl.
      apply ND_ImpI; [solve_wf|].
      set (Delta := [FmSub TyN1 TyN1 (TmVar 0) TmZeroN1]).
      assert (HwfD : Forall (wf_fm [TyN1]) Delta) by solve_wf.
      assert (Hs4 : si2_nd [TyN1] Delta
                      (FmIff (FmSub TyN1 TyN1 (TmVar 0) TmZeroN1)
                             (FmOr (FmEq TyN1 (TmVar 0) TmZeroN1)
                                   (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInl TyOne TyN1 TmUnit))))).
      { apply si2_ax_base; [exact HwfD|].
        change (FmEq TyN1 (TmVar 0) TmZeroN1) with (FmGuardEq TyN1 TyN1 (FmEq TyN1 (TmVar 0) TmZeroN1)).
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_S4; [reflexivity | solve_ht | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
      assert (Hor : si2_nd [TyN1] Delta
                      (FmOr (FmEq TyN1 (TmVar 0) TmZeroN1)
                            (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInl TyOne TyN1 TmUnit)))).
      { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs4) _).
        apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
      refine (ND_OrE _ _ _ _ _ _ _ Hor _ _).
      + set (D1 := FmEq TyN1 (TmVar 0) TmZeroN1 :: Delta).
        assert (HwfD1 : Forall (wf_fm [TyN1]) D1) by solve_wf.
        assert (Heq : si2_nd [TyN1] D1 (FmEq TyN1 (TmVar 0) TmZeroN1)).
        { apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity]. }
        assert (Hrefl : si2_nd [TyN1] D1 (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmSucc TmZeroN1))).
        { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD1 | solve_ht]. }
        assert (Heqs : si2_nd [TyN1] D1 (FmEq TyN1 TmZeroN1 (TmVar 0))).
        { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq]. }
        refine (ND_EqE _ _ [TyN1] D1 TyN1 TmZeroN1 (TmVar 0)
                  (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc TmZeroN1)) _ Heqs Hrefl).
        solve_wf.
      + set (D1 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInl TyOne TyN1 TmUnit) :: Delta).
        assert (HwfD1 : Forall (wf_fm [TyN1]) D1) by solve_wf.
        assert (Hs3 : si2_nd [TyN1] D1
                        (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInl TyOne TyN1 TmUnit))
                               (FmOr FmBot (FmSub TyN1 TyOne (TmVar 0) TmUnit)))).
        { apply si2_ax_base; [exact HwfD1|].
          change FmBot with (FmGuardEq TyN1 (TySum TyOne TyN1) (FmEq TyN1 (TmVar 0) (TmInl TyOne TyN1 TmUnit))).
          apply Ax_S3_L; [reflexivity | solve_ht | solve_ht]. }
        assert (Hor2 : si2_nd [TyN1] D1 (FmOr FmBot (FmSub TyN1 TyOne (TmVar 0) TmUnit))).
        { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs3) _).
          apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity]. }
        refine (ND_OrE _ _ _ _ _ _ _ Hor2 _ _).
        * apply ND_BotE; [solve_wf | apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]].
        * set (D2 := FmSub TyN1 TyOne (TmVar 0) TmUnit :: D1).
          assert (HwfD2 : Forall (wf_fm [TyN1]) D2) by solve_wf.
          assert (Hs1 : si2_nd [TyN1] D2 (FmIff (FmSub TyN1 TyOne (TmVar 0) TmUnit) FmBot)).
          { apply si2_ax_base; [exact HwfD2|].
            change FmBot with (FmGuardEq TyN1 TyOne (FmEq TyN1 (TmVar 0) TmUnit)).
            apply Ax_S1; solve_ht. }
          apply ND_BotE; [solve_wf|].
          refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs1) _).
          apply ND_Hyp; [reflexivity | exact HwfD2 | left; reflexivity].
    - simpl.
      set (ih := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                       (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0)))).
      apply ND_ImpI; [solve_wf|].
      set (Delta := [FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 0)); ih]).
      assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
      assert (Hs4 : si2_nd [TyN1; TyN1] Delta
                      (FmIff (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 0)))
                             (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))
                                   (FmSub TyN1 (TySum TyOne TyN1) (TmVar 1) (TmInr TyOne TyN1 (TmVar 0)))))).
      { apply si2_ax_base; [exact HwfD|].
        change (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))) with (FmGuardEq TyN1 TyN1 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_S4; [reflexivity | solve_ht | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
      assert (Hor : si2_nd [TyN1; TyN1] Delta
                      (FmOr (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))
                            (FmSub TyN1 (TySum TyOne TyN1) (TmVar 1) (TmInr TyOne TyN1 (TmVar 0))))).
      { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs4) _).
        apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
      refine (ND_OrE _ _ _ _ _ _ _ Hor _ _).
      + set (D1 := FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)) :: Delta).
        assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) D1) by solve_wf.
        assert (Heq : si2_nd [TyN1; TyN1] D1 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
        { apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity]. }
        assert (Heqs : si2_nd [TyN1; TyN1] D1 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
        { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Heq]. }
        assert (Hrefl : si2_nd [TyN1; TyN1] D1
                          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmVar 0))))).
        { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD1 | solve_ht]. }
        refine (ND_EqE _ _ [TyN1; TyN1] D1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)
                  (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 1)))) _ Heqs Hrefl).
        solve_wf.
      + set (D1 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 1) (TmInr TyOne TyN1 (TmVar 0)) :: Delta).
        assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) D1) by solve_wf.
        assert (Hs3 : si2_nd [TyN1; TyN1] D1
                        (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmVar 1) (TmInr TyOne TyN1 (TmVar 0)))
                               (FmOr FmBot (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))))).
        { apply si2_ax_base; [exact HwfD1|].
          change FmBot with (FmGuardEq TyN1 (TySum TyOne TyN1) (FmEq TyN1 (TmVar 1) (TmInr TyOne TyN1 (TmVar 0)))).
          apply Ax_S3_R; [reflexivity | solve_ht | solve_ht]. }
        assert (Hor2 : si2_nd [TyN1; TyN1] D1 (FmOr FmBot (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)))).
        { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs3) _).
          apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity]. }
        refine (ND_OrE _ _ _ _ _ _ _ Hor2 _ _).
        * apply ND_BotE; [solve_wf | apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]].
        * set (D2 := FmSub TyN1 TyN1 (TmVar 1) (TmVar 0) :: D1).
          assert (HwfD2 : Forall (wf_fm [TyN1; TyN1]) D2) by solve_wf.
          assert (Hih_h : si2_nd [TyN1; TyN1] D2 ih).
          { apply ND_Hyp; [reflexivity | exact HwfD2 | unfold D2, D1, Delta; repeat (right; try (left; reflexivity))]. }
          assert (Hle_ab : si2_nd [TyN1; TyN1] D2 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))).
          { apply ND_Hyp; [reflexivity | exact HwfD2 | left; reflexivity]. }
          assert (Hsa_sb : si2_nd [TyN1; TyN1] D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0)))).
          { exact (ND_ImpE _ _ _ _ _ _ Hih_h Hle_ab). }
          assert (Hsb_ssb : si2_nd [TyN1; TyN1] D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 0))))).
          { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD2 | solve_ht]. }
          refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hsa_sb Hsb_ssb)).
          apply si2_ax_base; [exact HwfD2 | apply Ax_S5_Trans; solve_ht]. }
  refine (@cl_inst2 [TyN1; TyN1] [] TyN1 TyN1 (TmVar 1) (TmVar 0)
            (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                   (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 0))))
            (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) Hswapped).
Qed.

Lemma cl_mul_succ_r_prv :
  si2_nd [TyN1; TyN1] []
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))).
Proof.
  set (phi := FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                        (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))).
  apply (cl_n1_ind_apply [TyN1] phi);
    try reflexivity; try solve [solve_wf];
    try (apply SP_FromPrevSigma; apply SP_Zero; try unfold phi; simpl; repeat constructor).
  - simpl.
    assert (H1 : si2_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1)).
    { apply si2_ax_base; [constructor | apply Ax_N1_MulZero; solve_ht]. }
    assert (H2 : si2_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1)).
    { apply si2_ax_base; [constructor | apply Ax_N1_MulZero; solve_ht]. }
    assert (H3 : si2_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)).
    { apply si2_ax_base; [constructor | apply Ax_N1_AddZero; solve_ht]. }
    assert (H2s : si2_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact H2]. }
    assert (H4 : si2_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmMul TmZeroN1 (TmVar 0)) TmZeroN1) TmZeroN1)).
    { refine (ND_EqE _ _ [TyN1] [] TyN1 TmZeroN1 (TmMul TmZeroN1 (TmVar 0))
                (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) TmZeroN1) _ H2s H3).
      solve_wf. }
    assert (H4s : si2_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmAdd (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact H4]. }
    refine (cl_eq_trans [TyN1] [] TyN1 _ TmZeroN1 _ eq_refl (Forall_nil _) _ _ _ H1 H4s); solve_ht.
  - simpl.
    set (Delta := [phi]).
    assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
    assert (He1 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                               (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1)))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_MulSucc; solve_ht]. }
    assert (He2 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_AddSucc; solve_ht]. }
    assert (Hih : si2_nd [TyN1; TyN1] Delta phi).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (He3 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmSucc (TmVar 1)))))
                               (TmSucc (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))
                (FmEq TyN1 (TmSucc (TmAdd (TmVar 2) (TmMul (TmVar 1) (TmSucc (TmVar 2)))))
                           (TmSucc (TmAdd (TmVar 2) (TmVar 0))))
                _ Hih _).
      - solve_wf.
      - apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (Hassoc : si2_nd [TyN1; TyN1] Delta
                       (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))
                                  (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))))).
    { refine (@cl_inst3 [TyN1; TyN1] Delta TyN1 TyN1 TyN1
                (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)
                (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                           (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))
                HwfD ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht) cl_add_assoc_prv). }
    assert (Hassocs : si2_nd [TyN1; TyN1] Delta
                        (FmEq TyN1 (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))
                                   (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hassoc]. }
    assert (He4 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))))
                               (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))
                (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))
                (FmEq TyN1 (TmSucc (TmAdd (TmVar 2) (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmVar 1))))
                           (TmSucc (TmVar 0)))
                _ Hassocs _).
      - solve_wf.
      - apply ND_EqI; [exact HwfD | solve_ht]. }
    assert (Hsr : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0)))
                               (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))))).
    { refine (@cl_inst2 [TyN1; TyN1] Delta TyN1 TyN1
                (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)
                (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1))))
                HwfD ltac:(solve_ht) ltac:(solve_ht) cl_add_succ_r_prv). }
    assert (He5 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)))
                               (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0))))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hsr]. }
    assert (Hms : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                               (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))).
    { apply si2_ax_base; [exact HwfD | apply Ax_N1_MulSucc; solve_ht]. }
    assert (Hmss : si2_nd [TyN1; TyN1] Delta
                     (FmEq TyN1 (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                                (TmMul (TmSucc (TmVar 0)) (TmVar 1)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hms]. }
    assert (He6 : si2_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0)))
                               (TmAdd (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmVar 0))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                (FmEq TyN1 (TmAdd (TmAdd (TmVar 2) (TmMul (TmVar 1) (TmVar 2))) (TmSucc (TmVar 1)))
                           (TmAdd (TmVar 0) (TmSucc (TmVar 1))))
                _ Hmss _).
      - solve_wf.
      - apply ND_EqI; [exact HwfD | solve_ht]. }
    refine (cl_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He1 _); try solve_ht.
    refine (cl_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He2 _); try solve_ht.
    refine (cl_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He3 _); try solve_ht.
    refine (cl_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He4 _); try solve_ht.
    refine (cl_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ eq_refl HwfD _ _ _ He5 He6); solve_ht.
Qed.

Lemma cl_succ_le_succ_inv_prv :
  si2_nd [TyN1; TyN1] []
    (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
           (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
Proof.
  apply ND_ImpI; [solve_wf|].
  set (Delta := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))]).
  assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by solve_wf.
  assert (Hs4 : si2_nd [TyN1; TyN1] Delta
                  (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                         (FmOr (FmGuardEq TyN1 TyN1 (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
                               (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)))))).
  { apply si2_ax_base; [exact HwfD|].
    apply Ax_S4; [reflexivity | solve_ht | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
  assert (Hor : si2_nd [TyN1; TyN1] Delta
                  (FmOr (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                        (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1))))).
  { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs4) _).
    apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
  refine (ND_OrE _ _ _ _ _ _ _ Hor _ _).
  - set (Delta1 := FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)) :: Delta).
    assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) Delta1) by solve_wf.
    assert (Hext_eq : si2_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0))
                                   (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0)))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta1 TyN1
                (TmSucc (TmVar 0)) (TmSucc (TmVar 1))
                (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0))
                           (TmCase (TmOut (TmVar 0)) TmZeroN1 (TmVar 0)))
                _ (ND_Hyp _ _ _ _ _ eq_refl HwfD1 (or_introl eq_refl)) _).
      - apply WF_Eq; apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht.
      - apply ND_EqI; [exact HwfD1|].
        apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht. }
    assert (Hbeta_a : si2_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) (TmVar 0))).
    { assert (Hb1 : si2_nd [TyN1; TyN1] Delta1
                      (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
      { apply si2_ax_base; [exact HwfD1|].
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_D4_Beta; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
      assert (Hb1s : si2_nd [TyN1; TyN1] Delta1
                       (FmEq (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 0)) (TmOut (TmSucc (TmVar 0))))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hb1]. }
      assert (Hb2 : si2_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) (TmVar 0))).
      { apply si2_ax_base; [exact HwfD1|].
        refine (Ax_D3_BetaR Classical [TyN1; TyN1] TyOne TyN1 TyN1 (TmVar 0) TmZeroN1 (TmVar 0) eq_refl _ _ _); solve_ht. }
      refine (ND_EqE _ _ [TyN1; TyN1] Delta1 (TySum TyOne TyN1)
                (TmInr TyOne TyN1 (TmVar 0)) (TmOut (TmSucc (TmVar 0)))
                (FmEq TyN1 (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) (TmVar 1))
                _ Hb1s Hb2).
      apply WF_Eq; [apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht | solve_ht]. }
    assert (Hbeta_b : si2_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0)) (TmVar 1))).
    { assert (Hb1 : si2_nd [TyN1; TyN1] Delta1
                      (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 1))) (TmInr TyOne TyN1 (TmVar 1)))).
      { apply si2_ax_base; [exact HwfD1|].
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_D4_Beta; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
      assert (Hb1s : si2_nd [TyN1; TyN1] Delta1
                       (FmEq (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 1)) (TmOut (TmSucc (TmVar 1))))).
      { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hb1]. }
      assert (Hb2 : si2_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 1)) TmZeroN1 (TmVar 0)) (TmVar 1))).
      { apply si2_ax_base; [exact HwfD1|].
        refine (Ax_D3_BetaR Classical [TyN1; TyN1] TyOne TyN1 TyN1 (TmVar 1) TmZeroN1 (TmVar 0) eq_refl _ _ _); solve_ht. }
      refine (ND_EqE _ _ [TyN1; TyN1] Delta1 (TySum TyOne TyN1)
                (TmInr TyOne TyN1 (TmVar 1)) (TmOut (TmSucc (TmVar 1)))
                (FmEq TyN1 (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) (TmVar 2))
                _ Hb1s Hb2).
      apply WF_Eq; [apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht | solve_ht]. }
    assert (Hba_s : si2_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmVar 0) (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)).
      - apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht.
      - solve_ht.
      - exact Hbeta_a. }
    assert (Heq_ab : si2_nd [TyN1; TyN1] Delta1 (FmEq TyN1 (TmVar 0) (TmVar 1))).
    { refine (cl_eq_trans _ Delta1 TyN1 _ _ _ eq_refl HwfD1 _ _ _ Hba_s _);
        try solve_ht; try (apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht).
      refine (cl_eq_trans _ Delta1 TyN1 _ _ _ eq_refl HwfD1 _ _ _ Hext_eq Hbeta_b);
        try solve_ht; try (apply T_Case with (sigma := TyOne) (tau := TyN1); solve_ht). }
    assert (Haa : si2_nd [TyN1; TyN1] Delta1 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
    { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD1 | solve_ht]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta1 TyN1 (TmVar 0) (TmVar 1)
              (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) _ Heq_ab Haa).
    solve_wf.
  - set (Delta2 := FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)) :: Delta).
    assert (HwfD2 : Forall (wf_fm [TyN1; TyN1]) Delta2) by solve_wf.
    assert (Hs3 : si2_nd [TyN1; TyN1] Delta2
                    (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)))
                           (FmOr (FmGuardEq TyN1 (TySum TyOne TyN1)
                                            (FmEq TyN1 (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1))))
                                 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))))).
    { apply si2_ax_base; [exact HwfD2 | apply Ax_S3_R; solve_ht]. }
    assert (Hor2 : si2_nd [TyN1; TyN1] Delta2
                     (FmOr FmBot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))).
    { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs3) _).
      apply ND_Hyp; [reflexivity | exact HwfD2 | left; reflexivity]. }
    refine (ND_OrE _ _ _ _ _ _ _ Hor2 _ _).
    + apply ND_BotE; [solve_wf | apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity]].
    + set (Delta3 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1) :: Delta2).
      assert (HwfD3 : Forall (wf_fm [TyN1; TyN1]) Delta3) by solve_wf.
      assert (Ha_sa : si2_nd [TyN1; TyN1] Delta3 (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
      { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD3 | solve_ht]. }
      assert (Hsa_b : si2_nd [TyN1; TyN1] Delta3 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
      { apply ND_Hyp; [reflexivity | exact HwfD3 | left; reflexivity]. }
      refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Ha_sa Hsa_b)).
      apply si2_ax_base; [exact HwfD3 | apply Ax_S5_Trans; solve_ht].
Qed.

Lemma cl_sq_step_le_prv :
  si2_nd [TyN1] []
    (FmSub TyN1 TyN1 (TmSucc (TmMul (TmVar 0) (TmVar 0)))
                     (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))).
Proof.
  assert (H1 : si2_nd [TyN1] []
                 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0))
                                  (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmVar 0)))).
  { refine (@cl_inst2 [TyN1] [] TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 0)
              (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1)))
              (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) cl_le_add_r_prv). }
  assert (Hmr : si2_nd [TyN1] []
                  (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 0)))
                             (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmVar 0)))).
  { refine (@cl_inst2 [TyN1] [] TyN1 TyN1 (TmVar 0) (TmVar 0)
              (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                         (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))
              (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) cl_mul_succ_r_prv). }
  assert (Hmrs : si2_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmVar 0))
                              (TmMul (TmVar 0) (TmSucc (TmVar 0))))).
  { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hmr]. }
  assert (H2 : si2_nd [TyN1] []
                 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0))
                                  (TmMul (TmVar 0) (TmSucc (TmVar 0))))).
  { refine (ND_EqE _ _ [TyN1] [] TyN1
              (TmAdd (TmMul (TmVar 0) (TmVar 0)) (TmVar 0))
              (TmMul (TmVar 0) (TmSucc (TmVar 0)))
              (FmSub TyN1 TyN1 (TmMul (TmVar 1) (TmVar 1)) (TmVar 0))
              _ Hmrs H1).
    solve_wf. }
  assert (H3 : si2_nd [TyN1] []
                 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 0)))
                                  (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))).
  { refine (@cl_inst2 [TyN1] [] TyN1 TyN1 (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))
              (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))
              (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) cl_le_add_l_prv). }
  assert (H4 : si2_nd [TyN1] []
                 (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0))
                                  (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))).
  { refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ H2 H3)).
    apply si2_ax_base; [constructor | apply Ax_S5_Trans; solve_ht]. }
  assert (Hmono : si2_nd [TyN1] []
                    (FmImp (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0))
                                            (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))
                           (FmSub TyN1 TyN1 (TmSucc (TmMul (TmVar 0) (TmVar 0)))
                                            (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))))).
  { refine (@cl_inst2 [TyN1] [] TyN1 TyN1
              (TmMul (TmVar 0) (TmVar 0))
              (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0))))
              (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                     (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
              (Forall_nil _) ltac:(solve_ht) ltac:(solve_ht) cl_succ_le_succ_prv). }
  assert (H5 : si2_nd [TyN1] []
                 (FmSub TyN1 TyN1 (TmSucc (TmMul (TmVar 0) (TmVar 0)))
                                  (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0))))))).
  { exact (ND_ImpE _ _ _ _ _ _ Hmono H4). }
  assert (Ha : si2_nd [TyN1] []
                 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0))))
                            (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0))))))).
  { apply si2_ax_base; [constructor | apply Ax_N1_AddSucc; solve_ht]. }
  assert (Has : si2_nd [TyN1] []
                  (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))
                             (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))).
  { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Ha]. }
  assert (Hm : si2_nd [TyN1] []
                 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
                            (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))).
  { apply si2_ax_base; [constructor | apply Ax_N1_MulSucc; solve_ht]. }
  assert (Hms' : si2_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0))))
                              (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))).
  { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hm]. }
  assert (Heq : si2_nd [TyN1] []
                  (FmEq TyN1 (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))
                             (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))).
  { refine (cl_eq_trans [TyN1] [] TyN1 _ _ _ eq_refl (Forall_nil _) _ _ _ Has Hms'); solve_ht. }
  refine (ND_EqE _ _ [TyN1] [] TyN1
            (TmSucc (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmSucc (TmVar 0)))))
            (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
            (FmSub TyN1 TyN1 (TmSucc (TmMul (TmVar 1) (TmVar 1))) (TmVar 0))
            _ Heq H5).
  solve_wf.
Qed.

Lemma cl_norm_succ_eq_prv :
  si2_nd [TyN1] []
    (FmEq TyN1 (TmNorm (TmSucc (TmVar 0)))
               (TmSucc (TmSucc (TmNorm (TmVar 0))))).
Proof.
  assert (H1 : si2_nd [TyN1] []
                 (FmEq TyN1 (TmNorm (TmSucc (TmVar 0)))
                            (TmSucc (TmNorm (TmInr TyOne TyN1 (TmVar 0)))))).
  { apply si2_ax_base; [constructor|].
    unfold TmSucc. apply Ax_N2_In; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1); solve_ht]. }
  assert (H2 : si2_nd [TyN1] []
                 (FmEq TyN1 (TmNorm (TmInr TyOne TyN1 (TmVar 0)))
                            (TmSucc (TmNorm (TmVar 0))))).
  { apply si2_ax_base; [constructor | apply Ax_N2_Inr; [reflexivity | solve_ht]]. }
  refine (ND_EqE _ _ [TyN1] [] TyN1
            (TmNorm (TmInr TyOne TyN1 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))
            (FmEq TyN1 (TmNorm (TmSucc (TmVar 1))) (TmSucc (TmVar 0))) _ H2 H1).
  solve_wf.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4: isqrt_exists in __fp_s12                                    *)
(* ------------------------------------------------------------------ *)

Definition isqrt_exists :
  fp_prv __fp_s12 [TyN1]
    (FmBExistsPrec TyN1 (TmVar 0)
       (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1))
              (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1))))).
Proof.
  set (phi_isqrt :=
         FmBExistsPrec TyN1 (TmVar 0)
           (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1))
                  (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1))))).
  change (muSi2_prv 1 [TyN1] phi_isqrt).
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom 1) (muSi2_axiom_wf 1) [TyN1] phi_isqrt)).
  apply (cl_n1_ind_apply [] phi_isqrt); try reflexivity; try solve [solve_wf].
  - change (fm_ren (up_ren S) phi_isqrt) with phi_isqrt.
    unfold phi_isqrt. apply SP_BExistsPrec.
    apply SP_FromPrevSigma. apply SP_Zero. repeat constructor.
  - (* Base case: n = 0 *)
    unfold phi_isqrt, FmBExistsPrec, FmPrec; simpl.
    apply ND_ExistsI with (t := TmZeroN1); [solve_wf | solve_ht | simpl].
    apply ND_AndI.
    + apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht].
    + apply ND_AndI.
      * assert (Hz : si2_nd [] [] (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1)).
        { apply si2_ax_base; [constructor | apply Ax_N1_MulZero; solve_ht]. }
        assert (Hzs : si2_nd [] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 TmZeroN1))).
        { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hz]. }
        assert (Hr : si2_nd [] [] (FmSub TyN1 TyN1 TmZeroN1 TmZeroN1)).
        { apply cl_ax_sub_refl_n1; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht]. }
        refine (ND_EqE _ _ [] [] TyN1 TmZeroN1 (TmMul TmZeroN1 TmZeroN1)
                  (FmSub TyN1 TyN1 (TmVar 0) TmZeroN1) _ Hzs Hr).
        solve_wf.
      * assert (Hm1 : si2_nd [] []
                        (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1))
                                   (TmAdd (TmSucc TmZeroN1) (TmMul TmZeroN1 (TmSucc TmZeroN1))))).
        { apply si2_ax_base; [constructor | apply Ax_N1_MulSucc; solve_ht]. }
        assert (Hm2 : si2_nd [] []
                        (FmEq TyN1 (TmMul TmZeroN1 (TmSucc TmZeroN1)) TmZeroN1)).
        { apply si2_ax_base; [constructor | apply Ax_N1_MulZero; solve_ht]. }
        assert (Hm3 : si2_nd [] []
                        (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1))
                                   (TmAdd (TmSucc TmZeroN1) TmZeroN1))).
        { refine (ND_EqE _ _ [] [] TyN1 (TmMul TmZeroN1 (TmSucc TmZeroN1)) TmZeroN1
                    (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1))
                               (TmAdd (TmSucc TmZeroN1) (TmVar 0)))
                    _ Hm2 Hm1).
          solve_wf. }
        assert (Hm4 : si2_nd [] []
                        (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) TmZeroN1) (TmSucc TmZeroN1))).
        { refine (@cl_inst1 [] [] TyN1 (TmSucc TmZeroN1)
                    (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))
                    (Forall_nil _) ltac:(solve_ht) cl_add_zero_r_prv). }
        assert (Hm5 : si2_nd [] []
                        (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1)) (TmSucc TmZeroN1))).
        { refine (cl_eq_trans [] [] TyN1 _ _ _ eq_refl (Forall_nil _) _ _ _ Hm3 Hm4); solve_ht. }
        assert (Hm5s : si2_nd [] []
                         (FmEq TyN1 (TmSucc TmZeroN1) (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1)))).
        { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht | exact Hm5]. }
        assert (Hns : si2_nd [] [] (FmNot (FmSub TyN1 TyN1 (TmSucc TmZeroN1) TmZeroN1))).
        { apply cl_ax_succ_not_sub_self; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | constructor | solve_ht]. }
        refine (ND_EqE _ _ [] [] TyN1 (TmSucc TmZeroN1) (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1))
                  (FmNot (FmSub TyN1 TyN1 (TmVar 0) TmZeroN1)) _ Hm5s Hns).
        solve_wf.
  - (* Inductive step: m -> S m *)
    simpl.
    set (body_isqrt :=
           FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                 (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1))
                        (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1))))).
    set (target :=
           FmExists TyN1
             (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmSucc (TmVar 1))))
                    (FmAnd (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmSucc (TmVar 1)))
                           (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 1))))))).
    refine (ND_ExistsE _ _ [TyN1] [phi_isqrt] TyN1 body_isqrt target ltac:(solve_wf) _ _).
    + apply ND_Hyp; [reflexivity | solve_wf | left; reflexivity].
    + unfold target; simpl.
      set (Delta2 := [body_isqrt; fm_shift phi_isqrt]).
      assert (HwfD2 : Forall (wf_fm [TyN1; TyN1]) Delta2) by solve_wf.
      set (P := FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmSucc (TmVar 1))).
      assert (Hlem : si2_nd [TyN1; TyN1] Delta2 (FmOr P (FmNot P))).
      { apply ND_LEM; [reflexivity | exact HwfD2 | solve_wf]. }
      refine (ND_OrE _ _ _ _ _ _ _ Hlem _ _).
      * (* Case 1: (S k)^2 <= S m, witness = S k *)
        set (D1 := P :: Delta2).
        assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) D1) by solve_wf.
        apply ND_ExistsI with (t := TmSucc (TmVar 0)); [solve_wf | solve_ht | simpl].
        assert (Hwit : si2_nd [TyN1; TyN1] D1 body_isqrt).
        { apply ND_Hyp; [reflexivity | exact HwfD1 | right; left; reflexivity]. }
        apply ND_AndI.
        -- assert (Hnk_nm : si2_nd [TyN1; TyN1] D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
           { exact (ND_AndE1 _ _ _ _ _ _ Hwit). }
           assert (Hs1 : si2_nd [TyN1; TyN1] D1
                           (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmNorm (TmVar 1))))).
           { refine (ND_ImpE _ _ _ _ _ _ _ Hnk_nm).
             refine (@cl_inst2 [TyN1; TyN1] D1 TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))
                       (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                              (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
                       HwfD1 ltac:(solve_ht) ltac:(solve_ht) cl_succ_le_succ_prv). }
           assert (Hs2 : si2_nd [TyN1; TyN1] D1
                           (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (TmVar 0))))
                                            (TmSucc (TmSucc (TmNorm (TmVar 1)))))).
           { refine (ND_ImpE _ _ _ _ _ _ _ Hs1).
             refine (@cl_inst2 [TyN1; TyN1] D1 TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmNorm (TmVar 1)))
                       (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                              (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
                       HwfD1 ltac:(solve_ht) ltac:(solve_ht) cl_succ_le_succ_prv). }
           assert (Hnk_eq : si2_nd [TyN1; TyN1] D1
                              (FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmSucc (TmVar 0))))).
           { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht|].
             refine (@cl_inst1 [TyN1; TyN1] D1 TyN1 (TmVar 0)
                       (FmEq TyN1 (TmNorm (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmNorm (TmVar 0)))))
                       HwfD1 ltac:(solve_ht) cl_norm_succ_eq_prv). }
           assert (Hnm_eq : si2_nd [TyN1; TyN1] D1
                              (FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmVar 1)))) (TmNorm (TmSucc (TmVar 1))))).
           { apply (nd_eq_sym _ _ (muSi2_axiom_wf 1)); [solve_ht | solve_ht|].
             refine (@cl_inst1 [TyN1; TyN1] D1 TyN1 (TmVar 1)
                       (FmEq TyN1 (TmNorm (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmNorm (TmVar 0)))))
                       HwfD1 ltac:(solve_ht) cl_norm_succ_eq_prv). }
           assert (Hs3 : si2_nd [TyN1; TyN1] D1
                           (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmNorm (TmVar 1)))))).
           { refine (ND_EqE _ _ [TyN1; TyN1] D1 TyN1
                       (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmSucc (TmVar 0)))
                       (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmSucc (TmNorm (TmVar 2)))))
                       _ Hnk_eq Hs2).
             solve_wf. }
           refine (ND_EqE _ _ [TyN1; TyN1] D1 TyN1
                     (TmSucc (TmSucc (TmNorm (TmVar 1)))) (TmNorm (TmSucc (TmVar 1)))
                     (FmSub TyN1 TyN1 (TmNorm (TmSucc (TmVar 1))) (TmVar 0))
                     _ Hnm_eq Hs3).
           solve_wf.
        -- apply ND_AndI.
           ++ apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity].
           ++ apply ND_ImpI; [solve_wf|].
              set (Q := FmSub TyN1 TyN1 (TmMul (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmVar 0)))) (TmSucc (TmVar 1))).
              set (D1' := Q :: D1).
              assert (HwfD1' : Forall (wf_fm [TyN1; TyN1]) D1') by solve_wf.
              assert (Hstep_le : si2_nd [TyN1; TyN1] D1'
                                   (FmSub TyN1 TyN1
                                     (TmSucc (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))
                                     (TmMul (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmSucc (TmVar 0)))))).
              { refine (@cl_inst1 [TyN1; TyN1] D1' TyN1 (TmSucc (TmVar 0))
                          (FmSub TyN1 TyN1 (TmSucc (TmMul (TmVar 0) (TmVar 0)))
                                           (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))
                          HwfD1' ltac:(solve_ht) cl_sq_step_le_prv). }
              assert (HQ : si2_nd [TyN1; TyN1] D1' Q).
              { apply ND_Hyp; [reflexivity | exact HwfD1' | left; reflexivity]. }
              assert (Htr : si2_nd [TyN1; TyN1] D1'
                              (FmSub TyN1 TyN1 (TmSucc (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))))
                                               (TmSucc (TmVar 1)))).
              { refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hstep_le HQ)).
                apply si2_ax_base; [exact HwfD1' | apply Ax_S5_Trans; solve_ht]. }
              assert (Hinv : si2_nd [TyN1; TyN1] D1'
                               (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1))).
              { refine (ND_ImpE _ _ _ _ _ _ _ Htr).
                refine (@cl_inst2 [TyN1; TyN1] D1' TyN1 TyN1
                          (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1)
                          (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                                 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
                          HwfD1' ltac:(solve_ht) ltac:(solve_ht) cl_succ_le_succ_inv_prv). }
              assert (Hnot : si2_nd [TyN1; TyN1] D1'
                               (FmNot (FmSub TyN1 TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0))) (TmVar 1)))).
              { refine (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ _)).
                apply ND_Hyp; [reflexivity | exact HwfD1' | right; right; left; reflexivity]. }
              exact (ND_ImpE _ _ _ _ _ _ Hnot Hinv).
      * (* Case 2: ~ ((S k)^2 <= S m), witness = k *)
        set (D1 := FmNot P :: Delta2).
        assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) D1) by solve_wf.
        apply ND_ExistsI with (t := TmVar 0); [solve_wf | solve_ht | simpl].
        assert (Hwit : si2_nd [TyN1; TyN1] D1 body_isqrt).
        { apply ND_Hyp; [reflexivity | exact HwfD1 | right; left; reflexivity]. }
        assert (Hm_sm : si2_nd [TyN1; TyN1] D1 (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmVar 1)))).
        { apply cl_ax_n_sub_succ_n; [exact (muSi2_axiom_wf 1) | exact Ax_Si2_Base | exact HwfD1 | solve_ht]. }
        apply ND_AndI.
        -- assert (Hnk_nm : si2_nd [TyN1; TyN1] D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
           { exact (ND_AndE1 _ _ _ _ _ _ Hwit). }
           assert (Hnm_nsm : si2_nd [TyN1; TyN1] D1
                               (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmSucc (TmVar 1))))).
           { refine (ND_ImpE _ _ _ _ _ _ _ Hm_sm).
             apply si2_ax_base; [exact HwfD1 | apply Ax_S5_NormMono; solve_ht]. }
           refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hnk_nm Hnm_nsm)).
           apply si2_ax_base; [exact HwfD1 | apply Ax_S5_Trans; solve_ht].
        -- apply ND_AndI.
           ++ assert (Hk2_m : si2_nd [TyN1; TyN1] D1
                                (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 0)) (TmVar 1))).
              { exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hwit)). }
              refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Hk2_m Hm_sm)).
              apply si2_ax_base; [exact HwfD1 | apply Ax_S5_Trans; solve_ht].
           ++ apply ND_Hyp; [reflexivity | exact HwfD1 | left; reflexivity].
Qed.
