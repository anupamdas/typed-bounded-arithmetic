From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmIff.
Search (fm_subst _ (fm_ren _ _)).
Search (tm_subst _ (tm_ren _ _)).
Search (fm_subst _ (fm_shift _)).
Search (has_type (_ :: _) (tm_shift _) _).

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

Lemma ipv_add_one_l_eq :
  forall G Delta t,
    Forall (wf_fm G) Delta ->
    has_type G t TyN1 ->
    muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) t) (TmSucc t)).
Proof.
  intros G Delta t HDelta Ht.
  pose proof (has_type_wf_ctx _ _ _ Ht) as HG.
  assert (Heq1 : muIPV_nd G Delta
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) t)
                              (TmSucc (TmAdd TmZeroN1 t)))).
  { apply ND_Ax; [exact HDelta|].
    apply Ax_N1_AddSucc; [apply ht_zero_n1; exact HG | exact Ht]. }
  assert (Heq2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 t) t)).
  { apply ND_Ax; [exact HDelta | apply Ax_N1_AddZero; exact Ht]. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta TyN1
            (TmAdd TmZeroN1 t) t
            (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (tm_shift t)) (TmSucc (TmVar 0)))
            _ Heq2 _).
  - apply WF_Eq.
    + apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | ].
      (* wait: we need has_type (TyN1 :: G) (tm_shift t) TyN1 *)
      Abort.

Lemma ipv_n1_le_succ_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))).
Proof.
  apply ipv_to_prv.
  assert (Hle_add : muIPV_nd [TyN1] []
                      (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmSucc TmZeroN1) (TmVar 0)))).
  { refine (@ipv_inst2 [TyN1] [] TyN1 TyN1 (TmSucc TmZeroN1) (TmVar 0)
              (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))
              (Forall_nil _) _ _ le_add_l_prv).
    - apply ht_succ_n1, ht_zero_n1; reflexivity.
    - apply T_Var; reflexivity. }
  assert (Heq1 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                              (TmSucc (TmAdd TmZeroN1 (TmVar 0))))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddSucc; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity]. }
  assert (Heq2 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
  { apply ND_Ax; [constructor|].
    apply Ax_N1_AddZero; apply T_Var; reflexivity. }
  assert (Heq3 : muIPV_nd [TyN1] []
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
              (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
              (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 0)))
              _ Heq2 Heq1).
    apply WF_Eq.
    - apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | apply T_Var; reflexivity].
    - apply ht_succ_n1, T_Var; reflexivity. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0))
            (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
            _ Heq3 Hle_add).
  apply WF_Sub; apply T_Var; reflexivity.
Qed.

Lemma zero_le_n1_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  - apply WF_Sub; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity].
  - apply D0_Sub.
  - simpl. apply sub_refl_nd; [reflexivity | constructor | apply ht_zero_n1; reflexivity].
  - simpl.
    assert (HwfD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]).
    { constructor; [apply WF_Sub; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | constructor]. }
    assert (H0 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (H1 : muIPV_nd [TyN1] [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]
                   (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
    { apply prv_to_ipv; [exact HwfD | exact ipv_n1_le_succ_prv]. }
    refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ H0 H1)).
    apply ND_Ax; [exact HwfD|].
    apply Ax_S5_Trans; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity].
Qed.

Definition zero_sq_le :
  fp_prv __fp_ipv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0)).
Proof.
  change (muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmMul TmZeroN1 TmZeroN1) (TmVar 0))).
  apply ipv_to_prv.
  assert (H0 : muIPV_nd [TyN1] [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  { apply prv_to_ipv; [constructor | exact zero_le_n1_prv]. }
  assert (Heq : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 TmZeroN1) TmZeroN1)).
  { apply ND_Ax; [constructor | apply Ax_N1_MulZero, ht_zero_n1; reflexivity]. }
  assert (Heqs : muIPV_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 TmZeroN1))).
  { apply (nd_eq_sym Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)).
    - apply T_Mul; apply ht_zero_n1; reflexivity.
    - apply ht_zero_n1; reflexivity.
    - exact Heq. }
  refine (ND_EqE Intuitionistic (muPV_axiom Intuitionistic) [TyN1] [] TyN1
            TmZeroN1 (TmMul TmZeroN1 TmZeroN1)
            (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
            _ Heqs H0).
  apply WF_Sub; apply T_Var; reflexivity.
Qed.

Lemma succ_le_succ_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  assert (Hwf01 : wf_fm [TyN1; TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
  { apply WF_Sub; apply T_Var; reflexivity. }
  apply ND_ImpI; [exact Hwf01|].
  set (Delta := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
  assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by (constructor; [exact Hwf01 | constructor]).
  assert (Hmono : muIPV_nd [TyN1; TyN1] Delta
                    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
                           (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                                            (TmAdd (TmSucc TmZeroN1) (TmVar 1))))).
  { refine (@ipv_inst3 [TyN1; TyN1] Delta TyN1 TyN1 TyN1
              (TmSucc TmZeroN1) (TmVar 0) (TmVar 1)
              (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                     (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2))))
              HwfD _ _ _ add_le_mono_l_prv).
    - apply ht_succ_n1, ht_zero_n1; reflexivity.
    - apply T_Var; reflexivity.
    - apply T_Var; reflexivity. }
  assert (Hle_add : muIPV_nd [TyN1; TyN1] Delta
                      (FmSub TyN1 TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                                       (TmAdd (TmSucc TmZeroN1) (TmVar 1)))).
  { refine (ND_ImpE _ _ _ _ _ _ Hmono _).
    apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
  assert (Heq_a : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0)))).
  { assert (H1 : muIPV_nd [TyN1; TyN1] Delta
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 0))
                              (TmSucc (TmAdd TmZeroN1 (TmVar 0))))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_AddSucc; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity]]. }
    assert (H2 : muIPV_nd [TyN1; TyN1] Delta (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_AddZero, T_Var; reflexivity]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
              (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 0))) _ H2 H1).
    apply WF_Eq; [apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | apply T_Var; reflexivity] | apply ht_succ_n1, T_Var; reflexivity]. }
  assert (Heq_b : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 1)))).
  { assert (H1 : muIPV_nd [TyN1; TyN1] Delta
                   (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 1))
                              (TmSucc (TmAdd TmZeroN1 (TmVar 1))))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_AddSucc; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity]]. }
    assert (H2 : muIPV_nd [TyN1; TyN1] Delta (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 1)) (TmVar 1))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_AddZero, T_Var; reflexivity]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1 (TmAdd TmZeroN1 (TmVar 1)) (TmVar 1)
              (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmVar 2)) (TmSucc (TmVar 0))) _ H2 H1).
    apply WF_Eq; [apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | apply T_Var; reflexivity] | apply ht_succ_n1, T_Var; reflexivity]. }
  assert (Hstep1 : muIPV_nd [TyN1; TyN1] Delta
                     (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd (TmSucc TmZeroN1) (TmVar 1)))).
  { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
              (TmAdd (TmSucc TmZeroN1) (TmVar 0)) (TmSucc (TmVar 0))
              (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmSucc TmZeroN1) (TmVar 2)))
              _ Heq_a Hle_add).
    apply WF_Sub; [apply T_Var; reflexivity | apply T_Add; [apply ht_succ_n1, ht_zero_n1; reflexivity | apply T_Var; reflexivity]]. }
  refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
            (TmAdd (TmSucc TmZeroN1) (TmVar 1)) (TmSucc (TmVar 1))
            (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))
            _ Heq_b Hstep1).
  apply WF_Sub; [apply ht_succ_n1, T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

Lemma mul_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))).
Proof.
  set (phi := FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                        (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))).
  apply (n1_ind_apply [TyN1] phi).
  - apply WF_Eq.
    + apply T_Mul; [apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity].
    + apply T_Add; [apply T_Mul; apply T_Var; reflexivity | apply T_Var; reflexivity].
  - apply D0_Eq.
  - simpl.
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1)).
    { apply ND_Ax; [constructor | apply Ax_N1_MulZero, ht_succ_n1, T_Var; reflexivity]. }
    assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1)).
    { apply ND_Ax; [constructor | apply Ax_N1_MulZero, T_Var; reflexivity]. }
    assert (H3 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)).
    { apply ND_Ax; [constructor | apply Ax_N1_AddZero, ht_zero_n1; reflexivity]. }
    assert (H2s : muIPV_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmMul TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)).
      - apply T_Mul; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity].
      - apply ht_zero_n1; reflexivity.
      - exact H2. }
    assert (H4 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd (TmMul TmZeroN1 (TmVar 0)) TmZeroN1) TmZeroN1)).
    { refine (ND_EqE _ _ [TyN1] [] TyN1 TmZeroN1 (TmMul TmZeroN1 (TmVar 0))
                (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) TmZeroN1) _ H2s H3).
      apply WF_Eq; [apply T_Add; [apply T_Var; reflexivity | apply ht_zero_n1; reflexivity] | apply ht_zero_n1; reflexivity]. }
    assert (H4s : muIPV_nd [TyN1] [] (FmEq TyN1 TmZeroN1 (TmAdd (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)).
      - apply T_Add; [apply T_Mul; [apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | apply ht_zero_n1; reflexivity].
      - apply ht_zero_n1; reflexivity.
      - exact H4. }
    exact (ipv_eq_trans [TyN1] [] TyN1 _ TmZeroN1 _ H1 H4s).
  - simpl.
    set (Delta := [phi]).
    assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta).
    { constructor; [apply WF_Eq; [apply T_Mul; [apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity] | apply T_Add; [apply T_Mul; apply T_Var; reflexivity | apply T_Var; reflexivity]] | constructor]. }
    assert (Ha : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hb : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hsa : has_type [TyN1; TyN1] (TmSucc (TmVar 0)) TyN1) by (apply ht_succ_n1; exact Ha).
    assert (Hsb : has_type [TyN1; TyN1] (TmSucc (TmVar 1)) TyN1) by (apply ht_succ_n1; exact Hb).
    assert (He1 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                               (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1)))))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_MulSucc; assumption]. }
    assert (He2 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_AddSucc; [exact Hb | apply T_Mul; assumption]]. }
    assert (Hih : muIPV_nd [TyN1; TyN1] Delta phi).
    { apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
    assert (He3 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmSucc (TmVar 1)))))
                               (TmSucc (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))
                (FmEq TyN1 (TmSucc (TmAdd (TmVar 2) (TmMul (TmVar 1) (TmSucc (TmVar 2)))))
                           (TmSucc (TmAdd (TmVar 2) (TmVar 0))))
                _ Hih _).
      - apply WF_Eq; apply ht_succ_n1, T_Add; [apply T_Var; reflexivity | apply T_Mul; [apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity] | apply T_Var; reflexivity | apply T_Var; reflexivity].
      - apply ND_EqI; [exact HwfD | apply ht_succ_n1, T_Add; [exact Hb | apply T_Mul; assumption]]. }
    assert (Hassoc : muIPV_nd [TyN1; TyN1] Delta
                       (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))
                                  (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))))).
    { refine (@ipv_inst3 [TyN1; TyN1] Delta TyN1 TyN1 TyN1
                (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)
                (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                           (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))
                HwfD Hb (T_Mul _ _ _ Ha Hb) Ha add_assoc_prv). }
    assert (Hassocs : muIPV_nd [TyN1; TyN1] Delta
                        (FmEq TyN1 (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))
                                   (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply T_Add; [exact Hb | apply T_Mul; assumption] | exact Ha] | apply T_Add; [exact Hb | apply T_Add; [apply T_Mul; assumption | exact Ha]] | exact Hassoc]. }
    assert (He4 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0))))
                               (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmAdd (TmVar 1) (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmVar 0)))
                (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))
                (FmEq TyN1 (TmSucc (TmAdd (TmVar 2) (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmVar 1))))
                           (TmSucc (TmVar 0)))
                _ Hassocs _).
      - apply WF_Eq; apply ht_succ_n1; [apply T_Add; [apply T_Var; reflexivity | apply T_Add; [apply T_Mul; apply T_Var; reflexivity | apply T_Var; reflexivity]] | apply T_Var; reflexivity].
      - apply ND_EqI; [exact HwfD | apply ht_succ_n1, T_Add; [exact Hb | apply T_Add; [apply T_Mul; assumption | exact Ha]]]. }
    assert (Hsr : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0)))
                               (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0))))).
    { refine (@ipv_inst2 [TyN1; TyN1] Delta TyN1 TyN1
                (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)
                (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1))))
                HwfD (T_Add _ _ _ Hb (T_Mul _ _ _ Ha Hb)) Ha add_succ_r_prv). }
    assert (He5 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmSucc (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmVar 0)))
                               (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0))))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply T_Add; [exact Hb | apply T_Mul; assumption] | exact Hsa] | apply ht_succ_n1, T_Add; [apply T_Add; [exact Hb | apply T_Mul; assumption] | exact Ha] | exact Hsr]. }
    assert (Hms : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                               (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))).
    { apply ND_Ax; [exact HwfD | apply Ax_N1_MulSucc; assumption]. }
    assert (Hmss : muIPV_nd [TyN1; TyN1] Delta
                     (FmEq TyN1 (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                                (TmMul (TmSucc (TmVar 0)) (TmVar 1)))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Mul; assumption | apply T_Add; [exact Hb | apply T_Mul; assumption] | exact Hms]. }
    assert (He6 : muIPV_nd [TyN1; TyN1] Delta
                    (FmEq TyN1 (TmAdd (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))) (TmSucc (TmVar 0)))
                               (TmAdd (TmMul (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmVar 0))))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta TyN1
                (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))
                (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                (FmEq TyN1 (TmAdd (TmAdd (TmVar 2) (TmMul (TmVar 1) (TmVar 2))) (TmSucc (TmVar 1)))
                           (TmAdd (TmVar 0) (TmSucc (TmVar 1))))
                _ Hmss _).
      - apply WF_Eq; apply T_Add; [apply T_Add; [apply T_Var; reflexivity | apply T_Mul; apply T_Var; reflexivity] | apply ht_succ_n1, T_Var; reflexivity | apply T_Var; reflexivity | apply ht_succ_n1, T_Var; reflexivity].
      - apply ND_EqI; [exact HwfD | apply T_Add; [apply T_Add; [exact Hb | apply T_Mul; assumption] | exact Hsa]]. }
    refine (ipv_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ He1 _).
    refine (ipv_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ He2 _).
    refine (ipv_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ He3 _).
    refine (ipv_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ He4 _).
    exact (ipv_eq_trans [TyN1; TyN1] Delta TyN1 _ _ _ He5 He6).
Qed.

Definition __probe : True := 0.
