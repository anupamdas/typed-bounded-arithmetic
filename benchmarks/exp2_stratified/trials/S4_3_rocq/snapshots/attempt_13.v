From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Print FmIff.
Check @nd_iff_l.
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

Lemma succ_le_succ_inv_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
           (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
Proof.
  apply ipv_to_prv.
  assert (Hwf_ab : wf_fm [TyN1; TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
    by (apply WF_Sub; apply T_Var; reflexivity).
  assert (Hwf_sab : wf_fm [TyN1; TyN1] (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
    by (apply WF_Sub; apply ht_succ_n1, T_Var; reflexivity).
  apply ND_ImpI; [exact Hwf_sab|].
  set (Delta := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))]).
  assert (HwfD : Forall (wf_fm [TyN1; TyN1]) Delta) by (constructor; [exact Hwf_sab | constructor]).
  assert (Ha : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hb : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hs4 : muIPV_nd [TyN1; TyN1] Delta
                  (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                         (FmOr (FmGuardEq TyN1 TyN1 (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
                               (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)))))).
  { apply ND_Ax; [exact HwfD|].
    refine (Ax_S4 Intuitionistic [TyN1; TyN1] TyN1 FN1 (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1))
              eq_refl (ht_succ_n1 _ _ Ha) _).
    change (unfold_mu FN1) with (TySum TyOne TyN1).
    apply T_Inr; [reflexivity | exact Hb]. }
  assert (Hor : muIPV_nd [TyN1; TyN1] Delta
                  (FmOr (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                        (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1))))).
  { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs4) _).
    apply ND_Hyp; [reflexivity | exact HwfD | left; reflexivity]. }
  refine (ND_OrE _ _ _ _ _ _ Hor _ _).
  - (* Case 1: TmSucc a = TmSucc b *)
    set (Delta1 := FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)) :: Delta).
    assert (Hwf_eq : wf_fm [TyN1; TyN1] (FmEq TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1))))
      by (apply WF_Eq; apply ht_succ_n1, T_Var; reflexivity).
    assert (HwfD1 : Forall (wf_fm [TyN1; TyN1]) Delta1) by (constructor; assumption).
    assert (Hext_eq : muIPV_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0))
                                   (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0)))).
    { refine (ND_EqE _ _ [TyN1; TyN1] Delta1 TyN1
                (TmSucc (TmVar 0)) (TmSucc (TmVar 1))
                (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0))
                           (TmCase (TmOut (TmVar 0)) TmZeroN1 (TmVar 0)))
                _ (ND_Hyp _ _ _ _ _ eq_refl HwfD1 (or_introl eq_refl)) _).
      - apply WF_Eq; apply T_Case with (sigma := TyOne) (tau := TyN1).
        + apply T_Out, ht_succ_n1, T_Var; reflexivity.
        + apply ht_zero_n1; reflexivity.
        + apply T_Var; reflexivity.
        + apply T_Out, T_Var; reflexivity.
        + apply ht_zero_n1; reflexivity.
        + apply T_Var; reflexivity.
      - apply ND_EqI; [exact HwfD1|].
        apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Out, ht_succ_n1; exact Ha | apply ht_zero_n1; reflexivity | apply T_Var; reflexivity]. }
    assert (Hbeta_a : muIPV_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) (TmVar 0))).
    { assert (Hb1 : muIPV_nd [TyN1; TyN1] Delta1
                      (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
      { apply ND_Ax; [exact HwfD1|].
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_D4_Beta; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Ha]]. }
      assert (Hb1s : muIPV_nd [TyN1; TyN1] Delta1
                       (FmEq (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 0)) (TmOut (TmSucc (TmVar 0))))).
      { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Out, ht_succ_n1; exact Ha | apply T_Inr; [reflexivity | exact Ha] | exact Hb1]. }
      assert (Hb2 : muIPV_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) (TmVar 0))).
      { apply ND_Ax; [exact HwfD1|].
        refine (Ax_D3_BetaR Intuitionistic [TyN1; TyN1] TyOne TyN1 TyN1 (TmVar 0) TmZeroN1 (TmVar 0) eq_refl Ha _ _).
        - apply ht_zero_n1; reflexivity.
        - apply T_Var; reflexivity. }
      refine (ND_EqE _ _ [TyN1; TyN1] Delta1 (TySum TyOne TyN1)
                (TmInr TyOne TyN1 (TmVar 0)) (TmOut (TmSucc (TmVar 0)))
                (FmEq TyN1 (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) (TmVar 1))
                _ Hb1s Hb2).
      apply WF_Eq; [apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Var; reflexivity | apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | apply T_Var; reflexivity]. }
    assert (Hbeta_b : muIPV_nd [TyN1; TyN1] Delta1
                        (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 1))) TmZeroN1 (TmVar 0)) (TmVar 1))).
    { assert (Hb1 : muIPV_nd [TyN1; TyN1] Delta1
                      (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 1))) (TmInr TyOne TyN1 (TmVar 1)))).
      { apply ND_Ax; [exact HwfD1|].
        change (TySum TyOne TyN1) with (unfold_mu FN1).
        apply Ax_D4_Beta; [reflexivity | change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hb]]. }
      assert (Hb1s : muIPV_nd [TyN1; TyN1] Delta1
                       (FmEq (TySum TyOne TyN1) (TmInr TyOne TyN1 (TmVar 1)) (TmOut (TmSucc (TmVar 1))))).
      { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Out, ht_succ_n1; exact Hb | apply T_Inr; [reflexivity | exact Hb] | exact Hb1]. }
      assert (Hb2 : muIPV_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 1)) TmZeroN1 (TmVar 0)) (TmVar 1))).
      { apply ND_Ax; [exact HwfD1|].
        refine (Ax_D3_BetaR Intuitionistic [TyN1; TyN1] TyOne TyN1 TyN1 (TmVar 1) TmZeroN1 (TmVar 0) eq_refl Hb _ _).
        - apply ht_zero_n1; reflexivity.
        - apply T_Var; reflexivity. }
      refine (ND_EqE _ _ [TyN1; TyN1] Delta1 (TySum TyOne TyN1)
                (TmInr TyOne TyN1 (TmVar 1)) (TmOut (TmSucc (TmVar 1)))
                (FmEq TyN1 (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) (TmVar 2))
                _ Hb1s Hb2).
      apply WF_Eq; [apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Var; reflexivity | apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | apply T_Var; reflexivity]. }
    assert (Hba_s : muIPV_nd [TyN1; TyN1] Delta1
                      (FmEq TyN1 (TmVar 0) (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))).
    { apply (nd_eq_sym _ _ (muPV_axiom_wf Intuitionistic)); [apply T_Case with (sigma := TyOne) (tau := TyN1); [apply T_Out, ht_succ_n1; exact Ha | apply ht_zero_n1; reflexivity | apply T_Var; reflexivity] | exact Ha | exact Hbeta_a]. }
    assert (Heq_ab : muIPV_nd [TyN1; TyN1] Delta1 (FmEq TyN1 (TmVar 0) (TmVar 1))).
    { exact (ipv_eq_trans _ _ _ _ _ _ Hba_s (ipv_eq_trans _ _ _ _ _ _ Hext_eq Hbeta_b)). }
    assert (Haa : muIPV_nd [TyN1; TyN1] Delta1 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0))).
    { apply sub_refl_nd; [reflexivity | exact HwfD1 | exact Ha]. }
    refine (ND_EqE _ _ [TyN1; TyN1] Delta1 TyN1 (TmVar 0) (TmVar 1)
              (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0)) _ Heq_ab Haa).
    apply WF_Sub; apply T_Var; reflexivity.
  - (* Case 2: TmSucc a <= TmInr _ _ b *)
    set (Delta2 := FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)) :: Delta).
    assert (Hwf_s2 : wf_fm [TyN1; TyN1] (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)))).
    { apply WF_Sub; [apply ht_succ_n1; exact Ha | apply T_Inr; [reflexivity | exact Hb]]. }
    assert (HwfD2 : Forall (wf_fm [TyN1; TyN1]) Delta2) by (constructor; assumption).
    assert (Hs3 : muIPV_nd [TyN1; TyN1] Delta2
                    (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1)))
                           (FmOr (FmGuardEq TyN1 (TySum TyOne TyN1)
                                            (FmEq TyN1 (TmSucc (TmVar 0)) (TmInr TyOne TyN1 (TmVar 1))))
                                 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))))).
    { apply ND_Ax; [exact HwfD2 | apply Ax_S3_R; [reflexivity | apply ht_succ_n1; exact Ha | exact Hb]]. }
    assert (Hor2 : muIPV_nd [TyN1; TyN1] Delta2
                     (FmOr FmBot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))).
    { refine (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hs3) _).
      apply ND_Hyp; [reflexivity | exact HwfD2 | left; reflexivity]. }
    refine (ND_OrE _ _ _ _ _ _ Hor2 _ _).
    + apply ND_BotE; [exact Hwf_ab | apply ND_Hyp; [reflexivity | constructor; [apply WF_Bot; reflexivity | exact HwfD2] | left; reflexivity]].
    + set (Delta3 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1) :: Delta2).
      assert (Hwf_sab' : wf_fm [TyN1; TyN1] (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))
        by (apply WF_Sub; [apply ht_succ_n1; exact Ha | exact Hb]).
      assert (HwfD3 : Forall (wf_fm [TyN1; TyN1]) Delta3) by (constructor; assumption).
      assert (Ha_sa : muIPV_nd [TyN1; TyN1] Delta3 (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))).
      { refine (@ipv_inst1 [TyN1; TyN1] Delta3 TyN1 (TmVar 0)
                  (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0)))
                  HwfD3 Ha ipv_n1_le_succ_prv). }
      assert (Hsa_b : muIPV_nd [TyN1; TyN1] Delta3 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
      { apply ND_Hyp; [reflexivity | exact HwfD3 | left; reflexivity]. }
      refine (ND_ImpE _ _ _ _ _ _ _ (ND_AndI _ _ _ _ _ _ Ha_sa Hsa_b)).
      apply ND_Ax; [exact HwfD3 | apply Ax_S5_Trans; [exact Ha | apply ht_succ_n1; exact Ha | exact Hb]].
Qed.

Definition __probe : True := 0.
