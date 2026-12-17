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

Definition zero_count_step : tm :=
  TmCase (TmVar 0)
    TmZeroN1
    (TmCase (TmFst (TmVar 0))
      (TmSucc (TmSnd (TmVar 1)))
      (TmSnd (TmVar 1))).

Definition zero_count (w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step w.

Definition zc_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyN1 w zero_count_step b.

Lemma zero_count_subst_ok :
  forall sigma w, tm_subst sigma (zero_count w) = zero_count (tm_subst sigma w).
Proof.
  intros sigma w. reflexivity.
Qed.

(* 1. zero_count_hit_kpt via KernelChecker *)

Fixpoint of_tm (t : tm) : ktm :=
  match t with
  | TmVar n => KTmVar n
  | TmAbsurd s r => KTmAbsurd s (of_tm r)
  | TmUnit => KTmUnit
  | TmPair a b => KTmPair (of_tm a) (of_tm b)
  | TmFst r => KTmFst (of_tm r)
  | TmSnd r => KTmSnd (of_tm r)
  | TmInl a b r => KTmInl a b (of_tm r)
  | TmInr a b r => KTmInr a b (of_tm r)
  | TmCase r u v => KTmCase (of_tm r) (of_tm u) (of_tm v)
  | TmIn F r => KTmIn F (of_tm r)
  | TmOut r => KTmOut (of_tm r)
  | TmMap G v bs => KTmMap G [] (of_tm v) (map of_tm bs)
  | TmNorm r => KTmNorm (of_tm r)
  | TmAdd m n => KTmAdd (of_tm m) (of_tm n)
  | TmMul m n => KTmMul (of_tm m) (of_tm n)
  | TmIter F s u st b => KTmIter F s (of_tm u) (of_tm st) (of_tm b)
  end.

Definition kzc (w : ktm) : ktm :=
  KTmIter (FList TyTwo) TyN1 w (of_tm zero_count_step) w.

Definition k_ff : ktm := KTmInl TyOne TyOne KTmUnit.
Definition k_tt : ktm := KTmInr TyOne TyOne KTmUnit.

Definition kpt_E : kfm :=
  KFmExists TyW2 (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 1)).

Definition kpt_body_y : kfm :=
  KFmForall TyW2
    (KFmImp
      (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2))
      (KFmEq TyN1 (kzc (KTmVar 1)) (KTmVar 2))).

Definition kpt_body_y_shifted : kfm :=
  KFmForall TyW2
    (KFmImp
      (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 3))
      (KFmEq TyN1 (kzc (KTmVar 1)) (KTmVar 3))).

Definition kpt_goal : kfm := KFmExists TyW2 kpt_body_y.

Definition kpt_proof : kproof :=
  KP_OrE
    (KP_LEM kpt_E)
    (KP_ExistsE kpt_goal (KP_Hyp 0)
      (KP_ExistsI TyW2 kpt_body_y_shifted (KTmVar 0)
        (KP_ForallI TyW2
          (KP_ImpI (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2))
            (KP_Hyp 1)))))
    (KP_ExistsI TyW2 kpt_body_y (KTmVar 1)
      (KP_ForallI TyW2
        (KP_ImpI (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 1))
          (KP_BotE (KFmEq TyN1 (kzc (KTmVar 2)) (KTmVar 1))
            (KP_ImpE
              (KP_Hyp 1)
              (KP_ExistsI TyW2 (KFmEq TyN1 (kzc (KTmVar 0)) (KTmVar 2)) (KTmVar 0)
                (KP_Hyp 0))))))).

Definition kpt_entry : kthm_entry :=
  {| kthm_ctx := [TyN1; TyW2];
     kthm_goal := kpt_goal;
     kthm_budget := Some __fp_pv;
     kthm_proof := kpt_proof |}.

Lemma kpt_module_ok : module_valid [kpt_entry].
Proof.
  apply check_module_sound.
  vm_compute. reflexivity.
Qed.

Definition zero_count_hit_kpt :
  fp_prv __fp_pv [TyN1; TyW2]
    (FmExists TyW2
      (FmForall TyW2
        (FmImp
          (FmEq TyN1 (zero_count (TmVar 0)) (TmVar 2))
          (FmEq TyN1 (zero_count (TmVar 1)) (TmVar 2))))).
Proof.
  exact (proj1 kpt_module_ok).
Qed.

(* 2. two_exhaust via KernelChecker *)

Definition e_two_exhaust_goal : kfm :=
  KFmOr (KFmEq TyTwo (KTmVar 0) k_ff) (KFmEq TyTwo (KTmVar 0) k_tt).

Definition e_two_exhaust : kthm_entry :=
  {| kthm_ctx := [TyTwo];
     kthm_goal := e_two_exhaust_goal;
     kthm_budget := Some __fp_ipv;
     kthm_proof :=
       KP_OrE (KP_Ax (KAx_D3_Exhaust (KTmVar 0)))
         (KP_ExistsE e_two_exhaust_goal (KP_Hyp 0)
           (KP_OrI1
             (KP_EqE
               (KFmEq TyTwo (KTmVar 2) (KTmInl TyOne TyOne (KTmVar 0)))
               (KP_Ax (KAx_D1_One (KTmVar 0)))
               (KP_AndE2 (KP_Hyp 0)))
             (KFmEq TyTwo (KTmVar 1) k_tt)))
         (KP_ExistsE e_two_exhaust_goal (KP_Hyp 0)
           (KP_OrI2
             (KFmEq TyTwo (KTmVar 1) k_ff)
             (KP_EqE
               (KFmEq TyTwo (KTmVar 2) (KTmInr TyOne TyOne (KTmVar 0)))
               (KP_Ax (KAx_D1_One (KTmVar 0)))
               (KP_AndE2 (KP_Hyp 0))))) |}.

Lemma ok_two_exhaust : module_valid [e_two_exhaust].
Proof. apply check_module_sound. vm_compute. reflexivity. Qed.

(* 3. Automation tactics *)

Ltac solve_htb :=
  try unfold has_type_branches;
  simpl;
  repeat match goal with
  | |- _ /\ _ => split
  | |- has_type_branches _ [] [] [] => constructor
  | |- has_type_branches _ (_ :: _) (_ :: _) (_ :: _) => constructor
  | |- Forall2 _ [] [] => constructor
  | |- Forall2 _ (_ :: _) (_ :: _) => constructor
  | |- True => exact I
  end.

Ltac solve_ht :=
  repeat match goal with
  | |- wf_ctx _ = true => reflexivity
  | |- is_closed _ = true => reflexivity
  | |- wf_ty _ _ = true => reflexivity
  | |- forallb _ _ = true => reflexivity
  | |- length _ = length _ => reflexivity
  | |- nth_error _ _ = Some _ => reflexivity
  | |- has_type _ (zc_B _ _) _ => unfold zc_B
  | |- has_type _ (zero_count _) _ => unfold zero_count
  | |- has_type _ (cobham_cand_out_w _ _ _ _) _ => unfold cobham_cand_out_w
  | |- has_type _ (cobham_iter_w _ _ _ _) _ => unfold cobham_iter_w
  | |- has_type _ (iter_step_cand _ _ _ _ _) _ => unfold iter_step_cand; simpl
  | |- has_type _ (tm_shift _) _ => simpl
  | |- has_type _ (tm_ren _ _) _ => simpl
  | |- has_type _ (tm_subst0 _ _) _ => unfold tm_subst0; simpl
  | |- has_type _ (TmOut _) _ => apply (T_Out _ (FList TyTwo))
  | |- has_type _ (TmIter ?F ?sig _ _ _) _ =>
      eapply (T_Iter _ F sig TyW2)
  | |- has_type _ (TmMap ?F _ [_]) _ =>
      eapply (T_Map _ F [TyW2] [TyN1])
  | |- has_type_branches _ _ _ _ => solve_htb
  | |- Forall2 _ _ _ => solve_htb
  | |- has_type _ _ _ => econstructor
  end.

Ltac solve_wf :=
  repeat match goal with
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor
  | |- _ /\ _ => split
  | |- True => exact I
  | |- is_closed _ = true => reflexivity
  | |- wf_ctx _ = true => reflexivity
  | |- wf_fm _ (FmGuardEq _ _ _) => unfold FmGuardEq
  | |- wf_fm _ (FmNot _) => unfold FmNot
  | |- wf_fm _ (FmIff _ _) => unfold FmIff
  | |- wf_fm _ (FmBForallSub _ _ _ _) => unfold FmBForallSub
  | |- wf_fm _ (FmBExistsSub _ _ _ _) => unfold FmBExistsSub
  | |- wf_fm _ (FmPrec _ _) => unfold FmPrec
  | |- wf_fm _ (FmBForallPrec _ _ _) => unfold FmBForallPrec
  | |- wf_fm _ (FmBExistsPrec _ _ _) => unfold FmBExistsPrec
  | |- wf_fm _ (cobham_Psi _ _ _ _ _) => unfold cobham_Psi
  | |- wf_fm _ (ind_hyp_ante _ _ _) => unfold ind_hyp_ante; simpl
  | |- wf_fm _ (fm_ren _ _) => simpl
  | |- wf_fm _ (fm_subst _ _) => simpl
  | |- wf_fm _ (fm_subst0 _ _) => unfold fm_subst0; simpl
  | |- wf_fm _ _ => first [ constructor | progress simpl ]
  | |- has_type _ _ _ => solve_ht
  | |- has_type_branches _ _ _ _ => solve_htb
  | |- wf_ty _ _ = true => reflexivity
  | |- forallb _ _ = true => reflexivity
  | |- length _ = length _ => reflexivity
  | |- nth_error _ _ = Some _ => reflexivity
  end.

Ltac solve_d0 :=
  first [ reflexivity
        | simpl; repeat split; exact I
        | repeat constructor ].

Lemma nd_weaken_closed :
  forall G Delta phi,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    fm_shift phi = phi ->
    muIPV_prv [] phi ->
    muIPV_nd G Delta phi.
Proof.
  intros G Delta phi HwfG HwfD Hsh Hprv.
  apply prv_to_ipv; [exact HwfD |].
  apply ipv_to_prv.
  induction G as [| rho G' IHG].
  - apply prv_to_ipv; [constructor | exact Hprv].
  - simpl in HwfG. apply andb_prop in HwfG. destruct HwfG as [Hrho HG'].
    rewrite <- Hsh.
    change ([] : list fm) with (map fm_shift ([] : list fm)).
    apply ND_Weak; [exact Hrho | exact (IHG HG')].
Qed.

Lemma nd_eq_sym_ipv :
  forall G Delta sigma s t,
    has_type G s sigma ->
    has_type G t sigma ->
    muIPV_nd G Delta (FmEq sigma s t) ->
    muIPV_nd G Delta (FmEq sigma t s).
Proof.
  intros G Delta sigma s t Hs Ht H.
  eapply nd_eq_sym; [exact muPV_axiom_wf | exact Hs | exact Ht | exact H].
Qed.

Lemma two_exhaust_nd :
  forall G Delta b,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyTwo ->
    muIPV_nd G Delta (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)).
Proof.
  intros G Delta b HwfG HwfD Hb.
  assert (Hcl : muIPV_prv [] (FmForall TyTwo (FmOr (FmEq TyTwo (TmVar 0) TmFF) (FmEq TyTwo (TmVar 0) TmTT)))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply prv_to_ipv; [constructor | exact (proj1 ok_two_exhaust)]. }
  assert (Hw : muIPV_nd G Delta (FmForall TyTwo (FmOr (FmEq TyTwo (TmVar 0) TmFF) (FmEq TyTwo (TmVar 0) TmTT)))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hb].
  exact Hw.
Qed.

Lemma le_add_l_nd :
  forall G Delta a b,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G a TyN1 ->
    has_type G b TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 b (TmAdd a b)).
Proof.
  intros G Delta a b HwfG HwfD Ha Hb.
  assert (Hcl : muIPV_prv [] (FmForall TyN1 (FmForall TyN1 (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply prv_to_ipv; [constructor | exact le_add_l_prv]. }
  assert (Hw : muIPV_nd G Delta (FmForall TyN1 (FmForall TyN1 (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hb].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Ha].
  simpl in Hw.
  exact Hw.
Qed.

(* 4. w2_exhaust_nd, sub_pair_r_nd, sub_cons_tail_nd, cand_nil_nd, cand_cons_nd *)

Lemma w2_exhaust_nd :
  forall G Delta w,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G w TyW2 ->
    muIPV_nd G Delta
      (FmOr
        (FmEq TyW2 w (TmNil TyTwo))
        (FmExists (TyProd TyTwo TyW2)
          (FmAnd
            (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (tm_shift w)))
            (FmEq TyW2 (tm_shift w) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))).
Proof.
  intros G Delta w HwfG HwfD Hw.
  assert (Hcl : muIPV_prv []
    (FmForall TyW2
      (FmOr
        (FmEq TyW2 (TmVar 0) (TmNil TyTwo))
        (FmExists (TyProd TyTwo TyW2)
          (FmAnd
            (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
            (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    assert (Hex : muIPV_nd [TyW2] []
      (FmOr
        (FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 0))
          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))))
        (FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 0))
          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))))).
    { apply ND_Ax; [constructor |].
      apply (Ax_D3_Exhaust Intuitionistic [TyW2] TyOne (TyProd TyTwo TyW2) (TmOut (TmVar 0))).
      solve_ht. }
    eapply ND_OrE; [exact Hex | |].
    - eapply ND_ExistsE; [solve_wf | apply ND_Hyp; [reflexivity | solve_wf | simpl; left; reflexivity] |].
      apply ND_OrI1; [solve_wf |].
      assert (HwfDL : Forall (wf_fm [TyOne; TyW2])
        [FmAnd (FmSub TyOne (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))])
        by solve_wf.
      assert (Heq1 : muIPV_nd [TyOne; TyW2]
        [FmAnd (FmSub TyOne (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
        (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
      { eapply ND_AndE2. apply ND_Hyp; [reflexivity | exact HwfDL | simpl; left; reflexivity]. }
      assert (Hu1 : muIPV_nd [TyOne; TyW2]
        [FmAnd (FmSub TyOne (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
        (FmEq TyOne (TmVar 0) TmUnit)).
      { apply ND_Ax; [exact HwfDL |]. apply Ax_D1_One. solve_ht. }
      assert (Heq2 : muIPV_nd [TyOne; TyW2]
        [FmAnd (FmSub TyOne (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
        (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
      { eapply (ND_EqE _ _ _ _ TyOne (TmVar 0) TmUnit
          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))));
          [solve_wf | exact Hu1 | exact Heq1]. }
      assert (Heta : muIPV_nd [TyOne; TyW2]
        [FmAnd (FmSub TyOne (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub TyOne (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
        (FmEq TyW2 (TmVar 1) (TmIn (FList TyTwo) (TmOut (TmVar 1))))).
      { apply nd_eq_sym_ipv; [solve_ht | solve_ht |].
        apply ND_Ax; [exact HwfDL |]. apply Ax_D4_Eta. solve_ht. }
      eapply (ND_EqE _ _ _ _ (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)
        (FmEq TyW2 (TmVar 2) (TmIn (FList TyTwo) (TmVar 0))));
        [solve_wf | exact Heq2 | exact Heta].
    - eapply ND_ExistsE; [solve_wf | apply ND_Hyp; [reflexivity | solve_wf | simpl; left; reflexivity] |].
      apply ND_OrI2; [solve_wf |].
      assert (HwfDR : Forall (wf_fm [TyProd TyTwo TyW2; TyW2])
        [FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)));
         FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))])
        by solve_wf.
      eapply (ND_ExistsI _ _ _ _ (TyProd TyTwo TyW2)
        (FmAnd
          (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 2)))
          (FmEq TyW2 (TmVar 2) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        (TmVar 0)).
      + solve_wf.
      + solve_ht.
      + simpl. apply ND_AndI.
        * eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact HwfDR | simpl; left; reflexivity].
        * assert (Heq1 : muIPV_nd [TyProd TyTwo TyW2; TyW2]
            [FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                   (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)));
             FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
            (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
          { eapply ND_AndE2. apply ND_Hyp; [reflexivity | exact HwfDR | simpl; left; reflexivity]. }
          assert (Hp : muIPV_nd [TyProd TyTwo TyW2; TyW2]
            [FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                   (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)));
             FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
            (FmEq (TyProd TyTwo TyW2) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
          { apply ND_Ax; [exact HwfDR |]. apply Ax_D2_Eta. solve_ht. }
          assert (Heq2 : muIPV_nd [TyProd TyTwo TyW2; TyW2]
            [FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                   (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)));
             FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
            (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
              (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
          { eapply (ND_EqE _ _ _ _ (TyProd TyTwo TyW2) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
              (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))));
              [solve_wf | exact Hp | exact Heq1]. }
          assert (Heta : muIPV_nd [TyProd TyTwo TyW2; TyW2]
            [FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                   (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)));
             FmBExistsSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
               (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))]
            (FmEq TyW2 (TmVar 1) (TmIn (FList TyTwo) (TmOut (TmVar 1))))).
          { apply nd_eq_sym_ipv; [solve_ht | solve_ht |].
            apply ND_Ax; [exact HwfDR |]. apply Ax_D4_Eta. solve_ht. }
          eapply (ND_EqE _ _ _ _ (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
            (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
            (FmEq TyW2 (TmVar 2) (TmIn (FList TyTwo) (TmVar 0))));
            [solve_wf | exact Heq2 | exact Heta]. }
  assert (Hweak : muIPV_nd G Delta
    (FmForall TyW2
      (FmOr
        (FmEq TyW2 (TmVar 0) (TmNil TyTwo))
        (FmExists (TyProd TyTwo TyW2)
          (FmAnd
            (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
            (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hweak; [| exact Hw].
  simpl in Hweak. exact Hweak.
Qed.

Lemma sub_pair_r_nd :
  forall G Delta h t,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G h TyTwo ->
    has_type G t TyW2 ->
    muIPV_nd G Delta (FmSub TyW2 (TyProd TyTwo TyW2) t (TmPair h t)).
Proof.
  intros G Delta h t HwfG HwfD Hh Ht.
  assert (Hax : muIPV_nd G Delta
    (FmIff (FmSub TyW2 (TyProd TyTwo TyW2) t (TmPair h t))
      (FmOr
        (FmOr
          (FmGuardEq TyW2 (TyProd TyTwo TyW2) (FmEq TyW2 t (TmPair h t)))
          (FmSub TyW2 TyTwo t h))
        (FmSub TyW2 TyW2 t t)))).
  { apply ND_Ax; [exact HwfD |]. apply Ax_S2; assumption. }
  eapply ND_ImpE; [eapply ND_AndE2; exact Hax |].
  apply ND_OrI2; [solve_wf |].
  apply sub_refl_nd; [reflexivity | exact HwfD | exact Ht].
Qed.

Lemma sub_cons_tail_nd :
  forall G Delta h t,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G h TyTwo ->
    has_type G t TyW2 ->
    muIPV_nd G Delta (FmSub TyW2 TyW2 t (TmCons TyTwo h t)).
Proof.
  intros G Delta h t HwfG HwfD Hh Ht.
  assert (Hpr : muIPV_nd G Delta (FmSub TyW2 (TyProd TyTwo TyW2) t (TmPair h t)))
    by (apply sub_pair_r_nd; assumption).
  assert (Hinr : muIPV_nd G Delta (FmSub TyW2 (unfold_mu (FList TyTwo)) t (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)))).
  { assert (Hax : muIPV_nd G Delta
      (FmIff (FmSub TyW2 (TySum TyOne (TyProd TyTwo TyW2)) t (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)))
        (FmOr
          (FmGuardEq TyW2 (TySum TyOne (TyProd TyTwo TyW2)) (FmEq TyW2 t (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t))))
          (FmSub TyW2 (TyProd TyTwo TyW2) t (TmPair h t))))).
    { apply ND_Ax; [exact HwfD |]. apply Ax_S3_R; [reflexivity | exact Ht | solve_ht]. }
    eapply ND_ImpE; [eapply ND_AndE2; exact Hax |].
    apply ND_OrI2; [solve_wf | exact Hpr]. }
  assert (Hax4 : muIPV_nd G Delta
    (FmIff (FmSub TyW2 (TyMu (FList TyTwo)) t (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t))))
      (FmOr
        (FmGuardEq TyW2 (TyMu (FList TyTwo)) (FmEq TyW2 t (TmIn (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)))))
        (FmSub TyW2 (unfold_mu (FList TyTwo)) t (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)))))).
  { apply ND_Ax; [exact HwfD |]. apply Ax_S4; [reflexivity | exact Ht | solve_ht]. }
  eapply ND_ImpE; [eapply ND_AndE2; exact Hax4 |].
  apply ND_OrI2; [solve_wf | exact Hinr].
Qed.

Lemma cand_nil_nd :
  forall G Delta b u1,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyW2 ->
    has_type G u1 TyOne ->
    muIPV_nd G Delta
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) u1) zero_count_step b)
        TmZeroN1).
Proof.
  intros G Delta b u1 HwfG HwfD Hb Hu1.
  assert (Hcl : muIPV_prv []
    (FmForall TyOne (FmForall TyW2
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1)) zero_count_step (TmVar 0))
        TmZeroN1)))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    assert (Hsum : muIPV_nd [TyW2; TyOne] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
        (TmInl TyOne (TyProd TyTwo TyN1)
          (TmMap TyOne (TmVar 1)
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])))).
    { apply ND_Ax; [constructor |].
      apply (Ax_D5_SumL Intuitionistic [TyW2; TyOne] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyN1]
        [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)] (TmVar 1));
        solve_ht. }
    assert (Hu1_eq : muIPV_nd [TyW2; TyOne] [] (FmEq TyOne (TmVar 1) TmUnit)).
    { apply ND_Ax; [constructor |]. apply Ax_D1_One. solve_ht. }
    assert (Hsum2 : muIPV_nd [TyW2; TyOne] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
        (TmInl TyOne (TyProd TyTwo TyN1)
          (TmMap TyOne TmUnit
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])))).
    { eapply (ND_EqE _ _ _ _ TyOne (TmVar 1) TmUnit
        (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 2))
            [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1))])
          (TmInl TyOne (TyProd TyTwo TyN1)
            (TmMap TyOne (TmVar 0)
              [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1))]))));
        [solve_wf | exact Hu1_eq | exact Hsum]. }
    assert (Hone : muIPV_nd [TyW2; TyOne] []
      (FmEq TyOne
        (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
        TmUnit)).
    { apply ND_Ax; [constructor |].
      eapply (Ax_D5_One Intuitionistic [TyW2; TyOne] [TyW2] [TyN1]); solve_ht. }
    assert (Hmap : muIPV_nd [TyW2; TyOne] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
        (TmInl TyOne (TyProd TyTwo TyN1) TmUnit))).
    { eapply (ND_EqE _ _ _ _ TyOne
        (TmMap TyOne TmUnit [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
        TmUnit
        (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 2))
            [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1))])
          (TmInl TyOne (TyProd TyTwo TyN1) (TmVar 0))));
        [solve_wf | exact Hone | exact Hsum2]. }
    assert (Hbeta : muIPV_nd [TyW2; TyOne] []
      (FmEq TyN1
        (TmCase (TmInl TyOne (TyProd TyTwo TyN1) TmUnit) TmZeroN1
          (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))
        TmZeroN1)).
    { apply ND_Ax; [constructor |].
      apply (Ax_D3_BetaL Intuitionistic [TyW2; TyOne] TyOne (TyProd TyTwo TyN1) TyN1 TmUnit TmZeroN1
        (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))));
        solve_ht. }
    assert (Hmap_sym : muIPV_nd [TyW2; TyOne] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmInl TyOne (TyProd TyTwo TyN1) TmUnit)
        (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)]))).
    { apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hmap]. }
    eapply (ND_EqE _ _ _ _ (TySum TyOne (TyProd TyTwo TyN1))
      (TmInl TyOne (TyProd TyTwo TyN1) TmUnit)
      (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1))
        [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 1)])
      (FmEq TyN1
        (TmCase (TmVar 0) TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))
        TmZeroN1));
      [solve_wf | exact Hmap_sym | exact Hbeta]. }
  assert (Hw : muIPV_nd G Delta
    (FmForall TyOne (FmForall TyW2
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 1)) zero_count_step (TmVar 0))
        TmZeroN1)))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hu1].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Hb].
  simpl in Hw. exact Hw.
Qed.

Lemma cand_cons_nd :
  forall G Delta b h t,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyW2 ->
    has_type G h TyTwo ->
    has_type G t TyW2 ->
    muIPV_nd G Delta
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair h t)) zero_count_step b)
        (TmCase h (TmSucc (tm_shift (zc_B b t))) (tm_shift (zc_B b t)))).
Proof.
  intros G Delta b h t HwfG HwfD Hb Hh Ht.
  assert (Hcl : muIPV_prv []
    (FmForall TyW2 (FmForall TyW2 (FmForall TyTwo
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
          zero_count_step (TmVar 2))
        (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))))))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    assert (Hsum : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmInr TyOne (TyProd TyTwo TyN1)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1))
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])))).
    { apply ND_Ax; [constructor |].
      apply (Ax_D5_SumR Intuitionistic [TyTwo; TyW2; TyW2] TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyN1]
        [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)] (TmPair (TmVar 0) (TmVar 1)));
        solve_ht. }
    assert (Hprod : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq (TyProd TyTwo TyN1)
        (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmPair
          (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
          (TmMap (TyVar 0) (TmVar 1) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])))).
    { apply ND_Ax; [constructor |].
      apply (Ax_D5_Prod Intuitionistic [TyTwo; TyW2; TyW2] (ty_shift TyTwo) (TyVar 0) [TyW2] [TyN1]
        [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)] (TmVar 0) (TmVar 1));
        solve_ht. }
    assert (Hh_id : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmVar 0))).
    { apply (map_TyTwo_id_nd [TyTwo; TyW2; TyW2] [] TyW2 TyN1
        (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)) (TmVar 0));
        [reflexivity | reflexivity | constructor | solve_htb; solve_ht | solve_ht]. }
    assert (Ht_map : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq TyN1
        (TmMap (TyVar 0) (TmVar 1) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (zc_B (TmVar 2) (TmVar 1)))).
    { assert (Hax : exists rhs,
        muPV_axiom Intuitionistic [TyTwo; TyW2; TyW2]
          (FmEq TyN1
            (TmMap (TyVar 0) (TmVar 1) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
            rhs) /\
        rhs = zc_B (TmVar 2) (TmVar 1)).
      - eexists. split.
        + eapply (Ax_D5_Var Intuitionistic [TyTwo; TyW2; TyW2] [TyW2] [TyN1]);
            all: try (simpl; reflexivity); try solve_ht; try lia.
        + simpl. reflexivity.
      - destruct Hax as [rhs [Hax Hrhs]]. rewrite <- Hrhs. apply ND_Ax; [constructor | exact Hax]. }
    assert (Hprod2 : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq (TyProd TyTwo TyN1)
        (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmPair (TmVar 0) (zc_B (TmVar 2) (TmVar 1))))).
    { eapply (ND_EqE _ _ _ _ TyTwo
        (TmMap TyTwo (TmVar 0) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmVar 0)
        (FmEq (TyProd TyTwo TyN1)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 1) (TmVar 2))
            [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
          (TmPair (TmVar 0) (tm_shift (zc_B (TmVar 2) (TmVar 1))))));
        [solve_wf | exact Hh_id |].
      eapply (ND_EqE _ _ _ _ TyN1
        (TmMap (TyVar 0) (TmVar 1) [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (zc_B (TmVar 2) (TmVar 1))
        (FmEq (TyProd TyTwo TyN1)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 1) (TmVar 2))
            [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
          (TmPair
            (TmMap TyTwo (TmVar 1)
              [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
            (TmVar 0))));
        [solve_wf | exact Ht_map | exact Hprod]. }
    assert (Hmap : muIPV_nd [TyTwo; TyW2; TyW2] []
      (FmEq (TySum TyOne (TyProd TyTwo TyN1))
        (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmInr TyOne (TyProd TyTwo TyN1) (TmPair (TmVar 0) (zc_B (TmVar 2) (TmVar 1)))))).
    { eapply (ND_EqE _ _ _ _ (TyProd TyTwo TyN1)
        (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair (TmVar 0) (TmVar 1))
          [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
        (TmPair (TmVar 0) (zc_B (TmVar 2) (TmVar 1)))
        (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 2)))
            [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmVar 0))));
        [solve_wf | exact Hprod2 | exact Hsum]. }
    assert (Hsplit : muIPV_nd [TyTwo; TyW2; TyW2] [] (FmOr (FmEq TyTwo (TmVar 0) TmFF) (FmEq TyTwo (TmVar 0) TmTT))).
    { apply two_exhaust_nd; [reflexivity | constructor | solve_ht]. }
    eapply ND_OrE; [exact Hsplit | |].
    - assert (HwfD0 : Forall (wf_fm [TyTwo; TyW2; TyW2]) [FmEq TyTwo (TmVar 0) TmFF]) by solve_wf.
      assert (Hmap_d : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ TyTwo (TmVar 0) TmFF
          (FmEq (TySum TyOne (TyProd TyTwo TyN1))
            (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 2)))
              [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
            (TmInr TyOne (TyProd TyTwo TyN1) (TmPair (TmVar 0) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))));
          [solve_wf | apply ND_Hyp; [reflexivity | exact HwfD0 | simpl; left; reflexivity] |].
        apply (prv_to_ipv [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF] _ HwfD0 (ipv_to_prv _ _ Hmap)). }
      assert (Hl1 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2))
          (TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))
            TmZeroN1
            (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))
          (FmEq TyN1
            (tm_shift (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2)))
            (TmCase (TmVar 0) TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))));
          [solve_wf | exact Hmap_d | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hl2 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))
            TmZeroN1
            (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))
          (TmCase (TmFst (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))
            (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaR Intuitionistic [TyTwo; TyW2; TyW2] TyOne (TyProd TyTwo TyN1) TyN1
          (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))) TmZeroN1
          (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))));
          solve_ht. }
      assert (Hl3 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmCase (TmFst (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))
            (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmCase TmFF
            (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))).
      { assert (Hfst : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
          (FmEq TyTwo (TmFst (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))) TmFF)).
        { apply ND_Ax; [exact HwfD0 |]. apply Ax_D2_Fst; solve_ht. }
        eapply (ND_EqE _ _ _ _ TyTwo (TmFst (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))) TmFF
          (FmEq TyN1
            (TmCase (TmFst (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1)))))
              (TmSucc (TmSnd (TmPair TmFF (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
              (TmSnd (TmPair TmFF (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
            (TmCase (TmVar 0)
              (TmSucc (TmSnd (TmPair TmFF (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
              (TmSnd (TmPair TmFF (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))));
          [solve_wf | exact Hfst | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hl4 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmCase TmFF
            (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmSucc (TmSnd (TmPair TmFF (zc_B (TmVar 2) (TmVar 1))))))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaL Intuitionistic [TyTwo; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
          (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1)))))); solve_ht. }
      assert (Hl5 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmSucc (TmSnd (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))))
          (TmSucc (zc_B (TmVar 2) (TmVar 1))))).
      { assert (Hsnd : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
          (FmEq TyN1 (TmSnd (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))) (zc_B (TmVar 2) (TmVar 1)))).
        { apply ND_Ax; [exact HwfD0 |]. apply Ax_D2_Snd; solve_ht. }
        eapply (ND_EqE _ _ _ _ TyN1 (TmSnd (TmPair TmFF (zc_B (TmVar 2) (TmVar 1)))) (zc_B (TmVar 2) (TmVar 1))
          (FmEq TyN1 (TmSucc (TmSnd (TmPair TmFF (tm_shift (zc_B (TmVar 2) (TmVar 1)))))) (TmSucc (TmVar 0))));
          [solve_wf | exact Hsnd | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hr1 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))
          (TmCase TmFF (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ TyTwo (TmVar 0) TmFF
          (FmEq TyN1
            (TmCase (TmVar 1) (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1))))) (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))
            (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1))))) (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))));
          [solve_wf | apply ND_Hyp; [reflexivity | exact HwfD0 | simpl; left; reflexivity] | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hr2 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmFF]
        (FmEq TyN1
          (TmCase TmFF (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))
          (TmSucc (zc_B (TmVar 2) (TmVar 1))))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaL Intuitionistic [TyTwo; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
          (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))); solve_ht. }
      eapply ipv_eq_trans; [exact Hl1 |].
      eapply ipv_eq_trans; [exact Hl2 |].
      eapply ipv_eq_trans; [exact Hl3 |].
      eapply ipv_eq_trans; [exact Hl4 |].
      eapply ipv_eq_trans; [exact Hl5 |].
      apply nd_eq_sym_ipv; [solve_ht | solve_ht |].
      eapply ipv_eq_trans; [exact Hr1 | exact Hr2].
    - assert (HwfD0 : Forall (wf_fm [TyTwo; TyW2; TyW2]) [FmEq TyTwo (TmVar 0) TmTT]) by solve_wf.
      assert (Hmap_d : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmTT (zc_B (TmVar 2) (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ TyTwo (TmVar 0) TmTT
          (FmEq (TySum TyOne (TyProd TyTwo TyN1))
            (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 2)))
              [tm_ren (up_ren S) (TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3))])
            (TmInr TyOne (TyProd TyTwo TyN1) (TmPair (TmVar 0) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))));
          [solve_wf | apply ND_Hyp; [reflexivity | exact HwfD0 | simpl; left; reflexivity] |].
        apply (prv_to_ipv [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT] _ HwfD0 (ipv_to_prv _ _ Hmap)). }
      assert (Hl1 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2))
          (TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))))
            TmZeroN1
            (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ (TySum TyOne (TyProd TyTwo TyN1))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
            [TmIter (FList TyTwo) TyN1 (TmVar 0) (tm_ren (up_ren S) zero_count_step) (TmVar 3)])
          (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))))
          (FmEq TyN1
            (tm_shift (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2)))
            (TmCase (TmVar 0) TmZeroN1 (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))));
          [solve_wf | exact Hmap_d | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hl2 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (TmCase (TmInr TyOne (TyProd TyTwo TyN1) (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))))
            TmZeroN1
            (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))))
          (TmCase (TmFst (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))))
            (TmSucc (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaR Intuitionistic [TyTwo; TyW2; TyW2] TyOne (TyProd TyTwo TyN1) TyN1
          (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))) TmZeroN1
          (TmCase (TmFst (TmVar 0)) (TmSucc (TmSnd (TmVar 1))) (TmSnd (TmVar 1))));
          solve_ht. }
      assert (Hl3 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (TmCase (TmFst (TmPair TmTT (zc_B (TmVar 2) (TmVar 1))))
            (TmSucc (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmCase TmTT
            (TmSucc (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))).
      { assert (Hfst : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
          (FmEq TyTwo (TmFst (TmPair TmTT (zc_B (TmVar 2) (TmVar 1)))) TmTT)).
        { apply ND_Ax; [exact HwfD0 |]. apply Ax_D2_Fst; solve_ht. }
        eapply (ND_EqE _ _ _ _ TyTwo (TmFst (TmPair TmTT (zc_B (TmVar 2) (TmVar 1)))) TmTT
          (FmEq TyN1
            (TmCase (TmFst (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1)))))
              (TmSucc (TmSnd (TmPair TmTT (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
              (TmSnd (TmPair TmTT (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
            (TmCase (TmVar 0)
              (TmSucc (TmSnd (TmPair TmTT (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))
              (TmSnd (TmPair TmTT (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))));
          [solve_wf | exact Hfst | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hl4 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (TmCase TmTT
            (TmSucc (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
            (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmSnd (TmPair TmTT (zc_B (TmVar 2) (TmVar 1)))))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaR Intuitionistic [TyTwo; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
          (TmSucc (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1))))))
          (TmSnd (TmPair TmTT (tm_shift (zc_B (TmVar 2) (TmVar 1)))))); solve_ht. }
      assert (Hl5 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1 (TmSnd (TmPair TmTT (zc_B (TmVar 2) (TmVar 1)))) (zc_B (TmVar 2) (TmVar 1)))).
      { apply ND_Ax; [exact HwfD0 |]. apply Ax_D2_Snd; solve_ht. }
      assert (Hr1 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))
          (TmCase TmTT (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))).
      { eapply (ND_EqE _ _ _ _ TyTwo (TmVar 0) TmTT
          (FmEq TyN1
            (TmCase (TmVar 1) (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1))))) (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))
            (TmCase (TmVar 0) (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1))))) (tm_shift (tm_shift (zc_B (TmVar 2) (TmVar 1)))))));
          [solve_wf | apply ND_Hyp; [reflexivity | exact HwfD0 | simpl; left; reflexivity] | apply ND_EqI; [exact HwfD0 | solve_ht]]. }
      assert (Hr2 : muIPV_nd [TyTwo; TyW2; TyW2] [FmEq TyTwo (TmVar 0) TmTT]
        (FmEq TyN1
          (TmCase TmTT (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))
          (zc_B (TmVar 2) (TmVar 1)))).
      { apply ND_Ax; [exact HwfD0 |].
        apply (Ax_D3_BetaR Intuitionistic [TyTwo; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
          (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))); solve_ht. }
      eapply ipv_eq_trans; [exact Hl1 |].
      eapply ipv_eq_trans; [exact Hl2 |].
      eapply ipv_eq_trans; [exact Hl3 |].
      eapply ipv_eq_trans; [exact Hl4 |].
      eapply ipv_eq_trans; [exact Hl5 |].
      apply nd_eq_sym_ipv; [solve_ht | solve_ht |].
      eapply ipv_eq_trans; [exact Hr1 | exact Hr2]. }
  assert (Hw : muIPV_nd G Delta
    (FmForall TyW2 (FmForall TyW2 (FmForall TyTwo
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1)))
          zero_count_step (TmVar 2))
        (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1))))))))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hb].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Ht].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Hh].
  simpl in Hw. exact Hw.
Qed.

(* 5. Cobham step obligation *)

Definition zc_Phi : fm :=
  FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)).

Definition zc_Psi : fm :=
  cobham_Psi (FList TyTwo) TyN1 zero_count_step (TmVar 0) zc_Phi.

Lemma zc_step_obligation_closed :
  muIPV_prv []
    (FmForall TyW2
      (cobham_step_obligation (FList TyTwo) TyN1 TyW2 (TmVar 0) zero_count_step (TmVar 0) zc_Phi)).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  unfold cobham_step_obligation, FmBForallSub.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ImpI; [unfold zc_Psi, zc_Phi; solve_wf |].
  apply ND_ImpI; [unfold zc_Psi, zc_Phi; solve_wf |].
  assert (HwfD1 : Forall (wf_fm [TyW2; TyW2])
    [ind_hyp_ante Intuitionistic TyW2 zc_Psi;
     FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]) by (unfold zc_Psi, zc_Phi; solve_wf).
  assert (Hex : muIPV_nd [TyW2; TyW2]
    [ind_hyp_ante Intuitionistic TyW2 zc_Psi;
     FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
    (FmOr
      (FmEq TyW2 (TmVar 0) (TmNil TyTwo))
      (FmExists (TyProd TyTwo TyW2)
        (FmAnd
          (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (tm_shift (TmVar 0))))
          (FmEq TyW2 (tm_shift (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))))).
  { apply w2_exhaust_nd; [reflexivity | exact HwfD1 | solve_ht]. }
  eapply ND_OrE; [exact Hex | |].
  - assert (HwfD2 : Forall (wf_fm [TyW2; TyW2])
      [FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]) by (unfold zc_Psi, zc_Phi; solve_wf).
    assert (Hcand_le_x_gen :
      forall D, Forall (wf_fm [TyW2; TyW2]) D ->
        In (FmEq TyW2 (TmVar 0) (TmNil TyTwo)) D ->
        muIPV_nd [TyW2; TyW2] D
          (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 0)))).
    { intros D HwfD Hin.
      assert (Hx_nil : muIPV_nd [TyW2; TyW2] D (FmEq TyW2 (TmVar 0) (TmNil TyTwo)))
        by (apply ND_Hyp; [reflexivity | exact HwfD | exact Hin]).
      assert (Hout_nil : muIPV_nd [TyW2; TyW2] D
        (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmNil TyTwo)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
      { apply ND_Ax; [exact HwfD |].
        apply (Ax_D4_Beta Intuitionistic [TyW2; TyW2] (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)); solve_ht. }
      assert (Hout_eq : muIPV_nd [TyW2; TyW2] D
        (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 0)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
      { eapply (ND_EqE _ _ _ _ TyW2 (TmNil TyTwo) (TmVar 0)
          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 0)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)));
          [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hx_nil] | exact Hout_nil]. }
      assert (Hcand_nil : muIPV_nd [TyW2; TyW2] D
        (FmEq TyN1 (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)) TmZeroN1)).
      { assert (Hc0 : muIPV_nd [TyW2; TyW2] D
          (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) zero_count_step (TmVar 1)) TmZeroN1)).
        { apply cand_nil_nd; [reflexivity | exact HwfD | solve_ht | solve_ht]. }
        eapply (ND_EqE _ _ _ _ (unfold_mu (FList TyTwo)) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (TmOut (TmVar 0))
          (FmEq TyN1 (iter_step_cand (FList TyTwo) TyN1 (TmVar 0) zero_count_step (tm_shift (TmVar 1))) TmZeroN1));
          [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hout_eq] | exact Hc0]. }
      assert (Hnorm_cand_x : muIPV_nd [TyW2; TyW2] D
        (FmEq TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 0)))).
      { assert (Hn0 : muIPV_nd [TyW2; TyW2] D (FmEq TyN1 (TmNorm TmZeroN1) (TmNorm (TmNil TyTwo)))).
        { apply norm_ZeroN1_eq_Nil_nd; [reflexivity | reflexivity | exact HwfD]. }
        assert (Hn1 : muIPV_nd [TyW2; TyW2] D
          (FmEq TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm TmZeroN1))).
        { eapply (ND_EqE _ _ _ _ TyN1 (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)) TmZeroN1
            (FmEq TyN1 (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))) (TmNorm (TmVar 0))));
            [solve_wf | exact Hcand_nil | apply ND_EqI; [exact HwfD | solve_ht]]. }
        assert (Hn2 : muIPV_nd [TyW2; TyW2] D (FmEq TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0)))).
        { eapply (ND_EqE _ _ _ _ TyW2 (TmNil TyTwo) (TmVar 0)
            (FmEq TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmVar 0))));
            [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hx_nil] | apply ND_EqI; [exact HwfD | solve_ht]]. }
        eapply ipv_eq_trans; [exact Hn1 |].
        eapply ipv_eq_trans; [exact Hn0 | exact Hn2]. }
      eapply (ND_EqE _ _ _ _ TyN1 (TmNorm (TmVar 0)) (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
        (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (tm_shift (TmVar 0)))));
        [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hnorm_cand_x] |
         apply sub_refl_nd; [reflexivity | exact HwfD | solve_ht]]. }
    assert (Hcand_le_x : muIPV_nd [TyW2; TyW2]
      [FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
      (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 0))))
      by (apply Hcand_le_x_gen; [exact HwfD2 | simpl; left; reflexivity]).
    assert (Hx_le_b : muIPV_nd [TyW2; TyW2]
      [FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
      (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)))
      by (apply ND_Hyp; [reflexivity | exact HwfD2 | simpl; do 2 right; left; reflexivity]).
    assert (Hnorm_x_le_b : muIPV_nd [TyW2; TyW2]
      [FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
    { eapply ND_ImpE.
      - apply ND_Ax; [exact HwfD2 |]. apply (Ax_S5_NormMono Intuitionistic [TyW2; TyW2] TyW2 TyW2 (TmVar 0) (TmVar 1)); solve_ht.
      - exact Hx_le_b. }
    assert (Hcand_le_b : muIPV_nd [TyW2; TyW2]
      [FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
      (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 1)))).
    { eapply ND_ImpE.
      - apply ND_Ax; [exact HwfD2 |].
        apply (Ax_S5_Trans Intuitionistic [TyW2; TyW2] TyN1 TyN1 TyN1
          (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 0)) (TmNorm (TmVar 1)));
          solve_ht.
      - apply ND_AndI; [exact Hcand_le_x | exact Hnorm_x_le_b]. }
    apply ND_AndI; [exact Hcand_le_b |].
    apply ND_ImpI; [solve_wf |].
    assert (HwfD3 : Forall (wf_fm [TyW2; TyW2])
      [FmEq TyN1 (cobham_iter_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))
                 (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0));
       FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]) by (unfold zc_Psi, zc_Phi; solve_wf).
    assert (Hcand_le_x3 : muIPV_nd [TyW2; TyW2]
      [FmEq TyN1 (cobham_iter_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))
                 (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0));
       FmEq TyW2 (TmVar 0) (TmNil TyTwo);
       ind_hyp_ante Intuitionistic TyW2 zc_Psi;
       FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]
      (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmNorm (TmVar 0))))
      by (apply Hcand_le_x_gen; [exact HwfD3 | simpl; right; left; reflexivity]).
    eapply (ND_EqE _ _ _ _ TyN1
      (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))
      (zc_B (TmVar 1) (TmVar 0))
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift (TmVar 0)))));
      [solve_wf |
       apply nd_eq_sym_ipv; [solve_ht | solve_ht | apply ND_Hyp; [reflexivity | exact HwfD3 | simpl; left; reflexivity]] |
       exact Hcand_le_x3].
  - eapply ND_ExistsE; [unfold zc_Psi, zc_Phi; solve_wf | apply ND_Hyp; [reflexivity | exact HwfD1 | simpl; left; reflexivity] |].
    assert (HwfD2c : Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2])
      (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
             (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]))
      by (unfold zc_Psi, zc_Phi; solve_wf).
    assert (Hcand_le_x_gen :
      forall D, Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) D ->
        In (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                  (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) D ->
        In (fm_shift (ind_hyp_ante Intuitionistic TyW2 zc_Psi)) D ->
        muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D
          (FmSub TyN1 TyN1 (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))) (TmNorm (TmVar 1)))).
    { intros D HwfD Hin_p Hin_ih.
      assert (H_rec_le_any :
        forall D', Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) D' ->
          In (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                    (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) D' ->
          In (fm_shift (ind_hyp_ante Intuitionistic TyW2 zc_Psi)) D' ->
          muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
            (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))) (TmNorm (TmSnd (TmVar 0))))).
      { intros D' HwfD' Hin_p' Hin_ih'.
        assert (Hp_sub : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1))))
          by (eapply ND_AndE1; apply ND_Hyp; [reflexivity | exact HwfD' | exact Hin_p']).
        assert (Ht_sub_pr : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmSub TyW2 (TyProd TyTwo TyW2) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
          by (apply sub_pair_r_nd; [reflexivity | exact HwfD' | solve_ht | solve_ht]).
        assert (Hp_eta : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq (TyProd TyTwo TyW2) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
        { apply ND_Ax; [exact HwfD' |]. apply Ax_D2_Eta. solve_ht. }
        assert (Ht_sub_p : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmSub TyW2 (TyProd TyTwo TyW2) (TmSnd (TmVar 0)) (TmVar 0))).
        { eapply (ND_EqE _ _ _ _ (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 0)
            (FmSub TyW2 (TyProd TyTwo TyW2) (tm_shift (TmSnd (TmVar 0))) (TmVar 0)));
            [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hp_eta] | exact Ht_sub_pr]. }
        assert (Ht_sub_out : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmSub TyW2 (unfold_mu (FList TyTwo)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)))).
        { eapply ND_ImpE.
          - apply ND_Ax; [exact HwfD' |].
            apply (Ax_S5_Trans Intuitionistic [TyProd TyTwo TyW2; TyW2; TyW2] TyW2 (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo))
              (TmSnd (TmVar 0)) (TmVar 0) (TmOut (TmVar 1))); solve_ht.
          - apply ND_AndI; [exact Ht_sub_p | exact Hp_sub]. }
        assert (H_ih_raw : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D' (fm_shift (ind_hyp_ante Intuitionistic TyW2 zc_Psi)))
          by (apply ND_Hyp; [reflexivity | exact HwfD' | exact Hin_ih']).
        unfold ind_hyp_ante, FmBForallSub in H_ih_raw.
        simpl in H_ih_raw.
        eapply (ND_ForallE _ _ _ _ _ _ (TmSnd (TmVar 0))) in H_ih_raw; [| solve_ht].
        unfold zc_Psi, cobham_Psi, zc_Phi in H_ih_raw; simpl in H_ih_raw.
        eapply ND_ImpE in H_ih_raw; [| exact Ht_sub_out].
        eapply ND_AndE1. exact H_ih_raw. }
      assert (H_cand_cons_any :
        forall D', Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) D' ->
          In (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                    (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) D' ->
          muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
            (FmEq TyN1
              (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
              (TmCase (TmFst (TmVar 0))
                (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
                (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))).
      { intros D' HwfD' Hin_p'.
        assert (Hx_eq : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
          by (eapply ND_AndE2; apply ND_Hyp; [reflexivity | exact HwfD' | exact Hin_p']).
        assert (Hout_cons : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq (unfold_mu (FList TyTwo))
            (TmOut (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
            (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
        { apply ND_Ax; [exact HwfD' |].
          apply (Ax_D4_Beta Intuitionistic [TyProd TyTwo TyW2; TyW2; TyW2] (FList TyTwo)
            (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))); solve_ht. }
        assert (Hout_eq : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
            (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
        { eapply (ND_EqE _ _ _ _ TyW2 (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1)
            (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 0))
              (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (tm_shift (TmFst (TmVar 0))) (tm_shift (TmSnd (TmVar 0)))))));
            [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hx_eq] | exact Hout_cons]. }
        assert (Hc0 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq TyN1
            (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) zero_count_step (TmVar 2))
            (TmCase (TmFst (TmVar 0)) (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))).
        { apply cand_cons_nd; [reflexivity | exact HwfD' | solve_ht | solve_ht | solve_ht]. }
        eapply (ND_EqE _ _ _ _ (unfold_mu (FList TyTwo))
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
          (TmOut (TmVar 1))
          (FmEq TyN1
            (iter_step_cand (FList TyTwo) TyN1 (TmVar 0) zero_count_step (tm_shift (TmVar 2)))
            (TmCase (tm_shift (TmFst (TmVar 0)))
              (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
              (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))));
          [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hout_eq] | exact Hc0]. }
      assert (H_norm_cons_x_any :
        forall D', Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) D' ->
          In (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                    (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))) D' ->
          muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
            (FmEq TyN1
              (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
              (TmNorm (TmVar 1)))).
      { intros D' HwfD' Hin_p'.
        assert (Hx_eq : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
          by (eapply ND_AndE2; apply ND_Hyp; [reflexivity | exact HwfD' | exact Hin_p']).
        assert (H_norm_cons : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D'
          (FmEq TyN1
            (TmNorm (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
        { apply norm_Cons_eq_nd; [exact HwfD' | solve_ht | solve_ht]. }
        apply nd_eq_sym_ipv; [solve_ht | solve_ht |].
        eapply (ND_EqE _ _ _ _ TyW2 (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1)
          (FmEq TyN1 (TmNorm (TmVar 0))
            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (tm_shift (TmFst (TmVar 0)))) (TmNorm (tm_shift (TmSnd (TmVar 0))))))))));
          [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hx_eq] | exact H_norm_cons]. }
      assert (Hsplit : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] D
        (FmOr (FmEq TyTwo (TmFst (TmVar 0)) TmFF) (FmEq TyTwo (TmFst (TmVar 0)) TmTT))).
      { apply two_exhaust_nd; [reflexivity | exact HwfD | solve_ht]. }
      eapply ND_OrE; [exact Hsplit | |].
      - assert (HwfDff : Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)) by solve_wf.
        assert (H_rec_le : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))) (TmNorm (TmSnd (TmVar 0)))))
          by (apply H_rec_le_any; [exact HwfDff | right; exact Hin_p | right; exact Hin_ih]).
        assert (H_cand_cons : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmEq TyN1
            (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
            (TmCase (TmFst (TmVar 0))
              (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))))
          by (apply H_cand_cons_any; [exact HwfDff | right; exact Hin_p]).
        assert (H_norm_cons_x : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmEq TyN1
            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
            (TmNorm (TmVar 1))))
          by (apply H_norm_cons_x_any; [exact HwfDff | right; exact Hin_p]).
        assert (Hcand_ff : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmEq TyN1 (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (TmSucc (zc_B (TmVar 2) (TmSnd (TmVar 0)))))).
        { assert (H1 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
            (FmEq TyN1
              (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
              (TmCase TmFF (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))).
          { eapply (ND_EqE _ _ _ _ TyTwo (TmFst (TmVar 0)) TmFF
              (FmEq TyN1
                (tm_shift (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
                (TmCase (TmVar 0)
                  (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
                  (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))));
              [solve_wf | apply ND_Hyp; [reflexivity | exact HwfDff | simpl; left; reflexivity] | exact H_cand_cons]. }
          assert (H2 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
            (FmEq TyN1
              (TmCase TmFF (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (TmSucc (zc_B (TmVar 2) (TmSnd (TmVar 0)))))).
          { apply ND_Ax; [exact HwfDff |].
            apply (Ax_D3_BetaL Intuitionistic [TyProd TyTwo TyW2; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
              (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))); solve_ht. }
          eapply ipv_eq_trans; [exact H1 | exact H2]. }
        assert (Hnorm_cand : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmEq TyN1
            (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
            (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))))))).
        { assert (Hns : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
            (FmEq TyN1 (TmNorm (TmSucc (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))))))).
          { apply norm_Succ_eq_nd; [exact HwfDff | solve_ht]. }
          assert (Hnc : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
            (FmEq TyN1
              (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
              (TmNorm (TmSucc (zc_B (TmVar 2) (TmSnd (TmVar 0))))))).
          { eapply (ND_EqE _ _ _ _ TyN1
              (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
              (TmSucc (zc_B (TmVar 2) (TmSnd (TmVar 0))))
              (FmEq TyN1
                (TmNorm (tm_shift (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))))
                (TmNorm (TmVar 0))));
              [solve_wf | exact Hcand_ff | apply ND_EqI; [exact HwfDff | solve_ht]]. }
          eapply ipv_eq_trans; [exact Hnc | exact Hns]. }
        assert (Hle1 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))))) (TmSucc (TmSucc (TmNorm (TmSnd (TmVar 0))))))).
        { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfDff | solve_ht | solve_ht] |].
          eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfDff | solve_ht | solve_ht] | exact H_rec_le]. }
        assert (Hle2 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (TmSnd (TmVar 0)))))
                          (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))).
        { eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfDff | solve_ht | solve_ht] |].
          eapply ND_ImpE; [apply succ_sub_mono_nd; [exact HwfDff | solve_ht | solve_ht] |].
          apply le_add_l_nd; [reflexivity | exact HwfDff | solve_ht | solve_ht]. }
        assert (Hle3 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))
                          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
        { apply n_sub_succ_n_nd; [exact HwfDff | solve_ht]. }
        assert (Hle12 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
                          (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDff |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hle1 | exact Hle2]]. }
        assert (Hle123 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmFF :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
                          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDff |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hle12 | exact Hle3]]. }
        eapply (ND_EqE _ _ _ _ TyN1
          (TmSucc (TmSucc (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
          (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
          (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (tm_shift (TmVar 1)))));
          [solve_wf | apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hnorm_cand] |].
        eapply (ND_EqE _ _ _ _ TyN1
          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
          (TmNorm (TmVar 1))
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmNorm (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))) (TmVar 0)));
          [solve_wf | exact H_norm_cons_x | exact Hle123].
      - assert (HwfDtt : Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2]) (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)) by solve_wf.
        assert (H_rec_le : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0)))) (TmNorm (TmSnd (TmVar 0)))))
          by (apply H_rec_le_any; [exact HwfDtt | right; exact Hin_p | right; exact Hin_ih]).
        assert (H_cand_cons : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmEq TyN1
            (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
            (TmCase (TmFst (TmVar 0))
              (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))))
          by (apply H_cand_cons_any; [exact HwfDtt | right; exact Hin_p]).
        assert (H_norm_cons_x : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmEq TyN1
            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
            (TmNorm (TmVar 1))))
          by (apply H_norm_cons_x_any; [exact HwfDtt | right; exact Hin_p]).
        assert (Hcand_tt : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmEq TyN1 (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))) (zc_B (TmVar 2) (TmSnd (TmVar 0))))).
        { assert (H1 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
            (FmEq TyN1
              (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
              (TmCase TmTT (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))).
          { eapply (ND_EqE _ _ _ _ TyTwo (TmFst (TmVar 0)) TmTT
              (FmEq TyN1
                (tm_shift (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
                (TmCase (TmVar 0)
                  (TmSucc (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))
                  (tm_shift (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))))));
              [solve_wf | apply ND_Hyp; [reflexivity | exact HwfDtt | simpl; left; reflexivity] | exact H_cand_cons]. }
          assert (H2 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
            (FmEq TyN1
              (TmCase TmTT (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (zc_B (TmVar 2) (TmSnd (TmVar 0))))).
          { apply ND_Ax; [exact HwfDtt |].
            apply (Ax_D3_BetaR Intuitionistic [TyProd TyTwo TyW2; TyW2; TyW2] TyOne TyOne TyN1 TmUnit
              (TmSucc (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0)))))
              (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))); solve_ht. }
          eapply ipv_eq_trans; [exact H1 | exact H2]. }
        assert (Hle_a : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmVar 0))) (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))
          by (apply le_add_l_nd; [reflexivity | exact HwfDtt | solve_ht | solve_ht]).
        assert (Hle_s1 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))
                          (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
          by (apply n_sub_succ_n_nd; [exact HwfDtt | solve_ht]).
        assert (Hle_s2 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))
                          (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))
          by (apply n_sub_succ_n_nd; [exact HwfDtt | solve_ht]).
        assert (Hle_s3 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))
                          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))))
          by (apply n_sub_succ_n_nd; [exact HwfDtt | solve_ht]).
        assert (Hle_t_s1 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmVar 0))) (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDtt |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hle_a | exact Hle_s1]]. }
        assert (Hle_t_s2 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmVar 0))) (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDtt |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hle_t_s1 | exact Hle_s2]]. }
        assert (Hle_t_s3 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmVar 0))) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDtt |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hle_t_s2 | exact Hle_s3]]. }
        assert (Hle_rec_s3 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2] (FmEq TyTwo (TmFst (TmVar 0)) TmTT :: D)
          (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0))))
                          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
        { eapply ND_ImpE; [apply ND_Ax; [exact HwfDtt |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact H_rec_le | exact Hle_t_s3]]. }
        eapply (ND_EqE _ _ _ _ TyN1
          (TmNorm (zc_B (TmVar 2) (TmSnd (TmVar 0))))
          (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0))))
          (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (tm_shift (TmVar 1)))));
          [solve_wf | |].
        { eapply (ND_EqE _ _ _ _ TyN1
            (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
            (zc_B (TmVar 2) (TmSnd (TmVar 0)))
            (FmEq TyN1 (TmNorm (TmVar 0))
              (TmNorm (tm_shift (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))))));
            [solve_wf | exact Hcand_tt | apply ND_EqI; [exact HwfDtt | solve_ht]]. }
        eapply (ND_EqE _ _ _ _ TyN1
          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
          (TmNorm (TmVar 1))
          (FmSub TyN1 TyN1 (TmNorm (tm_shift (zc_B (TmVar 2) (TmSnd (TmVar 0))))) (TmVar 0)));
          [solve_wf | exact H_norm_cons_x | exact Hle_rec_s3]. }
    assert (Hcand_le_x : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2]
      (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
             (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)])
      (FmSub TyN1 TyN1 (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))) (TmNorm (TmVar 1))))
      by (apply Hcand_le_x_gen; [exact HwfD2c | simpl; left; reflexivity | simpl; right; left; reflexivity]).
    assert (Hx_le_b : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2]
      (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
             (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)])
      (FmSub TyW2 TyW2 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HwfD2c | simpl; do 2 right; left; reflexivity]).
    assert (Hnorm_x_le_b : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2]
      (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
             (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)])
      (FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 2)))).
    { eapply ND_ImpE; [apply ND_Ax; [exact HwfD2c |]; apply Ax_S5_NormMono; solve_ht | exact Hx_le_b]. }
    assert (Hcand_le_b : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2]
      (FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
             (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)])
      (FmSub TyN1 TyN1 (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))) (TmNorm (TmVar 2)))).
    { eapply ND_ImpE; [apply ND_Ax; [exact HwfD2c |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Hcand_le_x | exact Hnorm_x_le_b]]. }
    apply ND_AndI; [exact Hcand_le_b |].
    apply ND_ImpI; [unfold zc_Psi, zc_Phi; solve_wf |].
    assert (HwfD3c : Forall (wf_fm [TyProd TyTwo TyW2; TyW2; TyW2])
      (FmEq TyN1 (zc_B (TmVar 2) (TmVar 1)) (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
       :: FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)]))
      by (unfold zc_Psi, zc_Phi; solve_wf).
    assert (Hcand_le_x3 : muIPV_nd [TyProd TyTwo TyW2; TyW2; TyW2]
      (FmEq TyN1 (zc_B (TmVar 2) (TmVar 1)) (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
       :: FmAnd (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1)))
                (FmEq TyW2 (TmVar 1) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
       :: map fm_shift [ind_hyp_ante Intuitionistic TyW2 zc_Psi; FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)])
      (FmSub TyN1 TyN1 (TmNorm (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))) (TmNorm (TmVar 1))))
      by (apply Hcand_le_x_gen; [exact HwfD3c | simpl; right; left; reflexivity | simpl; do 2 right; left; reflexivity]).
    eapply (ND_EqE _ _ _ _ TyN1
      (tm_shift (cobham_cand_out_w (FList TyTwo) TyN1 zero_count_step (TmVar 0)))
      (zc_B (TmVar 2) (TmVar 1))
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift (TmVar 1)))));
      [solve_wf |
       apply nd_eq_sym_ipv; [solve_ht | solve_ht | apply ND_Hyp; [reflexivity | exact HwfD3c | simpl; left; reflexivity]] |
       exact Hcand_le_x3].
Qed.

(* 6. Unfolding lemmas and two-bounds equality *)

Lemma zc_unfold_nil_nd :
  forall G Delta b,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyW2 ->
    muIPV_nd G Delta (FmSub TyW2 TyW2 (TmNil TyTwo) b) ->
    muIPV_nd G Delta (FmEq TyN1 (zc_B b (TmNil TyTwo)) TmZeroN1).
Proof.
  intros G Delta b HwfG HwfD Hb Hle.
  assert (Hcl : muIPV_prv []
    (FmForall TyW2
      (FmImp (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0))
             (FmEq TyN1 (zc_B (TmVar 0) (TmNil TyTwo)) TmZeroN1)))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    assert (Hob : muIPV_prv [TyW2]
      (cobham_step_obligation (FList TyTwo) TyN1 TyW2 (TmVar 0) zero_count_step (TmVar 0) zc_Phi)).
    { apply ipv_to_prv.
      assert (Hw0 : muIPV_nd [TyW2] []
        (FmForall TyW2
          (cobham_step_obligation (FList TyTwo) TyN1 TyW2 (TmVar 0) zero_count_step (TmVar 0) zc_Phi))).
      { apply nd_weaken_closed; [reflexivity | constructor | reflexivity | exact zc_step_obligation_closed]. }
      eapply ND_ForallE in Hw0; [| solve_ht].
      simpl in Hw0. exact Hw0. }
    pose proof (prop_3_7_c_cobham_unfold [TyW2] (FList TyTwo) TyN1 TyW2 TyW2
      (TmVar 0) zero_count_step (TmVar 0) zc_Phi
      eq_refl eq_refl ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)
      ltac:(unfold zc_Phi; solve_wf) ltac:(unfold zc_Phi; solve_d0)
      (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) ltac:(solve_ht) Hob) as Hunf.
    apply ND_ImpI; [solve_wf |].
    assert (Hwf1 : Forall (wf_fm [TyW2]) [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)]) by solve_wf.
    assert (H1 : muIPV_nd [TyW2] [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)]
      (FmEq TyN1 (zc_B (TmVar 0) (TmNil TyTwo))
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) zero_count_step (TmVar 0)))).
    { eapply ND_ImpE.
      - apply (prv_to_ipv [TyW2] _ _ Hwf1 Hunf).
      - apply ND_Hyp; [reflexivity | exact Hwf1 | simpl; left; reflexivity]. }
    assert (H2 : muIPV_nd [TyW2] [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)]
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) zero_count_step (TmVar 0))
        TmZeroN1)).
    { apply cand_nil_nd; [reflexivity | exact Hwf1 | solve_ht | solve_ht]. }
    eapply ipv_eq_trans; [exact H1 | exact H2]. }
  assert (Hw : muIPV_nd G Delta
    (FmForall TyW2
      (FmImp (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0))
             (FmEq TyN1 (zc_B (TmVar 0) (TmNil TyTwo)) TmZeroN1)))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hb].
  simpl in Hw.
  eapply ND_ImpE; [exact Hw | exact Hle].
Qed.

Lemma zc_unfold_cons_nd :
  forall G Delta b h t,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b TyW2 ->
    has_type G h TyTwo ->
    has_type G t TyW2 ->
    muIPV_nd G Delta (FmSub TyW2 TyW2 (TmCons TyTwo h t) b) ->
    muIPV_nd G Delta
      (FmEq TyN1
        (zc_B b (TmCons TyTwo h t))
        (TmCase h (TmSucc (tm_shift (zc_B b t))) (tm_shift (zc_B b t)))).
Proof.
  intros G Delta b h t HwfG HwfD Hb Hh Ht Hle.
  assert (Hcl : muIPV_prv []
    (FmForall TyW2 (FmForall TyW2 (FmForall TyTwo
      (FmImp (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2))
             (FmEq TyN1
               (zc_B (TmVar 2) (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    assert (Hob : muIPV_prv [TyTwo; TyW2; TyW2]
      (cobham_step_obligation (FList TyTwo) TyN1 TyW2 (TmVar 2) zero_count_step (TmVar 2)
        (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0))))).
    { apply ipv_to_prv.
      assert (Hw0 : muIPV_nd [TyTwo; TyW2; TyW2] []
        (FmForall TyW2
          (cobham_step_obligation (FList TyTwo) TyN1 TyW2 (TmVar 0) zero_count_step (TmVar 0) zc_Phi))).
      { apply nd_weaken_closed; [reflexivity | constructor | reflexivity | exact zc_step_obligation_closed]. }
      eapply ND_ForallE in Hw0; [| solve_ht].
      unfold zc_Phi in Hw0. simpl in Hw0. exact Hw0. }
    pose proof (prop_3_7_c_cobham_unfold [TyTwo; TyW2; TyW2] (FList TyTwo) TyN1 TyW2 TyW2
      (TmVar 2) zero_count_step (TmVar 2)
      (FmSub TyN1 TyN1 (TmNorm (zc_B (TmVar 3) (TmVar 0))) (TmNorm (TmVar 0)))
      eq_refl eq_refl ltac:(solve_ht) ltac:(solve_ht) ltac:(solve_ht)
      ltac:(solve_wf) ltac:(solve_d0)
      (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) ltac:(solve_ht) Hob) as Hunf.
    apply ND_ImpI; [solve_wf |].
    assert (Hwf0 : Forall (wf_fm [TyTwo; TyW2; TyW2]) [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2)]) by solve_wf.
    assert (H1 : muIPV_nd [TyTwo; TyW2; TyW2] [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2)]
      (FmEq TyN1 (zc_B (TmVar 2) (TmCons TyTwo (TmVar 0) (TmVar 1)))
        (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2)))).
    { eapply ND_ImpE.
      - apply (prv_to_ipv [TyTwo; TyW2; TyW2] _ _ Hwf0 Hunf).
      - apply ND_Hyp; [reflexivity | exact Hwf0 | simpl; left; reflexivity]. }
    assert (H2 : muIPV_nd [TyTwo; TyW2; TyW2] [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2)]
      (FmEq TyN1
        (iter_step_cand (FList TyTwo) TyN1 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 0) (TmVar 1))) zero_count_step (TmVar 2))
        (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))).
    { apply cand_cons_nd; [reflexivity | exact Hwf0 | solve_ht | solve_ht | solve_ht]. }
    eapply ipv_eq_trans; [exact H1 | exact H2]. }
  assert (Hw : muIPV_nd G Delta
    (FmForall TyW2 (FmForall TyW2 (FmForall TyTwo
      (FmImp (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 2))
             (FmEq TyN1
               (zc_B (TmVar 2) (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCase (TmVar 0) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 1)))) (tm_shift (zc_B (TmVar 2) (TmVar 1)))))))))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hw; [| exact Hb].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Ht].
  simpl in Hw.
  eapply ND_ForallE in Hw; [| exact Hh].
  simpl in Hw.
  eapply ND_ImpE; [exact Hw | exact Hle].
Qed.

Definition zc_eq_inv_fm : fm :=
  FmImp
    (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
    (FmEq TyN1 (zc_B (TmVar 1) (TmVar 0)) (zc_B (TmVar 2) (TmVar 0))).

Lemma zc_two_bounds_eq_nd :
  forall G Delta b1 b2 w,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    has_type G b1 TyW2 ->
    has_type G b2 TyW2 ->
    has_type G w TyW2 ->
    muIPV_nd G Delta (FmSub TyW2 TyW2 w b1) ->
    muIPV_nd G Delta (FmSub TyW2 TyW2 w b2) ->
    muIPV_nd G Delta (FmEq TyN1 (zc_B b1 w) (zc_B b2 w)).
Proof.
  intros G Delta b1 b2 w HwfG HwfD Hb1 Hb2 Hw Hle1 Hle2.
  assert (Hcl : muIPV_prv [] (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 zc_eq_inv_fm)))).
  { apply ipv_to_prv.
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    apply ND_ForallI; [reflexivity | reflexivity | constructor |].
    pose proof (lemma_3_8_b_list_ind [TyW2; TyW2] TyTwo zc_eq_inv_fm eq_refl
      ltac:(unfold zc_eq_inv_fm; solve_wf) ltac:(unfold zc_eq_inv_fm; solve_d0)) as Hind.
    unfold list_ind_fm in Hind.
    apply (prv_to_ipv [TyW2; TyW2] [] _ (Forall_nil _)).
    eapply ND_ImpE.
    - apply (prv_to_ipv [TyW2; TyW2] [] _ (Forall_nil _) Hind).
    - apply ND_AndI.
      + unfold zc_eq_inv_fm; simpl. apply ND_ImpI; [solve_wf |].
        assert (Hwf0 : Forall (wf_fm [TyW2; TyW2])
          [FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)) (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 1))]) by solve_wf.
        assert (H1 : muIPV_nd [TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)) (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 1))]
          (FmEq TyN1 (zc_B (TmVar 0) (TmNil TyTwo)) TmZeroN1)).
        { apply zc_unfold_nil_nd; [reflexivity | exact Hwf0 | solve_ht |].
          eapply ND_AndE1. apply ND_Hyp; [reflexivity | exact Hwf0 | simpl; left; reflexivity]. }
        assert (H2 : muIPV_nd [TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)) (FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 1))]
          (FmEq TyN1 (zc_B (TmVar 1) (TmNil TyTwo)) TmZeroN1)).
        { apply zc_unfold_nil_nd; [reflexivity | exact Hwf0 | solve_ht |].
          eapply ND_AndE2. apply ND_Hyp; [reflexivity | exact Hwf0 | simpl; left; reflexivity]. }
        eapply ipv_eq_trans; [exact H1 |].
        apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact H2].
      + unfold list_ind_step_fm.
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ForallI; [reflexivity | reflexivity | constructor |].
        apply ND_ImpI; [unfold zc_eq_inv_fm; solve_wf |].
        unfold zc_eq_inv_fm; simpl. apply ND_ImpI; [solve_wf |].
        assert (Hwfs : Forall (wf_fm [TyW2; TyTwo; TyW2; TyW2])
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))])
          by solve_wf.
        assert (Hcons1 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)))
          by (eapply ND_AndE1; apply ND_Hyp; [reflexivity | exact Hwfs | simpl; left; reflexivity]).
        assert (Hcons2 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3)))
          by (eapply ND_AndE2; apply ND_Hyp; [reflexivity | exact Hwfs | simpl; left; reflexivity]).
        assert (Htail : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmSub TyW2 TyW2 (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 0))))
          by (apply sub_cons_tail_nd; [reflexivity | exact Hwfs | solve_ht | solve_ht]).
        assert (Ht1 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2))).
        { eapply ND_ImpE; [apply ND_Ax; [exact Hwfs |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Htail | exact Hcons1]]. }
        assert (Ht2 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3))).
        { eapply ND_ImpE; [apply ND_Ax; [exact Hwfs |]; eapply Ax_S5_Trans; solve_ht | apply ND_AndI; [exact Htail | exact Hcons2]]. }
        assert (Heq_t : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))).
        { eapply ND_ImpE.
          - apply ND_Hyp; [reflexivity | exact Hwfs | simpl; right; left; reflexivity].
          - apply ND_AndI; [exact Ht1 | exact Ht2]. }
        assert (Hu1 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmEq TyN1 (zc_B (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)))
            (TmCase (TmVar 1) (TmSucc (tm_shift (zc_B (TmVar 2) (TmVar 0)))) (tm_shift (zc_B (TmVar 2) (TmVar 0)))))).
        { apply zc_unfold_cons_nd; [reflexivity | exact Hwfs | solve_ht | solve_ht | solve_ht | exact Hcons1]. }
        assert (Hu2 : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmEq TyN1 (zc_B (TmVar 3) (TmCons TyTwo (TmVar 1) (TmVar 0)))
            (TmCase (TmVar 1) (TmSucc (tm_shift (zc_B (TmVar 3) (TmVar 0)))) (tm_shift (zc_B (TmVar 3) (TmVar 0)))))).
        { apply zc_unfold_cons_nd; [reflexivity | exact Hwfs | solve_ht | solve_ht | solve_ht | exact Hcons2]. }
        assert (Hu1_rew : muIPV_nd [TyW2; TyTwo; TyW2; TyW2]
          [FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2))
                 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 3));
           FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)) (FmSub TyW2 TyW2 (TmVar 0) (TmVar 3)))
                 (FmEq TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0)))]
          (FmEq TyN1 (zc_B (TmVar 2) (TmCons TyTwo (TmVar 1) (TmVar 0)))
            (TmCase (TmVar 1) (TmSucc (tm_shift (zc_B (TmVar 3) (TmVar 0)))) (tm_shift (zc_B (TmVar 3) (TmVar 0)))))).
        { eapply (ND_EqE _ _ _ _ TyN1 (zc_B (TmVar 2) (TmVar 0)) (zc_B (TmVar 3) (TmVar 0))
            (FmEq TyN1 (zc_B (TmVar 3) (TmCons TyTwo (TmVar 2) (TmVar 1)))
                       (TmCase (TmVar 2) (TmSucc (TmVar 1)) (TmVar 1))));
            [solve_wf | exact Heq_t | exact Hu1]. }
        eapply ipv_eq_trans; [exact Hu1_rew |].
        apply nd_eq_sym_ipv; [solve_ht | solve_ht | exact Hu2]. }
  assert (Hweak : muIPV_nd G Delta (FmForall TyW2 (FmForall TyW2 (FmForall TyW2 zc_eq_inv_fm)))).
  { apply nd_weaken_closed; [exact HwfG | exact HwfD | reflexivity | exact Hcl]. }
  eapply ND_ForallE in Hweak; [| exact Hb2].
  simpl in Hweak.
  eapply ND_ForallE in Hweak; [| exact Hb1].
  simpl in Hweak.
  eapply ND_ForallE in Hweak; [| exact Hw].
  unfold zc_eq_inv_fm in Hweak. simpl in Hweak.
  eapply ND_ImpE; [exact Hweak | apply ND_AndI; [exact Hle1 | exact Hle2]].
Qed.

(* 7. Required exported theorems *)

Definition zero_count_nil :
  fp_prv __fp_ipv [] (FmEq TyN1 (zero_count (TmNil TyTwo)) TmZeroN1).
Proof.
  apply ipv_to_prv.
  apply (zc_unfold_nil_nd [] [] (TmNil TyTwo)); [reflexivity | constructor | solve_ht |].
  apply sub_refl_nd; [reflexivity | constructor | solve_ht].
Qed.

Definition zero_count_cons :
  fp_prv __fp_ipv [TyTwo; TyW2]
    (FmEq TyN1
      (zero_count (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0) (TmSucc (tm_shift (zero_count (TmVar 1)))) (tm_shift (zero_count (TmVar 1))))).
Proof.
  apply ipv_to_prv.
  assert (Hunf : muIPV_nd [TyTwo; TyW2] []
    (FmEq TyN1
      (zero_count (TmCons TyTwo (TmVar 0) (TmVar 1)))
      (TmCase (TmVar 0)
        (TmSucc (tm_shift (zc_B (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1))))
        (tm_shift (zc_B (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)))))).
  { apply zc_unfold_cons_nd; [reflexivity | constructor | solve_ht | solve_ht | solve_ht |].
    apply sub_refl_nd; [reflexivity | constructor | solve_ht]. }
  assert (Hbe : muIPV_nd [TyTwo; TyW2] []
    (FmEq TyN1 (zc_B (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)) (zero_count (TmVar 1)))).
  { apply zc_two_bounds_eq_nd; [reflexivity | constructor | solve_ht | solve_ht | solve_ht | |].
    - apply sub_cons_tail_nd; [reflexivity | constructor | solve_ht | solve_ht].
    - apply sub_refl_nd; [reflexivity | constructor | solve_ht]. }
  eapply (ND_EqE _ _ _ _ TyN1 (zc_B (TmCons TyTwo (TmVar 0) (TmVar 1)) (TmVar 1)) (zero_count (TmVar 1))
    (FmEq TyN1 (zero_count (TmCons TyTwo (TmVar 1) (TmVar 2)))
      (TmCase (TmVar 1) (TmSucc (TmVar 1)) (TmVar 1))));
    [solve_wf | exact Hbe | exact Hunf].
Qed.
