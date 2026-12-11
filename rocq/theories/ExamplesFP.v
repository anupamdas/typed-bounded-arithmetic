(** * Section 4 (Part I): Worked Examples, Remark 4.6, and Combinator Engines

    Mechanises Section 4 (Examples 4.1–4.3, Remark 4.6, and combinator engines)
    of the manuscript (100% axiom-free):
    - Example 4.1: Ordered commutative semiring laws for [\otimes] and constructive
      discrete linearity / trichotomy [(m \sqsubseteq n) \lor (\mathsf{S}(n) \sqsubseteq m)] on [\mathsf{N}_1]
    - Remark 4.6: Automatic unconditional [\beta]-unfolding for [\mu]-free return sorts
      and complete boolean algebra on [\mathsf{2}]
    - Functorial laws of [\mathsf{map}] ([\mathsf{map\_comp\_nd}], [\mathsf{map\_subst\_closed\_nd}]),
      [\mathsf{TmListCata}], monotone-bound [\mathsf{TmIter}] engine, and Example 4.2:
      Parametric list concatenation [\mathsf{app}_\tau] (with associativity) and
      involutive reversal [\mathsf{rev}_\tau]
    - Example 4.3: Dyadic bijection [[\mathsf{W}_2] \cong \mathbb{N}], dyadic successor,
      predecessor, and Buss's smash [#].
    (Lemma 4.4, Theorem 4.5, and Example 4.7 continue in [SerializationFP.v].) *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory.

(** ** Part 1: Proof-Engineering Tactics, Helpers, andUniversal Norm Positivity *)

Lemma is_closed_Prod : forall a b,
  is_closed a = true -> is_closed b = true -> is_closed (TyProd a b) = true.
Proof. intros a b Ha Hb; unfold is_closed in *; simpl; rewrite Ha, Hb; reflexivity. Qed.

Lemma is_closed_Sum : forall a b,
  is_closed a = true -> is_closed b = true -> is_closed (TySum a b) = true.
Proof. intros a b Ha Hb; unfold is_closed in *; simpl; rewrite Ha, Hb; reflexivity. Qed.

Ltac solve_closed :=
  repeat (reflexivity || assumption ||
          lazymatch goal with
          | |- is_closed ?s = true =>
              tryif is_evar s then fail else
              lazymatch s with
              | TyProd _ _ => apply is_closed_Prod
              | TySum _ _ => apply is_closed_Sum
              | TyList _ => apply is_closed_TyList
              | TyRose _ => apply is_closed_TyRose
              end
          end).

Ltac solve_ctx :=
  repeat (reflexivity || assumption ||
          lazymatch goal with
          | |- wf_ctx ?G = true =>
              tryif is_evar G then fail else (apply wf_ctx_cons; [solve_closed |])
          end).

Ltac solve_d0 :=
  repeat (assumption ||
          apply D0_Bot || apply D0_Top || apply D0_Eq || apply D0_Sub ||
          apply D0_And || apply D0_Or || apply D0_Imp ||
          apply D0_BForallSub || apply D0_BExistsSub ||
          apply D0_BForallStrictSub || apply D0_BExistsStrictSub).

Lemma ipv_iff_intro : forall G Delta phi psi,
  wf_fm G phi ->
  wf_fm G psi ->
  muIPV_nd G (phi :: Delta) psi ->
  muIPV_nd G (psi :: Delta) phi ->
  muIPV_nd G Delta (FmIff phi psi).
Proof.
  intros G Delta phi psi Hphi Hpsi H1 H2.
  exact (nd_iff_intro Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) G Delta phi psi Hphi Hpsi H1 H2).
Qed.

Lemma ipv_sub_trans : forall G Delta s1 s2 s3 t1 t2 t3,
  muIPV_nd G Delta (FmSub s1 s2 t1 t2) ->
  muIPV_nd G Delta (FmSub s2 s3 t2 t3) ->
  muIPV_nd G Delta (FmSub s1 s3 t1 t3).
Proof.
  intros G Delta s1 s2 s3 t1 t2 t3 H12 H23.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [HDel Hwf12]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H23) as [_ [_ Hwf23]].
  inversion Hwf12; inversion Hwf23; subst.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G s1 s2 s3 t1 t2 t3); assumption]
    | apply ND_AndI; [exact H12 | exact H23] ].
Qed.

Lemma ipv_norm_mono : forall G Delta s1 s2 t1 t2,
  muIPV_nd G Delta (FmSub s1 s2 t1 t2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t1) (TmNorm t2)).
Proof.
  intros G Delta s1 s2 t1 t2 H12.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [HDel Hwf12]].
  inversion Hwf12; subst.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_NormMono Intuitionistic G s1 s2 t1 t2); assumption]
    | exact H12 ].
Qed.

Lemma ipv_inst4 : forall G Delta s0 s1 s2 s3 a b c d phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  has_type G c s2 ->
  has_type G d s3 ->
  muIPV_prv [s0; s1; s2; s3] phi ->
  muIPV_nd G Delta (fm_subst (scons a (scons b (scons c (scons d TmVar)))) phi).
Proof.
  intros G Delta s0 s1 s2 s3 a b c d phi HDel Ha Hb Hc Hd Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2; s3] G
           (scons a (scons b (scons c (scons d TmVar)))) phi Hprv Hctx).
  intros [| [| [| [| [|x]]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Lemma list_ind_apply : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
  muIPV_nd (TyList tau :: tau :: G) [fm_ren (up_ren S) phi]
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Htau Hphi HD0 Hbase Hstep.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  unfold wf_ctx in HctxL; simpl in HctxL; apply andb_true_iff in HctxL as [_ Hctx].
  apply ipv_to_prv.
  assert (Hind : muIPV_nd G [] (list_ind_fm tau phi))
    by (apply prv_to_ipv; [constructor | apply lemma_3_8_b_list_ind; auto]).
  assert (HwIH : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    apply ND_ForallI; [exact Htau | exact Hctx | constructor |].
    apply ND_ForallI; [exact HcL | solve_ctx | constructor |].
    simpl; apply ND_ImpI; [exact HwIH | exact Hstep]. }
  assert (Hall1 : muIPV_nd (TyList tau :: G) [] (fm_shift (FmForall (TyList tau) phi)))
    by (apply prv_to_ipv; [constructor | apply H_Weak; [exact HcL | apply ipv_to_prv; exact Hall]]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList tau :: G) 0 (TyList tau) (wf_fm_wf_ctx _ _ Hphi) eq_refl) Hall1) as Hinst.
  change (muIPV_nd (TyList tau :: G) [] (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi))) in Hinst.
  replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hinst; [exact Hinst |].
  symmetry; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

Lemma ipv_succ_mono : forall G Delta m n,
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) (TmSucc n)).
Proof.
  intros G Delta m n Hmn.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hmn) as [_ [HDel Hwf]].
  inversion Hwf; subst.
  eapply ND_ImpE; [apply succ_sub_mono_nd; assumption | exact Hmn].
Qed.

Lemma zero_le_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0))).
  - apply WF_Sub; [apply has_type_ZeroN1; reflexivity | apply T_Var; reflexivity].
  - apply D0_Sub.
  - change (fm_subst0 TmZeroN1 (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)))
      with (FmSub TyN1 TyN1 TmZeroN1 TmZeroN1).
    apply sub_refl_nd; [reflexivity | constructor | apply has_type_ZeroN1; reflexivity].
  - change (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i)))
                     (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)))
      with (FmSub TyN1 TyN1 TmZeroN1 (TmSucc (TmVar 0))).
    assert (Hm : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (HD : Forall (wf_fm [TyN1]) [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)])
      by (constructor; [apply WF_Sub; [apply has_type_ZeroN1; reflexivity | exact Hm] | constructor]).
    eapply ipv_sub_trans;
      [ apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]
      | apply n_sub_succ_n_nd; [exact HD | exact Hm] ].
Qed.

Lemma ipv_zero_le_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 m).
Proof.
  intros G Delta m HDel Hm.
  pose proof (ipv_inst1 G Delta TyN1 m _ HDel Hm zero_le_prv) as H.
  change (fm_subst (scons m TmVar) (FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)))
    with (FmSub TyN1 TyN1 TmZeroN1 m) in H.
  exact H.
Qed.

(** Every value of any closed sort has positive constructor norm: [\mathsf{S}(0_{\mathsf{N}_1}) \sqsubseteq \|x\|_\sigma]. *)
Lemma norm_pos_nd : forall sigma G Delta x,
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm x)).
Proof.
  intros sigma G Delta x HDel Hx.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  pose proof (has_type_closed _ _ _ Hx) as Hsig.
  assert (H1 : has_type G (TmSucc TmZeroN1) TyN1)
    by (apply has_type_Succ, has_type_ZeroN1; exact Hctx).
  destruct sigma as [| | i | s1 s2 | s1 s2 | F].
  - apply ND_BotE; [apply WF_Sub; [exact H1 | eapply T_Norm; exact Hx] |].
    apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G x Hx)].
  - assert (Hu : muIPV_nd G Delta (FmEq TyOne x TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G x Hx)]).
    assert (Hf_n : has_type (TyOne :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyOne TyN1 (TmNorm (TmVar 0)) x TmUnit Hf_n Hu) as Hn1.
    unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2]
      | apply sub_refl_nd; [reflexivity | exact HDel | exact H1] ].
  - simpl in Hsig; discriminate.
  - unfold is_closed in Hsig; cbn [wf_ty] in Hsig; apply andb_true_iff in Hsig as [Hs1 Hs2].
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub s1 (TySum s1 s2) x
                             (FmEq (TySum s1 s2) (tm_shift x) (TmInl s1 s2 (TmVar 0))))
                           (FmBExistsSub s2 (TySum s1 s2) x
                             (FmEq (TySum s1 s2) (tm_shift x) (TmInr s1 s2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G s1 s2 x Hx)]).
    assert (HwGoal : wf_fm G (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm x)))
      by (apply WF_Sub; [exact H1 | eapply T_Norm; exact Hx]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub s1 (TySum s1 s2) x
                    (FmEq (TySum s1 s2) (tm_shift x) (TmInl s1 s2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact Hs1 | exact Hx | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact Hs2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) s1 (TySum s1 s2) x
                (FmEq (TySum s1 s2) (tm_shift x) (TmInl s1 s2 (TmVar 0))) _);
        [exact HwGoal | exact Hx | apply nd_hyp0; auto |].
      set (G1 := s1 :: G).
      set (D1 := FmSub s1 (TySum s1 s2) (TmVar 0) (tm_shift x)
                 :: FmEq (TySum s1 s2) (tm_shift x) (TmInl s1 s2 (TmVar 0))
                 :: map fm_shift (ExL :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) s1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx1 : has_type G1 (tm_shift x) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hx1 | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact Hs1 | constructor; auto]. }
      assert (Heq : muIPV_nd G1 D1 (FmEq (TySum s1 s2) (tm_shift x) (TmInl s1 s2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_n : has_type (TySum s1 s2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hn1.
      unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hn2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInl s1 s2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inl Intuitionistic G1 s1 s2 (TmVar 0) Hs2 Hu0)]).
      change (fm_shift (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm x)))
        with (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm (tm_shift x))).
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
      apply ipv_succ_mono, ipv_zero_le_nd; [exact HD1 | eapply T_Norm; exact Hu0].
    + set (ExR := FmBExistsSub s2 (TySum s1 s2) x
                    (FmEq (TySum s1 s2) (tm_shift x) (TmInr s1 s2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact Hs2 | exact Hx | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact Hs1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) s2 (TySum s1 s2) x
                (FmEq (TySum s1 s2) (tm_shift x) (TmInr s1 s2 (TmVar 0))) _);
        [exact HwGoal | exact Hx | apply nd_hyp0; auto |].
      set (G1 := s2 :: G).
      set (D1 := FmSub s2 (TySum s1 s2) (TmVar 0) (tm_shift x)
                 :: FmEq (TySum s1 s2) (tm_shift x) (TmInr s1 s2 (TmVar 0))
                 :: map fm_shift (ExR :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) s2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx1 : has_type G1 (tm_shift x) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hx1 | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact Hs2 | constructor; auto]. }
      assert (Heq : muIPV_nd G1 D1 (FmEq (TySum s1 s2) (tm_shift x) (TmInr s1 s2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_n : has_type (TySum s1 s2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hn1.
      unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hn2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInr s1 s2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inr Intuitionistic G1 s1 s2 (TmVar 0) Hs1 Hu0)]).
      change (fm_shift (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm x)))
        with (FmSub TyN1 TyN1 (TmSucc TmZeroN1) (TmNorm (tm_shift x))).
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
      apply ipv_succ_mono, ipv_zero_le_nd; [exact HD1 | eapply T_Norm; exact Hu0].
  - unfold is_closed in Hsig; cbn [wf_ty] in Hsig; apply andb_true_iff in Hsig as [Hs1 Hs2].
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) x (TmPair (TmFst x) (TmSnd x))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 x Hx)]).
    assert (Hf_n : has_type (TyProd s1 s2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyProd s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heta) as Hn1.
    unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta
                    (FmEq TyN1 (TmNorm (TmPair (TmFst x) (TmSnd x)))
                               (TmSucc (TmAdd (TmNorm (TmFst x)) (TmNorm (TmSnd x))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 _ _ (T_Fst _ _ _ _ Hx) (T_Snd _ _ _ _ Hx))]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
    set (sum_n := TmAdd (TmNorm (TmFst x)) (TmNorm (TmSnd x))).
    assert (Hsum : has_type G sum_n TyN1)
      by (apply T_Add; [eapply T_Norm; eapply T_Fst; exact Hx | eapply T_Norm; eapply T_Snd; exact Hx]).
    apply ipv_succ_mono, ipv_zero_le_nd; [exact HDel | exact Hsum].
  - assert (Heta : muIPV_nd G Delta (FmEq (TyMu F) (TmIn F (TmOut x)) x))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Eta Intuitionistic G F x Hx)]).
    assert (Hf_n : has_type (TyMu F :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyMu F) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heta) as Hn1.
    unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmIn F (TmOut x))) (TmSucc (TmNorm (TmOut x)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G F (TmOut x) Hsig (T_Out _ F _ Hx))]).
    eapply ipv_sub_eq_r; [eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hn2 | exact Hn1] |].
    apply ipv_succ_mono, ipv_zero_le_nd; [exact HDel | eapply T_Norm; apply T_Out; exact Hx].
Qed.

(** ** Part 2: Example 4.1 — Tally Multiplication Semiring Laws and Constructive Trichotomy *)

Lemma ipv_add_cong_nd : forall G Delta m1 m2 n1 n2,
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 n1 n2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m1 n1) (TmAdd m2 n2)).
Proof.
  intros G Delta m1 m2 n1 n2 Hm Hn.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hm) as [Hctx [_ Hwm]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hn) as [_ [_ Hwn]].
  inversion Hwm; inversion Hwn; subst.
  assert (Hf1 : has_type (TyN1 :: G) (TmAdd (TmVar 0) (tm_shift n1)) TyN1)
    by (apply T_Add; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift n1)) m1 m2 Hf1 Hm) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmAdd (tm_shift m2) (TmVar 0)) TyN1)
    by (apply T_Add; [apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift m2) (TmVar 0)) n1 n2 Hf2 Hn) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Lemma ipv_mul_cong_nd : forall G Delta m1 m2 n1 n2,
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 n1 n2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmMul m1 n1) (TmMul m2 n2)).
Proof.
  intros G Delta m1 m2 n1 n2 Hm Hn.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hm) as [Hctx [_ Hwm]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hn) as [_ [_ Hwn]].
  inversion Hwm; inversion Hwn; subst.
  assert (Hf1 : has_type (TyN1 :: G) (TmMul (TmVar 0) (tm_shift n1)) TyN1)
    by (apply T_Mul; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (TmVar 0) (tm_shift n1)) m1 m2 Hf1 Hm) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (TyN1 :: G) (TmMul (tm_shift m2) (TmVar 0)) TyN1)
    by (apply T_Mul; [apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmMul (tm_shift m2) (TmVar 0)) n1 n2 Hf2 Hn) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Lemma ipv_succ_cong_nd : forall G Delta m1 m2,
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m1) (TmSucc m2)).
Proof.
  intros G Delta m1 m2 Hm.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hm) as [Hctx _].
  assert (Hf : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) m1 m2 Hf Hm) as Hc.
  unfold tm_subst0 in Hc; simpl in Hc; exact Hc.
Qed.

(** [m \otimes 0_{\mathsf{N}_1} = 0_{\mathsf{N}_1}] *)
Theorem mul_zero_r_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1)).
  - apply WF_Eq; [apply T_Mul; [apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity] | apply has_type_ZeroN1; reflexivity].
  - solve_d0.
  - unfold fm_subst0; simpl.
    apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [] TmZeroN1 (has_type_ZeroN1 [] eq_refl))].
  - simpl.
    set (G1 := [TyN1]).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H0 : has_type G1 TmZeroN1 TyN1) by (apply has_type_ZeroN1; reflexivity).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Mul; auto | exact H0] | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) TmZeroN1) TmZeroN1))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hs : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) TmZeroN1)
                                           (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 (TmVar 0) TmZeroN1 Hm H0)]).
    assert (Ha0 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) TmZeroN1))
                                            (TmMul (TmVar 0) TmZeroN1)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddZero Intuitionistic G1 _ (T_Mul _ _ _ Hm H0))]).
    eapply ipv_eq_trans; [exact Hs | eapply ipv_eq_trans; [exact Ha0 | exact HIH]].
Qed.

(** [m \otimes \mathsf{S}(n) = m \oplus (m \otimes n)] *)
Theorem mul_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
               (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                      (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))).
  - apply WF_Eq;
      [ apply T_Mul; [apply T_Var; reflexivity | apply has_type_Succ, T_Var; reflexivity]
      | apply T_Add; [apply T_Var; reflexivity | apply T_Mul; apply T_Var; reflexivity] ].
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (Hn : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hm1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmSucc (TmVar 0))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ (has_type_Succ _ _ Hn))]).
    assert (Hm2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ Hn)]).
    assert (Ha0 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul TmZeroN1 (TmVar 0)))
                                                (TmMul TmZeroN1 (TmVar 0))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ (T_Mul [TyN1] _ _ (has_type_ZeroN1 [TyN1] eq_refl) Hn))]).
    eapply ipv_eq_trans; [exact Hm1 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Ha0 | exact Hm2]].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hsn : has_type G1 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hn).
    assert (Hmn : has_type G1 (TmMul (TmVar 0) (TmVar 1)) TyN1) by (apply T_Mul; auto).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                          (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Mul; auto | apply T_Add; auto] | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmSucc (TmVar 1)))
                                            (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    (* LHS: S m * S n = S n + (m * S n) = S (n + (m + m * n)) *)
    assert (HL1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                                            (TmAdd (TmSucc (TmVar 1)) (TmMul (TmVar 0) (TmSucc (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hsn)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 Hsn) HIH) as HL2.
    assert (HL3 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 1)) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hn (T_Add _ _ _ Hm Hmn))]).
    (* RHS: S m + (S m * n) = S (m + (n + m * n)) *)
    assert (HR1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                                            (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hn)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 (has_type_Succ _ _ Hm)) HR1) as HR2.
    assert (HR3 : muIPV_nd G1 D1
                    (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1))))
                               (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm (T_Add _ _ _ Hn Hmn))]).
    (* Now show n + (m + m*n) = m + (n + m*n) via add_assoc and add_comm *)
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmVar 0) (TmMul (TmVar 0) (TmVar 1))
                  _ HD1 Hn Hm Hmn add_assoc_prv) as Hassoc1.
    cbn [fm_subst tm_subst scons] in Hassoc1.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 0) (TmVar 1) (TmMul (TmVar 0) (TmVar 1))
                  _ HD1 Hm Hn Hmn add_assoc_prv) as Hassoc2.
    cbn [fm_subst tm_subst scons] in Hassoc2.
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 Hn Hm add_comm_prv) as Hcomm.
    cbn [fm_subst tm_subst scons] in Hcomm.
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ Hcomm (ND_EqI _ _ _ _ _ _ HD1 Hmn)) as Hcomm_mn.
    assert (Hmid : muIPV_nd G1 D1
                     (FmEq TyN1 (TmAdd (TmVar 1) (TmAdd (TmVar 0) (TmMul (TmVar 0) (TmVar 1))))
                                (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))).
    { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hassoc1 |].
      eapply ipv_eq_trans; [exact Hcomm_mn | exact Hassoc2]. }
    eapply ipv_eq_trans; [exact HL1 |].
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans; [apply ipv_succ_cong_nd; exact Hmid |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR2 | exact HR3].
Qed.

(** [m \otimes n = n \otimes m] *)
Theorem mul_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0)))).
  - apply WF_Eq; apply T_Mul; apply T_Var; reflexivity.
  - solve_d0.
  - unfold fm_subst0; simpl.
    assert (Hn : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic [TyN1] _ Hn)]).
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ (Forall_nil _) Hn mul_zero_r_prv) as H2.
    cbn [fm_subst tm_subst scons] in H2.
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    set (D1 := [FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; apply T_Mul; auto | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HL : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                                           (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hn)]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 Hn Hm mul_succ_r_prv) as HR.
    cbn [fm_subst tm_subst scons] in HR.
    eapply ipv_eq_trans; [exact HL |].
    eapply ipv_eq_trans; [apply ipv_add_cong_nd; [apply ND_EqI; auto | exact HIH] |].
    apply ipv_eq_sym; exact HR.
Qed.

(** [(m \oplus n) \otimes k = (m \otimes k) \oplus (n \otimes k)] *)
Theorem mul_distrib_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))))).
  - apply WF_Eq;
      [ apply T_Mul; [apply T_Add; apply T_Var; reflexivity | apply T_Var; reflexivity]
      | apply T_Add; apply T_Mul; apply T_Var; reflexivity ].
  - solve_d0.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (Hn : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hk : has_type G0 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Ha0 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic G0 _ Hn)]).
    pose proof (ipv_mul_cong_nd G0 [] _ _ _ _ Ha0 (ND_EqI _ _ _ _ _ _ (Forall_nil _) Hk)) as HL.
    assert (Hm0 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic G0 _ Hk)]).
    pose proof (ipv_add_cong_nd G0 [] _ _ _ _ Hm0 (ND_EqI _ _ _ _ _ _ (Forall_nil _) (T_Mul _ _ _ Hn Hk))) as HR1.
    assert (HR2 : muIPV_nd G0 [] (FmEq TyN1 (TmAdd TmZeroN1 (TmMul (TmVar 0) (TmVar 1)))
                                            (TmMul (TmVar 0) (TmVar 1))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic G0 _ (T_Mul _ _ _ Hn Hk))]).
    eapply ipv_eq_trans; [exact HL | apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hk : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    assert (Hmk : has_type G1 (TmMul (TmVar 0) (TmVar 2)) TyN1) by (apply T_Mul; auto).
    assert (Hnk : has_type G1 (TmMul (TmVar 1) (TmVar 2)) TyN1) by (apply T_Mul; auto).
    set (D1 := [FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Mul; [apply T_Add; auto | auto] | apply T_Add; auto] | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                                            (TmAdd (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HL1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                                            (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hn)]).
    pose proof (ipv_mul_cong_nd G1 D1 _ _ _ _ HL1 (ND_EqI _ _ _ _ _ _ HD1 Hk)) as HL2.
    assert (HL3 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                                            (TmAdd (TmVar 2) (TmMul (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ (T_Add _ _ _ Hm Hn) Hk)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 Hk) HIH) as HL4.
    assert (HR1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2))
                                            (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hk)]).
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ HR1 (ND_EqI _ _ _ _ _ _ HD1 Hnk)) as HR2.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 2) (TmMul (TmVar 0) (TmVar 2)) (TmMul (TmVar 1) (TmVar 2))
                  _ HD1 Hk Hmk Hnk add_assoc_prv) as Hassoc.
    cbn [fm_subst tm_subst scons] in Hassoc.
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans; [exact HL4 |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hassoc |].
    apply ipv_eq_sym; exact HR2.
Qed.

(** [k \otimes (m \oplus n) = (k \otimes m) \oplus (k \otimes n)] *)
Theorem mul_distrib_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))
               (TmAdd (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  assert (Hk : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hm : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type G (TmVar 2) TyN1) by (apply T_Var; reflexivity).
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))
                _ (Forall_nil _) Hk (T_Add _ _ _ Hm Hn) mul_comm_prv) as Hc1.
  cbn [fm_subst tm_subst scons] in Hc1.
  pose proof (ipv_inst3 G [] TyN1 TyN1 TyN1 (TmVar 1) (TmVar 2) (TmVar 0)
                _ (Forall_nil _) Hm Hn Hk mul_distrib_r_prv) as Hdr.
  cbn [fm_subst tm_subst scons] in Hdr.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 1) (TmVar 0) _ (Forall_nil _) Hm Hk mul_comm_prv) as Hcm.
  pose proof (ipv_inst2 G [] TyN1 TyN1 (TmVar 2) (TmVar 0) _ (Forall_nil _) Hn Hk mul_comm_prv) as Hcn.
  cbn [fm_subst tm_subst scons] in Hcm, Hcn.
  eapply ipv_eq_trans; [exact Hc1 |].
  eapply ipv_eq_trans; [exact Hdr |].
  apply ipv_add_cong_nd; [exact Hcm | exact Hcn].
Qed.

(** [(k \otimes m) \otimes n = k \otimes (m \otimes n)] *)
Theorem mul_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))).
  - apply WF_Eq; apply T_Mul; try apply T_Mul; apply T_Var; reflexivity.
  - solve_d0.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (Hm : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G0 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (H1 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic G0 _ Hm)]).
    pose proof (ipv_mul_cong_nd G0 [] _ _ _ _ H1 (ND_EqI _ _ _ _ _ _ (Forall_nil _) Hn)) as HL1.
    assert (HL2 : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmVar 1)) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic G0 _ Hn)]).
    assert (HR : muIPV_nd G0 [] (FmEq TyN1 (TmMul TmZeroN1 (TmMul (TmVar 0) (TmVar 1))) TmZeroN1))
      by (apply ND_Ax; [constructor | apply (Ax_N1_MulZero Intuitionistic G0 _ (T_Mul _ _ _ Hm Hn))]).
    eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | apply ipv_eq_sym; exact HR]].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (D1 := [FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; apply T_Mul; try apply T_Mul; auto | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmMul (TmVar 0) (TmVar 1)) (TmVar 2))
                                            (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HL1 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                                            (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hk Hm)]).
    pose proof (ipv_mul_cong_nd G1 D1 _ _ _ _ HL1 (ND_EqI _ _ _ _ _ _ HD1 Hn)) as HL2.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmMul (TmVar 0) (TmVar 1)) (TmVar 2)
                  _ HD1 Hm (T_Mul _ _ _ Hk Hm) Hn mul_distrib_r_prv) as HL3.
    cbn [fm_subst tm_subst scons] in HL3.
    pose proof (ipv_add_cong_nd G1 D1 _ _ _ _ (ND_EqI _ _ _ _ _ _ HD1 (T_Mul _ _ _ Hm Hn)) HIH) as HL4.
    assert (HR : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmMul (TmVar 1) (TmVar 2)))
                                           (TmAdd (TmMul (TmVar 1) (TmVar 2)) (TmMul (TmVar 0) (TmMul (TmVar 1) (TmVar 2))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hk (T_Mul _ _ _ Hm Hn))]).
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans; [exact HL4 |].
    apply ipv_eq_sym; exact HR.
Qed.

(** [m \sqsubseteq n \to k \otimes m \sqsubseteq k \otimes n] and [m \otimes k \sqsubseteq n \otimes k] *)
Theorem mul_le_mono_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))))).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; reflexivity | apply WF_Sub; apply T_Mul; apply T_Var; reflexivity].
  - solve_d0.
  - unfold fm_subst0; simpl.
    set (G0 := [TyN1; TyN1]).
    assert (Hm : has_type G0 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G0 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD0 : Forall (wf_fm G0) D0) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (Hz1 : muIPV_nd G0 D0 (FmEq TyN1 (TmMul TmZeroN1 (TmVar 0)) TmZeroN1))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N1_MulZero Intuitionistic G0 _ Hm)]).
    eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; exact Hz1
      | apply ipv_zero_le_nd; [exact HD0 | apply T_Mul; [apply has_type_ZeroN1; reflexivity | exact Hn]] ].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2)))).
    assert (HwIH : wf_fm G1 IHf)
      by (apply WF_Imp; [apply WF_Sub; auto | apply WF_Sub; apply T_Mul; auto]).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [exact HwIH | constructor]]).
    assert (Hmn : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (HIH : muIPV_nd G1 D1 IHf)
      by (apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]).
    pose proof (ND_ImpE _ _ _ _ _ _ HIH Hmn) as Hkm_kn.
    assert (HL : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 1))
                                           (TmAdd (TmVar 1) (TmMul (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hk Hm)]).
    assert (HR : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmVar 2))
                                           (TmAdd (TmVar 2) (TmMul (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hk Hn)]).
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 1) (TmVar 2) (TmMul (TmVar 0) (TmVar 1))
                  _ HD1 Hm Hn (T_Mul _ _ _ Hk Hm) add_le_mono_r_prv) as Ha1.
    cbn [fm_subst tm_subst scons] in Ha1.
    pose proof (ND_ImpE _ _ _ _ _ _ Ha1 Hmn) as Hs1.
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (TmVar 2) (TmMul (TmVar 0) (TmVar 1)) (TmMul (TmVar 0) (TmVar 2))
                  _ HD1 Hn (T_Mul _ _ _ Hk Hm) (T_Mul _ _ _ Hk Hn) add_le_mono_l_prv) as Ha2.
    cbn [fm_subst tm_subst scons] in Ha2.
    pose proof (ND_ImpE _ _ _ _ _ _ Ha2 Hkm_kn) as Hs2.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact HL |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact HR |].
    eapply ipv_sub_trans; [exact Hs1 | exact Hs2].
Qed.

Theorem mul_le_mono_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmMul (TmVar 1) (TmVar 0)) (TmMul (TmVar 2) (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  assert (Hk : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hm : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type G (TmVar 2) TyN1) by (apply T_Var; reflexivity).
  apply ND_ImpI; [apply WF_Sub; auto |].
  set (D := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2)]).
  assert (HD : Forall (wf_fm G) D) by (constructor; [apply WF_Sub; auto | constructor]).
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmVar 0) (TmVar 1) (TmVar 2)
                _ HD Hk Hm Hn mul_le_mono_l_prv) as Hmono.
  cbn [fm_subst tm_subst scons] in Hmono.
  pose proof (ND_ImpE _ _ _ _ _ _ Hmono (ND_Hyp _ _ G _ _ eq_refl HD (or_introl eq_refl))) as Hle.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 0) (TmVar 1) _ HD Hk Hm mul_comm_prv) as Hc1.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 0) (TmVar 2) _ HD Hk Hn mul_comm_prv) as Hc2.
  cbn [fm_subst tm_subst scons] in Hc1, Hc2.
  eapply ipv_sub_eq_l; [exact Hc1 | eapply ipv_sub_eq_r; [exact Hc2 | exact Hle]].
Qed.

(** Helper: case analysis on [n : \mathsf{N}_1] in [\mu\mathsf{IPV}] ([n = 0 \lor \exists n' \sqsubseteq \mathsf{out}(n).\, n = \mathsf{S}(n')]). *)
Lemma n1_cases_nd : forall G Delta n phi,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  wf_fm G phi ->
  muIPV_nd G (FmEq TyN1 n TmZeroN1 :: Delta) phi ->
  muIPV_nd (TyN1 :: G)
    (FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
     :: FmEq TyN1 (tm_shift n) (TmSucc (TmVar 0))
     :: map fm_shift Delta)
    (fm_shift phi) ->
  muIPV_nd G Delta phi.
Proof.
  intros G Delta n phi HDel Hn Hphi Hzero Hsucc.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hout : has_type G (TmOut n) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hn).
  assert (Hexh : muIPV_nd G Delta
                   (FmOr (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut n)
                           (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInl TyOne TyN1 (TmVar 0))))
                         (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut n)
                           (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInr TyOne TyN1 (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyN1 (TmOut n) Hout)]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut n)
                  (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInl TyOne TyN1 (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne (TySum TyOne TyN1) (TmOut n)
              (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInl TyOne TyN1 (TmVar 0))) phi);
      [exact Hphi | exact Hout | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    set (D1 := FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut n))
               :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInl TyOne TyN1 (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn1 : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; auto).
    assert (Hout1 : has_type G1 (TmOut (tm_shift n)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hn1).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; [exact Hu0 | exact Hout1] |].
      constructor; [apply WF_Eq; [exact Hout1 | apply T_Inl; [reflexivity | exact Hu0]] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
    assert (Heq_out : muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1) (TmOut (tm_shift n)) (TmInl TyOne TyN1 (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hu_unit : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf_in1 : has_type (TyOne :: G1) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
      by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyN1 (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) _ _ Hf_in1 Hu_unit) as Hc1.
    unfold tm_subst0 in Hc1; simpl in Hc1.
    assert (Hf_in2 : has_type (unfold_mu FN1 :: G1) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0)) _ _ Hf_in2 Heq_out) as Hc2.
    unfold tm_subst0 in Hc2; simpl in Hc2.
    assert (Heta : muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 (TmOut (tm_shift n))) (tm_shift n)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 FN1 _ Hn1)]).
    assert (Hn_eq_0 : muIPV_nd G1 D1 (FmEq TyN1 (tm_shift n) TmZeroN1))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heta | eapply ipv_eq_trans; [exact Hc2 | exact Hc1]]).
    pose proof (ND_Weak _ _ G (FmEq TyN1 n TmZeroN1 :: Delta) TyOne phi eq_refl Hzero) as Hzero1.
    cbn [map] in Hzero1; change (fm_shift (FmEq TyN1 n TmZeroN1)) with (FmEq TyN1 (tm_shift n) TmZeroN1) in Hzero1.
    eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hn_eq_0 |].
    eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hzero1);
      [ constructor; [apply WF_Eq; [exact Hn1 | apply has_type_ZeroN1; solve_ctx] | exact HD1]
      | intros p [-> | Hp]; [left; reflexivity | right; right; right; right; exact Hp] ].
  - set (ExR := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut n)
                  (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInr TyOne TyN1 (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyN1 (TySum TyOne TyN1) (TmOut n)
              (FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInr TyOne TyN1 (TmVar 0))) phi);
      [exact Hphi | exact Hout | apply nd_hyp0; auto |].
    set (G1 := TyN1 :: G).
    set (D1 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut n))
               :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut n)) (TmInr TyOne TyN1 (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hy : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn1 : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; auto).
    assert (Hout1 : has_type G1 (TmOut (tm_shift n)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hn1).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; [exact Hy | exact Hout1] |].
      constructor; [apply WF_Eq; [exact Hout1 | apply T_Inr; [reflexivity | exact Hy]] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
    assert (Heq_out : muIPV_nd G1 D1 (FmEq (TySum TyOne TyN1) (TmOut (tm_shift n)) (TmInr TyOne TyN1 (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hy_out : muIPV_nd G1 D1 (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (tm_shift n))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
    assert (Hf_in : has_type (unfold_mu FN1 :: G1) (TmIn FN1 (TmVar 0)) TyN1)
      by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0)) _ _ Hf_in Heq_out) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    assert (Heta : muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 (TmOut (tm_shift n))) (tm_shift n)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 FN1 _ Hn1)]).
    assert (Hn_eq_sy : muIPV_nd G1 D1 (FmEq TyN1 (tm_shift n) (TmSucc (TmVar 0))))
      by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Heta | exact Hc]).
    assert (Hy_sub_n : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 0) (tm_shift n))).
    { assert (HS4 : muIPV_nd G1 D1
                      (FmIff (FmSub TyN1 TyN1 (TmVar 0) (TmIn FN1 (TmOut (tm_shift n))))
                             (FmOr (FmGuardEq TyN1 TyN1 (FmEq TyN1 (TmVar 0) (TmIn FN1 (TmOut (tm_shift n)))))
                                   (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (tm_shift n))))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_S4 Intuitionistic G1 TyN1 FN1 (TmVar 0) (TmOut (tm_shift n)) eq_refl Hy Hout1)]).
      eapply ipv_sub_eq_r; [exact Heta |].
      eapply (nd_iff_r _ _ _ _ _ _ HS4).
      apply ND_OrI2; [rewrite FmGuardEq_same; apply WF_Eq; [exact Hy | apply T_In; [reflexivity | exact Hout1]] | exact Hy_out]. }
    eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hn_eq_sy |].
    eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic));
      [apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hn1 | apply has_type_Succ; exact Hy] | exact Hy_sub_n] |].
    eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsucc);
      [ constructor; [apply WF_Sub; [exact Hy | exact Hn1] |
        constructor; [apply WF_Eq; [exact Hn1 | apply has_type_Succ; exact Hy] | exact HD1]]
      | intros p [-> | [-> | Hp]];
          [ left; reflexivity
          | right; left; reflexivity
          | right; right; right; right; right; exact Hp ] ].
Qed.

(** Example 4.1 (Constructive Discrete Linearity / Trichotomy on [\mathsf{N}_1]):
    [\mu\mathsf{IPV} \vdash \forall m, n : \mathsf{N}_1.\; (m \sqsubseteq n \lor \mathsf{S}(n) \sqsubseteq m)]. *)
Theorem tally_trichotomy_prv :
  muIPV_prv [TyN1; TyN1]
    (FmOr (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
          (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))).
Proof.
  (* Prove bounded universal formula \forall n <= n0. (m <= n \/ S n <= m) by Peano induction on m *)
  assert (Hbd :
    muIPV_prv [TyN1; TyN1]
      (FmBForallSub TyN1 TyN1 (TmVar 1)
        (FmOr (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
              (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))))).
  { apply (n1_ind_apply [TyN1]
             (FmBForallSub TyN1 TyN1 (TmVar 1)
               (FmOr (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                     (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))))).
    - eapply wf_fm_BForallSub; [reflexivity | apply T_Var; reflexivity |].
      apply WF_Or; [apply WF_Sub; apply T_Var; reflexivity | apply WF_Sub; [apply has_type_Succ, T_Var; reflexivity | apply T_Var; reflexivity]].
    - solve_d0.
    - unfold fm_subst0; cbn [fm_subst FmBForallSub tm_subst scons].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [reflexivity | apply T_Var; reflexivity | constructor |].
      set (G1 := [TyN1; TyN1]).
      assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
      assert (HD1 : Forall (wf_fm G1) [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)])
        by (constructor; [apply WF_Sub; apply T_Var; reflexivity | constructor]).
      apply ND_OrI1;
        [ apply WF_Sub; [apply has_type_Succ; exact Hn | apply has_type_ZeroN1; reflexivity]
        | apply ipv_zero_le_nd; [exact HD1 | exact Hn] ].
    - cbn [fm_subst FmBForallSub tm_subst scons].
      rewrite up_tm_tm_shift; cbn [tm_subst scons].
      set (G1 := [TyN1; TyN1]).
      set (IHf := FmBForallSub TyN1 TyN1 (TmVar 1)
                    (FmOr (FmSub TyN1 TyN1 (TmVar 1) (TmVar 0))
                          (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))).
      assert (HwIH : wf_fm G1 IHf).
      { eapply wf_fm_BForallSub; [reflexivity | apply T_Var; reflexivity |].
        apply WF_Or; [apply WF_Sub; apply T_Var; reflexivity | apply WF_Sub; [apply has_type_Succ, T_Var; reflexivity | apply T_Var; reflexivity]]. }
      assert (HD1 : Forall (wf_fm G1) [IHf]) by (constructor; [exact HwIH | constructor]).
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [reflexivity | apply T_Var; reflexivity | exact HD1 |].
      (* Context G2 = [n; m; n0] *)
      set (G2 := [TyN1; TyN1; TyN1]).
      set (D2 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 2); fm_shift IHf]).
      assert (Hn : has_type G2 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
      assert (Hm : has_type G2 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
      assert (Hn0 : has_type G2 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; auto | constructor; [apply wf_fm_weaken; auto | constructor]]).
      set (Goal2 := FmOr (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 0))
                         (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))).
      assert (HwGoal2 : wf_fm G2 Goal2)
        by (apply WF_Or; apply WF_Sub; try apply has_type_Succ; auto).
      apply (n1_cases_nd G2 D2 (TmVar 0) Goal2 HD2 Hn HwGoal2).
      + (* Case n = 0: S(n) = S(0) <= S(m) *)
        set (D2z := FmEq TyN1 (TmVar 0) TmZeroN1 :: D2).
        assert (HD2z : Forall (wf_fm G2) D2z)
          by (constructor; [apply WF_Eq; [exact Hn | apply has_type_ZeroN1; reflexivity] | exact HD2]).
        assert (Heq0 : muIPV_nd G2 D2z (FmEq TyN1 (TmVar 0) TmZeroN1))
          by (apply ND_Hyp; [reflexivity | exact HD2z | left; reflexivity]).
        apply ND_OrI2; [apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn] |].
        eapply ipv_sub_eq_l; [apply ipv_succ_cong_nd, ipv_eq_sym; exact Heq0 |].
        apply ipv_succ_mono, ipv_zero_le_nd; [exact HD2z | exact Hm].
      + (* Case n = S(n') with n' <= n <= n0 *)
        set (G3 := [TyN1; TyN1; TyN1; TyN1]). (* [n'; n; m; n0] *)
        set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)
                   :: FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))
                   :: map fm_shift D2).
        assert (Hn' : has_type G3 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
        assert (Hn3 : has_type G3 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
        assert (Hm3 : has_type G3 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
        assert (Hn0_3 : has_type G3 (TmVar 3) TyN1) by (apply T_Var; reflexivity).
        assert (HD3 : Forall (wf_fm G3) D3).
        { unfold D3; constructor; [apply WF_Sub; auto |].
          constructor; [apply WF_Eq; [exact Hn3 | apply has_type_Succ; exact Hn'] |].
          apply Forall_map_fm_shift; [reflexivity | exact HD2]. }
        assert (Hn'_n : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
          by (apply ND_Hyp; [reflexivity | exact HD3 | left; reflexivity]).
        assert (Hn_sn' : muIPV_nd G3 D3 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))))
          by (apply ND_Hyp; [reflexivity | exact HD3 | right; left; reflexivity]).
        assert (Hn_n0 : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmVar 1) (TmVar 3)))
          by (apply ND_Hyp; [reflexivity | exact HD3 | right; right; left; reflexivity]).
        pose proof (ipv_sub_trans G3 D3 _ _ _ _ _ _ Hn'_n Hn_n0) as Hn'_n0.
        assert (HIH3 : muIPV_nd G3 D3 (fm_shift (fm_shift IHf)))
          by (apply ND_Hyp; [reflexivity | exact HD3 | right; right; right; left; reflexivity]).
        unfold IHf, fm_shift in HIH3; rewrite !fm_ren_BForallSub in HIH3; cbn [tm_ren] in HIH3.
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G3 D3 TyN1 TyN1 (TmVar 0) (TmVar 3) _ Hn' Hn0_3 HIH3 Hn'_n0) as Hor.
        change (muIPV_nd G3 D3
                  (FmOr (FmSub TyN1 TyN1 (TmVar 2) (TmVar 0))
                        (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2)))) in Hor.
        change (fm_shift Goal2)
          with (FmOr (FmSub TyN1 TyN1 (TmSucc (TmVar 2)) (TmVar 1))
                     (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 2)))).
        eapply ND_OrE; [exact Hor | |].
        * set (L3 := FmSub TyN1 TyN1 (TmVar 2) (TmVar 0)).
          assert (HD3a : Forall (wf_fm G3) (L3 :: D3)) by (constructor; [apply WF_Sub; auto | exact HD3]).
          apply ND_OrI1; [apply WF_Sub; [apply has_type_Succ; exact Hn3 | apply has_type_Succ; exact Hm3] |].
          eapply ipv_sub_eq_r;
            [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Sub; auto | exact Hn_sn']
            | apply ipv_succ_mono, ND_Hyp; [reflexivity | exact HD3a | left; reflexivity] ].
        * set (R3 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2)).
          assert (HD3b : Forall (wf_fm G3) (R3 :: D3))
            by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hn' | exact Hm3] | exact HD3]).
          apply ND_OrI2; [apply WF_Sub; [apply has_type_Succ; exact Hm3 | exact Hn3] |].
          eapply ipv_sub_eq_l;
            [ apply ipv_succ_cong_nd, ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Sub; [apply has_type_Succ; exact Hn' | exact Hm3] | exact Hn_sn']
            | apply ipv_succ_mono, ND_Hyp; [reflexivity | exact HD3b | left; reflexivity] ]. }
  apply ipv_to_prv.
  set (G := [TyN1; TyN1]).
  assert (Hm : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  pose proof (prv_to_ipv G [] _ (Forall_nil _) Hbd) as Hbd_nd.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G [] TyN1 TyN1 (TmVar 1) (TmVar 1) _
                Hn Hn Hbd_nd (sub_refl_nd TyN1 G [] (TmVar 1) eq_refl (Forall_nil _) Hn)) as Hres.
  unfold fm_subst0 in Hres; cbn [fm_subst tm_subst scons] in Hres; exact Hres.
Qed.

(** ** Part 3: Remark 4.6 — Unconditional Unfolding for [\mu]-Free Return Sorts & Boolean Algebra *)

Fixpoint is_mu_free (s : ty) : bool :=
  match s with
  | TyZero | TyOne | TyVar _ => true
  | TySum s1 s2 => is_mu_free s1 && is_mu_free s2
  | TyProd s1 s2 => is_mu_free s1 && is_mu_free s2
  | TyMu _ => false
  end.

Fixpoint nat_tally (k : nat) : tm :=
  match k with
  | 0 => TmZeroN1
  | S k' => TmSucc (nat_tally k')
  end.

Lemma has_type_nat_tally : forall k G,
  wf_ctx G = true ->
  has_type G (nat_tally k) TyN1.
Proof.
  induction k; intros G Hctx; simpl;
    [apply has_type_ZeroN1; exact Hctx | apply has_type_Succ, IHk; exact Hctx].
Qed.

Lemma tm_ren_nat_tally : forall k r,
  tm_ren r (nat_tally k) = nat_tally k.
Proof.
  induction k; intro r; simpl; [reflexivity | unfold TmSucc; simpl; rewrite IHk; reflexivity].
Qed.

Lemma tm_subst_nat_tally : forall k sub,
  tm_subst sub (nat_tally k) = nat_tally k.
Proof.
  induction k; intro sub; simpl; [reflexivity | unfold TmSucc; simpl; rewrite IHk; reflexivity].
Qed.

Fixpoint mu_free_max_size (s : ty) : nat :=
  match s with
  | TyZero | TyOne | TyVar _ => 1
  | TySum s1 s2 => S (mu_free_max_size s1 + mu_free_max_size s2)
  | TyProd s1 s2 => S (mu_free_max_size s1 + mu_free_max_size s2)
  | TyMu _ => 1
  end.

(** Closed tally bound term [b_\sigma : \mathsf{N}_1] whose norm [2 \cdot \mathrm{max}(\sigma) + 3 \ge \mathrm{max}(\sigma)] *)
Definition mu_free_bound (s : ty) : tm :=
  nat_tally (mu_free_max_size s).

Lemma has_type_mu_free_bound : forall s G,
  wf_ctx G = true ->
  has_type G (mu_free_bound s) TyN1.
Proof.
  intros s G Hctx; apply has_type_nat_tally; exact Hctx.
Qed.

Lemma nat_tally_le_mono_nd : forall a b G Delta,
  a <= b ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (nat_tally a) (nat_tally b)).
Proof.
  induction a as [|a IHa]; intros [|b] G Delta Hle Hctx HDel; try lia; simpl.
  - apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_ZeroN1; exact Hctx].
  - apply ipv_zero_le_nd; [exact HDel | apply has_type_Succ, has_type_nat_tally; exact Hctx].
  - apply ipv_succ_mono, IHa; [lia | exact Hctx | exact HDel].
Qed.

Lemma nat_tally_add_eq_nd : forall a b G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally a) (nat_tally b)) (nat_tally (a + b))).
Proof.
  induction a as [|a IHa]; intros b G Delta Hctx HDel; simpl.
  - apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ (has_type_nat_tally b G Hctx))].
  - assert (Hs : muIPV_nd G Delta
                   (FmEq TyN1 (TmAdd (TmSucc (nat_tally a)) (nat_tally b))
                              (TmSucc (TmAdd (nat_tally a) (nat_tally b)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_nat_tally a G Hctx) (has_type_nat_tally b G Hctx))]).
    eapply ipv_eq_trans; [exact Hs | apply ipv_succ_cong_nd, IHa; auto].
Qed.

Lemma tally_le_norm_nat_tally_nd : forall k G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (nat_tally k) (TmNorm (nat_tally k))).
Proof.
  induction k as [|k IHk]; intros G Delta Hctx HDel; simpl.
  - apply ipv_zero_le_nd; [exact HDel | eapply T_Norm; apply has_type_ZeroN1; exact Hctx].
  - pose proof (norm_Succ_eq_nd G Delta (nat_tally k) HDel (has_type_nat_tally k G Hctx)) as Hns.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hns |].
    apply ipv_succ_mono; eapply ipv_sub_trans;
      [ apply IHk; auto
      | apply n_sub_succ_n_nd; [exact HDel | eapply T_Norm; apply has_type_nat_tally; exact Hctx] ].
Qed.

Lemma mu_free_norm_le_tally_nd : forall sigma G Delta r,
  is_mu_free sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G r sigma ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (nat_tally (mu_free_max_size sigma))).
Proof.
  induction sigma as [| | i | s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | F _];
    intros G Delta r Hmf HDel Hr.
  - apply ND_BotE;
      [ apply WF_Sub; [eapply T_Norm; exact Hr | apply has_type_nat_tally; eapply has_type_wf_ctx; exact Hr]
      | apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G r Hr)] ].
  - pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    assert (Hu : muIPV_nd G Delta (FmEq TyOne r TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G r Hr)]).
    assert (Hf_n : has_type (TyOne :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyOne TyN1 (TmNorm (TmVar 0)) r TmUnit Hf_n Hu) as Hn1.
    unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    simpl; eapply ipv_sub_eq_l;
      [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2]
      | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Succ, has_type_ZeroN1; exact Hctx] ].
  - pose proof (has_type_closed _ _ _ Hr) as Hc; simpl in Hc; discriminate.
  - pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    pose proof (has_type_closed _ _ _ Hr) as Hc.
    unfold is_closed in Hc; cbn [wf_ty] in Hc; apply andb_true_iff in Hc as [Hs1 Hs2].
    simpl in Hmf; apply andb_true_iff in Hmf as [Hmf1 Hmf2].
    set (K := S (mu_free_max_size s1 + mu_free_max_size s2)).
    change (muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (nat_tally K))).
    assert (HwGoal : wf_fm G (FmSub TyN1 TyN1 (TmNorm r) (nat_tally K)))
      by (apply WF_Sub; [eapply T_Norm; exact Hr | apply has_type_nat_tally; exact Hctx]).
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub s1 (TySum s1 s2) r
                             (FmEq (TySum s1 s2) (tm_shift r) (TmInl s1 s2 (TmVar 0))))
                           (FmBExistsSub s2 (TySum s1 s2) r
                             (FmEq (TySum s1 s2) (tm_shift r) (TmInr s1 s2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G s1 s2 r Hr)]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub s1 (TySum s1 s2) r
                    (FmEq (TySum s1 s2) (tm_shift r) (TmInl s1 s2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact Hs1 | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact Hs2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) s1 (TySum s1 s2) r
                (FmEq (TySum s1 s2) (tm_shift r) (TmInl s1 s2 (TmVar 0))) _);
        [exact HwGoal | exact Hr | apply nd_hyp0; auto |].
      set (G1 := s1 :: G).
      set (D1 := FmSub s1 (TySum s1 s2) (TmVar 0) (tm_shift r)
                 :: FmEq (TySum s1 s2) (tm_shift r) (TmInl s1 s2 (TmVar 0))
                 :: map fm_shift (ExL :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) s1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hr1 : has_type G1 (tm_shift r) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hr1 | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact Hs1 | constructor; auto]. }
      assert (Heq : muIPV_nd G1 D1 (FmEq (TySum s1 s2) (tm_shift r) (TmInl s1 s2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_n : has_type (TySum s1 s2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hn1.
      unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hn2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInl s1 s2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inl Intuitionistic G1 s1 s2 (TmVar 0) Hs2 Hu0)]).
      unfold fm_shift; cbn [fm_ren tm_ren]; rewrite tm_ren_nat_tally.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
      unfold K; simpl; apply ipv_succ_mono;
        eapply ipv_sub_trans; [apply IH1; auto | apply nat_tally_le_mono_nd; [lia | solve_ctx | exact HD1]].
    + set (ExR := FmBExistsSub s2 (TySum s1 s2) r
                    (FmEq (TySum s1 s2) (tm_shift r) (TmInr s1 s2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact Hs2 | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact Hs1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) s2 (TySum s1 s2) r
                (FmEq (TySum s1 s2) (tm_shift r) (TmInr s1 s2 (TmVar 0))) _);
        [exact HwGoal | exact Hr | apply nd_hyp0; auto |].
      set (G1 := s2 :: G).
      set (D1 := FmSub s2 (TySum s1 s2) (TmVar 0) (tm_shift r)
                 :: FmEq (TySum s1 s2) (tm_shift r) (TmInr s1 s2 (TmVar 0))
                 :: map fm_shift (ExR :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) s2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hr1 : has_type G1 (tm_shift r) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hr1 | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact Hs2 | constructor; auto]. }
      assert (Heq : muIPV_nd G1 D1 (FmEq (TySum s1 s2) (tm_shift r) (TmInr s1 s2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_n : has_type (TySum s1 s2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 (TySum s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heq) as Hn1.
      unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hn2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInr s1 s2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inr Intuitionistic G1 s1 s2 (TmVar 0) Hs1 Hu0)]).
      unfold fm_shift; cbn [fm_ren tm_ren]; rewrite tm_ren_nat_tally.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
      unfold K; simpl; apply ipv_succ_mono;
        eapply ipv_sub_trans; [apply IH2; auto | apply nat_tally_le_mono_nd; [lia | solve_ctx | exact HD1]].
  - pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    pose proof (has_type_closed _ _ _ Hr) as HcP.
    simpl in Hmf; apply andb_true_iff in Hmf as [Hmf1 Hmf2].
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) r (TmPair (TmFst r) (TmSnd r))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 r Hr)]).
    assert (Hf_n : has_type (TyProd s1 s2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyProd s1 s2) TyN1 (TmNorm (TmVar 0)) _ _ Hf_n Heta) as Hn1.
    unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta
                    (FmEq TyN1 (TmNorm (TmPair (TmFst r) (TmSnd r)))
                               (TmSucc (TmAdd (TmNorm (TmFst r)) (TmNorm (TmSnd r))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 _ _ (T_Fst _ _ _ _ Hr) (T_Snd _ _ _ _ Hr))]).
    simpl; eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
    pose proof (IH1 G Delta (TmFst r) Hmf1 HDel (T_Fst _ _ _ _ Hr)) as Hle1.
    pose proof (IH2 G Delta (TmSnd r) Hmf2 HDel (T_Snd _ _ _ _ Hr)) as Hle2.
    set (k1 := mu_free_max_size s1) in *; set (k2 := mu_free_max_size s2) in *.
    pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm (TmFst r)) (nat_tally k1) (TmNorm (TmSnd r))
                  _ HDel (T_Norm _ _ _ (T_Fst _ _ _ _ Hr)) (has_type_nat_tally k1 G Hctx) (T_Norm _ _ _ (T_Snd _ _ _ _ Hr))
                  add_le_mono_r_prv) as Hm1.
    cbn [fm_subst tm_subst scons] in Hm1.
    pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally k1) (TmNorm (TmSnd r)) (nat_tally k2)
                  _ HDel (has_type_nat_tally k1 G Hctx) (T_Norm _ _ _ (T_Snd _ _ _ _ Hr)) (has_type_nat_tally k2 G Hctx)
                  add_le_mono_l_prv) as Hm2.
    cbn [fm_subst tm_subst scons] in Hm2.
    apply ipv_succ_mono.
    eapply ipv_sub_eq_r; [apply nat_tally_add_eq_nd; auto |].
    eapply ipv_sub_trans; [eapply ND_ImpE; [exact Hm1 | exact Hle1] | eapply ND_ImpE; [exact Hm2 | exact Hle2]].
  - simpl in Hmf; discriminate.
Qed.

(** Remark 4.6 (Part 1): Every [\mu]-free sort [\sigma] has a closed norm bound [b_\sigma]. *)
Theorem remark_4_6_mu_free_norm_bound : forall sigma,
  is_closed sigma = true ->
  is_mu_free sigma = true ->
  muIPV_prv []
    (FmForall sigma
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (mu_free_bound sigma)))).
Proof.
  intros sigma Hc Hmf.
  apply ipv_to_prv.
  apply ND_ForallI; [exact Hc | reflexivity | constructor |].
  unfold mu_free_bound.
  eapply ipv_sub_trans;
    [ apply mu_free_norm_le_tally_nd; [exact Hmf | constructor | apply T_Var; [solve_ctx | reflexivity]]
    | apply tally_le_norm_nat_tally_nd; [solve_ctx | constructor] ].
Qed.

(** Remark 4.6 (Part 2): Unconditional Cobham [\beta]-unfolding for [\mu]-free return sorts! *)
Theorem remark_4_6_unconditional_beta_nd : forall G Delta F sigma v t,
  Forall (wf_fm G) Delta ->
  is_closed (TyMu F) = true ->
  is_closed sigma = true ->
  is_mu_free sigma = true ->
  has_type G v (unfold_mu F) ->
  has_type (ty_subst0 sigma F :: G) t sigma ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmIter F sigma (TmIn F v) t (mu_free_bound sigma))
      (iter_step_cand F sigma v t (mu_free_bound sigma))).
Proof.
  intros G Delta F sigma v t HDel HcMu Hcsig Hmf Hv Ht.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hb : has_type G (mu_free_bound sigma) TyN1)
    by (apply has_type_mu_free_bound; exact Hctx).
  assert (Hcand : has_type G (iter_step_cand F sigma v t (mu_free_bound sigma)) sigma)
    by (eapply has_type_iter_step_cand; eauto).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand F sigma v t (mu_free_bound sigma)))
                                          (TmNorm (mu_free_bound sigma)))
                         (FmEq sigma (TmIter F sigma (TmIn F v) t (mu_free_bound sigma))
                                     (iter_step_cand F sigma v t (mu_free_bound sigma)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G F sigma TyN1 v t (mu_free_bound sigma) HcMu Hcsig Hv Ht Hb)]).
  eapply ND_ImpE; [exact HI1 |].
  unfold mu_free_bound at 2.
  eapply ipv_sub_trans;
    [ apply mu_free_norm_le_tally_nd; [exact Hmf | exact HDel | exact Hcand]
    | apply tally_le_norm_nat_tally_nd; [exact Hctx | exact HDel] ].
Qed.

(** *** Complete Boolean Algebra on [\mathsf{2} = 1 + 1] in [\mu\mathsf{IPV}] *)

Definition TmFalse : tm := TmInl TyOne TyOne TmUnit.
Definition TmTrue  : tm := TmInr TyOne TyOne TmUnit.

Definition TmNotB (b : tm) : tm :=
  TmCase b TmTrue TmFalse.

Definition TmAndB (b1 b2 : tm) : tm :=
  TmCase b1 TmFalse (tm_shift b2).

Definition TmOrB (b1 b2 : tm) : tm :=
  TmCase b1 (tm_shift b2) TmTrue.

Definition TmImpB (b1 b2 : tm) : tm :=
  TmCase b1 TmTrue (tm_shift b2).

Definition TmEqTwo (b1 b2 : tm) : tm :=
  TmCase b1 (tm_shift (TmNotB b2)) (tm_shift b2).

Lemma has_type_False : forall G, wf_ctx G = true -> has_type G TmFalse TyTwo.
Proof. intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]. Qed.

Lemma has_type_True : forall G, wf_ctx G = true -> has_type G TmTrue TyTwo.
Proof. intros G Hctx; apply T_Inr; [reflexivity | apply T_Unit; exact Hctx]. Qed.

Lemma has_type_NotB : forall G b, has_type G b TyTwo -> has_type G (TmNotB b) TyTwo.
Proof.
  intros G b Hb; pose proof (has_type_wf_ctx _ _ _ Hb).
  eapply T_Case; [exact Hb | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx].
Qed.

Lemma has_type_AndB : forall G b1 b2,
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G (TmAndB b1 b2) TyTwo.
Proof.
  intros G b1 b2 H1 H2; pose proof (has_type_wf_ctx _ _ _ H1).
  eapply T_Case; [exact H1 | apply has_type_False; solve_ctx | apply has_type_weaken; auto].
Qed.

Lemma has_type_OrB : forall G b1 b2,
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G (TmOrB b1 b2) TyTwo.
Proof.
  intros G b1 b2 H1 H2; pose proof (has_type_wf_ctx _ _ _ H1).
  eapply T_Case; [exact H1 | apply has_type_weaken; auto | apply has_type_True; solve_ctx].
Qed.

Lemma has_type_ImpB : forall G b1 b2,
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G (TmImpB b1 b2) TyTwo.
Proof.
  intros G b1 b2 H1 H2; pose proof (has_type_wf_ctx _ _ _ H1).
  eapply T_Case; [exact H1 | apply has_type_True; solve_ctx | apply has_type_weaken; auto].
Qed.

Lemma has_type_EqTwo : forall G b1 b2,
  has_type G b1 TyTwo -> has_type G b2 TyTwo -> has_type G (TmEqTwo b1 b2) TyTwo.
Proof.
  intros G b1 b2 H1 H2.
  eapply T_Case; [exact H1 | apply has_type_weaken; [reflexivity | apply has_type_NotB; exact H2] | apply has_type_weaken; auto].
Qed.

(** [\mu\mathsf{IPV} \vdash b = \mathsf{ff} \lor b = \mathsf{tt}] *)
Lemma two_exhaust_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hexh : muIPV_nd G Delta
                   (FmOr (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))))
                         (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyOne b Hb)]).
  assert (HwGoal : wf_fm G (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
    by (apply WF_Or; apply WF_Eq; [exact Hb | apply has_type_False; auto | exact Hb | apply has_type_True; auto]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne TyTwo b
              (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))) _);
      [exact HwGoal | exact Hb | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [apply WF_Eq; [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0]] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
    assert (Heq : muIPV_nd G1 D1 (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInl TyOne TyOne (TmVar 0)) _ _ Hf Hu) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFalse) (FmEq TyTwo (tm_shift b) TmTrue)).
    apply ND_OrI1; [apply WF_Eq; [exact Hb1 | apply has_type_True; solve_ctx] | eapply ipv_eq_trans; [exact Heq | exact Hc]].
  - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyOne TyTwo b
              (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))) _);
      [exact HwGoal | exact Hb | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [apply WF_Eq; [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0]] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
    assert (Heq : muIPV_nd G1 D1 (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInr TyOne TyOne (TmVar 0)) _ _ Hf Hu) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFalse) (FmEq TyTwo (tm_shift b) TmTrue)).
    apply ND_OrI2; [apply WF_Eq; [exact Hb1 | apply has_type_False; solve_ctx] | eapply ipv_eq_trans; [exact Heq | exact Hc]].
Qed.

(** [\mu\mathsf{IPV} \vdash \neg(\mathsf{ff} = \mathsf{tt})] *)
Lemma false_neq_true_nd : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmNot (FmEq TyTwo TmFalse TmTrue)).
Proof.
  intros G Delta Hctx HDel.
  apply ND_Ax; [exact HDel |].
  apply (Ax_D3_Disj Intuitionistic G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx)).
Qed.

(** Boolean case-beta helpers on [\mathsf{2}] *)
Lemma case_false_nd : forall G Delta sigma u v,
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u sigma ->
  has_type (TyOne :: G) v sigma ->
  muIPV_nd G Delta (FmEq sigma (TmCase TmFalse u v) (tm_subst0 TmUnit u)).
Proof.
  intros G Delta sigma u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hc1; unfold wf_ctx in Hc1; simpl in Hc1.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne sigma TmUnit u v eq_refl (T_Unit G Hc1) Hu Hv)].
Qed.

Lemma case_true_nd : forall G Delta sigma u v,
  Forall (wf_fm G) Delta ->
  has_type (TyOne :: G) u sigma ->
  has_type (TyOne :: G) v sigma ->
  muIPV_nd G Delta (FmEq sigma (TmCase TmTrue u v) (tm_subst0 TmUnit v)).
Proof.
  intros G Delta sigma u v HDel Hu Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hc1; unfold wf_ctx in Hc1; simpl in Hc1.
  apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne sigma TmUnit u v eq_refl (T_Unit G Hc1) Hu Hv)].
Qed.

Lemma not_true_iff_false_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmIff (FmNot (FmEq TyTwo b TmTrue)) (FmEq TyTwo b TmFalse)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (HwT : wf_fm G (FmEq TyTwo b TmTrue)) by (apply WF_Eq; [exact Hb | apply has_type_True; auto]).
  assert (HwF : wf_fm G (FmEq TyTwo b TmFalse)) by (apply WF_Eq; [exact Hb | apply has_type_False; auto]).
  apply ipv_iff_intro; [apply wf_fm_Not; exact HwT | exact HwF | |].
  - set (D1 := FmNot (FmEq TyTwo b TmTrue) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwT | exact HDel]).
    eapply ND_OrE; [apply two_exhaust_nd; [exact HD1 | exact Hb] | |].
    + apply ND_Hyp; [exact Hctx | constructor; [exact HwF | exact HD1] | left; reflexivity].
    + apply ND_BotE; [exact HwF |].
      eapply nd_not_elim;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact HwT | exact HD1] | right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | constructor; [exact HwT | exact HD1] | left; reflexivity] ].
  - apply nd_not_intro; [exact HwT |].
    set (D2 := FmEq TyTwo b TmTrue :: FmEq TyTwo b TmFalse :: Delta).
    assert (HD2 : Forall (wf_fm G) D2)
      by (constructor; [exact HwT | constructor; [exact HwF | exact HDel]]).
    eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
Qed.

Lemma notB_true_iff_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmIff (FmEq TyTwo (TmNotB b) TmTrue) (FmEq TyTwo b TmFalse)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hf : has_type (TyTwo :: G) (TmNotB (TmVar 0)) TyTwo)
    by (apply has_type_NotB, T_Var; [solve_ctx | reflexivity]).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HDel]).
    assert (Heq : muIPV_nd G D1 (FmEq TyTwo b TmFalse))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo (TmNotB (TmVar 0)) b TmFalse Hf Heq) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    pose proof (case_false_nd G D1 TyTwo TmTrue TmFalse HD1
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))) as Hbeta.
    unfold tm_subst0 in Hbeta; simpl in Hbeta.
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto]
      | apply WF_Eq; [exact Hb | apply has_type_False; auto]
      | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto] | exact Heq]
      | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_False; auto] | eapply ipv_eq_trans; [exact Hc | exact Hbeta]] ].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HDel]).
    assert (Heq : muIPV_nd G D1 (FmEq TyTwo b TmTrue))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo (TmNotB (TmVar 0)) b TmTrue Hf Heq) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    pose proof (case_true_nd G D1 TyTwo TmTrue TmFalse HD1
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))) as Hbeta.
    unfold tm_subst0 in Hbeta; simpl in Hbeta.
    apply ipv_iff_intro;
      [ apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto]
      | apply WF_Eq; [exact Hb | apply has_type_False; auto] | |].
    + set (D2 := FmEq TyTwo (TmNotB b) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G) D2)
        by (constructor; [apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [exact Hb | apply has_type_False; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
            [apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto] | eapply ipv_eq_trans; [exact Hc | exact Hbeta]]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
    + set (D2 := FmEq TyTwo b TmFalse :: D1).
      assert (HD2 : Forall (wf_fm G) D2)
        by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [apply has_type_NotB; exact Hb | apply has_type_True; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] ].
Qed.

Lemma andB_true_iff_nd : forall G Delta b1 b2,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmAndB b1 b2) TmTrue)
           (FmAnd (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue))).
Proof.
  intros G Delta b1 b2 HDel H1 H2.
  pose proof (has_type_wf_ctx _ _ _ H1) as Hctx.
  assert (Hf : has_type (TyTwo :: G) (TmCase (TmVar 0) TmFalse (tm_shift (tm_shift b2))) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_False; solve_ctx | repeat (apply has_type_weaken; auto)]).
  assert (Hsub_f : forall w, tm_subst0 w (TmCase (TmVar 0) TmFalse (tm_shift (tm_shift b2))) = TmAndB w b2).
  { intro w; unfold TmAndB, tm_subst0; cbn [tm_subst scons].
    f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (HwL : wf_fm G (FmEq TyTwo (TmAndB b1 b2) TmTrue))
    by (apply WF_Eq; [apply has_type_AndB; auto | apply has_type_True; auto]).
  assert (HwR : wf_fm G (FmAnd (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue)))
    by (apply WF_And; apply WF_Eq; [exact H1 | apply has_type_True; auto | exact H2 | apply has_type_True; auto]).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact H1] | |].
  - set (D1 := FmEq TyTwo b1 TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_False; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmFalse))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmFalse Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_false_nd G D1 TyTwo TmFalse (tm_shift b2) HD1
                  (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; cbn [tm_subst] in Hbeta.
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + set (D2 := FmEq TyTwo (TmAndB b1 b2) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact HwL | exact HD1]).
      apply ND_BotE; [exact HwR |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | eapply ipv_eq_trans; [exact Hc | exact Hbeta]]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
    + set (D2 := FmAnd (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact HwR | exact HD1]).
      apply ND_BotE; [exact HwL |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
        | eapply ND_AndE1, ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
  - set (D1 := FmEq TyTwo b1 TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmTrue))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmTrue Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_true_nd G D1 TyTwo TmFalse (tm_shift b2) HD1
                  (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    assert (Hand_eq_b2 : muIPV_nd G D1 (FmEq TyTwo (TmAndB b1 b2) b2))
      by (eapply ipv_eq_trans; [exact Hc | exact Hbeta]).
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + apply ND_AndI.
      * apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq1].
      * eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Hand_eq_b2]
          | apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HD1] | left; reflexivity] ].
    + eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Hand_eq_b2]
        | eapply ND_AndE2, ND_Hyp; [exact Hctx | constructor; [exact HwR | exact HD1] | left; reflexivity] ].
Qed.

Lemma orB_true_iff_nd : forall G Delta b1 b2,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmOrB b1 b2) TmTrue)
           (FmOr (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue))).
Proof.
  intros G Delta b1 b2 HDel H1 H2.
  pose proof (has_type_wf_ctx _ _ _ H1) as Hctx.
  assert (Hf : has_type (TyTwo :: G) (TmCase (TmVar 0) (tm_shift (tm_shift b2)) TmTrue) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto) | apply has_type_True; solve_ctx]).
  assert (Hsub_f : forall w, tm_subst0 w (TmCase (TmVar 0) (tm_shift (tm_shift b2)) TmTrue) = TmOrB w b2).
  { intro w; unfold TmOrB, tm_subst0; cbn [tm_subst scons].
    f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (HwL : wf_fm G (FmEq TyTwo (TmOrB b1 b2) TmTrue))
    by (apply WF_Eq; [apply has_type_OrB; auto | apply has_type_True; auto]).
  assert (HwR : wf_fm G (FmOr (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue)))
    by (apply WF_Or; apply WF_Eq; [exact H1 | apply has_type_True; auto | exact H2 | apply has_type_True; auto]).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact H1] | |].
  - set (D1 := FmEq TyTwo b1 TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_False; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmFalse))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmFalse Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_false_nd G D1 TyTwo (tm_shift b2) TmTrue HD1
                  (has_type_weaken G TyOne _ _ eq_refl H2)
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))) as Hbeta.
    unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    assert (Hor_eq_b2 : muIPV_nd G D1 (FmEq TyTwo (TmOrB b1 b2) b2))
      by (eapply ipv_eq_trans; [exact Hc | exact Hbeta]).
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + apply ND_OrI2; [apply WF_Eq; [exact H1 | apply has_type_True; auto] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Hor_eq_b2]
        | apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HD1] | left; reflexivity] ].
    + set (D2 := FmOr (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact HwR | exact HD1]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] | |].
      * set (D3 := FmEq TyTwo b1 TmTrue :: D2).
        assert (HD3 : Forall (wf_fm G) D3)
          by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | exact HD2]).
        apply ND_BotE; [exact HwL |].
        eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD3] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD3 | right; right; left; reflexivity]
          | apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity] ].
      * eapply ipv_eq_trans;
          [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact H2 | apply has_type_True; auto] | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Hor_eq_b2]]
          | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [exact H2 | apply has_type_True; auto] | exact HD2] | left; reflexivity] ].
  - set (D1 := FmEq TyTwo b1 TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmTrue))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmTrue Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_true_nd G D1 TyTwo (tm_shift b2) TmTrue HD1
                  (has_type_weaken G TyOne _ _ eq_refl H2)
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))) as Hbeta.
    unfold tm_subst0 in Hbeta; cbn [tm_subst] in Hbeta.
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + apply ND_OrI1; [apply WF_Eq; [exact H2 | apply has_type_True; auto] |].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq1].
    + apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | eapply ipv_eq_trans; [exact Hc | exact Hbeta]].
Qed.

Lemma impB_true_iff_nd : forall G Delta b1 b2,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmImpB b1 b2) TmTrue)
           (FmImp (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue))).
Proof.
  intros G Delta b1 b2 HDel H1 H2.
  pose proof (has_type_wf_ctx _ _ _ H1) as Hctx.
  assert (Hf : has_type (TyTwo :: G) (TmCase (TmVar 0) TmTrue (tm_shift (tm_shift b2))) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | repeat (apply has_type_weaken; auto)]).
  assert (Hsub_f : forall w, tm_subst0 w (TmCase (TmVar 0) TmTrue (tm_shift (tm_shift b2))) = TmImpB w b2).
  { intro w; unfold TmImpB, tm_subst0; cbn [tm_subst scons].
    f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (HwL : wf_fm G (FmEq TyTwo (TmImpB b1 b2) TmTrue))
    by (apply WF_Eq; [apply has_type_ImpB; auto | apply has_type_True; auto]).
  assert (HwR : wf_fm G (FmImp (FmEq TyTwo b1 TmTrue) (FmEq TyTwo b2 TmTrue)))
    by (apply WF_Imp; apply WF_Eq; [exact H1 | apply has_type_True; auto | exact H2 | apply has_type_True; auto]).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact H1] | |].
  - set (D1 := FmEq TyTwo b1 TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_False; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmFalse))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmFalse Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_false_nd G D1 TyTwo TmTrue (tm_shift b2) HD1
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; cbn [tm_subst] in Hbeta.
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + apply ND_ImpI; [apply WF_Eq; [exact H1 | apply has_type_True; auto] |].
      set (D3 := FmEq TyTwo b1 TmTrue :: FmEq TyTwo (TmImpB b1 b2) TmTrue :: D1).
      assert (HD3 : Forall (wf_fm G) D3)
        by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | constructor; [exact HwL | exact HD1]]).
      apply ND_BotE; [apply WF_Eq; [exact H2 | apply has_type_True; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD3] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD3 | right; right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity] ].
    + apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | eapply ipv_eq_trans; [exact Hc | exact Hbeta]].
  - set (D1 := FmEq TyTwo b1 TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmTrue))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmTrue Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_true_nd G D1 TyTwo TmTrue (tm_shift b2) HD1
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    assert (Himp_eq_b2 : muIPV_nd G D1 (FmEq TyTwo (TmImpB b1 b2) b2))
      by (eapply ipv_eq_trans; [exact Hc | exact Hbeta]).
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + apply ND_ImpI; [apply WF_Eq; [exact H1 | apply has_type_True; auto] |].
      apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact H1 | apply has_type_True; auto] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Himp_eq_b2]
        | apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HD1] | left; reflexivity] ].
    + eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Himp_eq_b2]
        | eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hctx | constructor; [exact HwR | exact HD1] | left; reflexivity]
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq1] ] ].
Qed.

Lemma eqTwo_true_iff_nd : forall G Delta b1 b2,
  Forall (wf_fm G) Delta ->
  has_type G b1 TyTwo ->
  has_type G b2 TyTwo ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmEqTwo b1 b2) TmTrue)
           (FmEq TyTwo b1 b2)).
Proof.
  intros G Delta b1 b2 HDel H1 H2.
  pose proof (has_type_wf_ctx _ _ _ H1) as Hctx.
  assert (Hf : has_type (TyTwo :: G)
                 (TmCase (TmVar 0) (tm_shift (tm_shift (TmNotB b2))) (tm_shift (tm_shift b2))) TyTwo)
    by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; [reflexivity |]); apply has_type_NotB; exact H2 | repeat (apply has_type_weaken; auto)]).
  assert (Hsub_f : forall w,
    tm_subst0 w (TmCase (TmVar 0) (tm_shift (tm_shift (TmNotB b2))) (tm_shift (tm_shift b2))) =
    TmEqTwo w b2).
  { intro w; unfold TmEqTwo, tm_subst0; cbn [tm_subst scons].
    f_equal; rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (HwL : wf_fm G (FmEq TyTwo (TmEqTwo b1 b2) TmTrue))
    by (apply WF_Eq; [apply has_type_EqTwo; auto | apply has_type_True; auto]).
  assert (HwR : wf_fm G (FmEq TyTwo b1 b2)) by (apply WF_Eq; auto).
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact H1] | |].
  - set (D1 := FmEq TyTwo b1 TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_False; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmFalse))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmFalse Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_false_nd G D1 TyTwo (tm_shift (TmNotB b2)) (tm_shift b2) HD1
                  (has_type_weaken G TyOne _ _ eq_refl (has_type_NotB _ _ H2))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    assert (Heq_notb2 : muIPV_nd G D1 (FmEq TyTwo (TmEqTwo b1 b2) (TmNotB b2)))
      by (eapply ipv_eq_trans; [exact Hc | exact Hbeta]).
    pose proof (notB_true_iff_nd G D1 b2 HD1 H2) as Hnb2.
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + assert (Hnb_t : muIPV_nd G (FmEq TyTwo (TmEqTwo b1 b2) TmTrue :: D1) (FmEq TyTwo (TmNotB b2) TmTrue)).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq_notb2]
          | apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HD1] | left; reflexivity] ]. }
      pose proof (nd_iff_l _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Hnb2) Hnb_t) as Hb2_f.
      eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq1]
        | apply ipv_eq_sym; exact Hb2_f ].
    + assert (Hb2_f : muIPV_nd G (FmEq TyTwo b1 b2 :: D1) (FmEq TyTwo b2 TmFalse)).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | constructor; [exact HwR | exact HD1] | left; reflexivity]
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq1] ]. }
      pose proof (nd_iff_r _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR Hnb2) Hb2_f) as Hnb_t.
      eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq_notb2]
        | exact Hnb_t ].
  - set (D1 := FmEq TyTwo b1 TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1)
      by (constructor; [apply WF_Eq; [exact H1 | apply has_type_True; auto] | exact HDel]).
    assert (Heq1 : muIPV_nd G D1 (FmEq TyTwo b1 TmTrue))
      by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo _ b1 TmTrue Hf Heq1) as Hc.
    rewrite !Hsub_f in Hc.
    pose proof (case_true_nd G D1 TyTwo (tm_shift (TmNotB b2)) (tm_shift b2) HD1
                  (has_type_weaken G TyOne _ _ eq_refl (has_type_NotB _ _ H2))
                  (has_type_weaken G TyOne _ _ eq_refl H2)) as Hbeta.
    unfold tm_subst0 in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    assert (Heq_b2 : muIPV_nd G D1 (FmEq TyTwo (TmEqTwo b1 b2) b2))
      by (eapply ipv_eq_trans; [exact Hc | exact Hbeta]).
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + assert (Hb2_t : muIPV_nd G (FmEq TyTwo (TmEqTwo b1 b2) TmTrue :: D1) (FmEq TyTwo b2 TmTrue)).
      { eapply ipv_eq_trans;
          [ apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq_b2]
          | apply ND_Hyp; [exact Hctx | constructor; [exact HwL | exact HD1] | left; reflexivity] ]. }
      eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq1]
        | apply ipv_eq_sym; exact Hb2_t ].
    + eapply ipv_eq_trans;
        [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq_b2]
        | eapply ipv_eq_trans;
            [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | constructor; [exact HwR | exact HD1] | left; reflexivity]
            | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq1] ] ].
Qed.

(** ** Part 4: Functorial Laws of [\mathsf{map}] and Generic List Catamorphism Engine *)

Lemma ipv_subst0_nd : forall G Delta alpha u phi psi,
  is_closed alpha = true ->
  Forall (wf_fm G) Delta ->
  has_type G u alpha ->
  wf_fm (alpha :: G) phi ->
  muIPV_nd (alpha :: G) (phi :: map fm_shift Delta) psi ->
  muIPV_nd G Delta (fm_subst0 u phi) ->
  muIPV_nd G Delta (fm_subst0 u psi).
Proof.
  intros G Delta alpha u phi psi Halp HDel Hu Hphi Hbody Harg.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Himp : muIPV_nd (alpha :: G) (map fm_shift Delta) (FmImp phi psi))
    by (apply ND_ImpI; [exact Hphi | exact Hbody]).
  assert (Hall : muIPV_nd G Delta (FmForall alpha (FmImp phi psi)))
    by (apply ND_ForallI; [exact Halp | exact Hctx | exact HDel | exact Himp]).
  pose proof (ND_ForallE _ _ _ _ _ _ u Hu Hall) as Hinst.
  change (muIPV_nd G Delta (FmImp (fm_subst0 u phi) (fm_subst0 u psi))) in Hinst.
  eapply ND_ImpE; [exact Hinst | exact Harg].
Qed.

Lemma fm_subst0_Var0_up_ren_S : forall chi,
  fm_subst0 (TmVar 0) (fm_ren (up_ren S) chi) = chi.
Proof.
  intro chi; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar chi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

Lemma ipv_ren_up1_nd : forall G Delta alpha rho phi psi,
  is_closed alpha = true ->
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  wf_fm (alpha :: G) phi ->
  muIPV_nd (alpha :: G) (phi :: map fm_shift Delta) psi ->
  muIPV_nd (alpha :: rho :: G)
    (fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
    (fm_ren (up_ren S) psi).
Proof.
  intros G Delta alpha rho phi psi Halp Hrho HDel Hphi Hbody.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxA.
  unfold wf_ctx in HctxA; simpl in HctxA; apply andb_true_iff in HctxA as [_ Hctx].
  assert (Himp : muIPV_nd (alpha :: G) (map fm_shift Delta) (FmImp phi psi))
    by (apply ND_ImpI; [exact Hphi | exact Hbody]).
  assert (Hall : muIPV_nd G Delta (FmForall alpha (FmImp phi psi)))
    by (apply ND_ForallI; [exact Halp | exact Hctx | exact HDel | exact Himp]).
  pose proof (ND_Weak _ _ G Delta rho _ Hrho Hall) as HallR.
  change (muIPV_nd (rho :: G) (map fm_shift Delta)
            (FmForall alpha (FmImp (fm_ren (up_ren S) phi) (fm_ren (up_ren S) psi)))) in HallR.
  pose proof (ND_Weak _ _ (rho :: G) (map fm_shift Delta) alpha _ Halp HallR) as HallAR.
  change (muIPV_nd (alpha :: rho :: G) (map fm_shift (map fm_shift Delta))
            (FmForall alpha
              (fm_ren (up_ren S) (FmImp (fm_ren (up_ren S) phi) (fm_ren (up_ren S) psi))))) in HallAR.
  assert (Hx0 : has_type (alpha :: rho :: G) (TmVar 0) alpha)
    by (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hx0 HallAR) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst.
  assert (HwPhi1 : wf_fm (alpha :: rho :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (alpha :: G) (alpha :: rho :: G) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  assert (HD2 : Forall (wf_fm (alpha :: rho :: G))
                  (fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))).
  { constructor; [exact HwPhi1 |].
    apply Forall_map_fm_shift; [exact Halp | apply Forall_map_fm_shift; [exact Hrho | exact HDel]]. }
  eapply ND_ImpE;
    [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwPhi1 | exact Hinst]
    | apply ND_Hyp; [repeat (apply wf_ctx_cons; auto) | exact HD2 | left; reflexivity] ].
Qed.

Lemma tm_ren_up_S_shift : forall t,
  tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t).
Proof.
  intro t; unfold tm_shift; rewrite !tm_ren_comp.
  apply tm_ren_ext; intro k; reflexivity.
Qed.

Lemma lift_branch_eq_hyp : forall G Delta D1 alpha beta rho s_u s_v u v1 b1 b2,
  is_closed alpha = true ->
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) D1 ->
  (forall p, In p (map fm_shift Delta) -> In p D1) ->
  has_type G u s_u ->
  has_type (rho :: G) v1 s_v ->
  muIPV_nd (rho :: G) D1 (FmSub s_v s_u v1 (tm_shift u)) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmEq beta b1 b2) ->
  muIPV_nd (alpha :: rho :: G)
    (FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmEq beta (tm_ren (up_ren S) b1) (tm_ren (up_ren S) b2)).
Proof.
  intros G Delta D1 alpha beta rho s_u s_v u v1 b1 b2
    Halp Hrho HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HwSub0 : wf_fm (alpha :: G) (FmSub alpha s_u (TmVar 0) (tm_shift u)))
    by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_ren_up1_nd G Delta alpha rho _ _ Halp Hrho HDel HwSub0 Hbr) as Hren.
  cbn [fm_ren] in Hren;
  change (tm_ren (up_ren S) (TmVar 0)) with (TmVar 0) in Hren;
  rewrite tm_ren_up_S_shift in Hren.
  set (G2 := alpha :: rho :: G).
  set (D2 := FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G2 (TmVar 0) alpha)
    by (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]).
  assert (HD2 : Forall (wf_fm G2) D2).
  { unfold D2; constructor;
      [ apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto]
      | apply Forall_map_fm_shift; [exact Halp | exact HD1] ]. }
  assert (Hv1_u : muIPV_nd G2 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u)))).
  { pose proof (ND_Weak _ _ (rho :: G) D1 alpha _ Halp Hsub) as Hw.
    change (fm_shift (FmSub s_v s_u v1 (tm_shift u)))
      with (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u))) in Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G2 D2 (FmSub alpha s_u (TmVar 0) (tm_shift (tm_shift u)))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [repeat (apply wf_ctx_cons; auto) | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hren).
  - constructor;
      [ apply WF_Sub; [exact Hx0 | repeat (apply has_type_weaken; auto)]
      | exact HD2 ].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right.
    apply in_map_iff in Hp as [q [<- Hq]].
    apply in_map, Hinc; exact Hq.
Qed.

Lemma lift_branch_eq_same_ctx : forall G Delta D1 alpha beta s_u s_v u v1 b1 b2,
  is_closed alpha = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm G) D1 ->
  (forall p, In p Delta -> In p D1) ->
  has_type G u s_u ->
  has_type G v1 s_v ->
  muIPV_nd G D1 (FmSub s_v s_u v1 u) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmEq beta b1 b2) ->
  muIPV_nd (alpha :: G)
    (FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmEq beta b1 b2).
Proof.
  intros G Delta D1 alpha beta s_u s_v u v1 b1 b2 Halp HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := alpha :: G).
  set (D2 := FmSub alpha s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) alpha) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (HD2 : Forall (wf_fm G1) D2).
  { unfold D2; constructor;
      [ apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto]
      | apply Forall_map_fm_shift; [exact Halp | exact HD1] ]. }
  assert (Hv1_u : muIPV_nd G1 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift u))).
  { pose proof (ND_Weak _ _ G D1 alpha _ Halp Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G1 D2 (FmSub alpha s_u (TmVar 0) (tm_shift u))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr).
  - constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right.
    apply in_map_iff in Hp as [q [<- Hq]].
    apply in_map, Hinc; exact Hq.
Qed.

Lemma fst_sub_nd : forall G Delta s1 s2 u,
  Forall (wf_fm G) Delta ->
  has_type G u (TyProd s1 s2) ->
  muIPV_nd G Delta (FmSub s1 (TyProd s1 s2) (TmFst u) u).
Proof.
  intros G Delta s1 s2 u HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (has_type_closed _ _ _ Hu) as Hc; unfold is_closed in Hc; cbn [wf_ty] in Hc;
    apply andb_true_iff in Hc as [Hs1 Hs2].
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) u (TmPair (TmFst u) (TmSnd u))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 u Hu)]).
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub s1 (TyProd s1 s2) (TmFst u) (TmPair (TmFst u) (TmSnd u)))
                         (FmOr (FmOr (FmGuardEq s1 (TyProd s1 s2)
                                       (FmEq s1 (TmFst u) (TmPair (TmFst u) (TmSnd u))))
                                     (FmSub s1 s1 (TmFst u) (TmFst u)))
                               (FmSub s1 s2 (TmFst u) (TmSnd u)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G s1 s1 s2 _ _ _ (T_Fst _ _ _ _ Hu) (T_Fst _ _ _ _ Hu) (T_Snd _ _ _ _ Hu))]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Heta |].
  eapply (nd_iff_r _ _ _ _ _ _ HS2).
  apply ND_OrI1; [apply WF_Sub; [eapply T_Fst; exact Hu | eapply T_Snd; exact Hu] |].
  apply ND_OrI2;
    [ apply wf_fm_GuardEq; [exact Hctx | intros Heq; symmetry in Heq;
        pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia]
    | apply sub_refl_nd; [exact Hs1 | exact HDel | eapply T_Fst; exact Hu] ].
Qed.

Lemma snd_sub_nd : forall G Delta s1 s2 u,
  Forall (wf_fm G) Delta ->
  has_type G u (TyProd s1 s2) ->
  muIPV_nd G Delta (FmSub s2 (TyProd s1 s2) (TmSnd u) u).
Proof.
  intros G Delta s1 s2 u HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (has_type_closed _ _ _ Hu) as Hc; unfold is_closed in Hc; cbn [wf_ty] in Hc;
    apply andb_true_iff in Hc as [Hs1 Hs2].
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) u (TmPair (TmFst u) (TmSnd u))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 u Hu)]).
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub s2 (TyProd s1 s2) (TmSnd u) (TmPair (TmFst u) (TmSnd u)))
                         (FmOr (FmOr (FmGuardEq s2 (TyProd s1 s2)
                                       (FmEq s2 (TmSnd u) (TmPair (TmFst u) (TmSnd u))))
                                     (FmSub s2 s1 (TmSnd u) (TmFst u)))
                               (FmSub s2 s2 (TmSnd u) (TmSnd u)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G s2 s1 s2 _ _ _ (T_Snd _ _ _ _ Hu) (T_Fst _ _ _ _ Hu) (T_Snd _ _ _ _ Hu))]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Heta |].
  eapply (nd_iff_r _ _ _ _ _ _ HS2).
  apply ND_OrI2.
  - apply WF_Or;
      [ apply wf_fm_GuardEq; [exact Hctx | intros Heq; symmetry in Heq;
          pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia]
      | apply WF_Sub; [eapply T_Snd; exact Hu | eapply T_Fst; exact Hu] ].
  - apply sub_refl_nd; [exact Hs2 | exact HDel | eapply T_Snd; exact Hu].
Qed.

Lemma out_sub_nd : forall G Delta F u,
  Forall (wf_fm G) Delta ->
  has_type G u (TyMu F) ->
  muIPV_nd G Delta (FmSub (unfold_mu F) (TyMu F) (TmOut u) u).
Proof.
  intros G Delta F u HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (has_type_closed _ _ _ Hu) as HcMu.
  pose proof (is_closed_unfold_mu F HcMu) as HcUnf.
  assert (Hout : has_type G (TmOut u) (unfold_mu F)) by (apply T_Out; exact Hu).
  assert (Heta : muIPV_nd G Delta (FmEq (TyMu F) (TmIn F (TmOut u)) u))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Eta Intuitionistic G F u Hu)]).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub (unfold_mu F) (TyMu F) (TmOut u) (TmIn F (TmOut u)))
                         (FmOr (FmGuardEq (unfold_mu F) (TyMu F)
                                 (FmEq (unfold_mu F) (TmOut u) (TmIn F (TmOut u))))
                               (FmSub (unfold_mu F) (unfold_mu F) (TmOut u) (TmOut u)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G (unfold_mu F) F (TmOut u) (TmOut u) HcMu Hout Hout)]).
  eapply ipv_sub_eq_r; [exact Heta |].
  eapply (nd_iff_r _ _ _ _ _ _ HS4).
  apply ND_OrI2.
  - apply wf_fm_GuardEq; [exact Hctx |].
    intros Heq.
    destruct (ty_eq_dec (unfold_mu F) (TyMu F)) as [_|Hne]; [| contradiction].
    apply WF_Eq; [exact Hout | rewrite Heq; apply T_In; [exact HcMu | exact Hout]].
  - apply sub_refl_nd; [exact HcUnf | exact HDel | exact Hout].
Qed.

Lemma has_type_branches_length : forall G alphas betas bs,
  has_type_branches G alphas betas bs ->
  length bs = length alphas.
Proof.
  intros G alphas betas bs H; induction H; simpl; auto.
Qed.

Lemma has_type_branches_weaken : forall G rho alphas betas bs,
  wf_ctx G = true ->
  is_closed rho = true ->
  forallb is_closed alphas = true ->
  has_type_branches G alphas betas bs ->
  has_type_branches (rho :: G) alphas betas (map (tm_ren (up_ren S)) bs).
Proof.
  intros G rho alphas betas bs Hctx Hrho Halp Hbs.
  eapply (proj2 has_type_ren_mut);
    [exact Hbs | apply wf_ctx_cons; auto | exact Halp | intros x a Hx; exact Hx].
Qed.

Lemma forallb_closed_nth : forall args j a,
  forallb is_closed args = true ->
  nth_error args j = Some a ->
  is_closed a = true.
Proof.
  intros args j a Hcl Hnth.
  rewrite forallb_forall in Hcl.
  apply Hcl; eapply nth_error_In; exact Hnth.
Qed.

Lemma ty_inst_prefix_eq : forall K k alphas betas,
  wf_ty k K = true ->
  k <= length alphas ->
  length alphas = length betas ->
  (forall j, j < k -> nth_error alphas j = nth_error betas j) ->
  ty_inst alphas K = ty_inst betas K.
Proof.
  intros K k alphas betas Hwf Hle Hlen Hpre.
  unfold ty_inst.
  apply (ty_subst_ext_wf K k _ _ Hwf).
  intros j Hj.
  unfold list_ty_subst; rewrite (Hpre j Hj), Hlen; reflexivity.
Qed.

Lemma ipv_pair_cong_nd : forall G Delta s1 s2 a1 a2 b1 b2,
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  inversion Hwa; inversion Hwb; subst.
  assert (Hs1 : is_closed s1 = true) by (eapply has_type_closed; eauto).
  assert (Hs2 : is_closed s2 = true) by (eapply has_type_closed; eauto).
  assert (Hf1 : has_type (s1 :: G) (TmPair (TmVar 0) (tm_shift b1)) (TyProd s1 s2))
    by (apply T_Pair; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta s1 (TyProd s1 s2) _ a1 a2 Hf1 Ha) as Hc1.
  unfold tm_subst0 in Hc1; simpl in Hc1; rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (s2 :: G) (TmPair (tm_shift a2) (TmVar 0)) (TyProd s1 s2))
    by (apply T_Pair; [apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta s2 (TyProd s1 s2) _ b1 b2 Hf2 Hb) as Hc2.
  unfold tm_subst0 in Hc2; simpl in Hc2; rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Lemma map_up_up_S_eq : forall bs,
  map (tm_ren (up_ren (up_ren S))) (map (tm_ren (up_ren S)) bs) =
  map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs).
Proof.
  intro bs; rewrite !map_map; apply map_ext; intro b.
  rewrite !tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity.
Qed.

(** *** Functorial Congruence Law for [\mathsf{map}] *)
Lemma map_ext_nd : forall K G Delta alphas betas bs1 bs2 u,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas betas bs1 ->
  has_type_branches G alphas betas bs2 ->
  has_type G u (ty_inst alphas K) ->
  (forall j alpha_j beta_j b1 b2,
     nth_error alphas j = Some alpha_j ->
     nth_error betas j = Some beta_j ->
     nth_error bs1 j = Some b1 ->
     nth_error bs2 j = Some b2 ->
     muIPV_nd (alpha_j :: G)
       (FmSub alpha_j (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmEq beta_j b1 b2)) ->
  muIPV_nd G Delta (FmEq (ty_inst betas K) (TmMap K u bs1) (TmMap K u bs2)).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros G Delta alphas betas bs1 bs2 u Hwf Halp Hbet Hlen HDel Hbs1 Hbs2 Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyZero) with TyZero in Hu.
    change (ty_inst betas TyZero) with TyZero.
    apply ND_BotE.
    + apply WF_Eq;
        [ apply (T_Map G TyZero alphas betas u bs1 Hctx eq_refl Halp Hbet Hlen Hu Hbs1)
        | apply (T_Map G TyZero alphas betas u bs2 Hctx eq_refl Halp Hbet Hlen Hu Hbs2) ].
    + apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u Hu)].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu.
    change (ty_inst betas TyOne) with TyOne.
    assert (Hu_unit : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hf1 : has_type (TyOne :: G) (TmMap TyOne (TmVar 0) (map (tm_ren (up_ren S)) bs1)) TyOne).
    { change TyOne with (ty_inst betas TyOne) at 3.
      apply (T_Map (TyOne :: G) TyOne alphas betas (TmVar 0) _ (wf_ctx_cons TyOne G eq_refl Hctx)
               eq_refl Halp Hbet Hlen (T_Var (TyOne :: G) 0 TyOne (wf_ctx_cons TyOne G eq_refl Hctx) eq_refl));
        apply has_type_branches_weaken; auto. }
    assert (Hf2 : has_type (TyOne :: G) (TmMap TyOne (TmVar 0) (map (tm_ren (up_ren S)) bs2)) TyOne).
    { change TyOne with (ty_inst betas TyOne) at 3.
      apply (T_Map (TyOne :: G) TyOne alphas betas (TmVar 0) _ (wf_ctx_cons TyOne G eq_refl Hctx)
               eq_refl Halp Hbet Hlen (T_Var (TyOne :: G) 0 TyOne (wf_ctx_cons TyOne G eq_refl Hctx) eq_refl));
        apply has_type_branches_weaken; auto. }
    assert (Hsub_bs : forall bs,
      tm_subst0 u (TmMap TyOne (TmVar 0) (map (tm_ren (up_ren S)) bs)) = TmMap TyOne u bs).
    { intro bs; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    assert (Hsub_u : forall bs,
      tm_subst0 TmUnit (TmMap TyOne (TmVar 0) (map (tm_ren (up_ren S)) bs)) = TmMap TyOne TmUnit bs).
    { intro bs; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    pose proof (ipv_eq_cong G Delta TyOne TyOne _ u TmUnit Hf1 Hu_unit) as Hc1.
    rewrite Hsub_bs, Hsub_u in Hc1.
    pose proof (ipv_eq_cong G Delta TyOne TyOne _ u TmUnit Hf2 Hu_unit) as Hc2.
    rewrite Hsub_bs, Hsub_u in Hc2.
    assert (Hm1 : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit bs1) TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G alphas betas bs1 Hctx Halp Hbet Hlen Hbs1)]).
    assert (Hm2 : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit bs2) TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G alphas betas bs2 Hctx Halp Hbet Hlen Hbs2)]).
    eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hm1 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc2 | exact Hm2]]].
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [alpha_j|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    destruct (nth_error betas j) as [beta_j|] eqn:Ebj; [| apply nth_error_None in Ebj; lia].
    pose proof (has_type_branches_length _ _ _ _ Hbs1) as Hlen1.
    pose proof (has_type_branches_length _ _ _ _ Hbs2) as Hlen2.
    destruct (nth_error bs1 j) as [b1|] eqn:Eb1; [| apply nth_error_None in Eb1; lia].
    destruct (nth_error bs2 j) as [b2|] eqn:Eb2; [| apply nth_error_None in Eb2; lia].
    assert (HTI_a : ty_inst alphas (TyVar j) = alpha_j)
      by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (HTI_b : ty_inst betas (TyVar j) = beta_j)
      by (unfold ty_inst, list_ty_subst; simpl; rewrite Ebj; reflexivity).
    rewrite HTI_a in Hu; rewrite HTI_b.
    pose proof (forallb_closed_nth alphas j alpha_j Halp Eaj) as Hc_aj.
    pose proof (Hbr j alpha_j beta_j b1 b2 Eaj Ebj Eb1 Eb2) as Hbr_j.
    rewrite HTI_a in Hbr_j.
    assert (HwSub : wf_fm (alpha_j :: G) (FmSub alpha_j alpha_j (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hsub_uu : muIPV_nd G Delta (fm_subst0 u (FmSub alpha_j alpha_j (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Hc_aj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta alpha_j u _ _ Hc_aj HDel Hu HwSub Hbr_j Hsub_uu) as Hsub_eq.
    change (muIPV_nd G Delta (FmEq beta_j (tm_subst0 u b1) (tm_subst0 u b2))) in Hsub_eq.
    assert (Hm1 : muIPV_nd G Delta (FmEq beta_j (TmMap (TyVar j) u bs1) (tm_subst0 u b1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas betas bs1 j alpha_j beta_j b1 u Hctx Halp Hbet Hlen Hbs1 Eaj Ebj Eb1 Hu)]).
    assert (Hm2 : muIPV_nd G Delta (FmEq beta_j (TmMap (TyVar j) u bs2) (tm_subst0 u b2)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas betas bs2 j alpha_j beta_j b2 u Hctx Halp Hbet Hlen Hbs2 Eaj Ebj Eb2 Hu)]).
    eapply ipv_eq_trans; [exact Hm1 | eapply ipv_eq_trans; [exact Hsub_eq | apply ipv_eq_sym; exact Hm2]].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sB1 := ty_inst betas K1);  set (sB2 := ty_inst betas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsB1 : is_closed sB1 = true) by (apply is_closed_inst; [rewrite <- Hlen; exact Hwf1 | exact Hbet]).
    assert (HsB2 : is_closed sB2 = true) by (apply is_closed_inst; [rewrite <- Hlen; exact Hwf2 | exact Hbet]).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu.
    change (ty_inst betas (TySum K1 K2)) with (TySum sB1 sB2).
    assert (HwGoal : wf_fm G (FmEq (TySum sB1 sB2) (TmMap (TySum K1 K2) u bs1) (TmMap (TySum K1 K2) u bs2))).
    { apply WF_Eq;
        [ apply (T_Map G (TySum K1 K2) alphas betas u bs1 Hctx); [simpl; rewrite Hwf1, Hwf2; reflexivity | auto | auto | auto | exact Hu | exact Hbs1]
        | apply (T_Map G (TySum K1 K2) alphas betas u bs2 Hctx); [simpl; rewrite Hwf1, Hwf2; reflexivity | auto | auto | auto | exact Hu | exact Hbs2] ]. }
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sA1 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sA1 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))) _);
        [exact HwGoal | exact Hu | apply nd_hyp0; auto |].
      set (G1 := sA1 :: G).
      set (D1 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)
                 :: FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))
                 :: map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) (TySum sA1 sA2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hu1 | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs1' := map (tm_ren (up_ren S)) bs1).
      set (bs2' := map (tm_ren (up_ren S)) bs2).
      assert (Hbs1' : has_type_branches G1 alphas betas bs1') by (apply has_type_branches_weaken; auto).
      assert (Hbs2' : has_type_branches G1 alphas betas bs2') by (apply has_type_branches_weaken; auto).
      change (fm_shift (FmEq (TySum sB1 sB2) (TmMap (TySum K1 K2) u bs1) (TmMap (TySum K1 K2) u bs2)))
        with (FmEq (TySum sB1 sB2) (TmMap (TySum K1 K2) (tm_shift u) bs1') (TmMap (TySum K1 K2) (tm_shift u) bs2')).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hsub_map : forall bs' w,
        tm_subst0 w (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
        TmMap (TySum K1 K2) w bs').
      { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
        rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      assert (Hf_m1 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1')) (TySum sB1 sB2)).
      { apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs1'] ]. }
      assert (Hf_m2 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2')) (TySum sB1 sB2)).
      { apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs2'] ]. }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_m1 Heq_u) as Hc1.
      rewrite !Hsub_map in Hc1.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_m2 Heq_u) as Hc2.
      rewrite !Hsub_map in Hc2.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bs1')
                          (TmInl sB1 sB2 (TmMap K1 (TmVar 0) bs1'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas betas bs1' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen Hbs1' Hv1)]).
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bs2')
                          (TmInl sB1 sB2 (TmMap K1 (TmVar 0) bs2'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas betas bs2' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen Hbs2' Hv1)]).
      assert (HIH1 : muIPV_nd G1 D1 (FmEq sB1 (TmMap K1 (TmVar 0) bs1') (TmMap K1 (TmVar 0) bs2'))).
      { apply (IH1 G1 D1 alphas betas bs1' bs2' (TmVar 0) Hwf1 Halp Hbet Hlen HD1 Hbs1' Hbs2' Hv1).
        intros j aj bj b1' b2' Eaj Ebj Eb1' Eb2'.
        unfold bs1' in Eb1'; rewrite nth_error_map in Eb1'.
        unfold bs2' in Eb2'; rewrite nth_error_map in Eb2'.
        destruct (nth_error bs1 j) as [b1|] eqn:Eb1; simpl in Eb1'; [inversion Eb1'; subst | discriminate].
        destruct (nth_error bs2 j) as [b2|] eqn:Eb2; simpl in Eb2'; [inversion Eb2'; subst | discriminate].
        exact (lift_branch_eq_hyp G Delta D1 aj bj sA1 (TySum sA1 sA2) sA1 u (TmVar 0) b1 b2
                 (forallb_closed_nth _ _ _ Halp Eaj) HsA1 HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv1 Hsub_v1 (Hbr j aj bj b1 b2 Eaj Ebj Eb1 Eb2)). }
      assert (Hf_inl : has_type (sB1 :: G1) (TmInl sB1 sB2 (TmVar 0)) (TySum sB1 sB2))
        by (apply T_Inl; [exact HsB2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sB1 (TySum sB1 sB2) _ _ _ Hf_inl HIH1) as Hinl_eq.
      unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
      eapply ipv_eq_trans; [exact Hc1 |].
      eapply ipv_eq_trans; [exact Hd5_1 |].
      eapply ipv_eq_trans; [exact Hinl_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc2 | exact Hd5_2].
    + set (ExR := FmBExistsSub sA2 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sA2 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))) _);
        [exact HwGoal | exact Hu | apply nd_hyp0; auto |].
      set (G1 := sA2 :: G).
      set (D1 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)
                 :: FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))
                 :: map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) (TySum sA1 sA2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hu1 | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs1' := map (tm_ren (up_ren S)) bs1).
      set (bs2' := map (tm_ren (up_ren S)) bs2).
      assert (Hbs1' : has_type_branches G1 alphas betas bs1') by (apply has_type_branches_weaken; auto).
      assert (Hbs2' : has_type_branches G1 alphas betas bs2') by (apply has_type_branches_weaken; auto).
      change (fm_shift (FmEq (TySum sB1 sB2) (TmMap (TySum K1 K2) u bs1) (TmMap (TySum K1 K2) u bs2)))
        with (FmEq (TySum sB1 sB2) (TmMap (TySum K1 K2) (tm_shift u) bs1') (TmMap (TySum K1 K2) (tm_shift u) bs2')).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hsub_map : forall bs' w,
        tm_subst0 w (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
        TmMap (TySum K1 K2) w bs').
      { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
        rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      assert (Hf_m1 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1')) (TySum sB1 sB2)).
      { apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs1'] ]. }
      assert (Hf_m2 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2')) (TySum sB1 sB2)).
      { apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs2'] ]. }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_m1 Heq_u) as Hc1.
      rewrite !Hsub_map in Hc1.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_m2 Heq_u) as Hc2.
      rewrite !Hsub_map in Hc2.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bs1')
                          (TmInr sB1 sB2 (TmMap K2 (TmVar 0) bs1'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas betas bs1' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen Hbs1' Hv2)]).
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bs2')
                          (TmInr sB1 sB2 (TmMap K2 (TmVar 0) bs2'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas betas bs2' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen Hbs2' Hv2)]).
      assert (HIH2 : muIPV_nd G1 D1 (FmEq sB2 (TmMap K2 (TmVar 0) bs1') (TmMap K2 (TmVar 0) bs2'))).
      { apply (IH2 G1 D1 alphas betas bs1' bs2' (TmVar 0) Hwf2 Halp Hbet Hlen HD1 Hbs1' Hbs2' Hv2).
        intros j aj bj b1' b2' Eaj Ebj Eb1' Eb2'.
        unfold bs1' in Eb1'; rewrite nth_error_map in Eb1'.
        unfold bs2' in Eb2'; rewrite nth_error_map in Eb2'.
        destruct (nth_error bs1 j) as [b1|] eqn:Eb1; simpl in Eb1'; [inversion Eb1'; subst | discriminate].
        destruct (nth_error bs2 j) as [b2|] eqn:Eb2; simpl in Eb2'; [inversion Eb2'; subst | discriminate].
        exact (lift_branch_eq_hyp G Delta D1 aj bj sA2 (TySum sA1 sA2) sA2 u (TmVar 0) b1 b2
                 (forallb_closed_nth _ _ _ Halp Eaj) HsA2 HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv2 Hsub_v2 (Hbr j aj bj b1 b2 Eaj Ebj Eb1 Eb2)). }
      assert (Hf_inr : has_type (sB2 :: G1) (TmInr sB1 sB2 (TmVar 0)) (TySum sB1 sB2))
        by (apply T_Inr; [exact HsB1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sB2 (TySum sB1 sB2) _ _ _ Hf_inr HIH2) as Hinr_eq.
      unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
      eapply ipv_eq_trans; [exact Hc1 |].
      eapply ipv_eq_trans; [exact Hd5_1 |].
      eapply ipv_eq_trans; [exact Hinr_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc2 | exact Hd5_2].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sB1 := ty_inst betas K1);  set (sB2 := ty_inst betas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu.
    change (ty_inst betas (TyProd K1 K2)) with (TyProd sB1 sB2).
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hsub_map : forall bs w,
      tm_subst0 w (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) =
      TmMap (TyProd K1 K2) w bs).
    { intros bs w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    assert (Hf_m1 : has_type (TyProd sA1 sA2 :: G)
                      (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1)) (TyProd sB1 sB2)).
    { apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas betas (TmVar 0) _);
        [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
        | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [exact Hctx | solve_closed | exact Halp | exact Hbs1] ]. }
    assert (Hf_m2 : has_type (TyProd sA1 sA2 :: G)
                      (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2)) (TyProd sB1 sB2)).
    { apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas betas (TmVar 0) _);
        [solve_ctx | simpl; rewrite Hwf1, Hwf2; reflexivity | exact Halp | exact Hbet | exact Hlen
        | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [exact Hctx | solve_closed | exact Halp | exact Hbs2] ]. }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sB1 sB2) _ _ _ Hf_m1 Heta) as Hc1.
    rewrite !Hsub_map in Hc1.
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sB1 sB2) _ _ _ Hf_m2 Heta) as Hc2.
    rewrite !Hsub_map in Hc2.
    assert (Hd5_1 : muIPV_nd G Delta
                      (FmEq (TyProd sB1 sB2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs1)
                        (TmPair (TmMap K1 (TmFst u) bs1) (TmMap K2 (TmSnd u) bs1))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 alphas betas bs1 _ _ Hctx Hwf1 Hwf2 Halp Hbet Hlen Hbs1 (T_Fst _ _ _ _ Hu) (T_Snd _ _ _ _ Hu))]).
    assert (Hd5_2 : muIPV_nd G Delta
                      (FmEq (TyProd sB1 sB2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs2)
                        (TmPair (TmMap K1 (TmFst u) bs2) (TmMap K2 (TmSnd u) bs2))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 alphas betas bs2 _ _ Hctx Hwf1 Hwf2 Halp Hbet Hlen Hbs2 (T_Fst _ _ _ _ Hu) (T_Snd _ _ _ _ Hu))]).
    assert (HIH1 : muIPV_nd G Delta (FmEq sB1 (TmMap K1 (TmFst u) bs1) (TmMap K1 (TmFst u) bs2))).
    { apply (IH1 G Delta alphas betas bs1 bs2 (TmFst u) Hwf1 Halp Hbet Hlen HDel Hbs1 Hbs2 (T_Fst _ _ _ _ Hu)).
      intros j aj bj b1 b2 Eaj Ebj Eb1 Eb2.
      exact (lift_branch_eq_same_ctx G Delta Delta aj bj (TyProd sA1 sA2) sA1 u (TmFst u) b1 b2
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu (T_Fst _ _ _ _ Hu) (fst_sub_nd _ _ _ _ _ HDel Hu)
               (Hbr j aj bj b1 b2 Eaj Ebj Eb1 Eb2)). }
    assert (HIH2 : muIPV_nd G Delta (FmEq sB2 (TmMap K2 (TmSnd u) bs1) (TmMap K2 (TmSnd u) bs2))).
    { apply (IH2 G Delta alphas betas bs1 bs2 (TmSnd u) Hwf2 Halp Hbet Hlen HDel Hbs1 Hbs2 (T_Snd _ _ _ _ Hu)).
      intros j aj bj b1 b2 Eaj Ebj Eb1 Eb2.
      exact (lift_branch_eq_same_ctx G Delta Delta aj bj (TyProd sA1 sA2) sA2 u (TmSnd u) b1 b2
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu (T_Snd _ _ _ _ Hu) (snd_sub_nd _ _ _ _ _ HDel Hu)
               (Hbr j aj bj b1 b2 Eaj Ebj Eb1 Eb2)). }
    eapply ipv_eq_trans; [exact Hc1 |].
    eapply ipv_eq_trans; [exact Hd5_1 |].
    eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact HIH1 | exact HIH2] |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc2 | exact Hd5_2].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (F_B := ty_subst (up_ty (list_ty_subst betas)) H).
    set (muA := TyMu F_A).
    set (muB := TyMu F_B).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    assert (HcMuB : is_closed muB = true)
      by (change muB with (ty_inst betas (TyMu H)); apply is_closed_inst; [simpl; rewrite <- Hlen; exact Hwf | exact Hbet]).
    change (ty_inst alphas (TyMu H)) with muA in Hu.
    change (ty_inst betas (TyMu H)) with muB.
    set (bs1_1 := map (tm_ren (up_ren S)) bs1).
    set (bs2_1 := map (tm_ren (up_ren S)) bs2).
    set (phi := FmEq muB (TmMap (TyMu H) (TmVar 0) bs1_1) (TmMap (TyMu H) (TmVar 0) bs2_1)).
    assert (Hbs1_1 : has_type_branches (muA :: G) alphas betas bs1_1)
      by (apply has_type_branches_weaken; auto).
    assert (Hbs2_1 : has_type_branches (muA :: G) alphas betas bs2_1)
      by (apply has_type_branches_weaken; auto).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_Eq;
        [ change muB with (ty_inst betas (TyMu H));
          apply (T_Map (muA :: G) (TyMu H) alphas betas (TmVar 0) bs1_1 ltac:(solve_ctx) Hwf Halp Hbet Hlen (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs1_1)
        | change muB with (ty_inst betas (TyMu H));
          apply (T_Map (muA :: G) (TyMu H) alphas betas (TmVar 0) bs2_1 ltac:(solve_ctx) Hwf Halp Hbet Hlen (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs2_1) ]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_Eq _ _ _))]).
    assert (Hall_sub : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hy : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hy).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hy | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (Hy_sub_u : muIPV_nd G1 D1 (FmSub muA muA (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (HIH : muIPV_nd G1 D1 IH_ante)
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hy)]).
      assert (Hsub_map : forall bs' w,
        tm_subst0 w (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
        TmMap (TyMu H) w bs').
      { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
        rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      assert (Hf_m1 : has_type (muA :: G1) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1)) muB).
      { change muB with (ty_inst betas (TyMu H)).
        apply (T_Map (muA :: G1) (TyMu H) alphas betas (TmVar 0) _);
          [solve_ctx | exact Hwf | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | exact HcMuA | exact Halp | exact Hbs1_1] ]. }
      assert (Hf_m2 : has_type (muA :: G1) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs2_1)) muB).
      { change muB with (ty_inst betas (TyMu H)).
        apply (T_Map (muA :: G1) (TyMu H) alphas betas (TmVar 0) _);
          [solve_ctx | exact Hwf | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | exact HcMuA | exact Halp | exact Hbs2_1] ]. }
      pose proof (ipv_eq_cong G1 D1 muA muB _ _ _ Hf_m1 (ipv_eq_sym _ _ _ _ _ Heta)) as Hc1.
      rewrite !Hsub_map in Hc1.
      pose proof (ipv_eq_cong G1 D1 muA muB _ _ _ Hf_m2 (ipv_eq_sym _ _ _ _ _ Heta)) as Hc2.
      rewrite !Hsub_map in Hc2.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq muB
                          (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) bs1_1)
                          (TmIn F_B (TmMap H (TmOut (TmVar 0))
                            (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1) :: bs1_1)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H alphas betas bs1_1 (TmOut (TmVar 0)) ltac:(solve_ctx) Hwf Halp Hbet Hlen Hbs1_1 Hout)]).
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq muB
                          (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) bs2_1)
                          (TmIn F_B (TmMap H (TmOut (TmVar 0))
                            (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs2_1) :: bs2_1)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H alphas betas bs2_1 (TmOut (TmVar 0)) ltac:(solve_ctx) Hwf Halp Hbet Hlen Hbs2_1 Hout)]).
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA.
      pose proof (unfold_mu_cons_ty_inst betas H ltac:(rewrite <- Hlen; exact Hwf) Hbet) as HunfB.
      change (ty_inst alphas (TyMu H)) with muA in HunfA.
      change (ty_inst betas (TyMu H)) with muB in HunfB.
      assert (Hout_inst : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      set (b0_1 := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1)).
      set (b0_2 := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs2_1)).
      assert (HIH_H : muIPV_nd G1 D1
                        (FmEq (ty_inst (muB :: betas) H)
                          (TmMap H (TmOut (TmVar 0)) (b0_1 :: bs1_1))
                          (TmMap H (TmOut (TmVar 0)) (b0_2 :: bs2_1)))).
      { apply (IHH G1 D1 (muA :: alphas) (muB :: betas) (b0_1 :: bs1_1) (b0_2 :: bs2_1) (TmOut (TmVar 0)));
          [ exact Hwf
          | simpl; rewrite HcMuA, Halp; reflexivity
          | simpl; rewrite HcMuB, Hbet; reflexivity
          | simpl; f_equal; exact Hlen
          | exact HD1
          | apply TB_Cons; [exact Hf_m1 | exact Hbs1_1]
          | apply TB_Cons; [exact Hf_m2 | exact Hbs2_1]
          | exact Hout_inst
          |].
        intros [|j] aj bj b1' b2' Eaj Ebj Eb1' Eb2'; simpl in Eaj, Ebj, Eb1', Eb2'.
        - inversion Eaj; inversion Ebj; inversion Eb1'; inversion Eb2'; subst.
          rewrite <- HunfA.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (Hz : has_type G2 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
          assert (HD2 : Forall (wf_fm G2) D2)
            by (constructor; [apply WF_Sub; [exact Hz | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
          pose proof (ND_Weak _ _ G1 D1 muA IH_ante HcMuA HIH) as HIH2.
          assert (HIH2w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Sub; [exact Hz | apply has_type_weaken; auto] | exact HIH2]).
          unfold IH_ante in HIH2w; simpl in HIH2w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH2w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        Hz (has_type_weaken _ _ _ _ HcMuA Hout) HIH2w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          unfold phi in Hinst; cbn [fm_ren tm_ren up_ren scons] in Hinst.
          unfold b0_1, b0_2, bs1_1, bs2_1 in Hinst |- *.
          rewrite !map_up_up_S_eq in Hinst.
          exact Hinst.
        - rewrite <- HunfA.
          unfold bs1_1 in Eb1'; rewrite nth_error_map in Eb1'.
          unfold bs2_1 in Eb2'; rewrite nth_error_map in Eb2'.
          destruct (nth_error bs1 j) as [b1|] eqn:Eb1; simpl in Eb1'; [inversion Eb1'; subst | discriminate].
          destruct (nth_error bs2 j) as [b2|] eqn:Eb2; simpl in Eb2'; [inversion Eb2'; subst | discriminate].
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hy] | exact Hy_sub_u]).
          exact (lift_branch_eq_hyp G Delta D1 aj bj muA muA (unfold_mu F_A) u (TmOut (TmVar 0)) b1 b2
                   (forallb_closed_nth _ _ _ Halp Eaj) HcMuA HDel HD1
                   (fun p Hp => or_intror (or_intror Hp))
                   Hu Hout Hout_sub_u (Hbr j aj bj b1 b2 Eaj Ebj Eb1 Eb2)). }
      rewrite <- HunfB in HIH_H.
      assert (Hf_in : has_type (unfold_mu F_B :: G1) (TmIn F_B (TmVar 0)) muB)
        by (apply T_In; [exact HcMuB | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuB | solve_ctx] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_B) muB _ _ _ Hf_in HIH_H) as Hin_eq.
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      eapply ipv_eq_trans; [exact Hc1 |].
      eapply ipv_eq_trans; [exact Hd5_1 |].
      eapply ipv_eq_trans; [exact Hin_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc2 | exact Hd5_2]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall_sub
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    unfold phi, fm_subst0 in Hres; cbn [fm_subst tm_subst scons] in Hres.
    assert (Hmap_id_sub : forall bs,
      map (tm_subst (up_tm (scons u TmVar))) (map (tm_ren (up_ren S)) bs) = bs).
    { intro bs; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    unfold bs1_1, bs2_1 in Hres; rewrite !Hmap_id_sub in Hres.
    exact Hres.
Qed.

(** *** Functorial Identity Law (with Active Prefix [k_{\mathrm{id}}]) for [\mathsf{map}] *)
Lemma map_id_prefix_nd : forall K k_id G Delta alphas betas bs u,
  wf_ty k_id K = true ->
  k_id <= length alphas ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  (forall j, j < k_id -> nth_error alphas j = nth_error betas j) ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas betas bs ->
  has_type G u (ty_inst alphas K) ->
  (forall j alpha_j bj,
     j < k_id ->
     nth_error alphas j = Some alpha_j ->
     nth_error bs j = Some bj ->
     muIPV_nd (alpha_j :: G)
       (FmSub alpha_j (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmEq alpha_j bj (TmVar 0))) ->
  muIPV_nd G Delta (FmEq (ty_inst alphas K) (TmMap K u bs) u).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros k_id G Delta alphas betas bs u Hwf Hkle Halp Hbet Hlen Hpre HDel Hbs Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyZero) with TyZero in Hu.
    change (ty_inst alphas TyZero) with TyZero.
    apply ND_BotE.
    + apply WF_Eq;
        [ change TyZero with (ty_inst betas TyZero);
          apply (T_Map G TyZero alphas betas u bs Hctx eq_refl Halp Hbet Hlen Hu Hbs)
        | exact Hu ].
    + apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u Hu)].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu.
    change (ty_inst alphas TyOne) with TyOne.
    assert (Hu_unit : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hf : has_type (TyOne :: G) (TmMap TyOne (TmVar 0) (map (tm_ren (up_ren S)) bs)) TyOne).
    { change TyOne with (ty_inst betas TyOne) at 3.
      apply (T_Map (TyOne :: G) TyOne alphas betas (TmVar 0) _ (wf_ctx_cons TyOne G eq_refl Hctx)
               eq_refl Halp Hbet Hlen (T_Var (TyOne :: G) 0 TyOne (wf_ctx_cons TyOne G eq_refl Hctx) eq_refl));
        apply has_type_branches_weaken; auto. }
    pose proof (ipv_eq_cong G Delta TyOne TyOne _ u TmUnit Hf Hu_unit) as Hc.
    unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    assert (Hmap_id_sub : forall w,
      map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs) = bs).
    { intro w; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    rewrite !Hmap_id_sub in Hc.
    assert (Hm : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit bs) TmUnit))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G alphas betas bs Hctx Halp Hbet Hlen Hbs)]).
    eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hm | apply ipv_eq_sym; exact Hu_unit]].
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    assert (Hjlen : j < length alphas) by lia.
    destruct (nth_error alphas j) as [alpha_j|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    assert (Ebj : nth_error betas j = Some alpha_j) by (rewrite <- (Hpre j Hwf); exact Eaj).
    pose proof (has_type_branches_length _ _ _ _ Hbs) as Hlen_bs.
    destruct (nth_error bs j) as [bj|] eqn:Ebsj; [| apply nth_error_None in Ebsj; lia].
    assert (HTI_a : ty_inst alphas (TyVar j) = alpha_j)
      by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    rewrite HTI_a in Hu; rewrite HTI_a.
    pose proof (forallb_closed_nth alphas j alpha_j Halp Eaj) as Hc_aj.
    pose proof (Hbr j alpha_j bj Hwf Eaj Ebsj) as Hbr_j.
    rewrite HTI_a in Hbr_j.
    assert (HwSub : wf_fm (alpha_j :: G) (FmSub alpha_j alpha_j (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hsub_uu : muIPV_nd G Delta (fm_subst0 u (FmSub alpha_j alpha_j (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Hc_aj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta alpha_j u _ _ Hc_aj HDel Hu HwSub Hbr_j Hsub_uu) as Hsub_eq.
    change (muIPV_nd G Delta (FmEq alpha_j (tm_subst0 u bj) u)) in Hsub_eq.
    assert (Hm : muIPV_nd G Delta (FmEq alpha_j (TmMap (TyVar j) u bs) (tm_subst0 u bj)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas betas bs j alpha_j alpha_j bj u Hctx Halp Hbet Hlen Hbs Eaj Ebj Ebsj Hu)]).
    eapply ipv_eq_trans; [exact Hm | exact Hsub_eq].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    pose proof (wf_ty_mono K1 k_id (length alphas) Hkle Hwf1) as HwfA1.
    pose proof (wf_ty_mono K2 k_id (length alphas) Hkle Hwf2) as HwfA2.
    pose proof (ty_inst_prefix_eq K1 k_id alphas betas Hwf1 Hkle Hlen Hpre) as HeqT1.
    pose proof (ty_inst_prefix_eq K2 k_id alphas betas Hwf2 Hkle Hlen Hpre) as HeqT2.
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu |- *.
    assert (Hmap_ty : has_type G (TmMap (TySum K1 K2) u bs) (TySum sA1 sA2)).
    { replace (TySum sA1 sA2) with (ty_inst betas (TySum K1 K2))
        by (simpl; unfold sA1, sA2; rewrite HeqT1, HeqT2; reflexivity).
      apply (T_Map G (TySum K1 K2) alphas betas u bs Hctx);
        [simpl; rewrite HwfA1, HwfA2; reflexivity | exact Halp | exact Hbet | exact Hlen | exact Hu | exact Hbs]. }
    assert (HwGoal : wf_fm G (FmEq (TySum sA1 sA2) (TmMap (TySum K1 K2) u bs) u))
      by (apply WF_Eq; auto).
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sA1 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sA1 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))) _);
        [exact HwGoal | exact Hu | apply nd_hyp0; auto |].
      set (G1 := sA1 :: G).
      set (D1 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)
                 :: FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))
                 :: map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) (TySum sA1 sA2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hu1 | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas betas bs') by (apply has_type_branches_weaken; auto).
      change (fm_shift (FmEq (TySum sA1 sA2) (TmMap (TySum K1 K2) u bs) u))
        with (FmEq (TySum sA1 sA2) (TmMap (TySum K1 K2) (tm_shift u) bs') (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_m : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) (TySum sA1 sA2)).
      { replace (TySum sA1 sA2) with (ty_inst betas (TySum K1 K2)) at 2
          by (simpl; unfold sA1, sA2; rewrite HeqT1, HeqT2; reflexivity).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite HwfA1, HwfA2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs'] ]. }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sA1 sA2) _ _ _ Hf_m Heq_u) as Hc.
      unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
      assert (Hmap_id_sub : forall w,
        map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      rewrite !Hmap_id_sub in Hc.
      pose proof (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas betas bs' (TmVar 0)
                    ltac:(solve_ctx) HwfA1 HwfA2 Halp Hbet Hlen Hbs' Hv1) as Hd5_ax.
      rewrite <- HeqT1, <- HeqT2 in Hd5_ax.
      assert (Hd5 : muIPV_nd G1 D1
                      (FmEq (TySum sA1 sA2)
                        (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bs')
                        (TmInl sA1 sA2 (TmMap K1 (TmVar 0) bs'))))
        by (apply ND_Ax; [exact HD1 | exact Hd5_ax]).
      assert (HIH1 : muIPV_nd G1 D1 (FmEq sA1 (TmMap K1 (TmVar 0) bs') (TmVar 0))).
      { apply (IH1 k_id G1 D1 alphas betas bs' (TmVar 0) Hwf1 Hkle Halp Hbet Hlen Hpre HD1 Hbs' Hv1).
        intros j aj bj' Hj Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj'; [inversion Ebj'; subst | discriminate].
        pose proof (lift_branch_eq_hyp G Delta D1 aj aj sA1 (TySum sA1 sA2) sA1 u (TmVar 0) bj (TmVar 0)
                      (forallb_closed_nth _ _ _ Halp Eaj) HsA1 HDel HD1
                      (fun p Hp => or_intror (or_intror (or_intror Hp)))
                      Hu Hv1 Hsub_v1 (Hbr j aj bj Hj Eaj Ebj)) as Hlift.
        exact Hlift. }
      assert (Hf_inl : has_type (sA1 :: G1) (TmInl sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA1 (TySum sA1 sA2) _ _ _ Hf_inl HIH1) as Hinl_eq.
      unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
      eapply ipv_eq_trans; [exact Hc |].
      eapply ipv_eq_trans; [exact Hd5 |].
      eapply ipv_eq_trans; [exact Hinl_eq | apply ipv_eq_sym; exact Heq_u].
    + set (ExR := FmBExistsSub sA2 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sA2 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))) _);
        [exact HwGoal | exact Hu | apply nd_hyp0; auto |].
      set (G1 := sA2 :: G).
      set (D1 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)
                 :: FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))
                 :: map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) (TySum sA1 sA2)) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hu1 | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas betas bs') by (apply has_type_branches_weaken; auto).
      change (fm_shift (FmEq (TySum sA1 sA2) (TmMap (TySum K1 K2) u bs) u))
        with (FmEq (TySum sA1 sA2) (TmMap (TySum K1 K2) (tm_shift u) bs') (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_m : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) (TySum sA1 sA2)).
      { replace (TySum sA1 sA2) with (ty_inst betas (TySum K1 K2)) at 2
          by (simpl; unfold sA1, sA2; rewrite HeqT1, HeqT2; reflexivity).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _);
          [solve_ctx | simpl; rewrite HwfA1, HwfA2; reflexivity | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | solve_closed | exact Halp | exact Hbs'] ]. }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sA1 sA2) _ _ _ Hf_m Heq_u) as Hc.
      unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
      assert (Hmap_id_sub : forall w,
        map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      rewrite !Hmap_id_sub in Hc.
      pose proof (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas betas bs' (TmVar 0)
                    ltac:(solve_ctx) HwfA1 HwfA2 Halp Hbet Hlen Hbs' Hv2) as Hd5_ax.
      rewrite <- HeqT1, <- HeqT2 in Hd5_ax.
      assert (Hd5 : muIPV_nd G1 D1
                      (FmEq (TySum sA1 sA2)
                        (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bs')
                        (TmInr sA1 sA2 (TmMap K2 (TmVar 0) bs'))))
        by (apply ND_Ax; [exact HD1 | exact Hd5_ax]).
      assert (HIH2 : muIPV_nd G1 D1 (FmEq sA2 (TmMap K2 (TmVar 0) bs') (TmVar 0))).
      { apply (IH2 k_id G1 D1 alphas betas bs' (TmVar 0) Hwf2 Hkle Halp Hbet Hlen Hpre HD1 Hbs' Hv2).
        intros j aj bj' Hj Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj'; [inversion Ebj'; subst | discriminate].
        pose proof (lift_branch_eq_hyp G Delta D1 aj aj sA2 (TySum sA1 sA2) sA2 u (TmVar 0) bj (TmVar 0)
                      (forallb_closed_nth _ _ _ Halp Eaj) HsA2 HDel HD1
                      (fun p Hp => or_intror (or_intror (or_intror Hp)))
                      Hu Hv2 Hsub_v2 (Hbr j aj bj Hj Eaj Ebj)) as Hlift.
        exact Hlift. }
      assert (Hf_inr : has_type (sA2 :: G1) (TmInr sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA2 (TySum sA1 sA2) _ _ _ Hf_inr HIH2) as Hinr_eq.
      unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
      eapply ipv_eq_trans; [exact Hc |].
      eapply ipv_eq_trans; [exact Hd5 |].
      eapply ipv_eq_trans; [exact Hinr_eq | apply ipv_eq_sym; exact Heq_u].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    pose proof (wf_ty_mono K1 k_id (length alphas) Hkle Hwf1) as HwfA1.
    pose proof (wf_ty_mono K2 k_id (length alphas) Hkle Hwf2) as HwfA2.
    pose proof (ty_inst_prefix_eq K1 k_id alphas betas Hwf1 Hkle Hlen Hpre) as HeqT1.
    pose proof (ty_inst_prefix_eq K2 k_id alphas betas Hwf2 Hkle Hlen Hpre) as HeqT2.
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu |- *.
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hf_m : has_type (TyProd sA1 sA2 :: G)
                     (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) (TyProd sA1 sA2)).
    { replace (TyProd sA1 sA2) with (ty_inst betas (TyProd K1 K2)) at 2
        by (simpl; unfold sA1, sA2; rewrite HeqT1, HeqT2; reflexivity).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas betas (TmVar 0) _);
        [solve_ctx | simpl; rewrite HwfA1, HwfA2; reflexivity | exact Halp | exact Hbet | exact Hlen
        | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [exact Hctx | solve_closed | exact Halp | exact Hbs] ]. }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sA1 sA2) _ _ _ Hf_m Heta) as Hc.
    unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
    assert (Hmap_id_sub : forall w,
      map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs) = bs).
    { intro w; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    rewrite !Hmap_id_sub in Hc.
    pose proof (Ax_D5_Prod Intuitionistic G K1 K2 alphas betas bs (TmFst u) (TmSnd u)
                  Hctx HwfA1 HwfA2 Halp Hbet Hlen Hbs (T_Fst _ _ _ _ Hu) (T_Snd _ _ _ _ Hu)) as Hd5_ax.
    rewrite <- HeqT1, <- HeqT2 in Hd5_ax.
    assert (Hd5 : muIPV_nd G Delta
                    (FmEq (TyProd sA1 sA2)
                      (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs)
                      (TmPair (TmMap K1 (TmFst u) bs) (TmMap K2 (TmSnd u) bs))))
      by (apply ND_Ax; [exact HDel | exact Hd5_ax]).
    assert (HIH1 : muIPV_nd G Delta (FmEq sA1 (TmMap K1 (TmFst u) bs) (TmFst u))).
    { apply (IH1 k_id G Delta alphas betas bs (TmFst u) Hwf1 Hkle Halp Hbet Hlen Hpre HDel Hbs (T_Fst _ _ _ _ Hu)).
      intros j aj bj Hj Eaj Ebj.
      exact (lift_branch_eq_same_ctx G Delta Delta aj aj (TyProd sA1 sA2) sA1 u (TmFst u) bj (TmVar 0)
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu (T_Fst _ _ _ _ Hu) (fst_sub_nd _ _ _ _ _ HDel Hu)
               (Hbr j aj bj Hj Eaj Ebj)). }
    assert (HIH2 : muIPV_nd G Delta (FmEq sA2 (TmMap K2 (TmSnd u) bs) (TmSnd u))).
    { apply (IH2 k_id G Delta alphas betas bs (TmSnd u) Hwf2 Hkle Halp Hbet Hlen Hpre HDel Hbs (T_Snd _ _ _ _ Hu)).
      intros j aj bj Hj Eaj Ebj.
      exact (lift_branch_eq_same_ctx G Delta Delta aj aj (TyProd sA1 sA2) sA2 u (TmSnd u) bj (TmVar 0)
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu (T_Snd _ _ _ _ Hu) (snd_sub_nd _ _ _ _ _ HDel Hu)
               (Hbr j aj bj Hj Eaj Ebj)). }
    eapply ipv_eq_trans; [exact Hc |].
    eapply ipv_eq_trans; [exact Hd5 |].
    eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact HIH1 | exact HIH2] | apply ipv_eq_sym; exact Heta].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    pose proof (wf_ty_mono H (S k_id) (S (length alphas)) (le_n_S _ _ Hkle) Hwf) as HwfA.
    assert (HF_eq : ty_subst (up_ty (list_ty_subst alphas)) H =
                    ty_subst (up_ty (list_ty_subst betas)) H).
    { apply (ty_subst_ext_wf H (S k_id) _ _ Hwf).
      intros [|j] Hj; simpl; [reflexivity |].
      unfold list_ty_subst; rewrite (Hpre j ltac:(lia)), Hlen; reflexivity. }
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (muA := TyMu F_A).
    assert (Hmu_eq : ty_inst betas (TyMu H) = muA)
      by (unfold ty_inst; simpl; rewrite <- HF_eq; reflexivity).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact HwfA | exact Halp]).
    change (ty_inst alphas (TyMu H)) with muA in Hu |- *.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    set (phi := FmEq muA (TmMap (TyMu H) (TmVar 0) bs1) (TmVar 0)).
    assert (Hbs1 : has_type_branches (muA :: G) alphas betas bs1)
      by (apply has_type_branches_weaken; auto).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_Eq;
        [ rewrite <- Hmu_eq at 2;
          apply (T_Map (muA :: G) (TyMu H) alphas betas (TmVar 0) bs1 ltac:(solve_ctx) HwfA Halp Hbet Hlen (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs1)
        | apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_Eq _ _ _))]).
    assert (Hall_sub : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hy : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hy).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hy | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (Hy_sub_u : muIPV_nd G1 D1 (FmSub muA muA (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (HIH : muIPV_nd G1 D1 IH_ante)
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hy)]).
      assert (Hf_m : has_type (muA :: G1) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)) muA).
      { rewrite <- Hmu_eq at 2.
        apply (T_Map (muA :: G1) (TyMu H) alphas betas (TmVar 0) _);
          [solve_ctx | exact HwfA | exact Halp | exact Hbet | exact Hlen
          | apply T_Var; [solve_ctx | reflexivity] | apply has_type_branches_weaken; [solve_ctx | exact HcMuA | exact Halp | exact Hbs1] ]. }
      pose proof (ipv_eq_cong G1 D1 muA muA _ _ _ Hf_m (ipv_eq_sym _ _ _ _ _ Heta)) as Hc.
      unfold tm_subst0 in Hc; cbn [tm_subst scons] in Hc.
      assert (Hmap_id_sub : forall w,
        map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs1) = bs1).
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs1); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren;
          transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      rewrite !Hmap_id_sub in Hc.
      pose proof (Ax_D5_Mu Intuitionistic G1 H alphas betas bs1 (TmOut (TmVar 0))
                    ltac:(solve_ctx) HwfA Halp Hbet Hlen Hbs1 Hout) as Hd5_ax.
      rewrite Hmu_eq, <- HF_eq in Hd5_ax.
      assert (Hd5 : muIPV_nd G1 D1
                      (FmEq muA
                        (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) bs1)
                        (TmIn F_A (TmMap H (TmOut (TmVar 0))
                          (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1) :: bs1)))))
        by (apply ND_Ax; [exact HD1 | exact Hd5_ax]).
      pose proof (unfold_mu_cons_ty_inst alphas H HwfA Halp) as HunfA.
      change (ty_inst alphas (TyMu H)) with muA in HunfA.
      assert (Hout_inst : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      set (b0 := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      assert (HIH_H : muIPV_nd G1 D1
                        (FmEq (ty_inst (muA :: alphas) H)
                          (TmMap H (TmOut (TmVar 0)) (b0 :: bs1))
                          (TmOut (TmVar 0)))).
      { apply (IHH (S k_id) G1 D1 (muA :: alphas) (muA :: betas) (b0 :: bs1) (TmOut (TmVar 0)));
          [ exact Hwf
          | simpl; lia
          | simpl; rewrite HcMuA, Halp; reflexivity
          | simpl; rewrite HcMuA, Hbet; reflexivity
          | simpl; f_equal; exact Hlen
          | intros [|j] Hj; [reflexivity | apply Hpre; lia]
          | exact HD1
          | apply TB_Cons; [exact Hf_m | exact Hbs1]
          | exact Hout_inst
          |].
        intros [|j] aj bj' Hj Eaj Ebj'; simpl in Eaj, Ebj'.
        - inversion Eaj; inversion Ebj'; subst.
          rewrite <- HunfA.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (Hz : has_type G2 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
          assert (HD2 : Forall (wf_fm G2) D2)
            by (constructor; [apply WF_Sub; [exact Hz | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
          pose proof (ND_Weak _ _ G1 D1 muA IH_ante HcMuA HIH) as HIH2.
          assert (HIH2w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Sub; [exact Hz | apply has_type_weaken; auto] | exact HIH2]).
          unfold IH_ante in HIH2w; simpl in HIH2w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH2w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        Hz (has_type_weaken _ _ _ _ HcMuA Hout) HIH2w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          unfold phi in Hinst; cbn [fm_ren tm_ren up_ren scons] in Hinst.
          unfold b0, bs1 in Hinst |- *.
          rewrite !map_up_up_S_eq in Hinst.
          exact Hinst.
        - rewrite <- HunfA.
          unfold bs1 in Ebj'; rewrite nth_error_map in Ebj'.
          destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl in Ebj'; [inversion Ebj'; subst | discriminate].
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hy] | exact Hy_sub_u]).
          pose proof (lift_branch_eq_hyp G Delta D1 aj aj muA muA (unfold_mu F_A) u (TmOut (TmVar 0)) bj (TmVar 0)
                        (forallb_closed_nth _ _ _ Halp Eaj) HcMuA HDel HD1
                        (fun p Hp => or_intror (or_intror Hp))
                        Hu Hout Hout_sub_u (Hbr j aj bj ltac:(lia) Eaj Ebj)) as Hlift.
          exact Hlift. }
      rewrite <- HunfA in HIH_H.
      assert (Hf_in : has_type (unfold_mu F_A :: G1) (TmIn F_A (TmVar 0)) muA)
        by (apply T_In; [exact HcMuA | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuA | solve_ctx] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_A) muA _ _ _ Hf_in HIH_H) as Hin_eq.
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      eapply ipv_eq_trans; [exact Hc |].
      eapply ipv_eq_trans; [exact Hd5 |].
      eapply ipv_eq_trans; [exact Hin_eq | exact Heta]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall_sub
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    unfold phi, fm_subst0 in Hres; cbn [fm_subst tm_subst scons] in Hres.
    assert (Hmap_id_sub : forall bs',
      map (tm_subst (up_tm (scons u TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
    { intro bs'; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren;
        transitivity (tm_subst TmVar b); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    unfold bs1 in Hres; rewrite Hmap_id_sub in Hres.
    exact Hres.
Qed.

Lemma map_id_nd : forall K G Delta alphas bs u,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas alphas bs ->
  has_type G u (ty_inst alphas K) ->
  (forall j alpha_j bj,
     nth_error alphas j = Some alpha_j ->
     nth_error bs j = Some bj ->
     muIPV_nd (alpha_j :: G)
       (FmSub alpha_j (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmEq alpha_j bj (TmVar 0))) ->
  muIPV_nd G Delta (FmEq (ty_inst alphas K) (TmMap K u bs) u).
Proof.
  intros K G Delta alphas bs u Hwf Halp HDel Hbs Hu Hbr.
  eapply (map_id_prefix_nd K (length alphas) G Delta alphas alphas bs u);
    [exact Hwf | lia | exact Halp | exact Halp | reflexivity | intros; reflexivity | exact HDel | exact Hbs | exact Hu |].
  intros j alpha_j bj _ Eaj Ebj; eapply Hbr; eauto.
Qed.

(** Every closed sort [\tau] is mapped identically by [\mathsf{map}_\tau], even across
    heterogeneous branch lists [\vec{\alpha} \to \vec{\beta}]. *)
Theorem map_closed_id_nd : forall tau G Delta alphas betas bs u,
  is_closed tau = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  length alphas = length betas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas betas bs ->
  has_type G u tau ->
  muIPV_nd G Delta (FmEq tau (TmMap tau u bs) u).
Proof.
  intros tau G Delta alphas betas bs u Htau Halp Hbet Hlen HDel Hbs Hu.
  assert (Hinst : ty_inst alphas tau = tau) by (apply ty_subst_closed; exact Htau).
  rewrite <- Hinst in Hu; rewrite <- Hinst at 1.
  eapply (map_id_prefix_nd tau 0 G Delta alphas betas bs u);
    [exact Htau | lia | exact Halp | exact Hbet | exact Hlen | intros j Hj; lia | exact HDel | exact Hbs | exact Hu |].
  intros j alpha_j bj Hj; lia.
Qed.

(** *** Universal Tally Self-Norm Inequality [m \sqsubseteq \|m\|_{\mathsf{N}_1}] and List Base Substructure *)

Theorem tally_le_own_norm_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0)))).
  - apply WF_Sub; [apply T_Var; reflexivity | eapply T_Norm; apply T_Var; reflexivity].
  - apply D0_Sub.
  - change (fm_subst0 TmZeroN1 (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))))
      with (FmSub TyN1 TyN1 TmZeroN1 (TmNorm TmZeroN1)).
    apply ipv_zero_le_nd; [constructor | eapply T_Norm; apply has_type_ZeroN1; reflexivity].
  - change (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i)))
                     (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))))
      with (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmNorm (TmSucc (TmVar 0)))).
    set (G1 := [TyN1]).
    set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hm | eapply T_Norm; exact Hm] | constructor]).
    pose proof (norm_Succ_eq_nd G1 D1 (TmVar 0) HD1 Hm) as Hns.
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hns |].
    apply ipv_succ_mono.
    eapply ipv_sub_trans;
      [ apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]
      | apply n_sub_succ_n_nd; [exact HD1 | eapply T_Norm; exact Hm] ].
Qed.

Lemma tally_le_own_norm_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m (TmNorm m)).
Proof.
  intros G Delta m HDel Hm.
  pose proof (ipv_inst1 G Delta TyN1 m _ HDel Hm tally_le_own_norm_prv) as H.
  change (fm_subst (scons m TmVar) (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (TmVar 0))))
    with (FmSub TyN1 TyN1 m (TmNorm m)) in H.
  exact H.
Qed.

Lemma tm_ren_Nil : forall r tau, tm_ren r (TmNil tau) = TmNil tau.
Proof. intros; reflexivity. Qed.

Lemma tm_subst_Nil : forall sub tau, tm_subst sub (TmNil tau) = TmNil tau.
Proof. intros; reflexivity. Qed.

Theorem nil_sub_list_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)).
Proof.
  intros tau Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  apply (list_ind_apply [] tau (FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)) Htau).
  - apply WF_Sub; [apply has_type_Nil; solve_ctx | apply T_Var; solve_ctx].
  - apply D0_Sub.
  - unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_Nil.
    apply sub_refl_nd; [exact HcL | constructor | apply has_type_Nil; auto].
  - cbn [fm_subst fm_ren tm_subst tm_ren up_ren scons]; rewrite tm_ren_Nil, tm_subst_Nil.
    set (G1 := [TyList tau; tau]).
    set (D1 := [FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)]).
    assert (Hw : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G1 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Nil; solve_ctx | exact Hw] | constructor]).
    eapply ipv_sub_trans;
      [ apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]
      | apply tl_sub_cons_nd; [exact HD1 | exact Ha | exact Hw] ].
Qed.

Lemma nil_sub_list_nd : forall tau G Delta u,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) (TmNil tau) u).
Proof.
  intros tau G Delta u Htau HDel Hu.
  pose proof (ipv_inst1 G Delta (TyList tau) u _ HDel Hu (nil_sub_list_prv tau Htau)) as H.
  unfold fm_subst in H; cbn [tm_subst scons] in H; rewrite tm_subst_Nil in H.
  exact H.
Qed.

(** *** Generic Parametric List Catamorphism Unfolding Engine *)

Definition list_cata_step (g_nil g_cons : tm) : tm :=
  TmCase (TmVar 0) (tm_shift (tm_shift g_nil)) (tm_ren (up_ren S) g_cons).

Definition TmListCata (tau sigma : ty) (u g_nil g_cons b : tm) : tm :=
  TmIter (FList tau) sigma u (list_cata_step g_nil g_cons) b.

Lemma tm_ren_list_cata_step : forall r g_nil g_cons,
  tm_ren (up_ren r) (list_cata_step g_nil g_cons) =
  list_cata_step (tm_ren r g_nil) (tm_ren (up_ren r) g_cons).
Proof.
  intros r g_nil g_cons; unfold list_cata_step; cbn [tm_ren]; f_equal.
  - unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity.
  - rewrite !tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity.
Qed.

Lemma tm_subst_list_cata_step : forall sub g_nil g_cons,
  tm_subst (up_tm sub) (list_cata_step g_nil g_cons) =
  list_cata_step (tm_subst sub g_nil) (tm_subst (up_tm sub) g_cons).
Proof.
  intros sub g_nil g_cons; unfold list_cata_step; cbn [tm_subst]; f_equal.
  - rewrite !up_tm_tm_shift; reflexivity.
  - rewrite tm_subst_ren, tm_ren_subst.
    apply tm_subst_ext; intros [|k]; [reflexivity |].
    simpl; unfold tm_shift; rewrite !tm_ren_comp.
    apply tm_ren_ext; intro x; reflexivity.
Qed.

Lemma tm_ren_ListCata : forall r tau sigma u g_nil g_cons b,
  tm_ren r (TmListCata tau sigma u g_nil g_cons b) =
  TmListCata tau sigma (tm_ren r u) (tm_ren r g_nil) (tm_ren (up_ren r) g_cons) (tm_ren r b).
Proof.
  intros; unfold TmListCata; cbn [tm_ren]; rewrite tm_ren_list_cata_step; reflexivity.
Qed.

Lemma tm_subst_ListCata : forall sub tau sigma u g_nil g_cons b,
  tm_subst sub (TmListCata tau sigma u g_nil g_cons b) =
  TmListCata tau sigma (tm_subst sub u) (tm_subst sub g_nil) (tm_subst (up_tm sub) g_cons) (tm_subst sub b).
Proof.
  intros; unfold TmListCata; cbn [tm_subst]; rewrite tm_subst_list_cata_step; reflexivity.
Qed.

Lemma has_type_list_cata_step : forall G tau sigma g_nil g_cons,
  is_closed tau = true ->
  is_closed sigma = true ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type (ty_subst0 sigma (FList tau) :: G) (list_cata_step g_nil g_cons) sigma.
Proof.
  intros G tau sigma g_nil g_cons Htau Hsig Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  rewrite ty_subst0_FList.
  unfold list_cata_step.
  apply T_Case with (sigma := TyOne) (tau := TyProd tau sigma).
  - apply T_Var; [solve_ctx | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [solve_closed | exact Hnil]].
  - apply (has_type_ren (TyProd tau sigma :: G)
             (TyProd tau sigma :: TySum TyOne (TyProd tau sigma) :: G)
             (up_ren S) g_cons sigma Hcons);
      [solve_ctx | intros [|k] a Hk; exact Hk].
Qed.

Lemma has_type_ListCata : forall G tau sigma rho_b u g_nil g_cons b,
  is_closed tau = true ->
  is_closed sigma = true ->
  has_type G u (TyList tau) ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b rho_b ->
  has_type G (TmListCata tau sigma u g_nil g_cons b) sigma.
Proof.
  intros G tau sigma rho_b u g_nil g_cons b Htau Hsig Hu Hnil Hcons Hb.
  unfold TmListCata.
  eapply T_Iter; [exact Hsig | exact Hu | apply has_type_list_cata_step; auto | exact Hb].
Qed.

Lemma list_cata_cand_nil_nd : forall G Delta tau sigma rho_b g_nil g_cons b,
  is_closed tau = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq sigma
      (iter_step_cand (FList tau) sigma
        (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
        (list_cata_step g_nil g_cons) b)
      g_nil).
Proof.
  intros G Delta tau sigma rho_b g_nil g_cons b Htau Hsig HDel Hnil Hcons Hb.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (t := list_cata_step g_nil g_cons).
  set (br := TmIter (FList tau) sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b)).
  assert (Ht : has_type (ty_subst0 sigma (FList tau) :: G) t sigma)
    by (apply has_type_list_cata_step; auto).
  assert (Hbr : has_type_branches G [TyList tau] [sigma] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ exact Hsig
      | apply T_Var; [solve_ctx | reflexivity]
      | apply (has_type_ren (ty_subst0 sigma (FList tau) :: G)
                 (ty_subst0 sigma (FList tau) :: TyList tau :: G) (up_ren S) t sigma Ht);
          [rewrite ty_subst0_FList; solve_ctx | intros [|k] a Hk; exact Hk]
      | apply has_type_weaken; eauto ]. }
  assert (Hwf_R : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true).
  { simpl; rewrite Bool.andb_true_r; unfold ty_shift.
    apply (wf_ty_ren tau 0 1 S Htau); intros i Hi; lia. }
  pose proof (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0))
                [TyList tau] [sigma] [br] TmUnit Hctx eq_refl Hwf_R
                ltac:(simpl; rewrite HcL; reflexivity)
                ltac:(simpl; rewrite Hsig; reflexivity)
                eq_refl Hbr (T_Unit G Hctx)) as Hd5_ax.
  change (ty_inst [TyList tau] TyOne) with TyOne in Hd5_ax.
  change (ty_inst [sigma] TyOne) with TyOne in Hd5_ax.
  rewrite !ty_inst1_FList_R in Hd5_ax.
  assert (Hd5 : muIPV_nd G Delta
                  (FmEq (TySum TyOne (TyProd tau sigma))
                    (TmMap (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) [br])
                    (TmInl TyOne (TyProd tau sigma) (TmMap TyOne TmUnit [br]))))
    by (apply ND_Ax; [exact HDel | exact Hd5_ax]).
  assert (Hm1 : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyList tau] [sigma] [br] Hctx
                                            ltac:(simpl; rewrite HcL; reflexivity)
                                            ltac:(simpl; rewrite Hsig; reflexivity) eq_refl Hbr)]).
  assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne (TyProd tau sigma) (TmVar 0))
                     (TySum TyOne (TyProd tau sigma)))
    by (apply T_Inl; [solve_closed | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyOne _ _ _ _ Hf_inl Hm1) as Hinl_eq.
  unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd tau sigma))
                        (TmMap (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) [br])
                        (TmInl TyOne (TyProd tau sigma) TmUnit)))
    by (eapply ipv_eq_trans; [exact Hd5 | exact Hinl_eq]).
  assert (Ht_rew : has_type (TySum TyOne (TyProd tau sigma) :: G) t sigma)
    by (rewrite <- ty_subst0_FList; exact Ht).
  pose proof (ipv_eq_cong G Delta _ sigma t _ _ Ht_rew Hmap_eq) as Hcand_eq.
  unfold iter_step_cand; fold t br.
  eapply ipv_eq_trans; [exact Hcand_eq |].
  unfold t, list_cata_step, tm_subst0; cbn [tm_subst].
  rewrite up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hg_cons_sub : has_type (TyProd tau sigma :: G)
                          (tm_subst (up_tm (scons (TmInl TyOne (TyProd tau sigma) TmUnit) TmVar))
                                    (tm_ren (up_ren S) g_cons)) sigma).
  { replace (tm_subst (up_tm (scons (TmInl TyOne (TyProd tau sigma) TmUnit) TmVar))
                      (tm_ren (up_ren S) g_cons)) with g_cons; [exact Hcons |].
    symmetry; rewrite tm_subst_ren; transitivity (tm_subst TmVar g_cons);
      [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne (TyProd tau sigma) sigma TmUnit
                (tm_shift g_nil) _ ltac:(solve_closed) (T_Unit G Hctx)
                (has_type_weaken G TyOne g_nil sigma eq_refl Hnil) Hg_cons_sub) as Hbeta_ax.
  unfold tm_subst0 in Hbeta_ax; rewrite tm_subst_scons_shift in Hbeta_ax.
  apply ND_Ax; [exact HDel | exact Hbeta_ax].
Qed.

Lemma list_cata_cand_cons_nd : forall G Delta tau sigma rho_b g_nil g_cons b a w,
  is_closed tau = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b rho_b ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmEq sigma
      (iter_step_cand (FList tau) sigma
        (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))
        (list_cata_step g_nil g_cons) b)
      (tm_subst0 (TmPair a (TmListCata tau sigma w g_nil g_cons b)) g_cons)).
Proof.
  intros G Delta tau sigma rho_b g_nil g_cons b a w Htau Hsig HDel Hnil Hcons Hb Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (t := list_cata_step g_nil g_cons).
  set (br := TmIter (FList tau) sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b)).
  assert (Ht : has_type (ty_subst0 sigma (FList tau) :: G) t sigma)
    by (apply has_type_list_cata_step; auto).
  assert (Hbr : has_type_branches G [TyList tau] [sigma] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ exact Hsig
      | apply T_Var; [solve_ctx | reflexivity]
      | apply (has_type_ren (ty_subst0 sigma (FList tau) :: G)
                 (ty_subst0 sigma (FList tau) :: TyList tau :: G) (up_ren S) t sigma Ht);
          [rewrite ty_subst0_FList; solve_ctx | intros [|k] a0 Hk; exact Hk]
      | apply has_type_weaken; eauto ]. }
  assert (Hsh_eq : ty_shift tau = tau) by (unfold ty_shift; apply ty_ren_closed; exact Htau).
  assert (Hwf_sh : wf_ty 1 (ty_shift tau) = true) by (rewrite Hsh_eq; apply is_closed_wf_ty; exact Htau).
  assert (Hwf_R : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  pose proof (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0))
                [TyList tau] [sigma] [br] (TmPair a w) Hctx eq_refl Hwf_R
                ltac:(simpl; rewrite HcL; reflexivity)
                ltac:(simpl; rewrite Hsig; reflexivity)
                eq_refl Hbr
                ltac:(rewrite ty_inst1_FList_R; apply T_Pair; auto)) as Hd5_r_ax.
  change (ty_inst [TyList tau] TyOne) with TyOne in Hd5_r_ax.
  change (ty_inst [sigma] TyOne) with TyOne in Hd5_r_ax.
  rewrite !ty_inst1_FList_R in Hd5_r_ax.
  assert (Hd5_r : muIPV_nd G Delta
                    (FmEq (TySum TyOne (TyProd tau sigma))
                      (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                      (TmInr TyOne (TyProd tau sigma)
                        (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br]))))
    by (apply ND_Ax; [exact HDel | exact Hd5_r_ax]).
  pose proof (Ax_D5_Prod Intuitionistic G (ty_shift tau) (TyVar 0)
                [TyList tau] [sigma] [br] a w Hctx Hwf_sh eq_refl
                ltac:(simpl; rewrite HcL; reflexivity)
                ltac:(simpl; rewrite Hsig; reflexivity)
                eq_refl Hbr
                ltac:(rewrite ty_inst1_shift; exact Ha) Hw) as Hd5_p_ax.
  rewrite !ty_inst1_shift in Hd5_p_ax.
  change (ty_inst [sigma] (TyVar 0)) with sigma in Hd5_p_ax.
  assert (Hd5_p : muIPV_nd G Delta
                    (FmEq (TyProd tau sigma)
                      (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])
                      (TmPair (TmMap (ty_shift tau) a [br]) (TmMap (TyVar 0) w [br]))))
    by (apply ND_Ax; [exact HDel | exact Hd5_p_ax]).
  assert (Hmap_a : muIPV_nd G Delta (FmEq tau (TmMap (ty_shift tau) a [br]) a)).
  { rewrite Hsh_eq.
    apply (map_closed_id_nd tau G Delta [TyList tau] [sigma] [br] a);
      [ exact Htau
      | simpl; rewrite HcL; reflexivity
      | simpl; rewrite Hsig; reflexivity
      | reflexivity
      | exact HDel | exact Hbr | exact Ha ]. }
  assert (Hmap_w : muIPV_nd G Delta
                     (FmEq sigma (TmMap (TyVar 0) w [br]) (TmListCata tau sigma w g_nil g_cons b))).
  { assert (Hv0 : muIPV_nd G Delta (FmEq sigma (TmMap (TyVar 0) w [br]) (tm_subst0 w br)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G [TyList tau] [sigma] [br] 0 (TyList tau) sigma br w Hctx
                                              ltac:(simpl; rewrite HcL; reflexivity)
                                              ltac:(simpl; rewrite Hsig; reflexivity)
                                              eq_refl Hbr eq_refl eq_refl eq_refl Hw)]).
    replace (tm_subst0 w br) with (TmListCata tau sigma w g_nil g_cons b) in Hv0; [exact Hv0 |].
    symmetry; unfold br, TmListCata, tm_subst0; cbn [tm_subst scons].
    f_equal; [| apply tm_subst_scons_shift].
    rewrite tm_subst_ren.
    transitivity (tm_subst TmVar t); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
  pose proof (ipv_pair_cong_nd G Delta tau sigma _ _ _ _ Hmap_a Hmap_w) as Hpair_eq.
  assert (Hprod_eq : muIPV_nd G Delta
                       (FmEq (TyProd tau sigma)
                         (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])
                         (TmPair a (TmListCata tau sigma w g_nil g_cons b))))
    by (eapply ipv_eq_trans; [exact Hd5_p | exact Hpair_eq]).
  assert (Hf_inr : has_type (TyProd tau sigma :: G)
                     (TmInr TyOne (TyProd tau sigma) (TmVar 0))
                     (TySum TyOne (TyProd tau sigma)))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyProd tau sigma) _ _ _ _ Hf_inr Hprod_eq) as Hinr_eq.
  unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd tau sigma))
                        (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                        (TmInr TyOne (TyProd tau sigma)
                          (TmPair a (TmListCata tau sigma w g_nil g_cons b)))))
    by (eapply ipv_eq_trans; [exact Hd5_r | exact Hinr_eq]).
  assert (Ht_rew : has_type (TySum TyOne (TyProd tau sigma) :: G) t sigma)
    by (rewrite <- ty_subst0_FList; exact Ht).
  pose proof (ipv_eq_cong G Delta _ sigma t _ _ Ht_rew Hmap_eq) as Hcand_eq.
  unfold iter_step_cand; fold t br.
  eapply ipv_eq_trans; [exact Hcand_eq |].
  set (p_res := TmPair a (TmListCata tau sigma w g_nil g_cons b)).
  assert (Hp_res : has_type G p_res (TyProd tau sigma))
    by (apply T_Pair; [exact Ha | eapply has_type_ListCata; eauto]).
  unfold t, list_cata_step, tm_subst0 at 1; cbn [tm_subst].
  rewrite up_tm_tm_shift, tm_subst_scons_shift.
  assert (Hg_cons_id :
    tm_subst (up_tm (scons (TmInr TyOne (TyProd tau sigma) p_res) TmVar))
             (tm_ren (up_ren S) g_cons) = g_cons).
  { rewrite tm_subst_ren; transitivity (tm_subst TmVar g_cons);
      [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
  rewrite Hg_cons_id.
  apply ND_Ax; [exact HDel |].
  apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau sigma) sigma p_res
           (tm_shift g_nil) g_cons eq_refl Hp_res
           (has_type_weaken G TyOne g_nil sigma eq_refl Hnil) Hcons).
Qed.

(** One-step conditional [\beta]-unfolding of [\mathsf{TmListCata}] on [\varepsilon_\tau]
    and [a :: w] once the step norm bound holds. *)
Lemma list_cata_beta_nil_nd : forall G Delta tau sigma rho_b g_nil g_cons b,
  is_closed tau = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm g_nil) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq sigma (TmListCata tau sigma (TmNil tau) g_nil g_cons b) g_nil).
Proof.
  intros G Delta tau sigma rho_b g_nil g_cons b Htau Hsig HDel Hnil Hcons Hb Hle.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (list_cata_cand_nil_nd G Delta tau sigma rho_b g_nil g_cons b
                Htau Hsig HDel Hnil Hcons Hb) as Hcand.
  assert (Hv : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [solve_closed | apply T_Unit; exact Hctx]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1
                            (TmNorm (iter_step_cand (FList tau) sigma
                                      (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                                      (list_cata_step g_nil g_cons) b))
                            (TmNorm b))
                         (FmEq sigma
                           (TmListCata tau sigma (TmNil tau) g_nil g_cons b)
                           (iter_step_cand (FList tau) sigma
                             (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                             (list_cata_step g_nil g_cons) b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G (FList tau) sigma rho_b _ _ b HcL Hsig Hv (has_type_list_cata_step _ _ _ _ _ Htau Hsig Hnil Hcons) Hb)]).
  assert (Hf_n : has_type (sigma :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta sigma TyN1 _ _ _ Hf_n Hcand) as Hn_eq.
  unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
  assert (Hcand_le : muIPV_nd G Delta
                       (FmSub TyN1 TyN1
                         (TmNorm (iter_step_cand (FList tau) sigma
                                   (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                                   (list_cata_step g_nil g_cons) b))
                         (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_eq | exact Hle]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hcand_le] | exact Hcand].
Qed.

Lemma list_cata_beta_cons_nd : forall G Delta tau sigma rho_b g_nil g_cons b a w,
  is_closed tau = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b rho_b ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmPair a (TmListCata tau sigma w g_nil g_cons b)) g_cons))
      (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmListCata tau sigma (TmCons tau a w) g_nil g_cons b)
      (tm_subst0 (TmPair a (TmListCata tau sigma w g_nil g_cons b)) g_cons)).
Proof.
  intros G Delta tau sigma rho_b g_nil g_cons b a w Htau Hsig HDel Hnil Hcons Hb Ha Hw Hle.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (list_cata_cand_cons_nd G Delta tau sigma rho_b g_nil g_cons b a w
                Htau Hsig HDel Hnil Hcons Hb Ha Hw) as Hcand.
  assert (Hv : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1
                            (TmNorm (iter_step_cand (FList tau) sigma
                                      (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))
                                      (list_cata_step g_nil g_cons) b))
                            (TmNorm b))
                         (FmEq sigma
                           (TmListCata tau sigma (TmCons tau a w) g_nil g_cons b)
                           (iter_step_cand (FList tau) sigma
                             (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))
                             (list_cata_step g_nil g_cons) b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G (FList tau) sigma rho_b _ _ b HcL Hsig Hv (has_type_list_cata_step _ _ _ _ _ Htau Hsig Hnil Hcons) Hb)]).
  assert (Hf_n : has_type (sigma :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta sigma TyN1 _ _ _ Hf_n Hcand) as Hn_eq.
  unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
  assert (Hcand_le : muIPV_nd G Delta
                       (FmSub TyN1 TyN1
                         (TmNorm (iter_step_cand (FList tau) sigma
                                   (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))
                                   (list_cata_step g_nil g_cons) b))
                         (TmNorm b)))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_eq | exact Hle]).
  eapply ipv_eq_trans; [eapply ND_ImpE; [exact HI1 | exact Hcand_le] | exact Hcand].
Qed.

(** Unconditional [\beta]-unfolding of [\mathsf{TmListCata}] into any [\mu]-free return sort! *)
Lemma list_cata_mu_free_nil_nd : forall G Delta tau sigma g_nil g_cons,
  is_closed tau = true ->
  is_closed sigma = true ->
  is_mu_free sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  muIPV_nd G Delta
    (FmEq sigma (TmListCata tau sigma (TmNil tau) g_nil g_cons (mu_free_bound sigma)) g_nil).
Proof.
  intros G Delta tau sigma g_nil g_cons Htau Hsig Hmf HDel Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  apply list_cata_beta_nil_nd with (rho_b := TyN1); auto;
    [ apply has_type_mu_free_bound; exact Hctx
    | unfold mu_free_bound; eapply ipv_sub_trans;
        [ exact (mu_free_norm_le_tally_nd sigma G Delta g_nil Hmf HDel Hnil)
        | apply tally_le_norm_nat_tally_nd; auto ] ].
Qed.

Lemma list_cata_mu_free_cons_nd : forall G Delta tau sigma g_nil g_cons a w,
  is_closed tau = true ->
  is_closed sigma = true ->
  is_mu_free sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmListCata tau sigma (TmCons tau a w) g_nil g_cons (mu_free_bound sigma))
      (tm_subst0 (TmPair a (TmListCata tau sigma w g_nil g_cons (mu_free_bound sigma))) g_cons)).
Proof.
  intros G Delta tau sigma g_nil g_cons a w Htau Hsig Hmf HDel Hnil Hcons Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Hnil) as Hctx.
  assert (Hb : has_type G (mu_free_bound sigma) TyN1) by (apply has_type_mu_free_bound; exact Hctx).
  assert (Hres : has_type G
                   (tm_subst0 (TmPair a (TmListCata tau sigma w g_nil g_cons (mu_free_bound sigma))) g_cons)
                   sigma)
    by (eapply has_type_subst0_tm; [exact Hcons | apply T_Pair; [exact Ha | eapply has_type_ListCata; eauto]]).
  apply list_cata_beta_cons_nd with (rho_b := TyN1); auto.
  unfold mu_free_bound at 2; eapply ipv_sub_trans;
    [ exact (mu_free_norm_le_tally_nd sigma G Delta _ Hmf HDel Hres)
    | apply tally_le_norm_nat_tally_nd; auto ].
Qed.

Lemma tm_ren_to_subst : forall t xi,
  tm_ren xi t = tm_subst (fun x => TmVar (xi x)) t.
Proof.
  intros t xi; rewrite <- (tm_subst_id t) at 1; rewrite tm_ren_subst; reflexivity.
Qed.

(** Generic two-bounds independence for [\mathsf{TmListCata}]: once both bounds [b_1, b_2]
    unfold on [\varepsilon_\tau] and on every [a :: w' \sqsubseteq u], they agree on [u]. *)
Lemma list_cata_two_bounds_eq_nd : forall G tau sigma rho1 rho2 g_nil g_cons b1 b2 u,
  is_closed tau = true ->
  is_closed sigma = true ->
  has_type G g_nil sigma ->
  has_type (TyProd tau sigma :: G) g_cons sigma ->
  has_type G b1 rho1 ->
  has_type G b2 rho2 ->
  has_type G u (TyList tau) ->
  muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm g_nil) (TmNorm b1)) ->
  muIPV_nd G [] (FmSub TyN1 TyN1 (TmNorm g_nil) (TmNorm b2)) ->
  muIPV_nd (TyList tau :: tau :: G)
    [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u))]
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0
                (TmPair (TmVar 1)
                  (TmListCata tau sigma (TmVar 0)
                    (tm_shift (tm_shift g_nil))
                    (tm_ren (up_ren (fun i => S (S i))) g_cons)
                    (tm_shift (tm_shift b1))))
                (tm_ren (up_ren (fun i => S (S i))) g_cons)))
      (TmNorm (tm_shift (tm_shift b1)))) ->
  muIPV_nd (TyList tau :: tau :: G)
    [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u))]
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0
                (TmPair (TmVar 1)
                  (TmListCata tau sigma (TmVar 0)
                    (tm_shift (tm_shift g_nil))
                    (tm_ren (up_ren (fun i => S (S i))) g_cons)
                    (tm_shift (tm_shift b2))))
                (tm_ren (up_ren (fun i => S (S i))) g_cons)))
      (TmNorm (tm_shift (tm_shift b2)))) ->
  muIPV_nd G []
    (FmEq sigma
      (TmListCata tau sigma u g_nil g_cons b1)
      (TmListCata tau sigma u g_nil g_cons b2)).
Proof.
  intros G tau sigma rho1 rho2 g_nil g_cons b1 b2 u
    Htau Hsig Hnil Hcons Hb1 Hb2 Hu Hn1 Hn2 Hc1 Hc2.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (g_nil1 := tm_shift g_nil).
  set (g_cons1 := tm_ren (up_ren S) g_cons).
  set (phi := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u))
                (FmEq sigma
                  (TmListCata tau sigma (TmVar 0) g_nil1 g_cons1 (tm_shift b1))
                  (TmListCata tau sigma (TmVar 0) g_nil1 g_cons1 (tm_shift b2)))).
  assert (Hg_cons1 : has_type (TyProd tau sigma :: TyList tau :: G) g_cons1 sigma).
  { apply (has_type_ren (TyProd tau sigma :: G) (TyProd tau sigma :: TyList tau :: G) (up_ren S) g_cons sigma Hcons);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (HwPhi : wf_fm (TyList tau :: G) phi).
  { apply WF_Imp; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto] |].
    apply WF_Eq;
      [ eapply has_type_ListCata; [exact Htau | exact Hsig | apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto | exact Hg_cons1 | apply has_type_weaken; eauto]
      | eapply has_type_ListCata; [exact Htau | exact Hsig | apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto | exact Hg_cons1 | apply has_type_weaken; eauto] ]. }
  assert (Hprv : muIPV_prv (TyList tau :: G) phi).
  { apply (list_ind_apply G tau phi Htau HwPhi); [solve_d0 | |].
    - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_ListCata.
      cbn [tm_subst scons]; unfold g_nil1; rewrite !tm_subst_scons_shift.
      assert (Hg_cons_sub : tm_subst (up_tm (scons (TmNil tau) TmVar)) g_cons1 = g_cons).
      { unfold g_cons1; rewrite tm_subst_ren; transitivity (tm_subst TmVar g_cons);
          [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
      rewrite !Hg_cons_sub.
      apply ND_ImpI; [apply WF_Sub; [apply has_type_Nil; auto | exact Hu] |].
      set (D0 := [FmSub (TyList tau) (TyList tau) (TmNil tau) u]).
      assert (HD0 : Forall (wf_fm G) D0)
        by (constructor; [apply WF_Sub; [apply has_type_Nil; auto | exact Hu] | constructor]).
      pose proof (list_cata_beta_nil_nd G D0 tau sigma rho1 g_nil g_cons b1
                    Htau Hsig HD0 Hnil Hcons Hb1
                    (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Sub _ _ _ _ _ (has_type_Nil _ _ Htau Hctx) Hu) Hn1)) as He1.
      pose proof (list_cata_beta_nil_nd G D0 tau sigma rho2 g_nil g_cons b2
                    Htau Hsig HD0 Hnil Hcons Hb2
                    (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ (WF_Sub _ _ _ _ _ (has_type_Nil _ _ Htau Hctx) Hu) Hn2)) as He2.
      eapply ipv_eq_trans; [exact He1 | apply ipv_eq_sym; exact He2].
    - set (G2 := TyList tau :: tau :: G).
      set (r2 := fun i => S (S i)).
      assert (Hsh2 : forall t, tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t))
        by exact tm_ren_up_S_shift.
      assert (Hsub2 : forall t, tm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift t) = tm_shift (tm_shift t)).
      { intro t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_comp, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity. }
      assert (Hgc_ren : tm_ren (up_ren (up_ren S)) g_cons1 = tm_ren (up_ren r2) g_cons)
        by (unfold g_cons1, r2; rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity).
      assert (Hgc_sub : tm_subst (up_tm (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i))))) g_cons1 = tm_ren (up_ren r2) g_cons).
      { unfold g_cons1, r2; rewrite tm_subst_ren, tm_ren_to_subst.
        apply tm_subst_ext; intros [|k]; reflexivity. }
      unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_ListCata, !tm_subst_ListCata.
      unfold g_nil1; rewrite !Hsh2, !Hsub2, Hgc_ren, Hgc_sub.
      change (tm_ren (up_ren S) (TmVar 0)) with (TmVar 0).
      change (tm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (TmVar 0))
        with (TmCons tau (TmVar 1) (TmVar 0)).
      set (g_nil2 := tm_shift (tm_shift g_nil)).
      set (g_cons2 := tm_ren (up_ren r2) g_cons).
      set (b1_2 := tm_shift (tm_shift b1)).
      set (b2_2 := tm_shift (tm_shift b2)).
      set (u2 := tm_shift (tm_shift u)).
      assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hu2 : has_type G2 u2 (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (Hb1_2 : has_type G2 b1_2 rho1)
        by (pose proof (has_type_closed _ _ _ Hb1); repeat (apply has_type_weaken; auto)).
      assert (Hb2_2 : has_type G2 b2_2 rho2)
        by (pose proof (has_type_closed _ _ _ Hb2); repeat (apply has_type_weaken; auto)).
      assert (Hg_nil2 : has_type G2 g_nil2 sigma) by (repeat (apply has_type_weaken; auto)).
      assert (Hg_cons2 : has_type (TyProd tau sigma :: G2) g_cons2 sigma).
      { apply (has_type_ren (TyProd tau sigma :: G) (TyProd tau sigma :: G2) (up_ren r2) g_cons sigma Hcons);
          [solve_ctx | intros [|k] a0 Hk; exact Hk]. }
      set (IHf := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) u2)
                    (FmEq sigma
                      (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b1_2)
                      (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b2_2))).
      assert (HwIHf : wf_fm G2 IHf).
      { apply WF_Imp; [apply WF_Sub; auto |].
        apply WF_Eq; eapply has_type_ListCata; eauto. }
      assert (HwSubC : wf_fm G2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) u2))
        by (apply WF_Sub; [apply has_type_Cons; auto | exact Hu2]).
      apply ND_ImpI; [exact HwSubC |].
      set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) u2; IHf]).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [exact HwSubC | constructor; [exact HwIHf | constructor]]).
      assert (Hsub_c : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) u2))
        by (apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
      assert (Hw_sub_u2 : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmVar 0) u2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Ha | exact Hw] | exact Hsub_c]).
      assert (HIH_eq : muIPV_nd G2 D2
                         (FmEq sigma
                           (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b1_2)
                           (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b2_2)))
        by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity] | exact Hw_sub_u2]).
      assert (Hc1_D2 : muIPV_nd G2 D2
                         (FmSub TyN1 TyN1
                           (TmNorm (tm_subst0 (TmPair (TmVar 1) (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b1_2)) g_cons2))
                           (TmNorm b1_2))).
      { eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hc1);
          [exact HD2 | intros p [<- | []]; left; reflexivity]. }
      assert (Hc2_D2 : muIPV_nd G2 D2
                         (FmSub TyN1 TyN1
                           (TmNorm (tm_subst0 (TmPair (TmVar 1) (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b2_2)) g_cons2))
                           (TmNorm b2_2))).
      { eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hc2);
          [exact HD2 | intros p [<- | []]; left; reflexivity]. }
      pose proof (list_cata_beta_cons_nd G2 D2 tau sigma rho1 g_nil2 g_cons2 b1_2 (TmVar 1) (TmVar 0)
                    Htau Hsig HD2 Hg_nil2 Hg_cons2 Hb1_2 Ha Hw Hc1_D2) as Hunf1.
      pose proof (list_cata_beta_cons_nd G2 D2 tau sigma rho2 g_nil2 g_cons2 b2_2 (TmVar 1) (TmVar 0)
                    Htau Hsig HD2 Hg_nil2 Hg_cons2 Hb2_2 Ha Hw Hc2_D2) as Hunf2.
      assert (Hp_eq : muIPV_nd G2 D2
                        (FmEq (TyProd tau sigma)
                          (TmPair (TmVar 1) (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b1_2))
                          (TmPair (TmVar 1) (TmListCata tau sigma (TmVar 0) g_nil2 g_cons2 b2_2))))
        by (apply ipv_pair_cong_nd; [apply ND_EqI; auto | exact HIH_eq]).
      pose proof (ipv_eq_cong G2 D2 (TyProd tau sigma) sigma g_cons2 _ _ Hg_cons2 Hp_eq) as Hgc_eq.
      eapply ipv_eq_trans; [exact Hunf1 | eapply ipv_eq_trans; [exact Hgc_eq | apply ipv_eq_sym; exact Hunf2]]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList tau) phi))
    by (apply ND_ForallI; [exact HcL | exact Hctx | constructor | apply prv_to_ipv; [constructor | exact Hprv]]).
  pose proof (ND_ForallE _ _ _ _ _ _ u Hu Hall) as Hinst.
  unfold phi, fm_subst0 in Hinst.
  assert (Hsub_u : muIPV_nd G []
                     (FmImp (FmSub (TyList tau) (TyList tau) u u)
                       (FmEq sigma
                         (TmListCata tau sigma u g_nil g_cons b1)
                         (TmListCata tau sigma u g_nil g_cons b2)))).
  { replace (FmImp (FmSub (TyList tau) (TyList tau) u u)
               (FmEq sigma
                 (TmListCata tau sigma u g_nil g_cons b1)
                 (TmListCata tau sigma u g_nil g_cons b2)))
      with (fm_subst (scons u TmVar)
              (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u))
                (FmEq sigma
                  (TmListCata tau sigma (TmVar 0) g_nil1 g_cons1 (tm_shift b1))
                  (TmListCata tau sigma (TmVar 0) g_nil1 g_cons1 (tm_shift b2))))); [exact Hinst |].
    cbn [fm_subst]; rewrite !tm_subst_ListCata; cbn [tm_subst scons].
    unfold g_nil1; rewrite !tm_subst_scons_shift.
    assert (Hgc_u : tm_subst (up_tm (scons u TmVar)) g_cons1 = g_cons).
    { unfold g_cons1; rewrite tm_subst_ren; transitivity (tm_subst TmVar g_cons);
        [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]. }
    rewrite !Hgc_u; reflexivity. }
  eapply ND_ImpE; [exact Hsub_u | apply sub_refl_nd; [exact HcL | constructor | exact Hu]].
Qed.

(** ** Part 5: Example 4.2 — Parametric Lists: Concatenation [\mathsf{app}_\tau] and Reversal [\mathsf{rev}_\tau] *)

(** *** Arithmetic Helpers for Norm Equations *)

Lemma ipv_add_le_mono_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  inversion Hwa; inversion Hwb; subst.
  assert (Ha1 : has_type G a1 TyN1) by assumption.
  assert (Ha2 : has_type G a2 TyN1) by assumption.
  assert (Hb1 : has_type G b1 TyN1) by assumption.
  assert (Hb2 : has_type G b2 TyN1) by assumption.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a1 a2 b1 _ HDel Ha1 Ha2 Hb1 add_le_mono_r_prv) as Hm1.
  cbn [fm_subst tm_subst scons] in Hm1.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 add_le_mono_l_prv) as Hm2.
  cbn [fm_subst tm_subst scons] in Hm2.
  eapply ipv_sub_trans; [eapply ND_ImpE; [exact Hm1 | exact Ha] | eapply ND_ImpE; [exact Hm2 | exact Hb]].
Qed.

Lemma ipv_le_add_l_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 ->
  has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b (TmAdd a b)).
Proof.
  intros G Delta a b HDel Ha Hb.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 a b _ HDel Ha Hb le_add_l_prv) as H.
  cbn [fm_subst tm_subst scons] in H; exact H.
Qed.

Lemma ipv_le_add_r_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 ->
  has_type G b TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a (TmAdd a b)).
Proof.
  intros G Delta a b HDel Ha Hb.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 b a _ HDel Hb Ha le_add_l_prv) as H1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 b a _ HDel Hb Ha add_comm_prv) as Hc.
  cbn [fm_subst tm_subst scons] in H1, Hc.
  eapply ipv_sub_eq_r; [exact Hc | exact H1].
Qed.

Lemma succ_inj_nd : forall G Delta m n,
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m) (TmSucc n)) ->
  muIPV_nd G Delta (FmEq TyN1 m n).
Proof.
  intros G Delta m n Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hsm : has_type G (TmSucc m) TyN1) by assumption.
  assert (Hsn : has_type G (TmSucc n) TyN1) by assumption.
  set (pred_f := TmCase (TmOut (TmVar 0)) TmZeroN1 (TmVar 0)).
  assert (Hpf : has_type (TyN1 :: G) pred_f TyN1).
  { unfold pred_f; apply T_Case with (sigma := TyOne) (tau := TyN1).
    - exact (T_Out (TyN1 :: G) FN1 (TmVar 0) (T_Var (TyN1 :: G) 0 TyN1 ltac:(solve_ctx) eq_refl)).
    - apply has_type_ZeroN1; solve_ctx.
    - apply T_Var; [solve_ctx | reflexivity]. }
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 pred_f (TmSucc m) (TmSucc n) Hpf Heq) as Hc.
  assert (Hred : forall k,
    has_type G k TyN1 ->
    muIPV_nd G Delta (FmEq TyN1 (tm_subst0 (TmSucc k) pred_f) k)).
  { intros k Hk.
    unfold pred_f, tm_subst0; cbn [tm_subst scons].
    assert (Hout_eq : muIPV_nd G Delta
                        (FmEq (TySum TyOne TyN1) (TmOut (TmSucc k)) (TmInr TyOne TyN1 k)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 (TmInr TyOne TyN1 k) eq_refl
                                              (T_Inr G TyOne TyN1 k eq_refl Hk))]).
    assert (Hf_case : has_type (TySum TyOne TyN1 :: G)
                        (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) TyN1).
    { apply T_Case with (sigma := TyOne) (tau := TyN1);
        [apply T_Var; [solve_ctx | reflexivity] | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]. }
    pose proof (ipv_eq_cong G Delta (TySum TyOne TyN1) TyN1 _ _ _ Hf_case Hout_eq) as Hc1.
    unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1.
    assert (Hbeta : muIPV_nd G Delta
                      (FmEq TyN1 (TmCase (TmInr TyOne TyN1 k) TmZeroN1 (TmVar 0)) k)).
    { pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyN1 k TmZeroN1 (TmVar 0) eq_refl Hk
                    (has_type_ZeroN1 (TyOne :: G) ltac:(solve_ctx))
                    (T_Var (TyN1 :: G) 0 TyN1 ltac:(solve_ctx) eq_refl)) as Hax.
      unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax.
      apply ND_Ax; [exact HDel | exact Hax]. }
    eapply ipv_eq_trans; [exact Hc1 | exact Hbeta]. }
  assert (Hm : has_type G m TyN1).
  { inversion Hsm; subst.
    assert (Hvr : has_type G (TmInr TyOne TyN1 m) (unfold_mu FN1)) by assumption.
    inversion Hvr; subst; assumption. }
  assert (Hn : has_type G n TyN1).
  { inversion Hsn; subst.
    assert (Hvr : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1)) by assumption.
    inversion Hvr; subst; assumption. }
  eapply ipv_eq_trans; [apply ipv_eq_sym, Hred; exact Hm |].
  eapply ipv_eq_trans; [exact Hc | apply Hred; exact Hn].
Qed.

Lemma add_3_l_eq_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 3) m) (TmSucc (TmSucc (TmSucc m)))).
Proof.
  intros G Delta m HDel Hm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  simpl.
  assert (H0 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 m) m))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G m Hm)]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) m) (TmSucc (TmAdd TmZeroN1 m))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ m (has_type_ZeroN1 G Hctx) Hm)]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc TmZeroN1)) m) (TmSucc (TmAdd (TmSucc TmZeroN1) m))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ m (has_type_nat_tally 1 G Hctx) Hm)]).
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmSucc TmZeroN1))) m) (TmSucc (TmAdd (TmSucc (TmSucc TmZeroN1)) m))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ m (has_type_nat_tally 2 G Hctx) Hm)]).
  eapply ipv_eq_trans; [exact H3 | apply ipv_succ_cong_nd].
  eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd].
  eapply ipv_eq_trans; [exact H1 | apply ipv_succ_cong_nd; exact H0].
Qed.

Lemma add_cancel_3_nd : forall G Delta m n,
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m (nat_tally 3)) (TmAdd n (nat_tally 3))) ->
  muIPV_nd G Delta (FmEq TyN1 m n).
Proof.
  intros G Delta m n Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Ham : has_type G (TmAdd m (nat_tally 3)) TyN1) by assumption.
  assert (Han : has_type G (TmAdd n (nat_tally 3)) TyN1) by assumption.
  assert (Hm : has_type G m TyN1) by (inversion Ham; subst; assumption).
  assert (Hn : has_type G n TyN1) by (inversion Han; subst; assumption).
  assert (H3 : has_type G (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hctx).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 m (nat_tally 3) _ HDel Hm H3 add_comm_prv) as Hcm.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 n (nat_tally 3) _ HDel Hn H3 add_comm_prv) as Hcn.
  cbn [fm_subst tm_subst scons] in Hcm, Hcn.
  assert (Hsss : muIPV_nd G Delta
                   (FmEq TyN1 (TmSucc (TmSucc (TmSucc m))) (TmSucc (TmSucc (TmSucc n))))).
  { eapply ipv_eq_trans; [apply ipv_eq_sym, add_3_l_eq_nd; auto |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hcm |].
    eapply ipv_eq_trans; [exact Heq |].
    eapply ipv_eq_trans; [exact Hcn | apply add_3_l_eq_nd; auto]. }
  apply succ_inj_nd, succ_inj_nd, succ_inj_nd; exact Hsss.
Qed.

Lemma norm_Nil_eq_3_nd : forall G Delta tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil tau)) (nat_tally 3)).
Proof.
  intros G Delta tau Htau Hctx HDel.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hu : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
  assert (Hinl : muIPV_nd G Delta
                   (FmEq TyN1 (TmNorm (TmInl TyOne (TyProd tau (TyList tau)) TmUnit))
                              (TmSucc (TmNorm TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne (TyProd tau (TyList tau)) TmUnit ltac:(solve_closed) (T_Unit G Hctx))]).
  assert (Hv : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [solve_closed | apply T_Unit; exact Hctx]).
  assert (Hin : muIPV_nd G Delta
                  (FmEq TyN1 (TmNorm (TmNil tau))
                             (TmSucc (TmNorm (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G (FList tau) _ HcL Hv)]).
  simpl; eapply ipv_eq_trans; [exact Hin | apply ipv_succ_cong_nd].
  eapply ipv_eq_trans; [exact Hinl | apply ipv_succ_cong_nd; exact Hu].
Qed.

(** *** Example 4.2(1): Parametric List Concatenation [\mathsf{app}_\tau] *)

Lemma tm_ren_Add : forall r a b, tm_ren r (TmAdd a b) = TmAdd (tm_ren r a) (tm_ren r b).
Proof. reflexivity. Qed.
Lemma tm_subst_Add : forall sub a b, tm_subst sub (TmAdd a b) = TmAdd (tm_subst sub a) (tm_subst sub b).
Proof. reflexivity. Qed.
Lemma tm_ren_Norm : forall r a, tm_ren r (TmNorm a) = TmNorm (tm_ren r a).
Proof. reflexivity. Qed.
Lemma tm_subst_Norm : forall sub a, tm_subst sub (TmNorm a) = TmNorm (tm_subst sub a).
Proof. reflexivity. Qed.

Definition app_cons_body (tau : ty) : tm :=
  TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0)).

Definition TmAppB (tau : ty) (b u v : tm) : tm :=
  TmListCata tau (TyList tau) u v (app_cons_body tau) b.

Definition TmApp (tau : ty) (u v : tm) : tm :=
  TmAppB tau (TmPair u v) u v.

Lemma TmApp_TyTwo_eq_AppW2 : forall u v,
  TmApp TyTwo u v = TmAppW2 u v.
Proof. intros; reflexivity. Qed.

Lemma tm_ren_app_cons_body : forall r tau,
  tm_ren (up_ren r) (app_cons_body tau) = app_cons_body tau.
Proof. intros; reflexivity. Qed.

Lemma tm_subst_app_cons_body : forall sub tau,
  tm_subst (up_tm sub) (app_cons_body tau) = app_cons_body tau.
Proof. intros; reflexivity. Qed.

Lemma tm_ren_AppB : forall r tau b u v,
  tm_ren r (TmAppB tau b u v) = TmAppB tau (tm_ren r b) (tm_ren r u) (tm_ren r v).
Proof.
  intros; unfold TmAppB; rewrite tm_ren_ListCata, tm_ren_app_cons_body; reflexivity.
Qed.

Lemma tm_subst_AppB : forall sub tau b u v,
  tm_subst sub (TmAppB tau b u v) = TmAppB tau (tm_subst sub b) (tm_subst sub u) (tm_subst sub v).
Proof.
  intros; unfold TmAppB; rewrite tm_subst_ListCata, tm_subst_app_cons_body; reflexivity.
Qed.

Lemma tm_ren_App : forall r tau u v,
  tm_ren r (TmApp tau u v) = TmApp tau (tm_ren r u) (tm_ren r v).
Proof.
  intros; unfold TmApp; rewrite tm_ren_AppB; reflexivity.
Qed.

Lemma tm_subst_App : forall sub tau u v,
  tm_subst sub (TmApp tau u v) = TmApp tau (tm_subst sub u) (tm_subst sub v).
Proof.
  intros; unfold TmApp; rewrite tm_subst_AppB; reflexivity.
Qed.

Lemma has_type_app_cons_body : forall G tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  has_type (TyProd tau (TyList tau) :: G) (app_cons_body tau) (TyList tau).
Proof.
  intros G tau Htau Hctx.
  unfold app_cons_body; apply has_type_Cons;
    [ eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ].
Qed.

Lemma has_type_AppB : forall G tau rho_b b u v,
  is_closed tau = true ->
  has_type G u (TyList tau) ->
  has_type G v (TyList tau) ->
  has_type G b rho_b ->
  has_type G (TmAppB tau b u v) (TyList tau).
Proof.
  intros G tau rho_b b u v Htau Hu Hv Hb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmAppB; eapply has_type_ListCata;
    [exact Htau | solve_closed | exact Hu | exact Hv | apply has_type_app_cons_body; auto | exact Hb].
Qed.

Lemma has_type_App : forall G tau u v,
  is_closed tau = true ->
  has_type G u (TyList tau) ->
  has_type G v (TyList tau) ->
  has_type G (TmApp tau u v) (TyList tau).
Proof.
  intros G tau u v Htau Hu Hv.
  eapply has_type_AppB; [exact Htau | exact Hu | exact Hv | apply T_Pair; eauto].
Qed.

Lemma tm_subst0_app_cons_body : forall G Delta tau a r,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G r (TyList tau) ->
  muIPV_nd G Delta
    (FmEq (TyList tau)
      (tm_subst0 (TmPair a r) (app_cons_body tau))
      (TmCons tau a r)).
Proof.
  intros G Delta tau a r Htau HDel Ha Hr.
  unfold app_cons_body, tm_subst0; cbn [tm_subst scons].
  assert (Hfst : muIPV_nd G Delta (FmEq tau (TmFst (TmPair a r)) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G tau (TyList tau) a r Ha Hr)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq (TyList tau) (TmSnd (TmPair a r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G tau (TyList tau) a r Ha Hr)]).
  apply ipv_cons_cong_nd; [exact Hfst | exact Hsnd].
Qed.

Lemma norm_v_le_pair_nd : forall G Delta s1 s2 u v,
  Forall (wf_fm G) Delta ->
  has_type G u s1 ->
  has_type G v s2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm v) (TmNorm (TmPair u v))).
Proof.
  intros G Delta s1 s2 u v HDel Hu Hv.
  assert (Hp : muIPV_nd G Delta
                 (FmEq TyN1 (TmNorm (TmPair u v)) (TmSucc (TmAdd (TmNorm u) (TmNorm v)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 u v Hu Hv)]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp |].
  eapply ipv_sub_trans;
    [ apply ipv_le_add_l_nd; [exact HDel | eapply T_Norm; exact Hu | eapply T_Norm; exact Hv]
    | apply n_sub_succ_n_nd; [exact HDel | apply T_Add; eapply T_Norm; eauto] ].
Qed.

Lemma add_le_norm_pair_nd : forall G Delta s1 s2 u v,
  Forall (wf_fm G) Delta ->
  has_type G u s1 ->
  has_type G v s2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm u) (TmNorm v)) (TmNorm (TmPair u v))).
Proof.
  intros G Delta s1 s2 u v HDel Hu Hv.
  assert (Hp : muIPV_nd G Delta
                 (FmEq TyN1 (TmNorm (TmPair u v)) (TmSucc (TmAdd (TmNorm u) (TmNorm v)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G s1 s2 u v Hu Hv)]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp |].
  apply n_sub_succ_n_nd; [exact HDel | apply T_Add; eapply T_Norm; eauto].
Qed.

(** Key norm invariant on fixed bound [\langle u_0, v \rangle]:
    for all [w \sqsubseteq u_0], [\|\mathsf{app}_\tau^{\langle u_0, v \rangle}(w, v)\| \oplus \underline{3} = \|w\| \oplus \|v\|]. *)
Lemma app_B_norm_inv_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau; TyList tau]
    (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1))
      (FmEq TyN1
        (TmAdd (TmNorm (TmAppB tau (TmPair (TmVar 1) (TmVar 2)) (TmVar 0) (TmVar 2))) (nat_tally 3))
        (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))).
Proof.
  intros tau Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (phi := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1))
                (FmEq TyN1
                  (TmAdd (TmNorm (TmAppB tau (TmPair (TmVar 1) (TmVar 2)) (TmVar 0) (TmVar 2))) (nat_tally 3))
                  (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))).
  apply (list_ind_apply [TyList tau; TyList tau] tau phi Htau).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] |].
    apply WF_Eq; apply T_Add;
      [ eapply T_Norm; eapply has_type_AppB;
          [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]
          | apply T_Pair; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]]
      | apply has_type_nat_tally; solve_ctx
      | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]
      | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity] ].
  - solve_d0.
  - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Add, !tm_subst_Norm, tm_subst_AppB;
      cbn [tm_subst scons]; rewrite tm_subst_nat_tally.
    set (G0 := [TyList tau; TyList tau]).
    assert (Hu0 : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G0 (TmVar 1) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    apply ND_ImpI; [apply WF_Sub; [apply has_type_Nil; solve_ctx | exact Hu0] |].
    set (D0 := [FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm G0) D0)
      by (constructor; [apply WF_Sub; [apply has_type_Nil; solve_ctx | exact Hu0] | constructor]).
    pose proof (list_cata_beta_nil_nd G0 D0 tau (TyList tau) (TyProd (TyList tau) (TyList tau))
                  (TmVar 1) (app_cons_body tau) (TmPair (TmVar 0) (TmVar 1))
                  Htau HcL HD0 Hv (has_type_app_cons_body G0 tau Htau ltac:(solve_ctx))
                  (T_Pair _ _ _ _ _ Hu0 Hv)
                  (norm_v_le_pair_nd G0 D0 _ _ _ _ HD0 Hu0 Hv)) as Hunf.
    assert (Hf_n : has_type (TyList tau :: G0) (TmAdd (TmNorm (TmVar 0)) (nat_tally 3)) TyN1)
      by (apply T_Add; [eapply T_Norm; apply T_Var; [solve_ctx | reflexivity] | apply has_type_nat_tally; solve_ctx]).
    pose proof (ipv_eq_cong G0 D0 (TyList tau) TyN1 _ _ _ Hf_n Hunf) as Hn1.
    unfold tm_subst0 in Hn1; cbn [tm_subst scons] in Hn1; rewrite !tm_subst_nat_tally in Hn1.
    pose proof (ipv_inst2 G0 D0 TyN1 TyN1 (TmNorm (TmVar 1)) (nat_tally 3) _
                  HD0 (T_Norm _ _ _ Hv) (has_type_nat_tally 3 G0 ltac:(solve_ctx)) add_comm_prv) as Hcomm.
    cbn [fm_subst tm_subst scons] in Hcomm.
    pose proof (norm_Nil_eq_3_nd G0 D0 tau Htau ltac:(solve_ctx) HD0) as Hn_nil.
    eapply ipv_eq_trans; [exact Hn1 |].
    eapply ipv_eq_trans; [exact Hcomm |].
    apply ipv_add_cong_nd; [apply ipv_eq_sym; exact Hn_nil | apply ND_EqI; [exact HD0 | eapply T_Norm; exact Hv]].
  - unfold phi; cbn [fm_ren fm_subst];
      rewrite !tm_ren_Add, !tm_subst_Add, !tm_ren_Norm, !tm_subst_Norm, tm_ren_AppB, tm_subst_AppB;
      cbn [tm_ren tm_subst up_ren scons]; rewrite tm_ren_nat_tally, tm_subst_nat_tally.
    set (G2 := [TyList tau; tau; TyList tau; TyList tau]). (* [w; a; u0; v] *)
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hu0 : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 3) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    set (b := TmPair (TmVar 2) (TmVar 3)).
    set (rw := TmAppB tau b (TmVar 0) (TmVar 3)).
    assert (Hb : has_type G2 b (TyProd (TyList tau) (TyList tau))) by (apply T_Pair; auto).
    assert (Hrw : has_type G2 rw (TyList tau)) by (eapply has_type_AppB; eauto).
    set (IHf := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2))
                  (FmEq TyN1 (TmAdd (TmNorm rw) (nat_tally 3))
                             (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 3))))).
    assert (HwIH : wf_fm G2 IHf).
    { apply WF_Imp; [apply WF_Sub; auto |].
      apply WF_Eq; apply T_Add; [eapply T_Norm; exact Hrw | apply has_type_nat_tally; solve_ctx | eapply T_Norm; exact Hw | eapply T_Norm; exact Hv]. }
    assert (HwSubC : wf_fm G2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply WF_Sub; [apply has_type_Cons; auto | exact Hu0]).
    apply ND_ImpI; [exact HwSubC |].
    set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2); IHf]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [exact HwSubC | constructor; [exact HwIH | constructor]]).
    assert (Hsub_c : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
    assert (Hw_u0 : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))
      by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Ha | exact Hw] | exact Hsub_c]).
    assert (HIH : muIPV_nd G2 D2
                    (FmEq TyN1 (TmAdd (TmNorm rw) (nat_tally 3))
                               (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 3)))))
      by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity] | exact Hw_u0]).
    (* Compute ||a :: rw|| + 3 = ||a :: w|| + ||v|| *)
    pose proof (norm_Cons_eq_nd G2 D2 tau (TmVar 1) rw HD2 Ha Hrw) as Hnc_r.
    pose proof (norm_Cons_eq_nd G2 D2 tau (TmVar 1) (TmVar 0) HD2 Ha Hw) as Hnc_w.
    pose proof (ipv_inst3 G2 D2 TyN1 TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm rw) (nat_tally 3) _
                  HD2 (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hrw) (has_type_nat_tally 3 G2 ltac:(solve_ctx))
                  add_sss_assoc_prv) as Hass1.
    cbn [fm_subst tm_subst scons] in Hass1.
    pose proof (ipv_inst3 G2 D2 TyN1 TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (TmVar 0)) (TmNorm (TmVar 3)) _
                  HD2 (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hv)
                  add_sss_assoc_prv) as Hass2.
    cbn [fm_subst tm_subst scons] in Hass2.
    assert (Hcand_plus3 : muIPV_nd G2 D2
                            (FmEq TyN1
                              (TmAdd (TmNorm (TmCons tau (TmVar 1) rw)) (nat_tally 3))
                              (TmAdd (TmNorm (TmCons tau (TmVar 1) (TmVar 0))) (TmNorm (TmVar 3))))).
    { eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hnc_r | apply ND_EqI; [exact HD2 | apply has_type_nat_tally; solve_ctx]] |].
      eapply ipv_eq_trans; [exact Hass1 |].
      eapply ipv_eq_trans;
        [ do 3 apply ipv_succ_cong_nd; apply ipv_add_cong_nd;
            [apply ND_EqI; [exact HD2 | eapply T_Norm; exact Ha] | exact HIH] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hass2 |].
      apply ipv_add_cong_nd;
        [apply ipv_eq_sym; exact Hnc_w | apply ND_EqI; [exact HD2 | eapply T_Norm; exact Hv]]. }
    (* Hence ||tm_subst0 (a, rw) (app_cons_body tau)|| <= ||b|| *)
    pose proof (tm_subst0_app_cons_body G2 D2 tau (TmVar 1) rw Htau HD2 Ha Hrw) as Hbody_eq.
    assert (Hf_n0 : has_type (TyList tau :: G2) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 (TyList tau) TyN1 _ _ _ Hf_n0 Hbody_eq) as Hbody_n.
    unfold tm_subst0 in Hbody_n; simpl in Hbody_n.
    assert (Hstep_le : muIPV_nd G2 D2
                         (FmSub TyN1 TyN1
                           (TmNorm (tm_subst0 (TmPair (TmVar 1) rw) (app_cons_body tau)))
                           (TmNorm b))).
    { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hbody_n |].
      eapply ipv_sub_trans;
        [ apply ipv_le_add_r_nd; [exact HD2 | eapply T_Norm; apply has_type_Cons; auto | apply has_type_nat_tally; solve_ctx] |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hcand_plus3 |].
      eapply ipv_sub_trans;
        [ apply ipv_add_le_mono_nd;
            [ eapply ipv_norm_mono; exact Hsub_c
            | apply sub_refl_nd; [reflexivity | exact HD2 | eapply T_Norm; exact Hv] ]
        | eapply add_le_norm_pair_nd; [exact HD2 | exact Hu0 | exact Hv] ]. }
    pose proof (list_cata_beta_cons_nd G2 D2 tau (TyList tau) (TyProd (TyList tau) (TyList tau))
                  (TmVar 3) (app_cons_body tau) b (TmVar 1) (TmVar 0)
                  Htau HcL HD2 Hv (has_type_app_cons_body G2 tau Htau ltac:(solve_ctx))
                  Hb Ha Hw Hstep_le) as Hunf.
    assert (Hunf_cons : muIPV_nd G2 D2
                          (FmEq (TyList tau)
                            (TmAppB tau b (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 3))
                            (TmCons tau (TmVar 1) rw)))
      by (eapply ipv_eq_trans; [exact Hunf | exact Hbody_eq]).
    assert (Hf_n3 : has_type (TyList tau :: G2) (TmAdd (TmNorm (TmVar 0)) (nat_tally 3)) TyN1)
      by (apply T_Add; [eapply T_Norm; apply T_Var; [solve_ctx | reflexivity] | apply has_type_nat_tally; solve_ctx]).
    pose proof (ipv_eq_cong G2 D2 (TyList tau) TyN1 _ _ _ Hf_n3 Hunf_cons) as Hlhs_eq.
    unfold tm_subst0 in Hlhs_eq; cbn [tm_subst scons] in Hlhs_eq; rewrite !tm_subst_nat_tally in Hlhs_eq.
    eapply ipv_eq_trans; [exact Hlhs_eq | exact Hcand_plus3].
Qed.

Lemma app_B_step_le_nd : forall G Delta tau u0 v a w,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u0 (TyList tau) ->
  has_type G v (TyList tau) ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) (TmCons tau a w) u0) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmPair a (TmAppB tau (TmPair u0 v) w v)) (app_cons_body tau)))
      (TmNorm (TmPair u0 v))).
Proof.
  intros G Delta tau u0 v a w Htau HDel Hu0 Hv Ha Hw Hsub_c.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  assert (Hw_u0 : muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) w u0))
    by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HDel | exact Ha | exact Hw] | exact Hsub_c]).
  pose proof (ipv_inst3 G Delta (TyList tau) (TyList tau) (TyList tau) w u0 v _
                HDel Hw Hu0 Hv (app_B_norm_inv_prv tau Htau)) as Hinv_imp.
  cbn [fm_subst] in Hinv_imp; rewrite !tm_subst_Add, !tm_subst_Norm, tm_subst_AppB in Hinv_imp;
    cbn [tm_subst scons] in Hinv_imp; rewrite tm_subst_nat_tally in Hinv_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hinv_imp Hw_u0) as Hinv.
  set (rw := TmAppB tau (TmPair u0 v) w v) in *.
  assert (Hrw : has_type G rw (TyList tau))
    by (eapply has_type_AppB; [exact Htau | exact Hw | exact Hv | apply T_Pair; eauto]).
  pose proof (tm_subst0_app_cons_body G Delta tau a rw Htau HDel Ha Hrw) as Hbody_eq.
  assert (Hf_n0 : has_type (TyList tau :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyList tau) TyN1 _ _ _ Hf_n0 Hbody_eq) as Hbody_n.
  unfold tm_subst0 in Hbody_n; simpl in Hbody_n.
  pose proof (norm_Cons_eq_nd G Delta tau a rw HDel Ha Hrw) as Hnc_r.
  pose proof (norm_Cons_eq_nd G Delta tau a w HDel Ha Hw) as Hnc_w.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm a) (TmNorm rw) (nat_tally 3) _
                HDel (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hrw) (has_type_nat_tally 3 G Hctx)
                add_sss_assoc_prv) as Hass1.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm a) (TmNorm w) (TmNorm v) _
                HDel (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hv)
                add_sss_assoc_prv) as Hass2.
  cbn [fm_subst tm_subst scons] in Hass1, Hass2.
  assert (Hcand_plus3 : muIPV_nd G Delta
                          (FmEq TyN1 (TmAdd (TmNorm (TmCons tau a rw)) (nat_tally 3))
                                     (TmAdd (TmNorm (TmCons tau a w)) (TmNorm v)))).
  { eapply ipv_eq_trans;
      [ apply ipv_add_cong_nd; [exact Hnc_r | apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx]] |].
    eapply ipv_eq_trans; [exact Hass1 |].
    eapply ipv_eq_trans;
      [ do 3 apply ipv_succ_cong_nd; apply ipv_add_cong_nd;
          [apply ND_EqI; [exact HDel | eapply T_Norm; exact Ha] | exact Hinv] |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hass2 |].
    apply ipv_add_cong_nd;
      [apply ipv_eq_sym; exact Hnc_w | apply ND_EqI; [exact HDel | eapply T_Norm; exact Hv]]. }
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hbody_n |].
  eapply ipv_sub_trans;
    [ apply ipv_le_add_r_nd; [exact HDel | eapply T_Norm; apply has_type_Cons; auto | apply has_type_nat_tally; exact Hctx] |].
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hcand_plus3 |].
  eapply ipv_sub_trans;
    [ apply ipv_add_le_mono_nd;
        [ eapply ipv_norm_mono; exact Hsub_c
        | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hv] ]
    | eapply add_le_norm_pair_nd; [exact HDel | exact Hu0 | exact Hv] ].
Qed.

Lemma app_nil_nd : forall G Delta tau v,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G v (TyList tau) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmApp tau (TmNil tau) v) v).
Proof.
  intros G Delta tau v Htau HDel Hv.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  unfold TmApp, TmAppB.
  eapply list_cata_beta_nil_nd;
    [ exact Htau | exact HcL | exact HDel | exact Hv
    | apply has_type_app_cons_body; auto
    | apply T_Pair; [exact Hnil | exact Hv]
    | eapply norm_v_le_pair_nd; [exact HDel | exact Hnil | exact Hv] ].
Qed.

Lemma app_cons_nd : forall G Delta tau a w v,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type G v (TyList tau) ->
  muIPV_nd G Delta
    (FmEq (TyList tau)
      (TmApp tau (TmCons tau a w) v)
      (TmCons tau a (TmApp tau w v))).
Proof.
  intros G Delta tau a w v Htau HDel Ha Hw Hv.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hcw : has_type G (TmCons tau a w) (TyList tau)) by (apply has_type_Cons; auto).
  (* Step 1: Unfold TmAppB (a::w, v) (a::w) v *)
  pose proof (app_B_step_le_nd G Delta tau (TmCons tau a w) v a w
                Htau HDel Hcw Hv Ha Hw (sub_refl_nd _ G Delta _ HcL HDel Hcw)) as Hle_top.
  pose proof (list_cata_beta_cons_nd G Delta tau (TyList tau) (TyProd (TyList tau) (TyList tau))
                v (app_cons_body tau) (TmPair (TmCons tau a w) v) a w
                Htau HcL HDel Hv (has_type_app_cons_body G tau Htau Hctx)
                (T_Pair _ _ _ _ _ Hcw Hv) Ha Hw Hle_top) as Hunf.
  pose proof (tm_subst0_app_cons_body G Delta tau a
                (TmAppB tau (TmPair (TmCons tau a w) v) w v)
                Htau HDel Ha
                (has_type_AppB G tau _ _ w v Htau Hw Hv (T_Pair _ _ _ _ _ Hcw Hv))) as Hbody.
  (* Step 2: Bound independence on w: TmAppB (a::w, v) w v = TmAppB (w, v) w v *)
  assert (Hindep_nil : muIPV_nd G []
                         (FmEq (TyList tau)
                           (TmAppB tau (TmPair (TmCons tau a w) v) w v)
                           (TmAppB tau (TmPair w v) w v))).
  { unfold TmAppB.
    apply (list_cata_two_bounds_eq_nd G tau (TyList tau)
             (TyProd (TyList tau) (TyList tau)) (TyProd (TyList tau) (TyList tau))
             v (app_cons_body tau) (TmPair (TmCons tau a w) v) (TmPair w v) w
             Htau HcL Hv (has_type_app_cons_body G tau Htau Hctx)
             (T_Pair _ _ _ _ _ Hcw Hv) (T_Pair _ _ _ _ _ Hw Hv) Hw).
    - eapply norm_v_le_pair_nd; [constructor | exact Hcw | exact Hv].
    - eapply norm_v_le_pair_nd; [constructor | exact Hw | exact Hv].
    - set (G2 := TyList tau :: tau :: G).
      set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha' : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (Ha2 : has_type G2 (tm_shift (tm_shift a)) tau) by (repeat (apply has_type_weaken; auto)).
      assert (Hv2 : has_type G2 (tm_shift (tm_shift v)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      assert (Hsub1 : muIPV_nd G2 D2
                        (FmSub (TyList tau) (TyList tau)
                          (TmCons tau (TmVar 1) (TmVar 0))
                          (TmCons tau (tm_shift (tm_shift a)) (tm_shift (tm_shift w))))).
      { eapply ipv_sub_trans;
          [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
          | apply tl_sub_cons_nd; [exact HD2 | exact Ha2 | exact Hw2] ]. }
      change (tm_ren (up_ren (fun i => S (S i))) (app_cons_body tau)) with (app_cons_body tau).
      change (tm_shift (tm_shift (TmPair (TmCons tau a w) v)))
        with (TmPair (TmCons tau (tm_shift (tm_shift a)) (tm_shift (tm_shift w))) (tm_shift (tm_shift v))).
      exact (app_B_step_le_nd G2 D2 tau _ _ (TmVar 1) (TmVar 0)
               Htau HD2 (has_type_Cons _ _ _ _ Ha2 Hw2) Hv2 Ha' Hw' Hsub1).
    - set (G2 := TyList tau :: tau :: G).
      set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha' : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (Hv2 : has_type G2 (tm_shift (tm_shift v)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      change (tm_ren (up_ren (fun i => S (S i))) (app_cons_body tau)) with (app_cons_body tau).
      change (tm_shift (tm_shift (TmPair w v)))
        with (TmPair (tm_shift (tm_shift w)) (tm_shift (tm_shift v))).
      exact (app_B_step_le_nd G2 D2 tau _ _ (TmVar 1) (TmVar 0)
               Htau HD2 Hw2 Hv2 Ha' Hw' (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))). }
  assert (Hindep : muIPV_nd G Delta
                     (FmEq (TyList tau)
                       (TmAppB tau (TmPair (TmCons tau a w) v) w v)
                       (TmApp tau w v)))
    by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hindep_nil); [exact HDel | intros p []]).
  unfold TmApp at 1, TmAppB at 1.
  eapply ipv_eq_trans; [exact Hunf |].
  eapply ipv_eq_trans; [exact Hbody |].
  apply ipv_cons_cong_nd; [apply ND_EqI; auto | exact Hindep].
Qed.

Theorem app_nil_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmEq (TyList tau) (TmApp tau (TmNil tau) (TmVar 0)) (TmVar 0)).
Proof.
  intros tau Htau; apply ipv_to_prv.
  apply app_nil_nd; [exact Htau | constructor | apply T_Var; [solve_ctx | reflexivity]].
Qed.

Theorem app_cons_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau; tau]
    (FmEq (TyList tau)
      (TmApp tau (TmCons tau (TmVar 2) (TmVar 1)) (TmVar 0))
      (TmCons tau (TmVar 2) (TmApp tau (TmVar 1) (TmVar 0)))).
Proof.
  intros tau Htau; apply ipv_to_prv.
  apply app_cons_nd;
    [exact Htau | constructor | apply T_Var; [solve_ctx | reflexivity]
    | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
Qed.

Theorem app_norm_eq_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau]
    (FmEq TyN1
      (TmAdd (TmNorm (TmApp tau (TmVar 0) (TmVar 1))) (nat_tally 3))
      (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  intros tau Htau; apply ipv_to_prv.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (G := [TyList tau; TyList tau]).
  assert (Hu : has_type G (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hv : has_type G (TmVar 1) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_inst3 G [] (TyList tau) (TyList tau) (TyList tau) (TmVar 0) (TmVar 0) (TmVar 1) _
                (Forall_nil _) Hu Hu Hv (app_B_norm_inv_prv tau Htau)) as Hinv.
  cbn [fm_subst] in Hinv; rewrite !tm_subst_Add, !tm_subst_Norm, tm_subst_AppB in Hinv;
    cbn [tm_subst scons] in Hinv; rewrite tm_subst_nat_tally in Hinv.
  eapply ND_ImpE; [exact Hinv | apply sub_refl_nd; [exact HcL | constructor | exact Hu]].
Qed.

Theorem app_norm_le_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau]
    (FmSub TyN1 TyN1
      (TmNorm (TmApp tau (TmVar 0) (TmVar 1)))
      (TmAdd (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
Proof.
  intros tau Htau; apply ipv_to_prv.
  set (G := [TyList tau; TyList tau]).
  assert (Hu : has_type G (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (Hv : has_type G (TmVar 1) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
  pose proof (prv_to_ipv G [] _ (Forall_nil _) (app_norm_eq_prv tau Htau)) as Heq.
  eapply ipv_sub_eq_r; [exact Heq |].
  apply ipv_le_add_r_nd; [constructor | eapply T_Norm; apply has_type_App; auto | apply has_type_nat_tally; solve_ctx].
Qed.

Theorem app_nil_r_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmEq (TyList tau) (TmApp tau (TmVar 0) (TmNil tau)) (TmVar 0)).
Proof.
  intros tau Htau.
  apply (list_ind_apply [] tau
           (FmEq (TyList tau) (TmApp tau (TmVar 0) (TmNil tau)) (TmVar 0)) Htau).
  - apply WF_Eq; [apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply has_type_Nil; solve_ctx] | apply T_Var; [solve_ctx | reflexivity]].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_App, tm_subst_Nil; cbn [tm_subst scons].
    apply app_nil_nd; [exact Htau | constructor | apply has_type_Nil; auto].
  - cbn [fm_ren fm_subst]; rewrite tm_ren_App, tm_subst_App, !tm_ren_Nil, !tm_subst_Nil;
      cbn [tm_ren tm_subst up_ren scons].
    set (G1 := [TyList tau; tau]).
    set (D1 := [FmEq (TyList tau) (TmApp tau (TmVar 0) (TmNil tau)) (TmVar 0)]).
    assert (Hw : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G1 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hnil : has_type G1 (TmNil tau) (TyList tau)) by (apply has_type_Nil; solve_ctx).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply has_type_App; auto | exact Hw] | constructor]).
    eapply ipv_eq_trans; [apply app_cons_nd; auto |].
    apply ipv_cons_cong_nd;
      [ apply ND_EqI; auto
      | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ].
Qed.

Theorem app_assoc_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau; TyList tau]
    (FmEq (TyList tau)
      (TmApp tau (TmApp tau (TmVar 0) (TmVar 1)) (TmVar 2))
      (TmApp tau (TmVar 0) (TmApp tau (TmVar 1) (TmVar 2)))).
Proof.
  intros tau Htau.
  apply (list_ind_apply [TyList tau; TyList tau] tau
           (FmEq (TyList tau)
             (TmApp tau (TmApp tau (TmVar 0) (TmVar 1)) (TmVar 2))
             (TmApp tau (TmVar 0) (TmApp tau (TmVar 1) (TmVar 2)))) Htau).
  - apply WF_Eq;
      [ apply has_type_App; [exact Htau | apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] | apply T_Var; [solve_ctx | reflexivity]]
      | apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]] ].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_App; cbn [tm_subst scons].
    set (G0 := [TyList tau; TyList tau]).
    assert (Hv : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hw : has_type G0 (TmVar 1) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    pose proof (app_nil_nd G0 [] tau (TmVar 0) Htau (Forall_nil _) Hv) as H1.
    assert (Hf : has_type (TyList tau :: G0) (TmApp tau (TmVar 0) (TmVar 2)) (TyList tau))
      by (apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G0 [] (TyList tau) (TyList tau) _ _ _ Hf H1) as HL.
    unfold tm_subst0 in HL; rewrite !tm_subst_App in HL; cbn [tm_subst scons] in HL.
    pose proof (app_nil_nd G0 [] tau (TmApp tau (TmVar 0) (TmVar 1)) Htau (Forall_nil _)
                  (has_type_App G0 tau _ _ Htau Hv Hw)) as HR.
    eapply ipv_eq_trans; [exact HL | apply ipv_eq_sym; exact HR].
  - cbn [fm_ren fm_subst]; rewrite !tm_ren_App, !tm_subst_App; cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyList tau; tau; TyList tau; TyList tau]). (* [u; a; v; w] *)
    assert (Hu : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hw : has_type G2 (TmVar 3) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmEq (TyList tau)
                  (TmApp tau (TmApp tau (TmVar 0) (TmVar 2)) (TmVar 3))
                  (TmApp tau (TmVar 0) (TmApp tau (TmVar 2) (TmVar 3)))]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; repeat (apply has_type_App; auto) | constructor]).
    pose proof (app_cons_nd G2 D2 tau (TmVar 1) (TmVar 0) (TmVar 2) Htau HD2 Ha Hu Hv) as HL1.
    assert (Hf : has_type (TyList tau :: G2) (TmApp tau (TmVar 0) (TmVar 4)) (TyList tau))
      by (apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G2 D2 (TyList tau) (TyList tau) _ _ _ Hf HL1) as HL2.
    unfold tm_subst0 in HL2; rewrite !tm_subst_App in HL2; cbn [tm_subst scons] in HL2.
    pose proof (app_cons_nd G2 D2 tau (TmVar 1) (TmApp tau (TmVar 0) (TmVar 2)) (TmVar 3)
                  Htau HD2 Ha (has_type_App G2 tau _ _ Htau Hu Hv) Hw) as HL3.
    pose proof (app_cons_nd G2 D2 tau (TmVar 1) (TmVar 0) (TmApp tau (TmVar 2) (TmVar 3))
                  Htau HD2 Ha Hu (has_type_App G2 tau _ _ Htau Hv Hw)) as HR.
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans;
      [ apply ipv_cons_cong_nd; [apply ND_EqI; auto | apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]]
      | apply ipv_eq_sym; exact HR ].
Qed.

(** *** Example 4.2(2): Parametric List Reversal [\mathsf{rev}_\tau] (Bounded by [u] Itself!) *)

Definition rev_cons_body (tau : ty) : tm :=
  TmApp tau (TmSnd (TmVar 0)) (TmCons tau (TmFst (TmVar 0)) (TmNil tau)).

Definition TmRevB (tau : ty) (b u : tm) : tm :=
  TmListCata tau (TyList tau) u (TmNil tau) (rev_cons_body tau) b.

Definition TmRev (tau : ty) (u : tm) : tm :=
  TmRevB tau u u.

Lemma tm_ren_rev_cons_body : forall r tau,
  tm_ren (up_ren r) (rev_cons_body tau) = rev_cons_body tau.
Proof.
  intros r tau; unfold rev_cons_body; rewrite tm_ren_App; reflexivity.
Qed.

Lemma tm_subst_rev_cons_body : forall sub tau,
  tm_subst (up_tm sub) (rev_cons_body tau) = rev_cons_body tau.
Proof.
  intros sub tau; unfold rev_cons_body; rewrite tm_subst_App; reflexivity.
Qed.

Lemma tm_ren_RevB : forall r tau b u,
  tm_ren r (TmRevB tau b u) = TmRevB tau (tm_ren r b) (tm_ren r u).
Proof.
  intros; unfold TmRevB; rewrite tm_ren_ListCata, tm_ren_Nil, tm_ren_rev_cons_body; reflexivity.
Qed.

Lemma tm_subst_RevB : forall sub tau b u,
  tm_subst sub (TmRevB tau b u) = TmRevB tau (tm_subst sub b) (tm_subst sub u).
Proof.
  intros; unfold TmRevB; rewrite tm_subst_ListCata, tm_subst_Nil, tm_subst_rev_cons_body; reflexivity.
Qed.

Lemma tm_ren_Rev : forall r tau u,
  tm_ren r (TmRev tau u) = TmRev tau (tm_ren r u).
Proof. intros; unfold TmRev; rewrite tm_ren_RevB; reflexivity. Qed.

Lemma tm_subst_Rev : forall sub tau u,
  tm_subst sub (TmRev tau u) = TmRev tau (tm_subst sub u).
Proof. intros; unfold TmRev; rewrite tm_subst_RevB; reflexivity. Qed.

Lemma has_type_rev_cons_body : forall G tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  has_type (TyProd tau (TyList tau) :: G) (rev_cons_body tau) (TyList tau).
Proof.
  intros G tau Htau Hctx.
  unfold rev_cons_body; apply has_type_App;
    [ exact Htau
    | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]
    | apply has_type_Cons; [eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] | apply has_type_Nil; solve_ctx] ].
Qed.

Lemma has_type_RevB : forall G tau rho_b b u,
  is_closed tau = true ->
  has_type G u (TyList tau) ->
  has_type G b rho_b ->
  has_type G (TmRevB tau b u) (TyList tau).
Proof.
  intros G tau rho_b b u Htau Hu Hb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmRevB; eapply has_type_ListCata;
    [exact Htau | solve_closed | exact Hu | apply has_type_Nil; auto | apply has_type_rev_cons_body; auto | exact Hb].
Qed.

Lemma has_type_Rev : forall G tau u,
  is_closed tau = true ->
  has_type G u (TyList tau) ->
  has_type G (TmRev tau u) (TyList tau).
Proof.
  intros G tau u Htau Hu; eapply has_type_RevB; eauto.
Qed.

Lemma ipv_app_cong_nd : forall G Delta tau u1 u2 v1 v2,
  is_closed tau = true ->
  muIPV_nd G Delta (FmEq (TyList tau) u1 u2) ->
  muIPV_nd G Delta (FmEq (TyList tau) v1 v2) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmApp tau u1 v1) (TmApp tau u2 v2)).
Proof.
  intros G Delta tau u1 u2 v1 v2 Htau Hu Hv.
  pose proof (is_closed_TyList tau Htau) as HcL.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hu) as [Hctx [_ Hwu]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hv) as [_ [_ Hwv]].
  inversion Hwu; inversion Hwv; subst.
  assert (Hf1 : has_type (TyList tau :: G) (TmApp tau (TmVar 0) (tm_shift v1)) (TyList tau))
    by (apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta (TyList tau) (TyList tau) _ u1 u2 Hf1 Hu) as Hc1.
  unfold tm_subst0 in Hc1; rewrite !tm_subst_App in Hc1; cbn [tm_subst scons] in Hc1;
    rewrite !tm_subst_scons_shift in Hc1.
  assert (Hf2 : has_type (TyList tau :: G) (TmApp tau (tm_shift u2) (TmVar 0)) (TyList tau))
    by (apply has_type_App; [exact Htau | apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyList tau) (TyList tau) _ v1 v2 Hf2 Hv) as Hc2.
  unfold tm_subst0 in Hc2; rewrite !tm_subst_App in Hc2; cbn [tm_subst scons] in Hc2;
    rewrite !tm_subst_scons_shift in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Lemma tm_subst0_rev_cons_body : forall G Delta tau a r,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G r (TyList tau) ->
  muIPV_nd G Delta
    (FmEq (TyList tau)
      (tm_subst0 (TmPair a r) (rev_cons_body tau))
      (TmApp tau r (TmCons tau a (TmNil tau)))).
Proof.
  intros G Delta tau a r Htau HDel Ha Hr.
  unfold rev_cons_body, tm_subst0; rewrite tm_subst_App; cbn [tm_subst scons].
  assert (Hfst : muIPV_nd G Delta (FmEq tau (TmFst (TmPair a r)) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G tau (TyList tau) a r Ha Hr)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq (TyList tau) (TmSnd (TmPair a r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G tau (TyList tau) a r Ha Hr)]).
  apply ipv_app_cong_nd; [exact Htau | exact Hsnd |].
  apply ipv_cons_cong_nd; [exact Hfst | apply ND_EqI; [exact HDel | apply has_type_Nil; [exact Htau | eapply has_type_wf_ctx; exact Ha]]].
Qed.

Lemma snoc_norm_eq_nd : forall G Delta tau a w r,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type G r (TyList tau) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm r) (TmNorm w)) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmApp tau r (TmCons tau a (TmNil tau))))
               (TmNorm (TmCons tau a w))).
Proof.
  intros G Delta tau a w r Htau HDel Ha Hw Hr Hrw_eq.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  set (sing := TmCons tau a (TmNil tau)).
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  assert (Hsing : has_type G sing (TyList tau)) by (apply has_type_Cons; auto).
  assert (H3 : has_type G (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hctx).
  pose proof (ipv_inst2 G Delta (TyList tau) (TyList tau) r sing _ HDel Hr Hsing (app_norm_eq_prv tau Htau)) as Han.
  cbn [fm_subst] in Han; rewrite !tm_subst_Add, !tm_subst_Norm, tm_subst_App in Han;
    cbn [tm_subst scons] in Han; rewrite tm_subst_nat_tally in Han.
  pose proof (norm_Cons_eq_nd G Delta tau a (TmNil tau) HDel Ha Hnil) as Hns1.
  pose proof (norm_Nil_eq_3_nd G Delta tau Htau Hctx HDel) as Hnn.
  assert (Hns : muIPV_nd G Delta (FmEq TyN1 (TmNorm sing) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm a) (nat_tally 3))))))).
  { eapply ipv_eq_trans; [exact Hns1 | do 3 apply ipv_succ_cong_nd; apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | eapply T_Norm; exact Ha] | exact Hnn]]. }
  pose proof (norm_Cons_eq_nd G Delta tau a w HDel Ha Hw) as Hncw.
  (* Show ||w|| + S^3(||a|| + 3) = S^3(||a|| + ||w||) + 3 *)
  set (sss_a3 := TmSucc (TmSucc (TmSucc (TmAdd (TmNorm a) (nat_tally 3))))).
  assert (Hsss_a3 : has_type G sss_a3 TyN1)
    by (do 3 apply has_type_Succ; apply T_Add; [eapply T_Norm; exact Ha | exact H3]).
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmNorm w) sss_a3 _ HDel (T_Norm _ _ _ Hw) Hsss_a3 add_comm_prv) as Hc1.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm a) (nat_tally 3) (TmNorm w) _
                HDel (T_Norm _ _ _ Ha) H3 (T_Norm _ _ _ Hw) add_sss_assoc_prv) as Ha1.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (nat_tally 3) (TmNorm w) _ HDel H3 (T_Norm _ _ _ Hw) add_comm_prv) as Hc2.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm a) (TmNorm w) (nat_tally 3) _
                HDel (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw) H3 add_sss_assoc_prv) as Ha2.
  cbn [fm_subst tm_subst scons] in Hc1, Ha1, Hc2, Ha2.
  apply add_cancel_3_nd.
  eapply ipv_eq_trans; [exact Han |].
  eapply ipv_eq_trans; [apply ipv_add_cong_nd; [exact Hrw_eq | exact Hns] |].
  eapply ipv_eq_trans; [exact Hc1 |].
  eapply ipv_eq_trans; [exact Ha1 |].
  eapply ipv_eq_trans; [do 3 apply ipv_succ_cong_nd; apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | eapply T_Norm; exact Ha] | exact Hc2] |].
  eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha2 |].
  apply ipv_add_cong_nd; [apply ipv_eq_sym; exact Hncw | apply ND_EqI; [exact HDel | exact H3]].
Qed.

(** Key norm invariant on fixed bound [u_0]:
    for all [w \sqsubseteq u_0], [\|\mathsf{rev}_\tau^{u_0}(w)\| = \|w\|]. *)
Lemma rev_B_norm_inv_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau]
    (FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1))
      (FmEq TyN1 (TmNorm (TmRevB tau (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  intros tau Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (phi := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1))
                (FmEq TyN1 (TmNorm (TmRevB tau (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
  apply (list_ind_apply [TyList tau] tau phi Htau).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity] |].
    apply WF_Eq; [eapply T_Norm; eapply has_type_RevB; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]].
  - solve_d0.
  - unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Norm, tm_subst_RevB; cbn [tm_subst scons].
    set (G0 := [TyList tau]).
    assert (Hu0 : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hnil : has_type G0 (TmNil tau) (TyList tau)) by (apply has_type_Nil; solve_ctx).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D0 := [FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm G0) D0) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (Hsub : muIPV_nd G0 D0 (FmSub (TyList tau) (TyList tau) (TmNil tau) (TmVar 0)))
      by (apply ND_Hyp; [solve_ctx | exact HD0 | left; reflexivity]).
    pose proof (list_cata_beta_nil_nd G0 D0 tau (TyList tau) (TyList tau)
                  (TmNil tau) (rev_cons_body tau) (TmVar 0)
                  Htau HcL HD0 Hnil (has_type_rev_cons_body G0 tau Htau ltac:(solve_ctx)) Hu0
                  (ipv_norm_mono _ _ _ _ _ _ Hsub)) as Hunf.
    assert (Hf_n : has_type (TyList tau :: G0) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G0 D0 (TyList tau) TyN1 _ _ _ Hf_n Hunf) as Hn_eq.
    unfold tm_subst0 in Hn_eq; simpl in Hn_eq; exact Hn_eq.
  - unfold phi; cbn [fm_ren fm_subst]; rewrite !tm_ren_Norm, !tm_subst_Norm, tm_ren_RevB, tm_subst_RevB;
      cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyList tau; tau; TyList tau]). (* [w; a; u0] *)
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hu0 : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    set (rw := TmRevB tau (TmVar 2) (TmVar 0)).
    assert (Hrw : has_type G2 rw (TyList tau)) by (eapply has_type_RevB; eauto).
    set (IHf := FmImp (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2))
                  (FmEq TyN1 (TmNorm rw) (TmNorm (TmVar 0)))).
    assert (HwIH : wf_fm G2 IHf)
      by (apply WF_Imp; [apply WF_Sub; auto | apply WF_Eq; eapply T_Norm; eauto]).
    assert (HwSubC : wf_fm G2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply WF_Sub; [apply has_type_Cons; auto | exact Hu0]).
    apply ND_ImpI; [exact HwSubC |].
    set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2); IHf]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [exact HwSubC | constructor; [exact HwIH | constructor]]).
    assert (Hsub_c : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
    assert (Hw_u0 : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))
      by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Ha | exact Hw] | exact Hsub_c]).
    assert (HIH : muIPV_nd G2 D2 (FmEq TyN1 (TmNorm rw) (TmNorm (TmVar 0))))
      by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity] | exact Hw_u0]).
    pose proof (snoc_norm_eq_nd G2 D2 tau (TmVar 1) (TmVar 0) rw Htau HD2 Ha Hw Hrw HIH) as Hsnoc_n.
    pose proof (tm_subst0_rev_cons_body G2 D2 tau (TmVar 1) rw Htau HD2 Ha Hrw) as Hbody_eq.
    assert (Hf_n0 : has_type (TyList tau :: G2) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G2 D2 (TyList tau) TyN1 _ _ _ Hf_n0 Hbody_eq) as Hbody_n.
    unfold tm_subst0 in Hbody_n; simpl in Hbody_n.
    assert (Hstep_le : muIPV_nd G2 D2
                         (FmSub TyN1 TyN1
                           (TmNorm (tm_subst0 (TmPair (TmVar 1) rw) (rev_cons_body tau)))
                           (TmNorm (TmVar 2)))).
    { eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hbody_n | exact Hsnoc_n] |].
      eapply ipv_norm_mono; exact Hsub_c. }
    pose proof (list_cata_beta_cons_nd G2 D2 tau (TyList tau) (TyList tau)
                  (TmNil tau) (rev_cons_body tau) (TmVar 2) (TmVar 1) (TmVar 0)
                  Htau HcL HD2 (has_type_Nil G2 tau Htau ltac:(solve_ctx))
                  (has_type_rev_cons_body G2 tau Htau ltac:(solve_ctx))
                  Hu0 Ha Hw Hstep_le) as Hunf.
    pose proof (ipv_eq_cong G2 D2 (TyList tau) TyN1 _ _ _ Hf_n0 Hunf) as Hunf_n.
    unfold tm_subst0 in Hunf_n; simpl in Hunf_n.
    eapply ipv_eq_trans; [exact Hunf_n | eapply ipv_eq_trans; [exact Hbody_n | exact Hsnoc_n]].
Qed.

Lemma rev_B_step_le_nd : forall G Delta tau u0 a w,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u0 (TyList tau) ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) (TmCons tau a w) u0) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmPair a (TmRevB tau u0 w)) (rev_cons_body tau)))
      (TmNorm u0)).
Proof.
  intros G Delta tau u0 a w Htau HDel Hu0 Ha Hw Hsub_c.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  assert (Hw_u0 : muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) w u0))
    by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HDel | exact Ha | exact Hw] | exact Hsub_c]).
  pose proof (ipv_inst2 G Delta (TyList tau) (TyList tau) w u0 _
                HDel Hw Hu0 (rev_B_norm_inv_prv tau Htau)) as Hinv_imp.
  cbn [fm_subst] in Hinv_imp; rewrite !tm_subst_Norm, tm_subst_RevB in Hinv_imp; cbn [tm_subst scons] in Hinv_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hinv_imp Hw_u0) as Hinv.
  set (rw := TmRevB tau u0 w) in *.
  assert (Hrw : has_type G rw (TyList tau)) by (eapply has_type_RevB; eauto).
  pose proof (snoc_norm_eq_nd G Delta tau a w rw Htau HDel Ha Hw Hrw Hinv) as Hsnoc_n.
  pose proof (tm_subst0_rev_cons_body G Delta tau a rw Htau HDel Ha Hrw) as Hbody_eq.
  assert (Hf_n0 : has_type (TyList tau :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyList tau) TyN1 _ _ _ Hf_n0 Hbody_eq) as Hbody_n.
  unfold tm_subst0 in Hbody_n; simpl in Hbody_n.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hbody_n | exact Hsnoc_n] |].
  eapply ipv_norm_mono; exact Hsub_c.
Qed.

Lemma rev_nil_nd : forall G Delta tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmRev tau (TmNil tau)) (TmNil tau)).
Proof.
  intros G Delta tau Htau Hctx HDel.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  unfold TmRev, TmRevB.
  eapply list_cata_beta_nil_nd;
    [ exact Htau | exact HcL | exact HDel | exact Hnil
    | apply has_type_rev_cons_body; auto
    | exact Hnil
    | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hnil] ].
Qed.

Lemma rev_cons_nd : forall G Delta tau a w,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmEq (TyList tau)
      (TmRev tau (TmCons tau a w))
      (TmApp tau (TmRev tau w) (TmCons tau a (TmNil tau)))).
Proof.
  intros G Delta tau a w Htau HDel Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  assert (Hcw : has_type G (TmCons tau a w) (TyList tau)) by (apply has_type_Cons; auto).
  pose proof (rev_B_step_le_nd G Delta tau (TmCons tau a w) a w
                Htau HDel Hcw Ha Hw (sub_refl_nd _ G Delta _ HcL HDel Hcw)) as Hle_top.
  pose proof (list_cata_beta_cons_nd G Delta tau (TyList tau) (TyList tau)
                (TmNil tau) (rev_cons_body tau) (TmCons tau a w) a w
                Htau HcL HDel Hnil (has_type_rev_cons_body G tau Htau Hctx)
                Hcw Ha Hw Hle_top) as Hunf.
  pose proof (tm_subst0_rev_cons_body G Delta tau a (TmRevB tau (TmCons tau a w) w)
                Htau HDel Ha (has_type_RevB G tau _ _ w Htau Hw Hcw)) as Hbody.
  assert (Hindep_nil : muIPV_nd G []
                         (FmEq (TyList tau)
                           (TmRevB tau (TmCons tau a w) w)
                           (TmRevB tau w w))).
  { unfold TmRevB.
    apply (list_cata_two_bounds_eq_nd G tau (TyList tau) (TyList tau) (TyList tau)
             (TmNil tau) (rev_cons_body tau) (TmCons tau a w) w w
             Htau HcL Hnil (has_type_rev_cons_body G tau Htau Hctx) Hcw Hw Hw).
    - eapply ipv_norm_mono, nil_sub_list_nd; [exact Htau | constructor | exact Hcw].
    - eapply ipv_norm_mono, nil_sub_list_nd; [exact Htau | constructor | exact Hw].
    - set (G2 := TyList tau :: tau :: G).
      set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha' : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (Ha2 : has_type G2 (tm_shift (tm_shift a)) tau) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      assert (Hsub1 : muIPV_nd G2 D2
                        (FmSub (TyList tau) (TyList tau)
                          (TmCons tau (TmVar 1) (TmVar 0))
                          (TmCons tau (tm_shift (tm_shift a)) (tm_shift (tm_shift w))))).
      { eapply ipv_sub_trans;
          [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
          | apply tl_sub_cons_nd; [exact HD2 | exact Ha2 | exact Hw2] ]. }
      rewrite tm_ren_rev_cons_body.
      change (tm_shift (tm_shift (TmNil tau))) with (TmNil tau).
      change (tm_shift (tm_shift (TmCons tau a w)))
        with (TmCons tau (tm_shift (tm_shift a)) (tm_shift (tm_shift w))).
      exact (rev_B_step_le_nd G2 D2 tau _ (TmVar 1) (TmVar 0)
               Htau HD2 (has_type_Cons _ _ _ _ Ha2 Hw2) Ha' Hw' Hsub1).
    - set (G2 := TyList tau :: tau :: G).
      set (D2 := [FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha' : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) (TyList tau)) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      rewrite tm_ren_rev_cons_body.
      change (tm_shift (tm_shift (TmNil tau))) with (TmNil tau).
      exact (rev_B_step_le_nd G2 D2 tau _ (TmVar 1) (TmVar 0)
               Htau HD2 Hw2 Ha' Hw' (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))). }
  assert (Hindep : muIPV_nd G Delta
                     (FmEq (TyList tau) (TmRevB tau (TmCons tau a w) w) (TmRev tau w)))
    by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hindep_nil); [exact HDel | intros p []]).
  unfold TmRev at 1, TmRevB at 1.
  eapply ipv_eq_trans; [exact Hunf |].
  eapply ipv_eq_trans; [exact Hbody |].
  apply ipv_app_cong_nd; [exact Htau | exact Hindep | apply ND_EqI; [exact HDel | apply has_type_Cons; auto]].
Qed.

Theorem rev_nil_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv []
    (FmEq (TyList tau) (TmRev tau (TmNil tau)) (TmNil tau)).
Proof.
  intros tau Htau; apply ipv_to_prv, rev_nil_nd; [exact Htau | reflexivity | constructor].
Qed.

Theorem rev_cons_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; tau]
    (FmEq (TyList tau)
      (TmRev tau (TmCons tau (TmVar 1) (TmVar 0)))
      (TmApp tau (TmRev tau (TmVar 0)) (TmCons tau (TmVar 1) (TmNil tau)))).
Proof.
  intros tau Htau; apply ipv_to_prv, rev_cons_nd;
    [exact Htau | constructor | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
Qed.

Theorem rev_norm_eq_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmEq TyN1 (TmNorm (TmRev tau (TmVar 0))) (TmNorm (TmVar 0))).
Proof.
  intros tau Htau; apply ipv_to_prv.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hu : has_type [TyList tau] (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_inst2 [TyList tau] [] (TyList tau) (TyList tau) (TmVar 0) (TmVar 0) _
                (Forall_nil _) Hu Hu (rev_B_norm_inv_prv tau Htau)) as Hinv.
  cbn [fm_subst] in Hinv; rewrite !tm_subst_Norm, tm_subst_RevB in Hinv; cbn [tm_subst scons] in Hinv.
  eapply ND_ImpE; [exact Hinv | apply sub_refl_nd; [exact HcL | constructor | exact Hu]].
Qed.

Theorem rev_app_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau; TyList tau]
    (FmEq (TyList tau)
      (TmRev tau (TmApp tau (TmVar 0) (TmVar 1)))
      (TmApp tau (TmRev tau (TmVar 1)) (TmRev tau (TmVar 0)))).
Proof.
  intros tau Htau.
  apply (list_ind_apply [TyList tau] tau
           (FmEq (TyList tau)
             (TmRev tau (TmApp tau (TmVar 0) (TmVar 1)))
             (TmApp tau (TmRev tau (TmVar 1)) (TmRev tau (TmVar 0)))) Htau).
  - apply WF_Eq;
      [ apply has_type_Rev; [exact Htau | apply has_type_App; [exact Htau | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]]
      | apply has_type_App; [exact Htau | apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]]] ].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Rev, !tm_subst_App, !tm_subst_Rev; cbn [tm_subst scons].
    set (G0 := [TyList tau]).
    assert (Hv : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hnil : has_type G0 (TmNil tau) (TyList tau)) by (apply has_type_Nil; solve_ctx).
    pose proof (app_nil_nd G0 [] tau (TmVar 0) Htau (Forall_nil _) Hv) as Ha0.
    assert (Hf_rev : has_type (TyList tau :: G0) (TmRev tau (TmVar 0)) (TyList tau))
      by (apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G0 [] (TyList tau) (TyList tau) _ _ _ Hf_rev Ha0) as HL.
    unfold tm_subst0 in HL; rewrite !tm_subst_Rev in HL; cbn [tm_subst scons] in HL.
    pose proof (rev_nil_nd G0 [] tau Htau ltac:(solve_ctx) (Forall_nil _)) as Hrn.
    pose proof (ipv_app_cong_nd G0 [] tau (TmRev tau (TmVar 0)) (TmRev tau (TmVar 0)) _ _
                  Htau (ND_EqI _ _ _ _ _ _ (Forall_nil _) (has_type_Rev _ _ _ Htau Hv)) Hrn) as HR1.
    pose proof (ipv_inst1 G0 [] (TyList tau) (TmRev tau (TmVar 0)) _
                  (Forall_nil _) (has_type_Rev _ _ _ Htau Hv) (app_nil_r_prv tau Htau)) as HR2.
    cbn [fm_subst] in HR2; rewrite tm_subst_App, tm_subst_Nil in HR2; cbn [tm_subst scons] in HR2.
    eapply ipv_eq_trans; [exact HL | apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2]].
  - cbn [fm_ren fm_subst]; rewrite !tm_ren_Rev, !tm_ren_App, !tm_ren_Rev, !tm_subst_Rev, !tm_subst_App, !tm_subst_Rev;
      cbn [tm_ren tm_subst up_ren scons].
    set (G2 := [TyList tau; tau; TyList tau]). (* [w; a; v] *)
    assert (Hw : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hv : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmEq (TyList tau)
                  (TmRev tau (TmApp tau (TmVar 0) (TmVar 2)))
                  (TmApp tau (TmRev tau (TmVar 2)) (TmRev tau (TmVar 0)))]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [apply has_type_Rev; [exact Htau | apply has_type_App; auto] | apply has_type_App; [exact Htau | apply has_type_Rev; auto | apply has_type_Rev; auto]] | constructor]).
    pose proof (app_cons_nd G2 D2 tau (TmVar 1) (TmVar 0) (TmVar 2) Htau HD2 Ha Hw Hv) as Hc1.
    assert (Hf_rev : has_type (TyList tau :: G2) (TmRev tau (TmVar 0)) (TyList tau))
      by (apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G2 D2 (TyList tau) (TyList tau) _ _ _ Hf_rev Hc1) as HL1.
    unfold tm_subst0 in HL1; rewrite !tm_subst_Rev in HL1; cbn [tm_subst scons] in HL1.
    pose proof (rev_cons_nd G2 D2 tau (TmVar 1) (TmApp tau (TmVar 0) (TmVar 2))
                  Htau HD2 Ha (has_type_App _ _ _ _ Htau Hw Hv)) as HL2.
    set (sing := TmCons tau (TmVar 1) (TmNil tau)).
    assert (Hsing : has_type G2 sing (TyList tau)) by (apply has_type_Cons; [exact Ha | apply has_type_Nil; solve_ctx]).
    pose proof (ipv_app_cong_nd G2 D2 tau _ _ sing sing Htau
                  (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))
                  (ND_EqI _ _ _ _ _ _ HD2 Hsing)) as HL3.
    pose proof (ipv_inst3 G2 D2 (TyList tau) (TyList tau) (TyList tau)
                  (TmRev tau (TmVar 2)) (TmRev tau (TmVar 0)) sing _
                  HD2 (has_type_Rev _ _ _ Htau Hv) (has_type_Rev _ _ _ Htau Hw) Hsing
                  (app_assoc_prv tau Htau)) as Hass.
    cbn [fm_subst] in Hass; rewrite !tm_subst_App in Hass; cbn [tm_subst scons] in Hass.
    pose proof (rev_cons_nd G2 D2 tau (TmVar 1) (TmVar 0) Htau HD2 Ha Hw) as HR1.
    pose proof (ipv_app_cong_nd G2 D2 tau (TmRev tau (TmVar 2)) (TmRev tau (TmVar 2)) _ _
                  Htau (ND_EqI _ _ _ _ _ _ HD2 (has_type_Rev _ _ _ Htau Hv)) HR1) as HR2.
    eapply ipv_eq_trans; [exact HL1 |].
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans; [exact Hass | apply ipv_eq_sym; exact HR2].
Qed.

Theorem rev_involutive_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmEq (TyList tau) (TmRev tau (TmRev tau (TmVar 0))) (TmVar 0)).
Proof.
  intros tau Htau.
  apply (list_ind_apply [] tau
           (FmEq (TyList tau) (TmRev tau (TmRev tau (TmVar 0))) (TmVar 0)) Htau).
  - apply WF_Eq; [repeat (apply has_type_Rev; [exact Htau |]); apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite !tm_subst_Rev; cbn [tm_subst scons].
    pose proof (rev_nil_nd [] [] tau Htau eq_refl (Forall_nil _)) as Hr0.
    assert (Hf_rev : has_type [TyList tau] (TmRev tau (TmVar 0)) (TyList tau))
      by (apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong [] [] (TyList tau) (TyList tau) _ _ _ Hf_rev Hr0) as Hr1.
    unfold tm_subst0 in Hr1; rewrite !tm_subst_Rev in Hr1; cbn [tm_subst scons] in Hr1.
    eapply ipv_eq_trans; [exact Hr1 | exact Hr0].
  - cbn [fm_ren fm_subst]; rewrite !tm_ren_Rev, !tm_subst_Rev; cbn [tm_ren tm_subst up_ren scons].
    set (G1 := [TyList tau; tau]).
    assert (Hw : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Ha : has_type G1 (TmVar 1) tau) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hnil : has_type G1 (TmNil tau) (TyList tau)) by (apply has_type_Nil; solve_ctx).
    set (sing := TmCons tau (TmVar 1) (TmNil tau)).
    assert (Hsing : has_type G1 sing (TyList tau)) by (apply has_type_Cons; auto).
    set (D1 := [FmEq (TyList tau) (TmRev tau (TmRev tau (TmVar 0))) (TmVar 0)]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [repeat (apply has_type_Rev; auto) | exact Hw] | constructor]).
    pose proof (rev_cons_nd G1 D1 tau (TmVar 1) (TmVar 0) Htau HD1 Ha Hw) as Hrc.
    assert (Hf_rev : has_type (TyList tau :: G1) (TmRev tau (TmVar 0)) (TyList tau))
      by (apply has_type_Rev; [exact Htau | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 (TyList tau) (TyList tau) _ _ _ Hf_rev Hrc) as HL1.
    unfold tm_subst0 in HL1; rewrite !tm_subst_Rev in HL1; cbn [tm_subst scons] in HL1.
    pose proof (ipv_inst2 G1 D1 (TyList tau) (TyList tau) (TmRev tau (TmVar 0)) sing _
                  HD1 (has_type_Rev _ _ _ Htau Hw) Hsing (rev_app_prv tau Htau)) as HL2.
    cbn [fm_subst] in HL2; rewrite !tm_subst_Rev, !tm_subst_App, !tm_subst_Rev in HL2;
      cbn [tm_subst scons] in HL2.
    (* rev(a :: []) = app(rev([]), a :: []) = app([], a :: []) = a :: [] *)
    pose proof (rev_cons_nd G1 D1 tau (TmVar 1) (TmNil tau) Htau HD1 Ha Hnil) as Hrs1.
    pose proof (rev_nil_nd G1 D1 tau Htau ltac:(solve_ctx) HD1) as Hrn.
    pose proof (ipv_app_cong_nd G1 D1 tau _ _ sing sing Htau Hrn (ND_EqI _ _ _ _ _ _ HD1 Hsing)) as Hrs2.
    pose proof (app_nil_nd G1 D1 tau sing Htau HD1 Hsing) as Hrs3.
    assert (Hrs : muIPV_nd G1 D1 (FmEq (TyList tau) (TmRev tau sing) sing))
      by (eapply ipv_eq_trans; [exact Hrs1 | eapply ipv_eq_trans; [exact Hrs2 | exact Hrs3]]).
    pose proof (ipv_app_cong_nd G1 D1 tau _ _ _ _ Htau Hrs
                  (ND_Hyp _ _ G1 D1 _ ltac:(solve_ctx) HD1 (or_introl eq_refl))) as HL3.
    (* app(a :: [], w) = a :: app([], w) = a :: w *)
    pose proof (app_cons_nd G1 D1 tau (TmVar 1) (TmNil tau) (TmVar 0) Htau HD1 Ha Hnil Hw) as Has1.
    pose proof (app_nil_nd G1 D1 tau (TmVar 0) Htau HD1 Hw) as Has2.
    pose proof (ipv_cons_cong_nd G1 D1 tau (TmVar 1) (TmVar 1) _ _ (ND_EqI _ _ _ _ _ _ HD1 Ha) Has2) as Has3.
    eapply ipv_eq_trans; [exact HL1 |].
    eapply ipv_eq_trans; [exact HL2 |].
    eapply ipv_eq_trans; [exact HL3 |].
    eapply ipv_eq_trans; [exact Has1 | exact Has3].
Qed.

(** ** Part 6: Example 4.3 — Dyadic Bijection [[\mathsf{W}_2] \cong \mathbb{N}], Successor, Predecessor, and Smash *)

(** *** Semantic Dyadic Bijection [\nu : [\mathsf{W}_2] \xrightarrow{\sim} \mathbb{N}] *)

Definition VFalse : val := VInl VUnit.
Definition VTrue  : val := VInr VUnit.
Definition VNilW2 : val := VFold (VInl VUnit).
Definition VConsW2 (d tl : val) : val := VFold (VInr (VPair d tl)).

Fixpoint val_to_dyadic (w : val) : nat :=
  match w with
  | VFold (VInr (VPair (VInl VUnit) tl)) => S (2 * val_to_dyadic tl)
  | VFold (VInr (VPair (VInr VUnit) tl)) => S (S (2 * val_to_dyadic tl))
  | _ => 0
  end.

Fixpoint dyadic_to_val_fuel (fuel n : nat) : val :=
  match fuel with
  | 0 => VNilW2
  | S fuel' =>
      match n with
      | 0 => VNilW2
      | S m =>
          if Nat.even m
          then VConsW2 VFalse (dyadic_to_val_fuel fuel' (Nat.div2 m))
          else VConsW2 VTrue (dyadic_to_val_fuel fuel' (Nat.div2 m))
      end
  end.

Definition dyadic_to_val (n : nat) : val :=
  dyadic_to_val_fuel n n.

Lemma div2_le : forall m, Nat.div2 m <= m.
Proof.
  assert (H : forall m, Nat.div2 m <= m /\ Nat.div2 (S m) <= S m).
  { induction m as [|m [H1 H2]]; [simpl; lia | split; [exact H2 | cbn [Nat.div2]; lia]]. }
  intro m; exact (proj1 (H m)).
Qed.

Lemma even_div2_spec : forall m,
  (Nat.even m = true /\ m = 2 * Nat.div2 m) \/
  (Nat.even m = false /\ m = S (2 * Nat.div2 m)).
Proof.
  assert (H : forall m,
    ((Nat.even m = true /\ m = 2 * Nat.div2 m) \/
     (Nat.even m = false /\ m = S (2 * Nat.div2 m))) /\
    ((Nat.even (S m) = true /\ S m = 2 * Nat.div2 (S m)) \/
     (Nat.even (S m) = false /\ S m = S (2 * Nat.div2 (S m))))).
  { induction m as [|m [Hm HSm]].
    - simpl; split; [left | right]; auto.
    - split; [exact HSm |].
      cbn [Nat.even Nat.div2].
      destruct Hm as [[He Hm] | [Ho Hm]]; [left | right]; split; auto; lia. }
  intro m; exact (proj1 (H m)).
Qed.

Lemma dyadic_to_val_fuel_irrel : forall fuel1 fuel2 n,
  n <= fuel1 ->
  n <= fuel2 ->
  dyadic_to_val_fuel fuel1 n = dyadic_to_val_fuel fuel2 n.
Proof.
  induction fuel1 as [|f1 IH]; intros [|f2] [|m] H1 H2; try lia; simpl; auto.
  pose proof (div2_le m) as Hd.
  destruct (Nat.even m); unfold VConsW2; f_equal; f_equal; f_equal; apply IH; lia.
Qed.

Lemma dyadic_to_val_zero : dyadic_to_val 0 = VNilW2.
Proof. reflexivity. Qed.

Lemma dyadic_to_val_succ : forall m,
  dyadic_to_val (S m) =
  if Nat.even m
  then VConsW2 VFalse (dyadic_to_val (Nat.div2 m))
  else VConsW2 VTrue (dyadic_to_val (Nat.div2 m)).
Proof.
  intro m; unfold dyadic_to_val; simpl.
  pose proof (div2_le m) as Hd.
  destruct (Nat.even m); unfold VConsW2; f_equal; f_equal; f_equal;
    apply dyadic_to_val_fuel_irrel; lia.
Qed.

Lemma wf_val_TyTwo_inv : forall d,
  wf_val d TyTwo = true ->
  d = VFalse \/ d = VTrue.
Proof.
  intros [| u | u | | ] Hwf; simpl in Hwf; try discriminate.
  - destruct u; simpl in Hwf; try discriminate; left; reflexivity.
  - destruct u; simpl in Hwf; try discriminate; right; reflexivity.
Qed.

Theorem wf_val_dyadic_to_val : forall n,
  wf_val (dyadic_to_val n) TyW2 = true.
Proof.
  assert (Hgen : forall fuel n, n <= fuel -> wf_val (dyadic_to_val n) TyW2 = true).
  { induction fuel as [|fuel IH]; intros [|m] Hle; try lia; [reflexivity | reflexivity |].
    rewrite dyadic_to_val_succ.
    pose proof (div2_le m) as Hd.
    pose proof (IH (Nat.div2 m) ltac:(lia)) as Hrec.
    destruct (Nat.even m).
    - unfold VConsW2;
        change (wf_val (VFold (VInr (VPair VFalse (dyadic_to_val (Nat.div2 m))))) TyW2)
          with (wf_val (VInr (VPair VFalse (dyadic_to_val (Nat.div2 m)))) (unfold_mu (FList TyTwo))).
      rewrite (unfold_mu_FList TyTwo); simpl; exact Hrec.
    - unfold VConsW2;
        change (wf_val (VFold (VInr (VPair VTrue (dyadic_to_val (Nat.div2 m))))) TyW2)
          with (wf_val (VInr (VPair VTrue (dyadic_to_val (Nat.div2 m)))) (unfold_mu (FList TyTwo))).
      rewrite (unfold_mu_FList TyTwo); simpl; exact Hrec. }
  intro n; exact (Hgen n n (Nat.le_refl n)).
Qed.

Theorem val_to_dyadic_of_nat : forall n,
  val_to_dyadic (dyadic_to_val n) = n.
Proof.
  assert (Hgen : forall fuel n, n <= fuel -> val_to_dyadic (dyadic_to_val n) = n).
  { induction fuel as [|fuel IH]; intros [|m] Hle; try lia; [reflexivity | reflexivity |].
    rewrite dyadic_to_val_succ.
    pose proof (div2_le m) as Hd.
    pose proof (IH (Nat.div2 m) ltac:(lia)) as Hrec.
    destruct (even_div2_spec m) as [[He Hm] | [Ho Hm]].
    - rewrite He; simpl; rewrite Nat.add_0_r, Hrec; lia.
    - rewrite Ho; simpl; rewrite Nat.add_0_r, Hrec; lia. }
  intro n; exact (Hgen n n (Nat.le_refl n)).
Qed.

Theorem dyadic_to_val_of_wf : forall w,
  wf_val w TyW2 = true ->
  dyadic_to_val (val_to_dyadic w) = w.
Proof.
  assert (Hgen : forall k w,
    val_depth w <= k ->
    wf_val w TyW2 = true ->
    dyadic_to_val (val_to_dyadic w) = w).
  { induction k as [|k IH]; intros w Hk Hwf.
    - destruct w; simpl in Hk; try lia; simpl in Hwf; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hwf) as [-> | [d [tl [-> [Hd Htl]]]]].
      + reflexivity.
      + pose proof (IH tl ltac:(simpl in Hk; lia) Htl) as Hrec.
        destruct (wf_val_TyTwo_inv d Hd) as [-> | ->].
        * change (val_to_dyadic (VFold (VInr (VPair VFalse tl)))) with (S (2 * val_to_dyadic tl)).
          rewrite dyadic_to_val_succ.
          destruct (even_div2_spec (2 * val_to_dyadic tl)) as [[He Hm] | [Ho Hm]]; [| lia].
          rewrite He; replace (Nat.div2 (2 * val_to_dyadic tl)) with (val_to_dyadic tl) by lia.
          rewrite Hrec; reflexivity.
        * change (val_to_dyadic (VFold (VInr (VPair VTrue tl)))) with (S (S (2 * val_to_dyadic tl))).
          rewrite dyadic_to_val_succ.
          destruct (even_div2_spec (S (2 * val_to_dyadic tl))) as [[He Hm] | [Ho Hm]]; [lia |].
          rewrite Ho; replace (Nat.div2 (S (2 * val_to_dyadic tl))) with (val_to_dyadic tl) by lia.
          rewrite Hrec; reflexivity. }
  intros w Hwf; exact (Hgen (val_depth w) w (Nat.le_refl _) Hwf).
Qed.

(** *** Evaluation Helpers for [\mathsf{TmListCata}] in [\mathfrak{M}] *)

Lemma eval_map_closed_id : forall s fs v,
  is_closed s = true ->
  wf_val v s = true ->
  eval_map fs v s = v.
Proof.
  assert (Hgen : forall k v s fs,
    val_depth v <= k ->
    is_closed s = true ->
    wf_val v s = true ->
    eval_map fs v s = v).
  { induction k as [|k IH]; intros v s fs Hk Hs Hwf.
    - destruct v; simpl in Hk; try lia.
      destruct s; simpl in *; try discriminate; reflexivity.
    - destruct s as [| | i | s1 s2 | s1 s2 | F]; try (simpl in Hs; discriminate).
      + destruct v; simpl in Hwf; discriminate.
      + destruct v; simpl in Hwf; try discriminate; reflexivity.
      + unfold is_closed in Hs; cbn [wf_ty] in Hs; apply andb_true_iff in Hs as [Hs1 Hs2].
        destruct v; simpl in Hwf; try discriminate; simpl; f_equal; apply IH; simpl in Hk; try lia; assumption.
      + unfold is_closed in Hs; cbn [wf_ty] in Hs; apply andb_true_iff in Hs as [Hs1 Hs2].
        destruct v; simpl in Hwf; try discriminate; apply andb_true_iff in Hwf as [Hw1 Hw2];
          simpl; f_equal; apply IH; simpl in Hk; try lia; assumption.
      + pose proof (is_closed_unfold_mu F Hs) as Hunf.
        destruct v; simpl in Hwf; try discriminate; simpl; f_equal; apply IH; [simpl in Hk; lia | exact Hunf | exact Hwf]. }
  intros s fs v Hs Hwf; exact (Hgen (val_depth v) v s fs (Nat.le_refl _) Hs Hwf).
Qed.

Lemma eval_iter_FList_nil : forall tau B d0 step,
  eval_iter (FList tau) B d0 step (VFold (VInl VUnit)) =
  let r := step (VInl VUnit) in
  if Nat.leb (val_size r) B then r else d0.
Proof.
  intros; rewrite eval_iter_unfold; reflexivity.
Qed.

Lemma eval_iter_FList_cons : forall tau B d0 step a w,
  is_closed tau = true ->
  wf_val a tau = true ->
  eval_iter (FList tau) B d0 step (VFold (VInr (VPair a w))) =
  let rw := eval_iter (FList tau) B d0 step w in
  let r := step (VInr (VPair a rw)) in
  if Nat.leb (val_size r) B then r else d0.
Proof.
  intros tau B d0 step a w Htau Ha.
  unfold FList, ty_shift; rewrite eval_iter_unfold; cbn [eval_map].
  rewrite (ty_ren_closed tau S Htau), eval_map_closed_id; [destruct w; reflexivity | exact Htau | exact Ha].
Qed.

(** *** Dyadic Successor [\mathsf{TmDyadicSucc}] in [\mu\mathsf{IPV}] and [\mathfrak{M}] *)

Definition TyW2Pair : ty := TyProd TyW2 TyW2.

Definition dsucc_nil : tm :=
  TmPair (TmNil TyTwo) (TmCons TyTwo TmFalse (TmNil TyTwo)).

Definition dsucc_cons : tm :=
  TmPair
    (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))
    (TmCase (TmFst (TmVar 0))
      (TmCons TyTwo TmTrue (TmFst (TmSnd (TmVar 1))))
      (TmCons TyTwo TmFalse (TmSnd (TmSnd (TmVar 1))))).

Definition dsucc_bound (u : tm) : tm :=
  TmAdd (TmAdd (TmNorm u) (TmNorm u)) (nat_tally 6).

Definition TmDyadicSuccPairB (b u : tm) : tm :=
  TmListCata TyTwo TyW2Pair u dsucc_nil dsucc_cons b.

Definition TmDyadicSuccPair (u : tm) : tm :=
  TmDyadicSuccPairB (dsucc_bound u) u.

Definition TmDyadicSucc (u : tm) : tm :=
  TmSnd (TmDyadicSuccPair u).

Lemma tm_ren_dsucc_bound : forall r u,
  tm_ren r (dsucc_bound u) = dsucc_bound (tm_ren r u).
Proof.
  intros r u; unfold dsucc_bound; cbn [tm_ren]; rewrite tm_ren_nat_tally; reflexivity.
Qed.

Lemma tm_subst_dsucc_bound : forall sub u,
  tm_subst sub (dsucc_bound u) = dsucc_bound (tm_subst sub u).
Proof.
  intros sub u; unfold dsucc_bound; cbn [tm_subst]; rewrite tm_subst_nat_tally; reflexivity.
Qed.

Lemma tm_ren_DyadicSuccPairB : forall r b u,
  tm_ren r (TmDyadicSuccPairB b u) = TmDyadicSuccPairB (tm_ren r b) (tm_ren r u).
Proof.
  intros; unfold TmDyadicSuccPairB; rewrite tm_ren_ListCata; reflexivity.
Qed.

Lemma tm_subst_DyadicSuccPairB : forall sub b u,
  tm_subst sub (TmDyadicSuccPairB b u) = TmDyadicSuccPairB (tm_subst sub b) (tm_subst sub u).
Proof.
  intros; unfold TmDyadicSuccPairB; rewrite tm_subst_ListCata; reflexivity.
Qed.

Lemma tm_ren_DyadicSucc : forall r u,
  tm_ren r (TmDyadicSucc u) = TmDyadicSucc (tm_ren r u).
Proof.
  intros; unfold TmDyadicSucc, TmDyadicSuccPair; cbn [tm_ren];
    rewrite tm_ren_DyadicSuccPairB, tm_ren_dsucc_bound; reflexivity.
Qed.

Lemma tm_subst_DyadicSucc : forall sub u,
  tm_subst sub (TmDyadicSucc u) = TmDyadicSucc (tm_subst sub u).
Proof.
  intros; unfold TmDyadicSucc, TmDyadicSuccPair; cbn [tm_subst];
    rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity.
Qed.

Lemma has_type_dsucc_nil : forall G,
  wf_ctx G = true ->
  has_type G dsucc_nil TyW2Pair.
Proof.
  intros G Hctx; unfold dsucc_nil, TyW2Pair.
  apply T_Pair; [apply has_type_Nil; auto | apply has_type_Cons; [apply has_type_False; auto | apply has_type_Nil; auto]].
Qed.

Lemma has_type_dsucc_cons : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyTwo TyW2Pair :: G) dsucc_cons TyW2Pair.
Proof.
  intros G Hctx; unfold dsucc_cons, TyW2Pair.
  assert (Hz : has_type (TyProd TyTwo (TyProd TyW2 TyW2) :: G) (TmVar 0) (TyProd TyTwo (TyProd TyW2 TyW2)))
    by (apply T_Var; [solve_ctx | reflexivity]).
  apply T_Pair.
  - apply has_type_Cons; [eapply T_Fst; exact Hz | eapply T_Fst; eapply T_Snd; exact Hz].
  - apply T_Case with (sigma := TyOne) (tau := TyOne).
    + eapply T_Fst; exact Hz.
    + apply has_type_Cons; [apply has_type_True; solve_ctx | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]].
    + apply has_type_Cons; [apply has_type_False; solve_ctx | eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]].
Qed.

Lemma has_type_dsucc_bound : forall G u,
  has_type G u TyW2 ->
  has_type G (dsucc_bound u) TyN1.
Proof.
  intros G u Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold dsucc_bound; apply T_Add; [apply T_Add; eapply T_Norm; exact Hu | apply has_type_nat_tally; exact Hctx].
Qed.

Lemma has_type_DyadicSuccPairB : forall G rho_b b u,
  has_type G u TyW2 ->
  has_type G b rho_b ->
  has_type G (TmDyadicSuccPairB b u) TyW2Pair.
Proof.
  intros G rho_b b u Hu Hb; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmDyadicSuccPairB; eapply has_type_ListCata;
    [reflexivity | reflexivity | exact Hu | apply has_type_dsucc_nil; auto | apply has_type_dsucc_cons; auto | exact Hb].
Qed.

Lemma has_type_DyadicSucc : forall G u,
  has_type G u TyW2 ->
  has_type G (TmDyadicSucc u) TyW2.
Proof.
  intros G u Hu; unfold TmDyadicSucc, TmDyadicSuccPair.
  eapply T_Snd; eapply has_type_DyadicSuccPairB; [exact Hu | apply has_type_dsucc_bound; exact Hu].
Qed.

Lemma norm_Bool_eq_2_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm b) (nat_tally 2)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HDel]).
    assert (Hf : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ b TmFalse Hf (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    assert (Hu : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hl : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmFalse) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inl Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hl | apply ipv_succ_cong_nd; exact Hu]].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HDel]).
    assert (Hf : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyN1 _ b TmTrue Hf (ND_Hyp _ _ G D1 _ Hctx HD1 (or_introl eq_refl))) as Hc.
    unfold tm_subst0 in Hc; simpl in Hc.
    assert (Hu : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hr : muIPV_nd G D1 (FmEq TyN1 (TmNorm TmTrue) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N2_Inr Intuitionistic G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact Hr | apply ipv_succ_cong_nd; exact Hu]].
Qed.

Lemma norm_ConsW2_eq_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo b w)) (TmAdd (nat_tally 5) (TmNorm w))).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (norm_Cons_eq_nd G Delta TyTwo b w HDel Hb Hw) as Hnc.
  pose proof (norm_Bool_eq_2_nd G Delta b HDel Hb) as Hnb.
  assert (H2w : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 2) (TmNorm w)) (TmSucc (TmSucc (TmNorm w))))).
  { simpl.
    assert (H0 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 (TmNorm w)) (TmNorm w)))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddZero Intuitionistic G _ (T_Norm _ _ _ Hw))]).
    assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmNorm w)) (TmSucc (TmAdd TmZeroN1 (TmNorm w)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_ZeroN1 G Hctx) (T_Norm _ _ _ Hw))]).
    assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc TmZeroN1)) (TmNorm w)) (TmSucc (TmAdd (TmSucc TmZeroN1) (TmNorm w)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_nat_tally 1 G Hctx) (T_Norm _ _ _ Hw))]).
    eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact H1 | apply ipv_succ_cong_nd; exact H0]]. }
  assert (H5w : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 5) (TmNorm w))
                                            (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm w)))))))).
  { assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 3) (TmNorm w)) (TmSucc (TmSucc (TmSucc (TmNorm w))))))
      by (apply add_3_l_eq_nd; [exact HDel | eapply T_Norm; exact Hw]).
    assert (H4 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 4) (TmNorm w)) (TmSucc (TmAdd (nat_tally 3) (TmNorm w)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_nat_tally 3 G Hctx) (T_Norm _ _ _ Hw))]).
    assert (H5 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (nat_tally 5) (TmNorm w)) (TmSucc (TmAdd (nat_tally 4) (TmNorm w)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_nat_tally 4 G Hctx) (T_Norm _ _ _ Hw))]).
    eapply ipv_eq_trans; [exact H5 | apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact H4 | apply ipv_succ_cong_nd; exact H3]]. }
  eapply ipv_eq_trans; [exact Hnc |].
  eapply ipv_eq_trans;
    [ do 3 apply ipv_succ_cong_nd; eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hnb | apply ND_EqI; [exact HDel | eapply T_Norm; exact Hw]]
        | exact H2w ]
    | apply ipv_eq_sym; exact H5w ].
Qed.

Lemma dsucc_nil_norm_le_nd : forall G Delta u0,
  Forall (wf_fm G) Delta ->
  has_type G u0 TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm dsucc_nil) (TmNorm (dsucc_bound u0))).
Proof.
  intros G Delta u0 HDel Hu0.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; auto).
  assert (H1w : has_type G (TmCons TyTwo TmFalse (TmNil TyTwo)) TyW2) by (apply has_type_Cons; auto).
  assert (Hp : muIPV_nd G Delta
                 (FmEq TyN1 (TmNorm dsucc_nil)
                   (TmSucc (TmAdd (TmNorm (TmNil TyTwo)) (TmNorm (TmCons TyTwo TmFalse (TmNil TyTwo)))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ Hnil H1w)]).
  pose proof (norm_Nil_eq_3_nd G Delta TyTwo eq_refl Hctx HDel) as Hn0.
  pose proof (norm_ConsW2_eq_nd G Delta TmFalse (TmNil TyTwo) HDel Hff Hnil) as Hnc.
  assert (Hn12 : muIPV_nd G Delta (FmEq TyN1 (TmNorm dsucc_nil) (nat_tally 12))).
  { eapply ipv_eq_trans; [exact Hp | apply ipv_succ_cong_nd].
    eapply ipv_eq_trans;
      [ apply ipv_add_cong_nd; [exact Hn0 | eapply ipv_eq_trans; [exact Hnc | apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx] | exact Hn0]]]
      | eapply ipv_eq_trans;
          [ apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx] | apply nat_tally_add_eq_nd; auto]
          | apply nat_tally_add_eq_nd; auto ] ]. }
  assert (H3_u0 : muIPV_nd G Delta (FmSub TyN1 TyN1 (nat_tally 3) (TmNorm u0))).
  { eapply ipv_sub_eq_l; [exact Hn0 |].
    eapply ipv_norm_mono; apply nil_sub_list_nd; [reflexivity | exact HDel | exact Hu0]. }
  assert (H12_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (nat_tally 12) (dsucc_bound u0))).
  { unfold dsucc_bound.
    assert (H12_eq : muIPV_nd G Delta
                       (FmEq TyN1 (TmAdd (TmAdd (nat_tally 3) (nat_tally 3)) (nat_tally 6)) (nat_tally 12))).
    { eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [apply nat_tally_add_eq_nd; auto | apply ND_EqI; [exact HDel | apply has_type_nat_tally; exact Hctx]]
        | apply nat_tally_add_eq_nd; auto ]. }
    eapply ipv_sub_eq_l; [exact H12_eq |].
    apply ipv_add_le_mono_nd;
      [ apply ipv_add_le_mono_nd; [exact H3_u0 | exact H3_u0]
      | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] ]. }
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn12 |].
  eapply ipv_sub_trans; [exact H12_b | apply tally_le_own_norm_nd; [exact HDel | apply has_type_dsucc_bound; exact Hu0]].
Qed.

Lemma tm_subst0_dsucc_cons_false : forall G Delta r,
  Forall (wf_fm G) Delta ->
  has_type G r TyW2Pair ->
  muIPV_nd G Delta
    (FmEq TyW2Pair
      (tm_subst0 (TmPair TmFalse r) dsucc_cons)
      (TmPair (TmCons TyTwo TmFalse (TmFst r)) (TmCons TyTwo TmTrue (TmFst r)))).
Proof.
  intros G Delta r HDel Hr.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Hfst_p : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair TmFalse r)) TmFalse))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2Pair TmFalse r Hff Hr)]).
  assert (Hsnd_p : muIPV_nd G Delta (FmEq TyW2Pair (TmSnd (TmPair TmFalse r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2Pair TmFalse r Hff Hr)]).
  assert (Hf_fst : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2)
    by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2Pair TyW2 _ _ _ Hf_fst Hsnd_p) as Hfst_r.
  unfold tm_subst0 in Hfst_r; simpl in Hfst_r.
  unfold dsucc_cons, tm_subst0; cbn [tm_subst scons].
  apply ipv_pair_cong_nd.
    apply ipv_cons_cong_nd; [exact Hfst_p | exact Hfst_r].
  - set (br1 := TmCons TyTwo TmTrue (TmFst (TmSnd (TmPair TmFalse (tm_shift r))))).
    set (br2 := TmCons TyTwo TmFalse (TmSnd (TmSnd (TmPair TmFalse (tm_shift r))))).
    assert (Hbr1 : has_type (TyOne :: G) br1 TyW2)
      by (apply has_type_Cons; [apply has_type_True; solve_ctx | eapply T_Fst; eapply T_Snd; apply T_Pair; [apply has_type_False; solve_ctx | apply has_type_weaken; [reflexivity | exact Hr]]]).
    assert (Hbr2 : has_type (TyOne :: G) br2 TyW2)
      by (apply has_type_Cons; [apply has_type_False; solve_ctx | eapply T_Snd; eapply T_Snd; apply T_Pair; [apply has_type_False; solve_ctx | apply has_type_weaken; [reflexivity | exact Hr]]]).
    assert (Hf_c : has_type (TyTwo :: G)
                     (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyOne);
        [ apply T_Var; [solve_ctx | reflexivity]
        | eapply has_type_ren; [exact Hbr1 | solve_ctx | intros [|i] a Ha; exact Ha]
        | eapply has_type_ren; [exact Hbr2 | solve_ctx | intros [|i] a Ha; exact Ha] ]. }
    pose proof (ipv_eq_cong G Delta TyTwo TyW2 _ _ _ Hf_c Hfst_p) as Hcc.
    assert (Hsub_c : forall w,
      tm_subst0 w (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) = TmCase w br1 br2).
    { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal;
        (rewrite tm_subst_ren; etransitivity;
          [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity). }
    rewrite !Hsub_c in Hcc.
    pose proof (case_false_nd G Delta TyW2 br1 br2 HDel Hbr1 Hbr2) as Hbeta.
    unfold br1, TmCons, TmTrue, TmFalse, tm_subst0 in Hbeta; cbn [tm_subst scons] in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    eapply ipv_eq_trans; [exact Hcc | eapply ipv_eq_trans; [exact Hbeta |]].
    apply ipv_cons_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_True; exact Hctx] | exact Hfst_r].
Qed.

Lemma tm_subst0_dsucc_cons_true : forall G Delta r,
  Forall (wf_fm G) Delta ->
  has_type G r TyW2Pair ->
  muIPV_nd G Delta
    (FmEq TyW2Pair
      (tm_subst0 (TmPair TmTrue r) dsucc_cons)
      (TmPair (TmCons TyTwo TmTrue (TmFst r)) (TmCons TyTwo TmFalse (TmSnd r)))).
Proof.
  intros G Delta r HDel Hr.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hfst_p : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair TmTrue r)) TmTrue))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2Pair TmTrue r Htt Hr)]).
  assert (Hsnd_p : muIPV_nd G Delta (FmEq TyW2Pair (TmSnd (TmPair TmTrue r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2Pair TmTrue r Htt Hr)]).
  assert (Hf_fst : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2)
    by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
  assert (Hf_snd : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2)
    by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2Pair TyW2 _ _ _ Hf_fst Hsnd_p) as Hfst_r.
  pose proof (ipv_eq_cong G Delta TyW2Pair TyW2 _ _ _ Hf_snd Hsnd_p) as Hsnd_r.
  unfold tm_subst0 in Hfst_r, Hsnd_r; simpl in Hfst_r, Hsnd_r.
  unfold dsucc_cons, tm_subst0; cbn [tm_subst scons].
  apply ipv_pair_cong_nd.
  - apply ipv_cons_cong_nd; [exact Hfst_p | exact Hfst_r].
  - set (br1 := TmCons TyTwo TmTrue (TmFst (TmSnd (TmPair TmTrue (tm_shift r))))).
    set (br2 := TmCons TyTwo TmFalse (TmSnd (TmSnd (TmPair TmTrue (tm_shift r))))).
    assert (Hbr1 : has_type (TyOne :: G) br1 TyW2)
      by (apply has_type_Cons; [apply has_type_True; solve_ctx | eapply T_Fst; eapply T_Snd; apply T_Pair; [apply has_type_True; solve_ctx | apply has_type_weaken; [reflexivity | exact Hr]]]).
    assert (Hbr2 : has_type (TyOne :: G) br2 TyW2)
      by (apply has_type_Cons; [apply has_type_False; solve_ctx | eapply T_Snd; eapply T_Snd; apply T_Pair; [apply has_type_True; solve_ctx | apply has_type_weaken; [reflexivity | exact Hr]]]).
    assert (Hf_c : has_type (TyTwo :: G)
                     (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) TyW2).
    { apply T_Case with (sigma := TyOne) (tau := TyOne);
        [ apply T_Var; [solve_ctx | reflexivity]
        | eapply has_type_ren; [exact Hbr1 | solve_ctx | intros [|i] a Ha; exact Ha]
        | eapply has_type_ren; [exact Hbr2 | solve_ctx | intros [|i] a Ha; exact Ha] ]. }
    pose proof (ipv_eq_cong G Delta TyTwo TyW2 _ _ _ Hf_c Hfst_p) as Hcc.
    assert (Hsub_c : forall w,
      tm_subst0 w (TmCase (TmVar 0) (tm_ren (up_ren S) br1) (tm_ren (up_ren S) br2)) = TmCase w br1 br2).
    { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal;
        (rewrite tm_subst_ren; etransitivity;
          [| apply tm_subst_id]; apply tm_subst_ext; intros [|x]; reflexivity). }
    rewrite !Hsub_c in Hcc.
    pose proof (case_true_nd G Delta TyW2 br1 br2 HDel Hbr1 Hbr2) as Hbeta.
    unfold br2, TmCons, TmTrue, TmFalse, tm_subst0 in Hbeta; cbn [tm_subst scons] in Hbeta; rewrite tm_subst_scons_shift in Hbeta.
    eapply ipv_eq_trans; [exact Hcc | eapply ipv_eq_trans; [exact Hbeta |]].
    apply ipv_cons_cong_nd; [apply ND_EqI; [exact HDel | apply has_type_False; exact Hctx] | exact Hsnd_r].
Qed.

Lemma dsucc_cons_inv_step_nd : forall G Delta u0 b w r,
  Forall (wf_fm G) Delta ->
  has_type G u0 TyW2 ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  has_type G r TyW2Pair ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmCons TyTwo b w) u0) ->
  muIPV_nd G Delta (FmEq TyW2 (TmFst r) w) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmSnd r)) (TmAdd (TmNorm w) (nat_tally 5))) ->
  muIPV_nd G Delta
    (FmAnd
      (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair b r) dsucc_cons)) (TmNorm (dsucc_bound u0)))
      (FmAnd
        (FmEq TyW2 (TmFst (tm_subst0 (TmPair b r) dsucc_cons)) (TmCons TyTwo b w))
        (FmSub TyN1 TyN1 (TmNorm (TmSnd (tm_subst0 (TmPair b r) dsucc_cons)))
                         (TmAdd (TmNorm (TmCons TyTwo b w)) (nat_tally 5))))).
Proof.
  intros G Delta u0 b w r HDel Hu0 Hb Hw Hr Hsub_c Hfst_eq Hsnd_le.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (cand := tm_subst0 (TmPair b r) dsucc_cons).
  assert (Hcand : has_type G cand TyW2Pair)
    by (eapply has_type_subst0_tm; [apply has_type_dsucc_cons; exact Hctx | apply T_Pair; auto]).
  set (Mid := FmAnd (FmEq TyW2 (TmFst cand) (TmCons TyTwo b w))
                    (FmSub TyN1 TyN1 (TmNorm (TmSnd cand))
                                     (TmAdd (TmNorm (TmCons TyTwo b w)) (nat_tally 5)))).
  assert (Hmid : muIPV_nd G Delta Mid).
  { eapply ND_OrE; [apply two_exhaust_nd; [exact HDel | exact Hb] | |].
    - set (D1 := FmEq TyTwo b TmFalse :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact HDel]).
      assert (Hb_ff : muIPV_nd G D1 (FmEq TyTwo b TmFalse)) by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
      pose proof (ipv_eq_cong G D1 (TyProd TyTwo TyW2Pair) TyW2Pair dsucc_cons
                    (TmPair b r) (TmPair TmFalse r) (has_type_dsucc_cons G Hctx)
                    (ipv_pair_cong_nd G D1 TyTwo TyW2Pair b TmFalse r r Hb_ff
                       (ND_EqI _ _ _ _ _ _ HD1 Hr))) as Hcb.
      pose proof (tm_subst0_dsucc_cons_false G D1 r HD1 Hr) as Hred.
      assert (Hcand_eq : muIPV_nd G D1
                           (FmEq TyW2Pair cand
                             (TmPair (TmCons TyTwo TmFalse (TmFst r)) (TmCons TyTwo TmTrue (TmFst r)))))
        by (eapply ipv_eq_trans; [exact Hcb | exact Hred]).
      assert (Hfst1 : muIPV_nd G D1 (FmEq TyW2 (TmFst cand) (TmCons TyTwo b w))).
      { assert (Hf1 : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2) by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G D1 TyW2Pair TyW2 _ _ _ Hf1 Hcand_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
        assert (H2 : muIPV_nd G D1 (FmEq TyW2 (TmFst (TmPair (TmCons TyTwo TmFalse (TmFst r)) (TmCons TyTwo TmTrue (TmFst r))))
                                              (TmCons TyTwo TmFalse (TmFst r))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 _ _
                                                 (has_type_Cons _ _ _ _ (has_type_False G Hctx) (T_Fst _ _ _ _ Hr))
                                                 (has_type_Cons _ _ _ _ (has_type_True G Hctx) (T_Fst _ _ _ _ Hr)))]).
        eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 |]].
        apply ipv_cons_cong_nd;
          [ apply ipv_eq_sym; exact Hb_ff
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact Hfst_eq] ]. }
      assert (Hsnd1 : muIPV_nd G D1 (FmEq TyW2 (TmSnd cand) (TmCons TyTwo TmTrue w))).
      { assert (Hf2 : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G D1 TyW2Pair TyW2 _ _ _ Hf2 Hcand_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
        assert (H2 : muIPV_nd G D1 (FmEq TyW2 (TmSnd (TmPair (TmCons TyTwo TmFalse (TmFst r)) (TmCons TyTwo TmTrue (TmFst r))))
                                              (TmCons TyTwo TmTrue (TmFst r))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _
                                                 (has_type_Cons _ _ _ _ (has_type_False G Hctx) (T_Fst _ _ _ _ Hr))
                                                 (has_type_Cons _ _ _ _ (has_type_True G Hctx) (T_Fst _ _ _ _ Hr)))]).
        eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 |]].
        apply ipv_cons_cong_nd;
          [ apply ND_EqI; [exact HD1 | apply has_type_True; exact Hctx]
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_False; auto] | exact Hfst_eq] ]. }
      apply ND_AndI; [exact Hfst1 |].
      assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyW2 TyN1 _ _ _ Hf_n Hsnd1) as Hns.
      unfold tm_subst0 in Hns; simpl in Hns.
      pose proof (norm_ConsW2_eq_nd G D1 TmTrue w HD1 (has_type_True G Hctx) Hw) as Hntw.
      pose proof (norm_ConsW2_eq_nd G D1 b w HD1 Hb Hw) as Hnbw.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hns | eapply ipv_eq_trans; [exact Hntw | apply ipv_eq_sym; exact Hnbw]] |].
      apply ipv_le_add_r_nd; [exact HD1 | eapply T_Norm; apply has_type_Cons; auto | apply has_type_nat_tally; exact Hctx].
    - set (D1 := FmEq TyTwo b TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HDel]).
      assert (Hb_tt : muIPV_nd G D1 (FmEq TyTwo b TmTrue)) by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
      pose proof (ipv_eq_cong G D1 (TyProd TyTwo TyW2Pair) TyW2Pair dsucc_cons
                    (TmPair b r) (TmPair TmTrue r) (has_type_dsucc_cons G Hctx)
                    (ipv_pair_cong_nd G D1 TyTwo TyW2Pair b TmTrue r r Hb_tt
                       (ND_EqI _ _ _ _ _ _ HD1 Hr))) as Hcb.
      pose proof (tm_subst0_dsucc_cons_true G D1 r HD1 Hr) as Hred.
      assert (Hcand_eq : muIPV_nd G D1
                           (FmEq TyW2Pair cand
                             (TmPair (TmCons TyTwo TmTrue (TmFst r)) (TmCons TyTwo TmFalse (TmSnd r)))))
        by (eapply ipv_eq_trans; [exact Hcb | exact Hred]).
      assert (Hfst1 : muIPV_nd G D1 (FmEq TyW2 (TmFst cand) (TmCons TyTwo b w))).
      { assert (Hf1 : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2) by (eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G D1 TyW2Pair TyW2 _ _ _ Hf1 Hcand_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
        assert (H2 : muIPV_nd G D1 (FmEq TyW2 (TmFst (TmPair (TmCons TyTwo TmTrue (TmFst r)) (TmCons TyTwo TmFalse (TmSnd r))))
                                              (TmCons TyTwo TmTrue (TmFst r))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Fst Intuitionistic G TyW2 TyW2 _ _
                                                 (has_type_Cons _ _ _ _ (has_type_True G Hctx) (T_Fst _ _ _ _ Hr))
                                                 (has_type_Cons _ _ _ _ (has_type_False G Hctx) (T_Snd _ _ _ _ Hr)))]).
        eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 |]].
        apply ipv_cons_cong_nd;
          [ apply ipv_eq_sym; exact Hb_tt
          | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact Hfst_eq] ]. }
      assert (Hsnd1 : muIPV_nd G D1 (FmEq TyW2 (TmSnd cand) (TmCons TyTwo TmFalse (TmSnd r)))).
      { assert (Hf2 : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G D1 TyW2Pair TyW2 _ _ _ Hf2 Hcand_eq) as H1; unfold tm_subst0 in H1; simpl in H1.
        assert (H2 : muIPV_nd G D1 (FmEq TyW2 (TmSnd (TmPair (TmCons TyTwo TmTrue (TmFst r)) (TmCons TyTwo TmFalse (TmSnd r))))
                                              (TmCons TyTwo TmFalse (TmSnd r))))
          by (apply ND_Ax; [exact HD1 | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _
                                                 (has_type_Cons _ _ _ _ (has_type_True G Hctx) (T_Fst _ _ _ _ Hr))
                                                 (has_type_Cons _ _ _ _ (has_type_False G Hctx) (T_Snd _ _ _ _ Hr)))]).
        eapply ipv_eq_trans; [exact H1 | exact H2]. }
      apply ND_AndI; [exact Hfst1 |].
      assert (Hf_n : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G D1 TyW2 TyN1 _ _ _ Hf_n Hsnd1) as Hns.
      unfold tm_subst0 in Hns; simpl in Hns.
      pose proof (norm_ConsW2_eq_nd G D1 TmFalse (TmSnd r) HD1 (has_type_False G Hctx) (T_Snd _ _ _ _ Hr)) as Hnfw.
      pose proof (norm_ConsW2_eq_nd G D1 b w HD1 Hb Hw) as Hnbw.
      pose proof (ipv_inst3 G D1 TyN1 TyN1 TyN1 (nat_tally 5) (TmNorm w) (nat_tally 5) _
                    HD1 (has_type_nat_tally 5 G Hctx) (T_Norm _ _ _ Hw) (has_type_nat_tally 5 G Hctx)
                    add_assoc_prv) as Hass.
      cbn [fm_subst tm_subst scons] in Hass.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hns | exact Hnfw] |].
      eapply ipv_sub_eq_r;
        [ eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hass | apply ipv_add_cong_nd; [apply ipv_eq_sym; exact Hnbw | apply ND_EqI; [exact HD1 | apply has_type_nat_tally; exact Hctx]]] |].
      apply ipv_add_le_mono_nd;
        [ apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; exact Hctx]
        | apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact Hsnd_le] ]. }
  pose proof (ND_AndE1 _ _ _ _ _ _ Hmid) as Hfst_m.
  pose proof (ND_AndE2 _ _ _ _ _ _ Hmid) as Hsnd_m.
  apply ND_AndI; [| exact Hmid].
  assert (Heta : muIPV_nd G Delta (FmEq TyW2Pair cand (TmPair (TmFst cand) (TmSnd cand))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G TyW2 TyW2 cand Hcand)]).
  assert (Hf_n : has_type (TyW2Pair :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2Pair TyN1 _ _ _ Hf_n Heta) as Hnc1.
  unfold tm_subst0 in Hnc1; simpl in Hnc1.
  assert (Hnc2 : muIPV_nd G Delta
                   (FmEq TyN1 (TmNorm (TmPair (TmFst cand) (TmSnd cand)))
                     (TmSucc (TmAdd (TmNorm (TmFst cand)) (TmNorm (TmSnd cand))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G TyW2 TyW2 _ _ (T_Fst _ _ _ _ Hcand) (T_Snd _ _ _ _ Hcand))]).
  assert (Hf_nw : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hf_nw Hfst_m) as Hnfst.
  unfold tm_subst0 in Hnfst; simpl in Hnfst.
  assert (Hnu0 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo b w)) (TmNorm u0)))
    by (eapply ipv_norm_mono; exact Hsub_c).
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (TmNorm u0) (TmNorm u0) (nat_tally 5) _
                HDel (T_Norm _ _ _ Hu0) (T_Norm _ _ _ Hu0) (has_type_nat_tally 5 G Hctx)
                add_assoc_prv) as Hass_u0.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 (TmAdd (TmNorm u0) (TmNorm u0)) (nat_tally 5) _
                HDel (T_Add _ _ _ (T_Norm _ _ _ Hu0) (T_Norm _ _ _ Hu0))
                (has_type_nat_tally 5 G Hctx) add_succ_r_prv) as Hsr.
  cbn [fm_subst tm_subst scons] in Hass_u0, Hsr.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnc1 | exact Hnc2] |].
  eapply ipv_sub_trans; [| apply tally_le_own_norm_nd; [exact HDel | apply has_type_dsucc_bound; exact Hu0]].
  unfold dsucc_bound.
  eapply ipv_sub_eq_r;
    [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hsr | apply ipv_succ_cong_nd; exact Hass_u0] |].
  apply ipv_succ_mono.
  apply ipv_add_le_mono_nd.
  - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst | exact Hnu0].
  - eapply ipv_sub_trans; [exact Hsnd_m |].
    apply ipv_add_le_mono_nd;
      [ exact Hnu0
      | apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] ].
Qed.

Lemma dsucc_B_inv_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
      (FmAnd
        (FmEq TyW2 (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))) (TmVar 0))
        (FmSub TyN1 TyN1
          (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
          (TmAdd (TmNorm (TmVar 0)) (nat_tally 5))))).
Proof.
  set (phi := FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 1))
                (FmAnd
                  (FmEq TyW2 (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))) (TmVar 0))
                  (FmSub TyN1 TyN1
                    (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
                    (TmAdd (TmNorm (TmVar 0)) (nat_tally 5))))).
  apply (list_ind_apply [TyW2] TyTwo phi eq_refl).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; reflexivity |].
    apply WF_And.
    + apply WF_Eq; [eapply T_Fst; eapply has_type_DyadicSuccPairB; [apply T_Var; reflexivity | apply has_type_dsucc_bound; apply T_Var; reflexivity] | apply T_Var; reflexivity].
    + apply WF_Sub; [eapply T_Norm; eapply T_Snd; eapply has_type_DyadicSuccPairB; [apply T_Var; reflexivity | apply has_type_dsucc_bound; apply T_Var; reflexivity] | apply T_Add; [eapply T_Norm; apply T_Var; reflexivity | apply has_type_nat_tally; reflexivity]].
  - solve_d0.
  - unfold phi, fm_subst0; cbn [fm_subst].
    replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
      with (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 0)) (TmNil TyTwo)))
      by (cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity).
    replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)))))
      with (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 0)) (TmNil TyTwo))))
      by (cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity).
    replace (tm_subst (scons (TmNil TyTwo) TmVar) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))
      with (TmAdd (TmNorm (TmNil TyTwo)) (nat_tally 5))
      by (cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity).
    cbn [tm_subst scons].
    set (G0 := [TyW2]).
    assert (Hu0 : has_type G0 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type G0 (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D0 := [FmSub TyW2 TyW2 (TmNil TyTwo) (TmVar 0)]).
    assert (HD0 : Forall (wf_fm G0) D0) by (constructor; [apply WF_Sub; auto | constructor]).
    pose proof (list_cata_beta_nil_nd G0 D0 TyTwo TyW2Pair TyN1
                  dsucc_nil dsucc_cons (dsucc_bound (TmVar 0))
                  eq_refl eq_refl HD0 (has_type_dsucc_nil G0 eq_refl) (has_type_dsucc_cons G0 eq_refl)
                  (has_type_dsucc_bound G0 _ Hu0)
                  (dsucc_nil_norm_le_nd G0 D0 _ HD0 Hu0)) as Hunf.
    change (TmListCata TyTwo TyW2Pair (TmNil TyTwo) dsucc_nil dsucc_cons (dsucc_bound (TmVar 0)))
      with (TmDyadicSuccPairB (dsucc_bound (TmVar 0)) (TmNil TyTwo)) in Hunf.
    assert (H1w : has_type G0 (TmCons TyTwo TmFalse (TmNil TyTwo)) TyW2)
      by (apply has_type_Cons; [apply has_type_False; reflexivity | exact Hnil]).
    assert (Hf1 : has_type (TyW2Pair :: G0) (TmFst (TmVar 0)) TyW2) by (eapply T_Fst; apply T_Var; reflexivity).
    assert (Hf2 : has_type (TyW2Pair :: G0) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; reflexivity).
    pose proof (ipv_eq_cong G0 D0 TyW2Pair TyW2 _ _ _ Hf1 Hunf) as Hc1; unfold tm_subst0 in Hc1; simpl in Hc1.
    pose proof (ipv_eq_cong G0 D0 TyW2Pair TyW2 _ _ _ Hf2 Hunf) as Hc2; unfold tm_subst0 in Hc2; simpl in Hc2.
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Hc1 | apply ND_Ax; [exact HD0 | apply (Ax_D2_Fst Intuitionistic G0 TyW2 TyW2 _ _ Hnil H1w)]].
    + assert (Hs_eq : muIPV_nd G0 D0
                        (FmEq TyW2 (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 0)) (TmNil TyTwo)))
                                   (TmCons TyTwo TmFalse (TmNil TyTwo))))
        by (eapply ipv_eq_trans; [exact Hc2 | apply ND_Ax; [exact HD0 | apply (Ax_D2_Snd Intuitionistic G0 TyW2 TyW2 _ _ Hnil H1w)]]).
      assert (Hfn : has_type (TyW2 :: G0) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; reflexivity).
      pose proof (ipv_eq_cong G0 D0 TyW2 TyN1 _ _ _ Hfn Hs_eq) as Hns; unfold tm_subst0 in Hns; simpl in Hns.
      pose proof (norm_ConsW2_eq_nd G0 D0 TmFalse (TmNil TyTwo) HD0 (has_type_False G0 eq_refl) Hnil) as Hnc.
      pose proof (ipv_inst2 G0 D0 TyN1 TyN1 (nat_tally 5) (TmNorm (TmNil TyTwo)) _
                    HD0 (has_type_nat_tally 5 G0 eq_refl) (T_Norm _ _ _ Hnil) add_comm_prv) as Hcm.
      cbn [fm_subst tm_subst scons] in Hcm.
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hns | eapply ipv_eq_trans; [exact Hnc | exact Hcm]]
        | apply sub_refl_nd; [reflexivity | exact HD0 | apply T_Add; [eapply T_Norm; exact Hnil | apply has_type_nat_tally; reflexivity]] ].
  - unfold phi; cbn [fm_ren fm_subst];
      replace (tm_ren (up_ren S) (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
        with (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmVar 0)))
        by (cbn [tm_ren]; rewrite tm_ren_DyadicSuccPairB, tm_ren_dsucc_bound; reflexivity);
      replace (tm_ren (up_ren S) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))
        with (TmAdd (TmNorm (TmVar 0)) (nat_tally 5))
        by (cbn [tm_ren]; rewrite tm_ren_nat_tally; reflexivity);
      replace (tm_ren (up_ren S) (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)))))
        with (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmVar 0))))
        by (cbn [tm_ren]; rewrite tm_ren_DyadicSuccPairB, tm_ren_dsucc_bound; reflexivity);
      change (tm_ren (up_ren S) (TmVar 0)) with (TmVar 0);
      change (tm_ren (up_ren S) (TmVar 1)) with (TmVar 2).
    set (sub_s := scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))).
    assert (Hsub_p : tm_subst sub_s (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)) =
                     TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0)))
      by (unfold sub_s; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity).
    fold sub_s.
    replace (tm_subst sub_s (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
      with (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0))))
      by (cbn [tm_subst]; rewrite Hsub_p; reflexivity).
    replace (tm_subst sub_s (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)))))
      with (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0)))))
      by (cbn [tm_subst]; rewrite Hsub_p; reflexivity).
    replace (tm_subst sub_s (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))
      with (TmAdd (TmNorm (TmCons TyTwo (TmVar 1) (TmVar 0))) (nat_tally 5))
      by (unfold sub_s; cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity).
    change (tm_subst sub_s (TmVar 0)) with (TmCons TyTwo (TmVar 1) (TmVar 0)).
    change (tm_subst sub_s (TmVar 1)) with (TmVar 2).
    set (G2 := [TyW2; TyTwo; TyW2]).
    assert (Hw : has_type G2 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
    assert (Hu0 : has_type G2 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    set (rw := TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmVar 0)).
    assert (Hrw : has_type G2 rw TyW2Pair)
      by (eapply has_type_DyadicSuccPairB; [exact Hw | apply has_type_dsucc_bound; exact Hu0]).
    set (IHf := FmImp (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2))
                  (FmAnd (FmEq TyW2 (TmFst rw) (TmVar 0))
                         (FmSub TyN1 TyN1 (TmNorm (TmSnd rw)) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5))))).
    assert (HwIH : wf_fm G2 IHf).
    { apply WF_Imp; [apply WF_Sub; auto | apply WF_And;
        [apply WF_Eq; [eapply T_Fst; exact Hrw | exact Hw]
        | apply WF_Sub; [eapply T_Norm; eapply T_Snd; exact Hrw | apply T_Add; [eapply T_Norm; exact Hw | apply has_type_nat_tally; reflexivity]]]]. }
    assert (HwSubC : wf_fm G2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply WF_Sub; [apply has_type_Cons; auto | exact Hu0]).
    apply ND_ImpI; [exact HwSubC |].
    set (D2 := [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2); IHf]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [exact HwSubC | constructor; [exact HwIH | constructor]]).
    assert (Hsub_c : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (TmVar 2)))
      by (apply ND_Hyp; [reflexivity | exact HD2 | left; reflexivity]).
    assert (Hw_u0 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmVar 2)))
      by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Hb | exact Hw] | exact Hsub_c]).
    assert (HIH : muIPV_nd G2 D2
                    (FmAnd (FmEq TyW2 (TmFst rw) (TmVar 0))
                           (FmSub TyN1 TyN1 (TmNorm (TmSnd rw)) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))))
      by (eapply ND_ImpE; [apply ND_Hyp; [reflexivity | exact HD2 | right; left; reflexivity] | exact Hw_u0]).
    pose proof (dsucc_cons_inv_step_nd G2 D2 (TmVar 2) (TmVar 1) (TmVar 0) rw
                  HD2 Hu0 Hb Hw Hrw Hsub_c
                  (ND_AndE1 _ _ _ _ _ _ HIH) (ND_AndE2 _ _ _ _ _ _ HIH)) as Hstep.
    pose proof (list_cata_beta_cons_nd G2 D2 TyTwo TyW2Pair TyN1
                  dsucc_nil dsucc_cons (dsucc_bound (TmVar 2)) (TmVar 1) (TmVar 0)
                  eq_refl eq_refl HD2 (has_type_dsucc_nil G2 eq_refl) (has_type_dsucc_cons G2 eq_refl)
                  (has_type_dsucc_bound G2 _ Hu0) Hb Hw (ND_AndE1 _ _ _ _ _ _ Hstep)) as Hunf.
    change (TmListCata TyTwo TyW2Pair (TmCons TyTwo (TmVar 1) (TmVar 0)) dsucc_nil dsucc_cons (dsucc_bound (TmVar 2)))
      with (TmDyadicSuccPairB (dsucc_bound (TmVar 2)) (TmCons TyTwo (TmVar 1) (TmVar 0))) in Hunf.
    pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hstep)) as Hcfst.
    pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hstep)) as Hcsnd.
    assert (Hf1 : has_type (TyW2Pair :: G2) (TmFst (TmVar 0)) TyW2) by (eapply T_Fst; apply T_Var; reflexivity).
    assert (Hf2 : has_type (TyW2Pair :: G2) (TmNorm (TmSnd (TmVar 0))) TyN1)
      by (eapply T_Norm; eapply T_Snd; apply T_Var; reflexivity).
    pose proof (ipv_eq_cong G2 D2 TyW2Pair TyW2 _ _ _ Hf1 Hunf) as Huf1; unfold tm_subst0 in Huf1; simpl in Huf1.
    pose proof (ipv_eq_cong G2 D2 TyW2Pair TyN1 _ _ _ Hf2 Hunf) as Huf2; unfold tm_subst0 in Huf2; simpl in Huf2.
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Huf1 | exact Hcfst].
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Huf2 | exact Hcsnd].
Qed.

Lemma dsucc_B_step_le_nd : forall G Delta u0 b w,
  Forall (wf_fm G) Delta ->
  has_type G u0 TyW2 ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmCons TyTwo b w) u0) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (tm_subst0 (TmPair b (TmDyadicSuccPairB (dsucc_bound u0) w)) dsucc_cons))
      (TmNorm (dsucc_bound u0))).
Proof.
  intros G Delta u0 b w HDel Hu0 Hb Hw Hsub_c.
  assert (Hw_u0 : muIPV_nd G Delta (FmSub TyW2 TyW2 w u0))
    by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HDel | exact Hb | exact Hw] | exact Hsub_c]).
  pose proof (ipv_inst2 G Delta TyW2 TyW2 w u0 _ HDel Hw Hu0 dsucc_B_inv_prv) as Hinv_imp.
  cbn [fm_subst] in Hinv_imp;
    replace (tm_subst (scons w (scons u0 TmVar)) (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
      with (TmFst (TmDyadicSuccPairB (dsucc_bound u0) w)) in Hinv_imp
      by (cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity);
    replace (tm_subst (scons w (scons u0 TmVar)) (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)))))
      with (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound u0) w))) in Hinv_imp
      by (cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity);
    replace (tm_subst (scons w (scons u0 TmVar)) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))
      with (TmAdd (TmNorm w) (nat_tally 5)) in Hinv_imp
      by (cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity);
    cbn [tm_subst scons] in Hinv_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hinv_imp Hw_u0) as Hinv.
  pose proof (dsucc_cons_inv_step_nd G Delta u0 b w (TmDyadicSuccPairB (dsucc_bound u0) w)
                HDel Hu0 Hb Hw
                (has_type_DyadicSuccPairB G TyN1 _ w Hw (has_type_dsucc_bound G u0 Hu0))
                Hsub_c (ND_AndE1 _ _ _ _ _ _ Hinv) (ND_AndE2 _ _ _ _ _ _ Hinv)) as Hstep.
  exact (ND_AndE1 _ _ _ _ _ _ Hstep).
Qed.

Lemma dsucc_pair_fst_nd : forall G Delta w,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmFst (TmDyadicSuccPair w)) w).
Proof.
  intros G Delta w HDel Hw.
  pose proof (ipv_inst2 G Delta TyW2 TyW2 w w _ HDel Hw Hw dsucc_B_inv_prv) as Hinv_imp.
  cbn [fm_subst] in Hinv_imp;
    replace (tm_subst (scons w (scons w TmVar)) (TmFst (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0))))
      with (TmFst (TmDyadicSuccPair w)) in Hinv_imp
      by (unfold TmDyadicSuccPair; cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity);
    replace (tm_subst (scons w (scons w TmVar)) (TmNorm (TmSnd (TmDyadicSuccPairB (dsucc_bound (TmVar 1)) (TmVar 0)))))
      with (TmNorm (TmSnd (TmDyadicSuccPair w))) in Hinv_imp
      by (unfold TmDyadicSuccPair; cbn [tm_subst]; rewrite tm_subst_DyadicSuccPairB, tm_subst_dsucc_bound; reflexivity);
    replace (tm_subst (scons w (scons w TmVar)) (TmAdd (TmNorm (TmVar 0)) (nat_tally 5)))
      with (TmAdd (TmNorm w) (nat_tally 5)) in Hinv_imp
      by (cbn [tm_subst scons]; rewrite tm_subst_nat_tally; reflexivity);
    cbn [tm_subst scons] in Hinv_imp.
  pose proof (ND_ImpE _ _ _ _ _ _ Hinv_imp (sub_refl_nd TyW2 G Delta w eq_refl HDel Hw)) as Hinv.
  exact (ND_AndE1 _ _ _ _ _ _ Hinv).
Qed.

Lemma dsucc_pair_indep_nd : forall G Delta b w,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  has_type G w TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2Pair
      (TmDyadicSuccPairB (dsucc_bound (TmCons TyTwo b w)) w)
      (TmDyadicSuccPair w)).
Proof.
  intros G Delta b w HDel Hb Hw.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hcw : has_type G (TmCons TyTwo b w) TyW2) by (apply has_type_Cons; auto).
  assert (Hindep_nil : muIPV_nd G []
                         (FmEq TyW2Pair
                           (TmDyadicSuccPairB (dsucc_bound (TmCons TyTwo b w)) w)
                           (TmDyadicSuccPairB (dsucc_bound w) w))).
  { unfold TmDyadicSuccPairB.
    apply (list_cata_two_bounds_eq_nd G TyTwo TyW2Pair TyN1 TyN1
             dsucc_nil dsucc_cons (dsucc_bound (TmCons TyTwo b w)) (dsucc_bound w) w
             eq_refl eq_refl (has_type_dsucc_nil G Hctx) (has_type_dsucc_cons G Hctx)
             (has_type_dsucc_bound G _ Hcw) (has_type_dsucc_bound G _ Hw) Hw).
    - apply dsucc_nil_norm_le_nd; [constructor | exact Hcw].
    - apply dsucc_nil_norm_le_nd; [constructor | exact Hw].
    - set (G2 := TyW2 :: TyTwo :: G).
      set (D2 := [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hb' : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hb2 : has_type G2 (tm_shift (tm_shift b)) TyTwo) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      assert (Hsub1 : muIPV_nd G2 D2
                        (FmSub TyW2 TyW2
                          (TmCons TyTwo (TmVar 1) (TmVar 0))
                          (TmCons TyTwo (tm_shift (tm_shift b)) (tm_shift (tm_shift w))))).
      { eapply ipv_sub_trans;
          [ apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]
          | apply tl_sub_cons_nd; [exact HD2 | exact Hb2 | exact Hw2] ]. }
      change (tm_shift (tm_shift dsucc_nil)) with dsucc_nil.
      change (tm_ren (up_ren (fun i => S (S i))) dsucc_cons) with dsucc_cons.
      replace (tm_shift (tm_shift (dsucc_bound (TmCons TyTwo b w))))
        with (dsucc_bound (TmCons TyTwo (tm_shift (tm_shift b)) (tm_shift (tm_shift w))))
        by (unfold tm_shift; rewrite !tm_ren_dsucc_bound; reflexivity).
      exact (dsucc_B_step_le_nd G2 D2 _ (TmVar 1) (TmVar 0)
               HD2 (has_type_Cons _ _ _ _ Hb2 Hw2) Hb' Hw' Hsub1).
    - set (G2 := TyW2 :: TyTwo :: G).
      set (D2 := [FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))]).
      assert (Hw' : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hb' : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] | constructor]).
      change (tm_shift (tm_shift dsucc_nil)) with dsucc_nil.
      change (tm_ren (up_ren (fun i => S (S i))) dsucc_cons) with dsucc_cons.
      replace (tm_shift (tm_shift (dsucc_bound w)))
        with (dsucc_bound (tm_shift (tm_shift w)))
        by (unfold tm_shift; rewrite !tm_ren_dsucc_bound; reflexivity).
      exact (dsucc_B_step_le_nd G2 D2 _ (TmVar 1) (TmVar 0)
               HD2 Hw2 Hb' Hw' (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))). }
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hindep_nil); [exact HDel | intros p []].
Qed.

Theorem dyadic_succ_nil_prv :
  muIPV_prv []
    (FmEq TyW2 (TmDyadicSucc (TmNil TyTwo)) (TmCons TyTwo TmFalse (TmNil TyTwo))).
Proof.
  apply ipv_to_prv.
  assert (Hnil : has_type [] (TmNil TyTwo) TyW2) by (apply has_type_Nil; reflexivity).
  assert (H1w : has_type [] (TmCons TyTwo TmFalse (TmNil TyTwo)) TyW2)
    by (apply has_type_Cons; [apply has_type_False; reflexivity | exact Hnil]).
  pose proof (list_cata_beta_nil_nd [] [] TyTwo TyW2Pair TyN1
                dsucc_nil dsucc_cons (dsucc_bound (TmNil TyTwo))
                eq_refl eq_refl (Forall_nil _) (has_type_dsucc_nil [] eq_refl)
                (has_type_dsucc_cons [] eq_refl) (has_type_dsucc_bound [] _ Hnil)
                (dsucc_nil_norm_le_nd [] [] _ (Forall_nil _) Hnil)) as Hunf.
  assert (Hf2 : has_type [TyW2Pair] (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; reflexivity).
  pose proof (ipv_eq_cong [] [] TyW2Pair TyW2 _ _ _ Hf2 Hunf) as Hc; unfold tm_subst0 in Hc; simpl in Hc.
  unfold TmDyadicSucc, TmDyadicSuccPair, TmDyadicSuccPairB.
  eapply ipv_eq_trans; [exact Hc | apply ND_Ax; [constructor | apply (Ax_D2_Snd Intuitionistic [] TyW2 TyW2 _ _ Hnil H1w)]].
Qed.

Theorem dyadic_succ_bit0_prv :
  muIPV_prv [TyW2]
    (FmEq TyW2 (TmDyadicSucc (TmCons TyTwo TmFalse (TmVar 0)))
               (TmCons TyTwo TmTrue (TmVar 0))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2]).
  assert (Hw : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; reflexivity).
  assert (Hcw : has_type G (TmCons TyTwo TmFalse (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
  pose proof (dsucc_B_step_le_nd G [] (TmCons TyTwo TmFalse (TmVar 0)) TmFalse (TmVar 0)
                (Forall_nil _) Hcw Hff Hw (sub_refl_nd TyW2 G [] _ eq_refl (Forall_nil _) Hcw)) as Hle.
  pose proof (list_cata_beta_cons_nd G [] TyTwo TyW2Pair TyN1
                dsucc_nil dsucc_cons (dsucc_bound (TmCons TyTwo TmFalse (TmVar 0))) TmFalse (TmVar 0)
                eq_refl eq_refl (Forall_nil _) (has_type_dsucc_nil G eq_refl)
                (has_type_dsucc_cons G eq_refl) (has_type_dsucc_bound G _ Hcw) Hff Hw Hle) as Hunf.
  set (r_big := TmDyadicSuccPairB (dsucc_bound (TmCons TyTwo TmFalse (TmVar 0))) (TmVar 0)).
  assert (Hr_big : has_type G r_big TyW2Pair)
    by (eapply has_type_DyadicSuccPairB; [exact Hw | apply has_type_dsucc_bound; exact Hcw]).
  pose proof (tm_subst0_dsucc_cons_false G [] r_big (Forall_nil _) Hr_big) as Hred.
  pose proof (dsucc_pair_indep_nd G [] TmFalse (TmVar 0) (Forall_nil _) Hff Hw) as Hind.
  pose proof (dsucc_pair_fst_nd G [] (TmVar 0) (Forall_nil _) Hw) as Hfst_w.
  assert (Hf1 : has_type (TyW2Pair :: G) (TmFst (TmVar 0)) TyW2) by (eapply T_Fst; apply T_Var; reflexivity).
  assert (Hf2 : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; reflexivity).
  pose proof (ipv_eq_cong G [] TyW2Pair TyW2 _ _ _ Hf1 Hind) as Hfst_ind; unfold tm_subst0 in Hfst_ind; simpl in Hfst_ind.
  assert (Hp_eq : muIPV_nd G []
                    (FmEq TyW2Pair (TmDyadicSuccPair (TmCons TyTwo TmFalse (TmVar 0)))
                      (TmPair (TmCons TyTwo TmFalse (TmFst r_big)) (TmCons TyTwo TmTrue (TmFst r_big)))))
    by (unfold TmDyadicSuccPair, TmDyadicSuccPairB; eapply ipv_eq_trans; [exact Hunf | exact Hred]).
  pose proof (ipv_eq_cong G [] TyW2Pair TyW2 _ _ _ Hf2 Hp_eq) as Hsnd_eq; unfold tm_subst0 in Hsnd_eq; simpl in Hsnd_eq.
  unfold TmDyadicSucc; eapply ipv_eq_trans; [exact Hsnd_eq |].
  eapply ipv_eq_trans;
    [ apply ND_Ax; [constructor | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _
                                           (has_type_Cons _ _ _ _ Hff (T_Fst _ _ _ _ Hr_big))
                                           (has_type_Cons _ _ _ _ (has_type_True G eq_refl) (T_Fst _ _ _ _ Hr_big)))]
    | apply ipv_cons_cong_nd; [apply ND_EqI; [constructor | apply has_type_True; reflexivity] | eapply ipv_eq_trans; [exact Hfst_ind | exact Hfst_w]] ].
Qed.

Theorem dyadic_succ_bit1_prv :
  muIPV_prv [TyW2]
    (FmEq TyW2 (TmDyadicSucc (TmCons TyTwo TmTrue (TmVar 0)))
               (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 0)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyW2]).
  assert (Hw : has_type G (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; reflexivity).
  assert (Hcw : has_type G (TmCons TyTwo TmTrue (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
  pose proof (dsucc_B_step_le_nd G [] (TmCons TyTwo TmTrue (TmVar 0)) TmTrue (TmVar 0)
                (Forall_nil _) Hcw Htt Hw (sub_refl_nd TyW2 G [] _ eq_refl (Forall_nil _) Hcw)) as Hle.
  pose proof (list_cata_beta_cons_nd G [] TyTwo TyW2Pair TyN1
                dsucc_nil dsucc_cons (dsucc_bound (TmCons TyTwo TmTrue (TmVar 0))) TmTrue (TmVar 0)
                eq_refl eq_refl (Forall_nil _) (has_type_dsucc_nil G eq_refl)
                (has_type_dsucc_cons G eq_refl) (has_type_dsucc_bound G _ Hcw) Htt Hw Hle) as Hunf.
  set (r_big := TmDyadicSuccPairB (dsucc_bound (TmCons TyTwo TmTrue (TmVar 0))) (TmVar 0)).
  assert (Hr_big : has_type G r_big TyW2Pair)
    by (eapply has_type_DyadicSuccPairB; [exact Hw | apply has_type_dsucc_bound; exact Hcw]).
  pose proof (tm_subst0_dsucc_cons_true G [] r_big (Forall_nil _) Hr_big) as Hred.
  pose proof (dsucc_pair_indep_nd G [] TmTrue (TmVar 0) (Forall_nil _) Htt Hw) as Hind.
  assert (Hf2 : has_type (TyW2Pair :: G) (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; apply T_Var; reflexivity).
  pose proof (ipv_eq_cong G [] TyW2Pair TyW2 _ _ _ Hf2 Hind) as Hsnd_ind; unfold tm_subst0 in Hsnd_ind; simpl in Hsnd_ind.
  assert (Hp_eq : muIPV_nd G []
                    (FmEq TyW2Pair (TmDyadicSuccPair (TmCons TyTwo TmTrue (TmVar 0)))
                      (TmPair (TmCons TyTwo TmTrue (TmFst r_big)) (TmCons TyTwo TmFalse (TmSnd r_big)))))
    by (unfold TmDyadicSuccPair, TmDyadicSuccPairB; eapply ipv_eq_trans; [exact Hunf | exact Hred]).
  pose proof (ipv_eq_cong G [] TyW2Pair TyW2 _ _ _ Hf2 Hp_eq) as Hsnd_eq; unfold tm_subst0 in Hsnd_eq; simpl in Hsnd_eq.
  unfold TmDyadicSucc at 1; eapply ipv_eq_trans; [exact Hsnd_eq |].
  eapply ipv_eq_trans;
    [ apply ND_Ax; [constructor | apply (Ax_D2_Snd Intuitionistic G TyW2 TyW2 _ _
                                           (has_type_Cons _ _ _ _ Htt (T_Fst _ _ _ _ Hr_big))
                                           (has_type_Cons _ _ _ _ (has_type_False G eq_refl) (T_Snd _ _ _ _ Hr_big)))]
    | apply ipv_cons_cong_nd; [apply ND_EqI; [constructor | apply has_type_False; reflexivity] | exact Hsnd_ind] ].
Qed.

Lemma eval_DyadicSucc_Var0_ext : forall w eta1 eta2,
  eval_tm (scons w eta1) (TmDyadicSucc (TmVar 0)) =
  eval_tm (scons w eta2) (TmDyadicSucc (TmVar 0)).
Proof.
  intros w eta1 eta2.
  assert (Hren : tm_ren (fun _ => 0) (TmDyadicSucc (TmVar 0)) = TmDyadicSucc (TmVar 0))
    by (rewrite tm_ren_DyadicSucc; reflexivity).
  transitivity (eval_tm (fun _ => w) (TmDyadicSucc (TmVar 0)));
    [rewrite <- Hren at 1; rewrite eval_tm_ren; reflexivity
    | symmetry; rewrite <- Hren at 1; rewrite eval_tm_ren; reflexivity].
Qed.

Theorem eval_DyadicSucc_spec : forall w eta,
  wf_val w TyW2 = true ->
  val_to_dyadic (eval_tm (scons w eta) (TmDyadicSucc (TmVar 0))) = S (val_to_dyadic w).
Proof.
  intros w eta.
  rewrite (eval_DyadicSucc_Var0_ext w eta (fun _ => VUnit)).
  set (eta0 := fun _ : nat => VUnit).
  assert (Hgen : forall k u,
    val_depth u <= k ->
    wf_val u TyW2 = true ->
    val_to_dyadic (eval_tm (scons u eta0) (TmDyadicSucc (TmVar 0))) = S (val_to_dyadic u)).
  { induction k as [|k IH]; intros u Hk Hu.
    - destruct u; simpl in Hk; try lia; simpl in Hu; discriminate.
    - destruct (wf_val_TyList_inv TyTwo u eq_refl Hu) as [-> | [d [tl [-> [Hd Htl]]]]].
      + pose proof (muIPV_sound [] _ eta0 dyadic_succ_nil_prv (wf_env_nil eta0)) as Hnil.
        cbn [sat_fm] in Hnil.
        assert (Hsub : tm_subst0 (TmNil TyTwo) (TmDyadicSucc (TmVar 0)) = TmDyadicSucc (TmNil TyTwo))
          by (unfold tm_subst0; rewrite tm_subst_DyadicSucc; reflexivity).
        rewrite <- Hsub, eval_tm_subst0 in Hnil.
        change (eval_tm eta0 (TmNil TyTwo)) with (VFold (VInl VUnit)) in Hnil.
        rewrite Hnil; reflexivity.
      + pose proof (IH tl ltac:(simpl in Hk; lia) Htl) as Hrec.
        destruct (wf_val_TyTwo_inv d Hd) as [-> | ->].
        * assert (Henv1 : wf_env [TyW2] (scons tl eta0))
            by (intros [|i] a Ha; simpl in *; [inversion Ha; subst; exact Htl | destruct i; discriminate]).
          pose proof (muIPV_sound [TyW2] _ (scons tl eta0) dyadic_succ_bit0_prv Henv1) as Hb0.
          cbn [sat_fm] in Hb0.
          assert (Hsub : tm_subst0 (TmCons TyTwo TmFalse (TmVar 0)) (TmDyadicSucc (TmVar 0)) =
                         TmDyadicSucc (TmCons TyTwo TmFalse (TmVar 0)))
            by (unfold tm_subst0; rewrite tm_subst_DyadicSucc; reflexivity).
          rewrite <- Hsub, eval_tm_subst0 in Hb0.
          change (eval_tm (scons tl eta0) (TmCons TyTwo TmFalse (TmVar 0)))
            with (VFold (VInr (VPair VFalse tl))) in Hb0.
          change (eval_tm (scons tl eta0) (TmCons TyTwo TmTrue (TmVar 0)))
            with (VFold (VInr (VPair VTrue tl))) in Hb0.
          rewrite (eval_DyadicSucc_Var0_ext (VFold (VInr (VPair VFalse tl))) (scons tl eta0) eta0) in Hb0.
          rewrite Hb0; unfold VFalse, VTrue; cbn [val_to_dyadic]; lia.
        * assert (Henv1 : wf_env [TyW2] (scons tl eta0))
            by (intros [|i] a Ha; simpl in *; [inversion Ha; subst; exact Htl | destruct i; discriminate]).
          pose proof (muIPV_sound [TyW2] _ (scons tl eta0) dyadic_succ_bit1_prv Henv1) as Hb1.
          cbn [sat_fm] in Hb1.
          assert (Hsub : tm_subst0 (TmCons TyTwo TmTrue (TmVar 0)) (TmDyadicSucc (TmVar 0)) =
                         TmDyadicSucc (TmCons TyTwo TmTrue (TmVar 0)))
            by (unfold tm_subst0; rewrite tm_subst_DyadicSucc; reflexivity).
          rewrite <- Hsub, eval_tm_subst0 in Hb1.
          change (eval_tm (scons tl eta0) (TmCons TyTwo TmTrue (TmVar 0)))
            with (VFold (VInr (VPair VTrue tl))) in Hb1.
          rewrite (eval_DyadicSucc_Var0_ext (VFold (VInr (VPair VTrue tl))) (scons tl eta0) eta0) in Hb1.
          change (eval_tm (scons tl eta0) (TmCons TyTwo TmFalse (TmDyadicSucc (TmVar 0))))
            with (VFold (VInr (VPair VFalse (eval_tm (scons tl eta0) (TmDyadicSucc (TmVar 0)))))) in Hb1.
          rewrite Hb1; unfold VFalse, VTrue; cbn [val_to_dyadic]; rewrite Hrec; lia. }
  intro Hw; exact (Hgen (val_depth w) w (Nat.le_refl _) Hw).
Qed.

(** *** Dyadic Predecessor [\mathsf{TmDyadicPred}] and Buss's Smash [\mathsf{TmSmash}] *)

Definition dpred_nil : tm :=
  TmPair (TmNil TyTwo) (TmNil TyTwo).

Definition dpred_cons : tm :=
  TmPair
    (TmCons TyTwo (TmFst (TmVar 0)) (TmFst (TmSnd (TmVar 0))))
    (TmCase (TmFst (TmVar 0))
      (TmCase (TmOut (TmFst (TmSnd (TmVar 1))))
        (TmNil TyTwo)
        (TmCons TyTwo TmTrue (TmSnd (TmSnd (TmVar 2)))))
      (TmCons TyTwo TmFalse (TmFst (TmSnd (TmVar 1))))).

Definition TmDyadicPred (u : tm) : tm :=
  TmSnd (TmListCata TyTwo TyW2Pair u dpred_nil dpred_cons (dsucc_bound u)).

Lemma has_type_dpred_nil : forall G,
  wf_ctx G = true ->
  has_type G dpred_nil TyW2Pair.
Proof.
  intros G Hctx; unfold dpred_nil, TyW2Pair; apply T_Pair; apply has_type_Nil; auto.
Qed.

Lemma has_type_dpred_cons : forall G,
  wf_ctx G = true ->
  has_type (TyProd TyTwo TyW2Pair :: G) dpred_cons TyW2Pair.
Proof.
  intros G Hctx; unfold dpred_cons, TyW2Pair.
  assert (Hz : has_type (TyProd TyTwo (TyProd TyW2 TyW2) :: G) (TmVar 0) (TyProd TyTwo (TyProd TyW2 TyW2)))
    by (apply T_Var; [solve_ctx | reflexivity]).
  apply T_Pair.
  - apply has_type_Cons; [eapply T_Fst; exact Hz | eapply T_Fst; eapply T_Snd; exact Hz].
  - apply T_Case with (sigma := TyOne) (tau := TyOne).
    + eapply T_Fst; exact Hz.
    + apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
      * unfold TyW2; rewrite <- (unfold_mu_FList TyTwo).
        apply T_Out; eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity].
      * apply has_type_Nil; solve_ctx.
      * apply has_type_Cons; [apply has_type_True; solve_ctx | eapply T_Snd; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]].
    + apply has_type_Cons; [apply has_type_False; solve_ctx | eapply T_Fst; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]].
Qed.

Lemma has_type_DyadicPred : forall G u,
  has_type G u TyW2 ->
  has_type G (TmDyadicPred u) TyW2.
Proof.
  intros G u Hu; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmDyadicPred; eapply T_Snd; eapply has_type_ListCata;
    [reflexivity | reflexivity | exact Hu | apply has_type_dpred_nil; auto | apply has_type_dpred_cons; auto | apply has_type_dsucc_bound; exact Hu].
Qed.

Lemma val_size_nat_to_tally : forall n,
  val_size (nat_to_tally n) = 2 * n + 3.
Proof.
  induction n as [|n IH]; simpl; lia.
Qed.

Theorem eval_DyadicPred_spec : forall w eta,
  wf_val w TyW2 = true ->
  val_to_dyadic (eval_tm (scons w eta) (TmDyadicPred (TmVar 0))) = Nat.pred (val_to_dyadic w).
Proof.
  intros w eta Hw.
  unfold TmDyadicPred, TmListCata; cbn [eval_tm scons].
  set (B := val_size (eval_tm (scons w eta) (dsucc_bound (TmVar 0)))).
  assert (HB : 2 * val_size w + 4 <= B).
  { unfold B, dsucc_bound; cbn [eval_tm scons nat_tally TmSucc TmZeroN1 tally_to_nat].
    rewrite !tally_to_nat_of_nat, val_size_nat_to_tally; lia. }
  assert (Hgen : forall k u,
    val_depth u <= k ->
    wf_val u TyW2 = true ->
    2 * val_size u + 4 <= B ->
    exists pu,
      eval_iter (FList TyTwo) B (default_val TyW2Pair)
        (fun z => eval_tm (scons z (scons w eta)) (list_cata_step dpred_nil dpred_cons)) u =
      VPair u pu /\
      val_size pu <= val_size u /\
      val_to_dyadic pu = Nat.pred (val_to_dyadic u)).
  { induction k as [|k IH]; intros u Hk Hu HBu.
    - destruct u; simpl in Hk; try lia; simpl in Hu; discriminate.
    - destruct (wf_val_TyList_inv TyTwo u eq_refl Hu) as [-> | [d [tl [-> [Hd Htl]]]]].
      + exists (VFold (VInl VUnit)).
        rewrite eval_iter_FList_nil.
        cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons dpred_nil TmNil val_size Nat.add].
        assert (Hle7 : Nat.leb 7 B = true) by (apply Nat.leb_le; simpl in HBu; lia).
        rewrite Hle7; repeat split; auto.
      + assert (HBtl : 2 * val_size tl + 4 <= B) by (simpl in HBu; lia).
        destruct (IH tl ltac:(simpl in Hk; lia) Htl HBtl) as [ptl [Hiter [Hsz Hnu]]].
        rewrite eval_iter_FList_cons; [| reflexivity | exact Hd].
        rewrite Hiter.
        destruct (wf_val_TyTwo_inv d Hd) as [-> | ->].
        * destruct (wf_val_TyList_inv TyTwo tl eq_refl Htl) as [-> | [d2 [tl2 [-> [Hd2 Htl2]]]]].
          -- exists (VFold (VInl VUnit)).
             cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons dpred_cons TmFalse TmTrue TmNil TmCons VFalse VTrue val_size Nat.add].
             assert (Hle : Nat.leb 12 B = true) by (apply Nat.leb_le; simpl in HBu; lia).
             rewrite Hle; split; [reflexivity | split; [simpl; lia | reflexivity]].
          -- exists (VConsW2 VTrue ptl).
             cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons dpred_cons TmFalse TmTrue TmNil TmCons VFalse VTrue].
             match goal with |- context [Nat.leb (val_size ?rc) B] => set (r_cand := rc) end.
             assert (Hle : Nat.leb (val_size r_cand) B = true).
             { apply Nat.leb_le; unfold r_cand; simpl in *; lia. }
             rewrite Hle; unfold r_cand, VConsW2, VFalse, VTrue; split; [reflexivity | split; [simpl in *; lia |]].
             assert (Hpos : 1 <= val_to_dyadic (VFold (VInr (VPair d2 tl2)))).
             { destruct (wf_val_TyTwo_inv d2 Hd2) as [-> | ->]; unfold VFalse, VTrue; cbn [val_to_dyadic]; lia. }
             change (val_to_dyadic (VFold (VInr (VPair (VInr VUnit) ptl))))
               with (S (S (2 * val_to_dyadic ptl))).
             change (Nat.pred (val_to_dyadic (VFold (VInr (VPair (VInl VUnit) (VFold (VInr (VPair d2 tl2))))))))
               with (2 * val_to_dyadic (VFold (VInr (VPair d2 tl2)))).
             rewrite Hnu; lia.
        * exists (VConsW2 VFalse tl).
          cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons dpred_cons TmFalse TmTrue TmNil TmCons VFalse VTrue].
          match goal with |- context [Nat.leb (val_size ?rc) B] => set (r_cand := rc) end.
          assert (Hle : Nat.leb (val_size r_cand) B = true).
          { apply Nat.leb_le; unfold r_cand; simpl in *; lia. }
          rewrite Hle; unfold r_cand, VConsW2, VFalse, VTrue; split; [reflexivity | split; [simpl; lia | reflexivity]]. }
  destruct (Hgen (val_depth w) w (Nat.le_refl _) Hw HB) as [pw [Hiter [_ Hnu]]].
  fold B; rewrite Hiter; simpl; exact Hnu.
Qed.

(** Buss's Smash [\mathsf{TmSmash}(u, v) : \mathsf{W}_2] mapping [(u, v)] to [\mathsf{ff}^{|u| \cdot |v| + 1}]. *)

Definition TmZeroPad (v : tm) : tm :=
  TmListCata TyTwo TyW2 v (TmNil TyTwo) (TmCons TyTwo TmFalse (TmSnd (TmVar 0))) v.

Definition TmSmash (u v : tm) : tm :=
  TmCons TyTwo TmFalse
    (TmListCata TyTwo TyW2 u (TmNil TyTwo)
      (TmApp TyTwo (TmZeroPad (tm_shift v)) (TmSnd (TmVar 0)))
      (TmMul (TmNorm u) (TmNorm v))).

Lemma has_type_ZeroPad : forall G v,
  has_type G v TyW2 ->
  has_type G (TmZeroPad v) TyW2.
Proof.
  intros G v Hv; pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  unfold TmZeroPad; eapply has_type_ListCata;
    [ reflexivity | reflexivity | exact Hv | apply has_type_Nil; auto
    | apply has_type_Cons; [apply has_type_False; solve_ctx | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]]
    | exact Hv ].
Qed.

Lemma has_type_Smash : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (TmSmash u v) TyW2.
Proof.
  intros G u v Hu Hv; pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmSmash; apply has_type_Cons; [apply has_type_False; exact Hctx |].
  eapply has_type_ListCata;
    [ reflexivity | reflexivity | exact Hu | apply has_type_Nil; auto
    | apply has_type_App;
        [ reflexivity
        | apply has_type_ZeroPad; apply has_type_weaken; [reflexivity | exact Hv]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ]
    | apply T_Mul; eapply T_Norm; [exact Hu | exact Hv] ].
Qed.

Lemma val_size_TyW2_eq : forall w,
  wf_val w TyW2 = true ->
  val_size w = 5 * val_list_len w + 3.
Proof.
  assert (Hgen : forall k w,
    val_depth w <= k ->
    wf_val w TyW2 = true ->
    val_size w = 5 * val_list_len w + 3).
  { induction k as [|k IH]; intros w Hk Hwf.
    - destruct w; simpl in Hk; try lia; simpl in Hwf; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hwf) as [-> | [d [tl [-> [Hd Htl]]]]].
      + reflexivity.
      + pose proof (IH tl ltac:(simpl in Hk; lia) Htl) as Hrec.
        destruct (wf_val_TyTwo_inv d Hd) as [-> | ->]; simpl in *; lia. }
  intros w Hwf; exact (Hgen (val_depth w) w (Nat.le_refl _) Hwf).
Qed.

Lemma eval_ZeroPad_wf_len : forall v eta,
  wf_val v TyW2 = true ->
  wf_val (eval_tm (scons v eta) (TmZeroPad (TmVar 0))) TyW2 = true /\
  val_list_len (eval_tm (scons v eta) (TmZeroPad (TmVar 0))) = val_list_len v.
Proof.
  intros v eta Hv.
  unfold TmZeroPad, TmListCata; cbn [eval_tm scons].
  set (B := val_size v).
  assert (HB : val_size v <= B) by lia.
  assert (Hgen : forall k u,
    val_depth u <= k ->
    wf_val u TyW2 = true ->
    val_size u <= B ->
    let r := eval_iter (FList TyTwo) B (default_val TyW2)
               (fun z => eval_tm (scons z (scons v eta))
                 (list_cata_step (TmNil TyTwo) (TmCons TyTwo TmFalse (TmSnd (TmVar 0))))) u in
    wf_val r TyW2 = true /\ val_list_len r = val_list_len u).
  { induction k as [|k IH]; intros u Hk Hu HBu.
    - destruct u; simpl in Hk; try lia; simpl in Hu; discriminate.
    - destruct (wf_val_TyList_inv TyTwo u eq_refl Hu) as [-> | [d [tl [-> [Hd Htl]]]]].
      + simpl; rewrite eval_iter_FList_nil; cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmNil val_size Nat.add].
        assert (Hle : Nat.leb 3 B = true) by (apply Nat.leb_le; simpl in HBu; lia).
        rewrite Hle; split; reflexivity.
      + assert (HBtl : val_size tl <= B) by (simpl in HBu; lia).
        destruct (IH tl ltac:(simpl in Hk; lia) Htl HBtl) as [Hwfr Hlenr].
        cbn zeta; rewrite eval_iter_FList_cons; [| reflexivity | exact Hd].
        set (rt := eval_iter (FList TyTwo) B (default_val TyW2)
                     (fun z => eval_tm (scons z (scons v eta))
                       (list_cata_step (TmNil TyTwo) (TmCons TyTwo TmFalse (TmSnd (TmVar 0))))) tl) in *.
        cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmCons TmFalse].
        match goal with |- context [Nat.leb (val_size ?rc) B] => set (r_cand := rc) end.
        pose proof (val_size_TyW2_eq rt Hwfr) as Hszr.
        pose proof (val_size_TyW2_eq (VFold (VInr (VPair d tl))) Hu) as Hszu.
        assert (Hle : Nat.leb (val_size r_cand) B = true).
        { apply Nat.leb_le; unfold r_cand; simpl val_size; rewrite Hszr, Hlenr; cbn [val_list_len] in Hszu; lia. }
        rewrite Hle; unfold r_cand; split.
        * change (wf_val (VFold (VInr (VPair (VInl VUnit) rt))) TyW2)
            with (wf_val (VInr (VPair (VInl VUnit) rt)) (unfold_mu (FList TyTwo))).
          rewrite (unfold_mu_FList TyTwo); simpl; exact Hwfr.
        * cbn [val_list_len]; lia. }
  exact (Hgen (val_depth v) v (Nat.le_refl _) Hv HB).
Qed.

Theorem eval_Smash_len : forall u v eta,
  wf_val u TyW2 = true ->
  wf_val v TyW2 = true ->
  val_list_len (eval_tm (scons v (scons u eta)) (TmSmash (TmVar 1) (TmVar 0))) =
  S (val_list_len u * val_list_len v).
Proof.
  intros u v eta Hu Hv.
  unfold TmSmash; change (eval_tm (scons v (scons u eta))
    (TmCons TyTwo TmFalse
      (TmListCata TyTwo TyW2 (TmVar 1) (TmNil TyTwo)
        (TmApp TyTwo (TmZeroPad (tm_shift (TmVar 0))) (TmSnd (TmVar 0)))
        (TmMul (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))
    with (VFold (VInr (VPair VFalse
      (eval_tm (scons v (scons u eta))
        (TmListCata TyTwo TyW2 (TmVar 1) (TmNil TyTwo)
          (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0)))
          (TmMul (TmNorm (TmVar 1)) (TmNorm (TmVar 0)))))))).
  cbn [val_list_len]; f_equal.
  unfold TmListCata; cbn [eval_tm scons].
  set (B := val_size (nat_to_tally (tally_to_nat (nat_to_tally (val_size u)) * tally_to_nat (nat_to_tally (val_size v))))).
  assert (HB : val_size u * val_size v <= B).
  { unfold B; rewrite !tally_to_nat_of_nat, val_size_nat_to_tally; lia. }
  set (eta2 := scons v (scons u eta)).
  assert (Hzp_eq : forall z,
    eval_tm (scons z eta2) (TmZeroPad (TmVar 1)) =
    eval_tm (scons v eta2) (TmZeroPad (TmVar 0))).
  { intro z; assert (Hren : TmZeroPad (TmVar 1) = tm_ren S (TmZeroPad (TmVar 0)))
      by (unfold TmZeroPad; rewrite tm_ren_ListCata; reflexivity).
    rewrite Hren, eval_tm_ren; reflexivity. }
  destruct (eval_ZeroPad_wf_len v eta2 Hv) as [Hwf_zp Hlen_zp].
  set (zp := eval_tm (scons v eta2) (TmZeroPad (TmVar 0))) in *.
  assert (Hgen : forall k w,
    val_depth w <= k ->
    wf_val w TyW2 = true ->
    val_list_len w <= val_list_len u ->
    let r := eval_iter (FList TyTwo) B (default_val TyW2)
               (fun z => eval_tm (scons z eta2)
                 (list_cata_step (TmNil TyTwo) (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0))))) w in
    wf_val r TyW2 = true /\ val_list_len r = val_list_len w * val_list_len v).
  { induction k as [|k IH]; intros w Hk Hw Hlenw.
    - destruct w; simpl in Hk; try lia; simpl in Hw; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hw) as [-> | [d [tl [-> [Hd Htl]]]]].
      + cbn zeta; rewrite eval_iter_FList_nil; cbn [eval_tm list_cata_step tm_shift tm_ren up_ren scons TmNil val_size Nat.add].
        pose proof (val_size_TyW2_eq u Hu) as Hszu; pose proof (val_size_TyW2_eq v Hv) as Hszv.
        assert (Hle : Nat.leb 3 B = true) by (apply Nat.leb_le; nia).
        rewrite Hle; split; reflexivity.
      + cbn [val_list_len] in Hlenw.
        destruct (IH tl ltac:(simpl in Hk; lia) Htl ltac:(lia)) as [Hwfr Hlenr].
        cbn zeta; rewrite eval_iter_FList_cons; [| reflexivity | exact Hd].
        set (rt := eval_iter (FList TyTwo) B (default_val TyW2)
                     (fun z => eval_tm (scons z eta2)
                       (list_cata_step (TmNil TyTwo) (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0))))) tl) in *.
        set (eta_in := scons (VPair d rt) (scons (VInr (VPair d rt)) eta2)).
        assert (Hstep_eq :
          eval_tm (scons (VInr (VPair d rt)) eta2)
            (list_cata_step (TmNil TyTwo) (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0)))) =
          eval_tm (scons rt (scons zp eta2)) (TmAppW2 (TmVar 1) (TmVar 0))).
        { cbn [eval_tm list_cata_step scons]; rewrite eval_tm_ren.
          change (TmApp TyTwo (TmZeroPad (TmVar 1)) (TmSnd (TmVar 0)))
            with (tm_subst (scons (TmSnd (TmVar 0)) (scons (TmZeroPad (TmVar 1)) TmVar))
                           (TmAppW2 (TmVar 1) (TmVar 0))).
          rewrite eval_tm_subst.
          transitivity (eval_tm (scons rt (scons zp (fun x => eval_tm (scons (VPair d rt) eta2) (TmVar x))))
                                (TmAppW2 (TmVar 1) (TmVar 0))).
          - apply eval_tm_ext; intros [| [|x]]; simpl;
              [ reflexivity
              | unfold zp; reflexivity
              | destruct x; reflexivity ].
          - apply eval_AppW2_Var1_Var0_ext. }
        cbn zeta; rewrite Hstep_eq.
        set (cand := eval_tm (scons rt (scons zp eta2)) (TmAppW2 (TmVar 1) (TmVar 0))).
        assert (Hwf_cand : wf_val cand TyW2 = true).
        { apply (eval_tm_wf [TyW2; TyW2] (TmAppW2 (TmVar 1) (TmVar 0)) TyW2 (scons rt (scons zp eta2))
                   (has_type_AppW2 [TyW2; TyW2] _ _ (T_Var [TyW2; TyW2] 1 TyW2 eq_refl eq_refl) (T_Var [TyW2; TyW2] 0 TyW2 eq_refl eq_refl))).
          intros [| [| [|i]]] a Ha; simpl in *; try discriminate; inversion Ha; subst; assumption. }
        pose proof (eval_AppW2_len zp rt eta2 Hwf_zp Hwfr) as Hlen_cand; fold cand in Hlen_cand.
        pose proof (val_size_TyW2_eq cand Hwf_cand) as Hsz_cand.
        pose proof (val_size_TyW2_eq u Hu) as Hszu; pose proof (val_size_TyW2_eq v Hv) as Hszv.
        assert (Hle : Nat.leb (val_size cand) B = true).
        { apply Nat.leb_le; rewrite Hsz_cand, Hlen_cand, Hlen_zp, Hlenr; nia. }
        rewrite Hle; split; [exact Hwf_cand | cbn [val_list_len]; rewrite Hlen_cand, Hlen_zp, Hlenr; lia]. }
  exact (proj2 (Hgen (val_depth u) u (Nat.le_refl _) Hu (Nat.le_refl _))).
Qed.

(* ========================================================================= *)
(** ** Part 7: Functorial Composition, Monotone [\mathsf{iter}] Unfolding, and Lemma 4.4 *)
(* ========================================================================= *)

(** *** Context-Bounded Substitution Identity Helpers for 0- and 1-Variable Combinators *)

Lemma has_type_subst_ext_on_ctx : forall G t s,
  has_type G t s ->
  forall sig1 sig2,
    (forall i a, nth_error G i = Some a -> sig1 i = sig2 i) ->
    tm_subst sig1 t = tm_subst sig2 t.
Proof.
  refine (proj1 (has_type_comb
    (fun G t s _ => forall sig1 sig2,
       (forall i a, nth_error G i = Some a -> sig1 i = sig2 i) ->
       tm_subst sig1 t = tm_subst sig2 t)
    (fun G alphas betas bs _ => forall sig1 sig2,
       (forall i a, nth_error G i = Some a -> sig1 i = sig2 i) ->
       map (tm_subst (up_tm sig1)) bs = map (tm_subst (up_tm sig2)) bs)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  - intros G x s _ Hnth sig1 sig2 Hsig; simpl; exact (Hsig x s Hnth).
  - intros G s r _ _ IHr sig1 sig2 Hsig; simpl; f_equal; apply IHr; exact Hsig.
  - intros; reflexivity.
  - intros G a b s1 s2 _ IHa _ IHb sig1 sig2 Hsig; simpl; f_equal; [apply IHa | apply IHb]; exact Hsig.
  - intros G p s1 s2 _ IHp sig1 sig2 Hsig; simpl; f_equal; apply IHp; exact Hsig.
  - intros G p s1 s2 _ IHp sig1 sig2 Hsig; simpl; f_equal; apply IHp; exact Hsig.
  - intros G s1 s2 a _ _ IHa sig1 sig2 Hsig; simpl; f_equal; apply IHa; exact Hsig.
  - intros G s1 s2 b _ _ IHb sig1 sig2 Hsig; simpl; f_equal; apply IHb; exact Hsig.
  - intros G r u v s1 s2 rho _ IHr _ IHu _ IHv sig1 sig2 Hsig; simpl; f_equal.
    + apply IHr; exact Hsig.
    + apply IHu; intros [|i] a Ha; simpl in *; [reflexivity | f_equal; eapply Hsig; exact Ha].
    + apply IHv; intros [|i] a Ha; simpl in *; [reflexivity | f_equal; eapply Hsig; exact Ha].
  - intros G F a _ _ IHa sig1 sig2 Hsig; simpl; f_equal; apply IHa; exact Hsig.
  - intros G F u _ IHu sig1 sig2 Hsig; simpl; f_equal; apply IHu; exact Hsig.
  - intros G K alphas betas v bs _ _ _ _ _ _ IHv _ IHbs sig1 sig2 Hsig; simpl; f_equal;
      [apply IHv | apply IHbs]; exact Hsig.
  - intros G a s _ IHa sig1 sig2 Hsig; simpl; f_equal; apply IHa; exact Hsig.
  - intros G m n _ IHm _ IHn sig1 sig2 Hsig; simpl; f_equal; [apply IHm | apply IHn]; exact Hsig.
  - intros G m n _ IHm _ IHn sig1 sig2 Hsig; simpl; f_equal; [apply IHm | apply IHn]; exact Hsig.
  - intros G F s tau u t0 b _ _ IHu _ IHt _ IHb sig1 sig2 Hsig; simpl; f_equal.
    + apply IHu; exact Hsig.
    + apply IHt; intros [|i] a Ha; simpl in *; [reflexivity | f_equal; eapply Hsig; exact Ha].
    + apply IHb; exact Hsig.
  - intros; reflexivity.
  - intros G a b s alphas betas bs _ IHs _ IHbs sig1 sig2 Hsig; simpl; f_equal.
    + apply IHs; intros [|i] a0 Ha; simpl in *; [reflexivity | f_equal; eapply Hsig; exact Ha].
    + apply IHbs; exact Hsig.
Qed.

Lemma has_type_subst_id_on_ctx : forall G t s,
  has_type G t s ->
  forall sig,
    (forall i a, nth_error G i = Some a -> sig i = TmVar i) ->
    tm_subst sig t = t.
Proof.
  intros G t s Ht sig Hsig.
  transitivity (tm_subst TmVar t); [eapply has_type_subst_ext_on_ctx; eauto | apply tm_subst_id].
Qed.

Lemma has_type_ren_id_on_ctx : forall G t s,
  has_type G t s ->
  forall xi,
    (forall i a, nth_error G i = Some a -> xi i = i) ->
    tm_ren xi t = t.
Proof.
  intros G t s Ht xi Hxi; rewrite tm_ren_as_subst.
  eapply has_type_subst_id_on_ctx; [exact Ht | intros i a Ha; simpl; f_equal; eauto].
Qed.

Lemma closed0_ren : forall c s xi,
  has_type [] c s ->
  tm_ren xi c = c.
Proof.
  intros c s xi Hc; eapply has_type_ren_id_on_ctx; [exact Hc | intros [|i] a Ha; discriminate].
Qed.

Lemma closed0_subst : forall c s sig,
  has_type [] c s ->
  tm_subst sig c = c.
Proof.
  intros c s sig Hc; eapply has_type_subst_id_on_ctx; [exact Hc | intros [|i] a Ha; discriminate].
Qed.

Lemma closed1_ren_up : forall A B e xi,
  has_type [A] e B ->
  tm_ren (up_ren xi) e = e.
Proof.
  intros A B e xi He; eapply has_type_ren_id_on_ctx; [exact He |].
  intros [| [|i]] a Ha; simpl in *; try reflexivity; discriminate.
Qed.

Lemma closed1_subst_up : forall A B e sig,
  has_type [A] e B ->
  tm_subst (up_tm sig) e = e.
Proof.
  intros A B e sig He; eapply has_type_subst_id_on_ctx; [exact He |].
  intros [| [|i]] a Ha; simpl in *; try reflexivity; discriminate.
Qed.

Lemma closed1_subst0_ren : forall A B e t xi,
  has_type [A] e B ->
  tm_ren xi (tm_subst0 t e) = tm_subst0 (tm_ren xi t) e.
Proof.
  intros A B e t xi He; unfold tm_subst0; rewrite tm_ren_subst.
  eapply has_type_subst_ext_on_ctx; [exact He |].
  intros [| [|i]] a Ha; simpl in *; try reflexivity; discriminate.
Qed.

Lemma closed1_subst0_subst : forall A B e t sig,
  has_type [A] e B ->
  tm_subst sig (tm_subst0 t e) = tm_subst0 (tm_subst sig t) e.
Proof.
  intros A B e t sig He; unfold tm_subst0; rewrite tm_subst_comp.
  eapply has_type_subst_ext_on_ctx; [exact He |].
  intros [| [|i]] a Ha; simpl in *; try reflexivity; discriminate.
Qed.

(** *** Functorial Composition Law [\mathsf{map}_K(\mathsf{map}_K(u; \vec{b}_1); \vec{b}_2) = \mathsf{map}_K(u; \vec{b}_2 \circ \vec{b}_1)] *)

Definition comp_br (b1 b2 : tm) : tm :=
  tm_subst (scons b1 (fun x => TmVar (S x))) b2.

Fixpoint comp_branches (bs1 bs2 : list tm) : list tm :=
  match bs1, bs2 with
  | b1 :: bs1', b2 :: bs2' => comp_br b1 b2 :: comp_branches bs1' bs2'
  | _, _ => []
  end.

Lemma comp_br_ren_up_S : forall b1 b2,
  tm_ren (up_ren S) (comp_br b1 b2) =
  comp_br (tm_ren (up_ren S) b1) (tm_ren (up_ren S) b2).
Proof.
  intros b1 b2; unfold comp_br; rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; intros [|k]; reflexivity.
Qed.

Lemma map_ren_up_S_comp_branches : forall bs1 bs2,
  map (tm_ren (up_ren S)) (comp_branches bs1 bs2) =
  comp_branches (map (tm_ren (up_ren S)) bs1) (map (tm_ren (up_ren S)) bs2).
Proof.
  induction bs1 as [|b1 bs1 IH]; intros [|b2 bs2]; simpl; auto.
  rewrite comp_br_ren_up_S, IH; reflexivity.
Qed.

Lemma tm_subst0_comp_br : forall u b1 b2,
  tm_subst0 u (comp_br b1 b2) = tm_subst0 (tm_subst0 u b1) b2.
Proof.
  intros u b1 b2; unfold tm_subst0, comp_br; rewrite tm_subst_comp.
  apply tm_subst_ext; intros [|k]; reflexivity.
Qed.

Lemma nth_error_comp_branches : forall bs1 bs2 j b1 b2,
  nth_error bs1 j = Some b1 ->
  nth_error bs2 j = Some b2 ->
  nth_error (comp_branches bs1 bs2) j = Some (comp_br b1 b2).
Proof.
  induction bs1 as [|x1 bs1 IH]; intros [|x2 bs2] [|j] b1 b2 E1 E2; simpl in *;
    try discriminate; [inversion E1; inversion E2; subst; reflexivity | eapply IH; eauto].
Qed.

Lemma has_type_comp_br : forall G a b c b1 b2,
  is_closed a = true ->
  has_type (a :: G) b1 b ->
  has_type (b :: G) b2 c ->
  has_type (a :: G) (comp_br b1 b2) c.
Proof.
  intros G a b c b1 b2 Ha Hb1 Hb2.
  pose proof (has_type_wf_ctx _ _ _ Hb1) as Hctx_a.
  eapply has_type_subst; [exact Hb2 | exact Hctx_a |].
  intros [|x] s Hs; simpl in *.
  - inversion Hs; subst; exact Hb1.
  - apply T_Var; [exact Hctx_a | exact Hs].
Qed.

Lemma has_type_comp_branches : forall G alphas betas gammas bs1 bs2,
  forallb is_closed alphas = true ->
  has_type_branches G alphas betas bs1 ->
  has_type_branches G betas gammas bs2 ->
  has_type_branches G alphas gammas (comp_branches bs1 bs2).
Proof.
  intros G alphas betas gammas bs1 bs2 Halp H1.
  revert Halp gammas bs2.
  induction H1 as [G | G a b b1 alphas betas bs1 Hb1 Hbs1 IH]; intros Halp gammas bs2 H2.
  - inversion H2; subst; simpl; apply TB_Nil.
  - simpl in Halp; apply andb_true_iff in Halp as [Ha Halp].
    inversion H2 as [| ? ? c b2 ? ? bs2' Hb2 Hbs2]; subst; simpl.
    apply TB_Cons; [eapply has_type_comp_br; eauto | apply IH; auto].
Qed.

Lemma has_type_branches_nth : forall G alphas betas bs j a b,
  has_type_branches G alphas betas bs ->
  nth_error alphas j = Some a ->
  nth_error betas j = Some b ->
  exists br, nth_error bs j = Some br /\ has_type (a :: G) br b.
Proof.
  intros G alphas betas bs j a b Hbs; revert j a b.
  induction Hbs as [G | G a0 b0 br0 alphas betas bs Hbr0 Hbs IH]; intros [|j] a b Ea Eb; simpl in *;
    try discriminate.
  - inversion Ea; inversion Eb; subst; exists br0; auto.
  - eapply IH; eauto.
Qed.

Lemma map_comp_nd : forall K G Delta alphas betas gammas bs1 bs2 u,
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  forallb is_closed gammas = true ->
  length alphas = length betas ->
  length betas = length gammas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas betas bs1 ->
  has_type_branches G betas gammas bs2 ->
  has_type G u (ty_inst alphas K) ->
  muIPV_nd G Delta
    (FmEq (ty_inst gammas K)
      (TmMap K (TmMap K u bs1) bs2)
      (TmMap K u (comp_branches bs1 bs2))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros G Delta alphas betas gammas bs1 bs2 u Hwf Halp Hbet Hgam Hlen1 Hlen2 HDel Hbs1 Hbs2 Hu.
  - (* TyZero *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    change (ty_inst alphas TyZero) with TyZero in Hu.
    change (ty_inst gammas TyZero) with TyZero.
    apply ND_BotE.
    + apply WF_Eq.
      * apply (T_Map G TyZero betas gammas (TmMap TyZero u bs1) bs2 Hctx eq_refl Hbet Hgam Hlen2
                 (T_Map G TyZero alphas betas u bs1 Hctx eq_refl Halp Hbet Hlen1 Hu Hbs1) Hbs2).
      * apply (T_Map G TyZero alphas gammas u _ Hctx eq_refl Halp Hgam ( eq_trans Hlen1 Hlen2 ) Hu Hbc).
    + apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u Hu)].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    change (ty_inst alphas TyOne) with TyOne in Hu.
    change (ty_inst gammas TyOne) with TyOne.
    assert (Hm1 : has_type G (TmMap TyOne u bs1) TyOne)
      by (apply (T_Map G TyOne alphas betas u bs1 Hctx eq_refl Halp Hbet Hlen1 Hu Hbs1)).
    assert (Hm2 : has_type G (TmMap TyOne (TmMap TyOne u bs1) bs2) TyOne)
      by (apply (T_Map G TyOne betas gammas _ bs2 Hctx eq_refl Hbet Hgam Hlen2 Hm1 Hbs2)).
    assert (Hmc : has_type G (TmMap TyOne u (comp_branches bs1 bs2)) TyOne)
      by (apply (T_Map G TyOne alphas gammas u _ Hctx eq_refl Halp Hgam (eq_trans Hlen1 Hlen2) Hu Hbc)).
    eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G _ Hm2)]
      | apply ipv_eq_sym; apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G _ Hmc)] ].
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    destruct (nth_error betas j) as [bj|] eqn:Ebj; [| apply nth_error_None in Ebj; lia].
    destruct (nth_error gammas j) as [cj|] eqn:Ecj; [| apply nth_error_None in Ecj; lia].
    destruct (has_type_branches_nth G alphas betas bs1 j aj bj Hbs1 Eaj Ebj) as [b1 [Eb1 Hb1]].
    destruct (has_type_branches_nth G betas gammas bs2 j bj cj Hbs2 Ebj Ecj) as [b2 [Eb2 Hb2]].
    pose proof (nth_error_comp_branches bs1 bs2 j b1 b2 Eb1 Eb2) as Ebc.
    assert (HinstA : ty_inst alphas (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (HinstB : ty_inst betas (TyVar j) = bj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Ebj; reflexivity).
    assert (HinstC : ty_inst gammas (TyVar j) = cj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Ecj; reflexivity).
    rewrite HinstA in Hu; rewrite HinstC.
    assert (Hd1 : muIPV_nd G Delta (FmEq bj (TmMap (TyVar j) u bs1) (tm_subst0 u b1)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas betas bs1 j aj bj b1 u Hctx Halp Hbet Hlen1 Hbs1 Eaj Ebj Eb1 Hu)]).
    assert (Hf2 : has_type (bj :: G) (TmMap (TyVar j) (TmVar 0) (map (tm_ren (up_ren S)) bs2)) cj).
    { rewrite <- HinstC.
      assert (HwfB : wf_ty (length betas) (TyVar j) = true) by (simpl; apply Nat.ltb_lt; lia).
      apply (T_Map (bj :: G) (TyVar j) betas gammas (TmVar 0) _);
        [ apply wf_ctx_cons; [exact (forallb_closed_nth _ _ _ Hbet Ebj) | exact Hctx]
        | exact HwfB | exact Hbet | exact Hgam | exact Hlen2
        | rewrite HinstB; apply T_Var; [apply wf_ctx_cons; [exact (forallb_closed_nth _ _ _ Hbet Ebj) | exact Hctx] | reflexivity]
        | apply has_type_branches_weaken; [exact Hctx | exact (forallb_closed_nth _ _ _ Hbet Ebj) | exact Hbet | exact Hbs2] ]. }
    pose proof (ipv_eq_cong G Delta bj cj _ _ _ Hf2 Hd1) as Hc2.
    assert (Hsub_m : forall w,
      tm_subst0 w (TmMap (TyVar j) (TmVar 0) (map (tm_ren (up_ren S)) bs2)) = TmMap (TyVar j) w bs2).
    { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs2); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    rewrite !Hsub_m in Hc2.
    assert (Hu1 : has_type G (tm_subst0 u b1) bj) by (eapply has_type_subst0_tm; [exact Hb1 | exact Hu]).
    assert (Hd2 : muIPV_nd G Delta (FmEq cj (TmMap (TyVar j) (tm_subst0 u b1) bs2) (tm_subst0 (tm_subst0 u b1) b2)))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G betas gammas bs2 j bj cj b2 _ Hctx Hbet Hgam Hlen2 Hbs2 Ebj Ecj Eb2 Hu1)]).
    assert (Hdc : muIPV_nd G Delta (FmEq cj (TmMap (TyVar j) u (comp_branches bs1 bs2)) (tm_subst0 u (comp_br b1 b2))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas gammas _ j aj cj _ u Hctx Halp Hgam (eq_trans Hlen1 Hlen2) Hbc Eaj Ecj Ebc Hu)]).
    rewrite tm_subst0_comp_br in Hdc.
    eapply ipv_eq_trans; [exact Hc2 | eapply ipv_eq_trans; [exact Hd2 | apply ipv_eq_sym; exact Hdc]].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    assert (HwfB1 : wf_ty (length betas) K1 = true) by (rewrite <- Hlen1; exact Hwf1).
    assert (HwfB2 : wf_ty (length betas) K2 = true) by (rewrite <- Hlen1; exact Hwf2).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sB1 := ty_inst betas K1);  set (sB2 := ty_inst betas K2).
    set (sC1 := ty_inst gammas K1); set (sC2 := ty_inst gammas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsB1 : is_closed sB1 = true) by (apply is_closed_inst; auto).
    assert (HsB2 : is_closed sB2 = true) by (apply is_closed_inst; auto).
    assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [rewrite <- Hlen2; exact HwfB1 | exact Hgam]).
    assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [rewrite <- Hlen2; exact HwfB2 | exact Hgam]).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu.
    change (ty_inst gammas (TySum K1 K2)) with (TySum sC1 sC2).
    set (Goal := FmEq (TySum sC1 sC2)
                   (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) u bs1) bs2)
                   (TmMap (TySum K1 K2) u (comp_branches bs1 bs2))).
    assert (HwGoal : wf_fm G Goal).
    { apply WF_Eq.
      - change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map G (TySum K1 K2) betas gammas (TmMap (TySum K1 K2) u bs1) bs2 Hctx
                 ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2
                 (T_Map G (TySum K1 K2) alphas betas u bs1 Hctx
                    ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hbet Hlen1 Hu Hbs1) Hbs2).
      - change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map G (TySum K1 K2) alphas gammas u _ Hctx
                 ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hgam (eq_trans Hlen1 Hlen2) Hu Hbc). }
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hsub_m : forall bs' w,
      tm_subst0 w (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
      TmMap (TySum K1 K2) w bs').
    { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sA1 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sA1 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu
                (ND_Hyp _ _ G (ExL :: Delta) ExL Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
      set (G1 := sA1 :: G).
      set (D1 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv1 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs1' := map (tm_ren (up_ren S)) bs1).
      set (bs2' := map (tm_ren (up_ren S)) bs2).
      set (bc'  := comp_branches bs1' bs2').
      assert (Hbs1' : has_type_branches G1 alphas betas bs1') by (apply has_type_branches_weaken; auto).
      assert (Hbs2' : has_type_branches G1 betas gammas bs2') by (apply has_type_branches_weaken; auto).
      assert (Hbc'  : has_type_branches G1 alphas gammas bc') by (eapply has_type_comp_branches; eauto).
      change (fm_shift Goal)
        with (FmEq (TySum sC1 sC2)
                (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (tm_shift u) bs1') bs2')
                (TmMap (TySum K1 K2) (tm_shift u) (map (tm_ren (up_ren S)) (comp_branches bs1 bs2)))).
      rewrite map_ren_up_S_comp_branches; fold bs1' bs2' bc'.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_12 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                                             (map (tm_ren (up_ren S)) bs2')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) betas gammas _ _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2).
        - apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
                   ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hbet Hlen1
                   (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                   (has_type_branches_weaken G1 (TySum sA1 sA2) alphas betas bs1' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs1')).
        - exact (has_type_branches_weaken G1 (TySum sA1 sA2) betas gammas bs2' ltac:(solve_ctx) ltac:(solve_closed) Hbet Hbs2'). }
      assert (Hf_c : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bc')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas gammas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hgam (eq_trans Hlen1 Hlen2)
                 (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sA1 sA2) alphas gammas bc' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbc')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sC1 sC2) _ _ _ Hf_12 Heq_u) as Hc12.
      assert (Hsub_12 : forall w,
        tm_subst0 w (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                                         (map (tm_ren (up_ren S)) bs2')) =
        TmMap (TySum K1 K2) (TmMap (TySum K1 K2) w bs1') bs2').
      { intro w; change (tm_subst0 w (TmMap (TySum K1 K2)
                           (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                           (map (tm_ren (up_ren S)) bs2')))
          with (TmMap (TySum K1 K2)
                  (tm_subst0 w (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1')))
                  (map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs2'))).
        rewrite Hsub_m; f_equal; rewrite map_map; transitivity (map (fun x => x) bs2'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
          [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hsub_12 in Hc12.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sC1 sC2) _ _ _ Hf_c Heq_u) as Hcc; rewrite !Hsub_m in Hcc.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bs1')
                          (TmInl sB1 sB2 (TmMap K1 (TmVar 0) bs1'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas betas bs1' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen1 Hbs1' Hv1)]).
      assert (Hf_outer : has_type (TySum sB1 sB2 :: G1)
                           (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sB1 sB2 :: G1) (TySum K1 K2) betas gammas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2
                 (T_Var (TySum sB1 sB2 :: G1) 0 (TySum sB1 sB2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sB1 sB2) betas gammas bs2' ltac:(solve_ctx) ltac:(solve_closed) Hbet Hbs2')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sB1 sB2) (TySum sC1 sC2) _ _ _ Hf_outer Hd5_1) as Hco; rewrite !Hsub_m in Hco.
      assert (Hm1_v1 : has_type G1 (TmMap K1 (TmVar 0) bs1') sB1)
        by (apply (T_Map G1 K1 alphas betas (TmVar 0) bs1' ltac:(solve_ctx) Hwf1 Halp Hbet Hlen1 Hv1 Hbs1')).
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq (TySum sC1 sC2)
                          (TmMap (TySum K1 K2) (TmInl sB1 sB2 (TmMap K1 (TmVar 0) bs1')) bs2')
                          (TmInl sC1 sC2 (TmMap K1 (TmMap K1 (TmVar 0) bs1') bs2'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 betas gammas bs2' _ ltac:(solve_ctx) HwfB1 HwfB2 Hbet Hgam Hlen2 Hbs2' Hm1_v1)]).
      assert (Hd5_c : muIPV_nd G1 D1
                        (FmEq (TySum sC1 sC2)
                          (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) bc')
                          (TmInl sC1 sC2 (TmMap K1 (TmVar 0) bc'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 alphas gammas bc' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hgam (eq_trans Hlen1 Hlen2) Hbc' Hv1)]).
      pose proof (IH1 G1 D1 alphas betas gammas bs1' bs2' (TmVar 0) Hwf1 Halp Hbet Hgam Hlen1 Hlen2 HD1 Hbs1' Hbs2' Hv1) as HIH1.
      assert (Hf_inl : has_type (sC1 :: G1) (TmInl sC1 sC2 (TmVar 0)) (TySum sC1 sC2))
        by (apply T_Inl; [exact HsC2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sC1 (TySum sC1 sC2) _ _ _ Hf_inl HIH1) as Hinl_eq; unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
      eapply ipv_eq_trans; [exact Hc12 |].
      eapply ipv_eq_trans; [exact Hco |].
      eapply ipv_eq_trans; [exact Hd5_2 |].
      eapply ipv_eq_trans; [exact Hinl_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcc | exact Hd5_c].
    + set (ExR := FmBExistsSub sA2 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sA2 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu
                (ND_Hyp _ _ G (ExR :: Delta) ExR Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
      set (G1 := sA2 :: G).
      set (D1 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv2 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs1' := map (tm_ren (up_ren S)) bs1).
      set (bs2' := map (tm_ren (up_ren S)) bs2).
      set (bc'  := comp_branches bs1' bs2').
      assert (Hbs1' : has_type_branches G1 alphas betas bs1') by (apply has_type_branches_weaken; auto).
      assert (Hbs2' : has_type_branches G1 betas gammas bs2') by (apply has_type_branches_weaken; auto).
      assert (Hbc'  : has_type_branches G1 alphas gammas bc') by (eapply has_type_comp_branches; eauto).
      change (fm_shift Goal)
        with (FmEq (TySum sC1 sC2)
                (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (tm_shift u) bs1') bs2')
                (TmMap (TySum K1 K2) (tm_shift u) (map (tm_ren (up_ren S)) (comp_branches bs1 bs2)))).
      rewrite map_ren_up_S_comp_branches; fold bs1' bs2' bc'.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_12 : has_type (TySum sA1 sA2 :: G1)
                        (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                                             (map (tm_ren (up_ren S)) bs2')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) betas gammas _ _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2).
        - apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
                   ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hbet Hlen1
                   (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                   (has_type_branches_weaken G1 (TySum sA1 sA2) alphas betas bs1' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs1')).
        - exact (has_type_branches_weaken G1 (TySum sA1 sA2) betas gammas bs2' ltac:(solve_ctx) ltac:(solve_closed) Hbet Hbs2'). }
      assert (Hf_c : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bc')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) alphas gammas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hgam (eq_trans Hlen1 Hlen2)
                 (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sA1 sA2) alphas gammas bc' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbc')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sC1 sC2) _ _ _ Hf_12 Heq_u) as Hc12.
      assert (Hsub_12 : forall w,
        tm_subst0 w (TmMap (TySum K1 K2) (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                                         (map (tm_ren (up_ren S)) bs2')) =
        TmMap (TySum K1 K2) (TmMap (TySum K1 K2) w bs1') bs2').
      { intro w; change (tm_subst0 w (TmMap (TySum K1 K2)
                           (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1'))
                           (map (tm_ren (up_ren S)) bs2')))
          with (TmMap (TySum K1 K2)
                  (tm_subst0 w (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1')))
                  (map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs2'))).
        rewrite Hsub_m; f_equal; rewrite map_map; transitivity (map (fun x => x) bs2'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
          [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hsub_12 in Hc12.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sC1 sC2) _ _ _ Hf_c Heq_u) as Hcc; rewrite !Hsub_m in Hcc.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bs1')
                          (TmInr sB1 sB2 (TmMap K2 (TmVar 0) bs1'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas betas bs1' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hbet Hlen1 Hbs1' Hv2)]).
      assert (Hf_outer : has_type (TySum sB1 sB2 :: G1)
                           (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2')) (TySum sC1 sC2)).
      { change (TySum sC1 sC2) with (ty_inst gammas (TySum K1 K2)).
        apply (T_Map (TySum sB1 sB2 :: G1) (TySum K1 K2) betas gammas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2
                 (T_Var (TySum sB1 sB2 :: G1) 0 (TySum sB1 sB2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sB1 sB2) betas gammas bs2' ltac:(solve_ctx) ltac:(solve_closed) Hbet Hbs2')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sB1 sB2) (TySum sC1 sC2) _ _ _ Hf_outer Hd5_1) as Hco; rewrite !Hsub_m in Hco.
      assert (Hm1_v2 : has_type G1 (TmMap K2 (TmVar 0) bs1') sB2)
        by (apply (T_Map G1 K2 alphas betas (TmVar 0) bs1' ltac:(solve_ctx) Hwf2 Halp Hbet Hlen1 Hv2 Hbs1')).
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq (TySum sC1 sC2)
                          (TmMap (TySum K1 K2) (TmInr sB1 sB2 (TmMap K2 (TmVar 0) bs1')) bs2')
                          (TmInr sC1 sC2 (TmMap K2 (TmMap K2 (TmVar 0) bs1') bs2'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 betas gammas bs2' _ ltac:(solve_ctx) HwfB1 HwfB2 Hbet Hgam Hlen2 Hbs2' Hm1_v2)]).
      assert (Hd5_c : muIPV_nd G1 D1
                        (FmEq (TySum sC1 sC2)
                          (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) bc')
                          (TmInr sC1 sC2 (TmMap K2 (TmVar 0) bc'))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 alphas gammas bc' (TmVar 0) ltac:(solve_ctx) Hwf1 Hwf2 Halp Hgam (eq_trans Hlen1 Hlen2) Hbc' Hv2)]).
      pose proof (IH2 G1 D1 alphas betas gammas bs1' bs2' (TmVar 0) Hwf2 Halp Hbet Hgam Hlen1 Hlen2 HD1 Hbs1' Hbs2' Hv2) as HIH2.
      assert (Hf_inr : has_type (sC2 :: G1) (TmInr sC1 sC2 (TmVar 0)) (TySum sC1 sC2))
        by (apply T_Inr; [exact HsC1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sC2 (TySum sC1 sC2) _ _ _ Hf_inr HIH2) as Hinr_eq; unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
      eapply ipv_eq_trans; [exact Hc12 |].
      eapply ipv_eq_trans; [exact Hco |].
      eapply ipv_eq_trans; [exact Hd5_2 |].
      eapply ipv_eq_trans; [exact Hinr_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcc | exact Hd5_c].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    assert (HwfB1 : wf_ty (length betas) K1 = true) by (rewrite <- Hlen1; exact Hwf1).
    assert (HwfB2 : wf_ty (length betas) K2 = true) by (rewrite <- Hlen1; exact Hwf2).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sB1 := ty_inst betas K1);  set (sB2 := ty_inst betas K2).
    set (sC1 := ty_inst gammas K1); set (sC2 := ty_inst gammas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsB1 : is_closed sB1 = true) by (apply is_closed_inst; auto).
    assert (HsB2 : is_closed sB2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu.
    change (ty_inst gammas (TyProd K1 K2)) with (TyProd sC1 sC2).
    assert (Hu1 : has_type G (TmFst u) sA1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sA2) by (eapply T_Snd; exact Hu).
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hsub_m : forall bs' w,
      tm_subst0 w (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
      TmMap (TyProd K1 K2) w bs').
    { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hf1 : has_type (TyProd sA1 sA2 :: G)
                    (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs1)) (TyProd sB1 sB2)).
    { change (TyProd sB1 sB2) with (ty_inst betas (TyProd K1 K2)).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
               ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hbet Hlen1
               (T_Var (TyProd sA1 sA2 :: G) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl)
               (has_type_branches_weaken G (TyProd sA1 sA2) alphas betas bs1 Hctx ltac:(solve_closed) Halp Hbs1)). }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sB1 sB2) _ _ _ Hf1 Heta) as Hc1; rewrite !Hsub_m in Hc1.
    assert (Hd5_1 : muIPV_nd G Delta
                      (FmEq (TyProd sB1 sB2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs1)
                        (TmPair (TmMap K1 (TmFst u) bs1) (TmMap K2 (TmSnd u) bs1))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 alphas betas bs1 (TmFst u) (TmSnd u) Hctx Hwf1 Hwf2 Halp Hbet Hlen1 Hbs1 Hu1 Hu2)]).
    assert (Hf2 : has_type (TyProd sB1 sB2 :: G)
                    (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs2)) (TyProd sC1 sC2)).
    { change (TyProd sC1 sC2) with (ty_inst gammas (TyProd K1 K2)).
      apply (T_Map (TyProd sB1 sB2 :: G) (TyProd K1 K2) betas gammas (TmVar 0) _ ltac:(solve_ctx)
               ltac:(simpl; rewrite HwfB1, HwfB2; reflexivity) Hbet Hgam Hlen2
               (T_Var (TyProd sB1 sB2 :: G) 0 (TyProd sB1 sB2) ltac:(solve_ctx) eq_refl)
               (has_type_branches_weaken G (TyProd sB1 sB2) betas gammas bs2 Hctx ltac:(solve_closed) Hbet Hbs2)). }
    pose proof (ipv_eq_cong G Delta (TyProd sB1 sB2) (TyProd sC1 sC2) _ _ _ Hf2 (ipv_eq_trans _ _ _ _ _ _ Hc1 Hd5_1)) as Hc12;
      rewrite !Hsub_m in Hc12.
    assert (Hm1_1 : has_type G (TmMap K1 (TmFst u) bs1) sB1)
      by (apply (T_Map G K1 alphas betas (TmFst u) bs1 Hctx Hwf1 Halp Hbet Hlen1 Hu1 Hbs1)).
    assert (Hm1_2 : has_type G (TmMap K2 (TmSnd u) bs1) sB2)
      by (apply (T_Map G K2 alphas betas (TmSnd u) bs1 Hctx Hwf2 Halp Hbet Hlen1 Hu2 Hbs1)).
    assert (Hd5_2 : muIPV_nd G Delta
                      (FmEq (TyProd sC1 sC2)
                        (TmMap (TyProd K1 K2) (TmPair (TmMap K1 (TmFst u) bs1) (TmMap K2 (TmSnd u) bs1)) bs2)
                        (TmPair (TmMap K1 (TmMap K1 (TmFst u) bs1) bs2) (TmMap K2 (TmMap K2 (TmSnd u) bs1) bs2))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 betas gammas bs2 _ _ Hctx HwfB1 HwfB2 Hbet Hgam Hlen2 Hbs2 Hm1_1 Hm1_2)]).
    assert (Hfc : has_type (TyProd sA1 sA2 :: G)
                    (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) (comp_branches bs1 bs2))) (TyProd sC1 sC2)).
    { change (TyProd sC1 sC2) with (ty_inst gammas (TyProd K1 K2)).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) alphas gammas (TmVar 0) _ ltac:(solve_ctx)
               ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity) Halp Hgam (eq_trans Hlen1 Hlen2)
               (T_Var (TyProd sA1 sA2 :: G) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl)
               (has_type_branches_weaken G (TyProd sA1 sA2) alphas gammas _ Hctx ltac:(solve_closed) Halp Hbc)). }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sC1 sC2) _ _ _ Hfc Heta) as Hcc; rewrite !Hsub_m in Hcc.
    assert (Hd5_c : muIPV_nd G Delta
                      (FmEq (TyProd sC1 sC2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) (comp_branches bs1 bs2))
                        (TmPair (TmMap K1 (TmFst u) (comp_branches bs1 bs2)) (TmMap K2 (TmSnd u) (comp_branches bs1 bs2)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 alphas gammas _ (TmFst u) (TmSnd u) Hctx Hwf1 Hwf2 Halp Hgam (eq_trans Hlen1 Hlen2) Hbc Hu1 Hu2)]).
    pose proof (IH1 G Delta alphas betas gammas bs1 bs2 (TmFst u) Hwf1 Halp Hbet Hgam Hlen1 Hlen2 HDel Hbs1 Hbs2 Hu1) as HIH1.
    pose proof (IH2 G Delta alphas betas gammas bs1 bs2 (TmSnd u) Hwf2 Halp Hbet Hgam Hlen1 Hlen2 HDel Hbs1 Hbs2 Hu2) as HIH2.
    eapply ipv_eq_trans; [exact Hc12 |].
    eapply ipv_eq_trans; [exact Hd5_2 |].
    eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact HIH1 | exact HIH2] |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcc | exact Hd5_c].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_comp_branches G alphas betas gammas bs1 bs2 Halp Hbs1 Hbs2) as Hbc.
    simpl in Hwf.
    assert (HwfB : wf_ty (S (length betas)) H = true) by (rewrite <- Hlen1; exact Hwf).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (F_B := ty_subst (up_ty (list_ty_subst betas)) H).
    set (F_C := ty_subst (up_ty (list_ty_subst gammas)) H).
    set (muA := TyMu F_A); set (muB := TyMu F_B); set (muC := TyMu F_C).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    assert (HcMuB : is_closed muB = true)
      by (change muB with (ty_inst betas (TyMu H)); apply is_closed_inst; [simpl; exact HwfB | exact Hbet]).
    assert (HcMuC : is_closed muC = true)
      by (change muC with (ty_inst gammas (TyMu H)); apply is_closed_inst; [simpl; rewrite <- Hlen2; exact HwfB | exact Hgam]).
    change (ty_inst alphas (TyMu H)) with muA in Hu.
    change (ty_inst gammas (TyMu H)) with muC.
    set (bs1_1 := map (tm_ren (up_ren S)) bs1).
    set (bs2_1 := map (tm_ren (up_ren S)) bs2).
    set (bc_1  := comp_branches bs1_1 bs2_1).
    assert (Hbs1_1 : has_type_branches (muA :: G) alphas betas bs1_1)
      by (apply has_type_branches_weaken; auto).
    assert (Hbs2_1 : has_type_branches (muA :: G) betas gammas bs2_1)
      by (apply has_type_branches_weaken; auto).
    assert (Hbc_1  : has_type_branches (muA :: G) alphas gammas bc_1)
      by (eapply has_type_comp_branches; eauto).
    set (phi := FmEq muC (TmMap (TyMu H) (TmMap (TyMu H) (TmVar 0) bs1_1) bs2_1)
                         (TmMap (TyMu H) (TmVar 0) bc_1)).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_Eq.
      - change muC with (ty_inst gammas (TyMu H)).
        apply (T_Map (muA :: G) (TyMu H) betas gammas _ bs2_1 ltac:(solve_ctx) HwfB Hbet Hgam Hlen2
                 (T_Map (muA :: G) (TyMu H) alphas betas (TmVar 0) bs1_1 ltac:(solve_ctx) Hwf Halp Hbet Hlen1
                    (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs1_1) Hbs2_1).
      - change muC with (ty_inst gammas (TyMu H)).
        apply (T_Map (muA :: G) (TyMu H) alphas gammas (TmVar 0) bc_1 ltac:(solve_ctx) Hwf Halp Hgam
                 (eq_trans Hlen1 Hlen2) (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbc_1). }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_Eq _ _ _))]).
    assert (Hsub_m : forall bs' w,
      tm_subst0 w (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs')) =
      TmMap (TyMu H) w bs').
    { intros bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hall : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hy : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hy).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hy | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (HIH : muIPV_nd G1 D1 IH_ante)
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hy)]).
      assert (Hf_m1 : has_type (muA :: G1) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1)) muB).
      { change muB with (ty_inst betas (TyMu H)).
        apply (T_Map (muA :: G1) (TyMu H) alphas betas (TmVar 0) _ ltac:(solve_ctx) Hwf Halp Hbet Hlen1
                 (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 muA alphas betas bs1_1 ltac:(solve_ctx) HcMuA Halp Hbs1_1)). }
      pose proof (ipv_eq_cong G1 D1 muA muB _ _ _ Hf_m1 (ipv_eq_sym _ _ _ _ _ Heta)) as Hc1; rewrite !Hsub_m in Hc1.
      assert (Hd5_1 : muIPV_nd G1 D1
                        (FmEq muB
                          (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) bs1_1)
                          (TmIn F_B (TmMap H (TmOut (TmVar 0))
                            (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1) :: bs1_1)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H alphas betas bs1_1 (TmOut (TmVar 0)) ltac:(solve_ctx) Hwf Halp Hbet Hlen1 Hbs1_1 Hout)]).
      assert (Hf_m2 : has_type (muB :: G1) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs2_1)) muC).
      { change muC with (ty_inst gammas (TyMu H)).
        apply (T_Map (muB :: G1) (TyMu H) betas gammas (TmVar 0) _ ltac:(solve_ctx) HwfB Hbet Hgam Hlen2
                 (T_Var (muB :: G1) 0 muB ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 muB betas gammas bs2_1 ltac:(solve_ctx) HcMuB Hbet Hbs2_1)). }
      pose proof (ipv_eq_cong G1 D1 muB muC _ _ _ Hf_m2 (ipv_eq_trans _ _ _ _ _ _ Hc1 Hd5_1)) as Hc12;
        rewrite !Hsub_m in Hc12.
      set (M1 := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1_1)).
      set (M2 := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs2_1)).
      set (Mc := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bc_1)).
      assert (HM1 : has_type (muA :: G1) M1 muB) by exact Hf_m1.
      assert (HM2 : has_type (muB :: G1) M2 muC) by exact Hf_m2.
      assert (HMc : has_type (muA :: G1) Mc muC).
      { change muC with (ty_inst gammas (TyMu H)).
        apply (T_Map (muA :: G1) (TyMu H) alphas gammas (TmVar 0) _ ltac:(solve_ctx) Hwf Halp Hgam
                 (eq_trans Hlen1 Hlen2) (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 muA alphas gammas bc_1 ltac:(solve_ctx) HcMuA Halp Hbc_1)). }
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      pose proof (unfold_mu_cons_ty_inst betas H HwfB Hbet) as HunfB;
        change (ty_inst betas (TyMu H)) with muB in HunfB; fold F_B in HunfB.
      pose proof (unfold_mu_cons_ty_inst gammas H ltac:(rewrite <- Hlen2; exact HwfB) Hgam) as HunfC;
        change (ty_inst gammas (TyMu H)) with muC in HunfC; fold F_C in HunfC.
      assert (Hm1_out : has_type G1 (TmMap H (TmOut (TmVar 0)) (M1 :: bs1_1)) (unfold_mu F_B)).
      { rewrite HunfB; apply (T_Map G1 H (muA :: alphas) (muB :: betas) (TmOut (TmVar 0)) (M1 :: bs1_1)
                 ltac:(solve_ctx) Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                 ltac:(simpl; rewrite HcMuB, Hbet; reflexivity) ltac:(simpl; lia)
                 ltac:(rewrite <- HunfA; exact Hout) (TB_Cons G1 muA muB M1 alphas betas bs1_1 HM1 Hbs1_1)). }
      assert (Hd5_2 : muIPV_nd G1 D1
                        (FmEq muC
                          (TmMap (TyMu H) (TmIn F_B (TmMap H (TmOut (TmVar 0)) (M1 :: bs1_1))) bs2_1)
                          (TmIn F_C (TmMap H (TmMap H (TmOut (TmVar 0)) (M1 :: bs1_1)) (M2 :: bs2_1)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H betas gammas bs2_1 _ ltac:(solve_ctx) HwfB Hbet Hgam Hlen2 Hbs2_1 Hm1_out)]).
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      pose proof (IHH G1 D1 (muA :: alphas) (muB :: betas) (muC :: gammas) (M1 :: bs1_1) (M2 :: bs2_1) (TmOut (TmVar 0))
                    Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                    ltac:(simpl; rewrite HcMuB, Hbet; reflexivity)
                    ltac:(simpl; rewrite HcMuC, Hgam; reflexivity)
                    ltac:(simpl; lia) ltac:(simpl; lia) HD1
                    (TB_Cons G1 muA muB M1 alphas betas bs1_1 HM1 Hbs1_1)
                    (TB_Cons G1 muB muC M2 betas gammas bs2_1 HM2 Hbs2_1) Hout') as HIH_H.
      cbn [comp_branches] in HIH_H; fold bc_1 in HIH_H.
      assert (Hext : muIPV_nd G1 D1
                       (FmEq (ty_inst (muC :: gammas) H)
                         (TmMap H (TmOut (TmVar 0)) (comp_br M1 M2 :: bc_1))
                         (TmMap H (TmOut (TmVar 0)) (Mc :: bc_1)))).
      { apply (map_ext_nd H G1 D1 (muA :: alphas) (muC :: gammas) (comp_br M1 M2 :: bc_1) (Mc :: bc_1) (TmOut (TmVar 0))
                 Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                 ltac:(simpl; rewrite HcMuC, Hgam; reflexivity)
                 ltac:(simpl; lia) HD1
                 (TB_Cons G1 muA muC _ alphas gammas bc_1 (has_type_comp_br G1 muA muB muC M1 M2 HcMuA HM1 HM2) Hbc_1)
                 (TB_Cons G1 muA muC Mc alphas gammas bc_1 HMc Hbc_1) Hout').
        intros [|j] aj cj b_l b_r Eaj Ecj Ebl Ebr; simpl in *.
        - inversion Eaj; inversion Ecj; inversion Ebl; inversion Ebr; subst.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (ty_inst (muA :: alphas) H) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact HcMuA | exact Hout']]
              | apply Forall_map_fm_shift; [exact HcMuA | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          assert (Hz : has_type G2 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
          assert (Hz_sub : muIPV_nd G2 D2 (FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))))
            by (rewrite HunfA; apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        Hz (has_type_weaken _ _ _ _ HcMuA Hout) HIH_w Hz_sub) as Hinst_z.
          rewrite fm_subst0_Var0_up_ren_S in Hinst_z.
          assert (Heq_fm : fm_ren (up_ren S) phi = FmEq muC (comp_br M1 M2) Mc).
          { unfold phi, M1, M2, Mc, bc_1, bs1_1, bs2_1, comp_br.
            rewrite <- !map_ren_up_S_comp_branches.
            cbn [fm_ren tm_ren up_ren scons].
            rewrite !map_up_up_S_eq; f_equal.
            change (tm_subst (scons (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs1)))
                                    (fun x => TmVar (S x)))
                             (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs2))))
              with (TmMap (TyMu H) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs1)))
                      (map (tm_subst (up_tm (scons (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs1)))
                                                   (fun x => TmVar (S x)))))
                           (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs2)))).
            f_equal; symmetry; rewrite !map_map; apply map_ext; intro b; rewrite !tm_subst_ren, !tm_ren_comp.
            unfold tm_ren; rewrite !tm_ren_as_subst; apply tm_subst_ext; intros [|k]; reflexivity. }
          rewrite Heq_fm in Hinst_z; exact Hinst_z.
        - assert (Ebc : nth_error bc_1 j = Some b_r) by exact Ebr.
          rewrite Ebc in Ebl; inversion Ebl; subst.
          destruct (has_type_branches_nth G1 alphas gammas bc_1 j aj cj Hbc_1 Eaj Ecj) as [br [Ebr' Hbr']].
          rewrite Ebc in Ebr'; inversion Ebr'; subst.
          set (G2 := aj :: G1).
          set (D2 := FmSub aj (ty_inst (muA :: alphas) H) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact Haj | exact Hout']]
              | apply Forall_map_fm_shift; [exact Haj | exact HD1] ]. }
          apply ND_EqI; [exact HD2 | exact Hbr']. }
      pose proof (ipv_eq_cong G1 D1 muA muC _ _ _ HMc (ipv_eq_sym _ _ _ _ _ Heta)) as Hcc; unfold Mc in Hcc; rewrite !Hsub_m in Hcc.
      assert (Hd5_c : muIPV_nd G1 D1
                        (FmEq muC
                          (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) bc_1)
                          (TmIn F_C (TmMap H (TmOut (TmVar 0)) (Mc :: bc_1)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H alphas gammas bc_1 (TmOut (TmVar 0)) ltac:(solve_ctx) Hwf Halp Hgam (eq_trans Hlen1 Hlen2) Hbc_1 Hout)]).
      assert (Hf_inC : has_type (unfold_mu F_C :: G1) (TmIn F_C (TmVar 0)) muC)
        by (apply T_In; [exact HcMuC | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuC | solve_ctx] | reflexivity]]).
      assert (Hmid : muIPV_nd G1 D1
                       (FmEq (unfold_mu F_C)
                         (TmMap H (TmMap H (TmOut (TmVar 0)) (M1 :: bs1_1)) (M2 :: bs2_1))
                         (TmMap H (TmOut (TmVar 0)) (Mc :: bc_1))))
        by (rewrite HunfC; eapply ipv_eq_trans; [exact HIH_H | exact Hext]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_C) muC _ _ _ Hf_inC Hmid) as Hin_eq; unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      eapply ipv_eq_trans; [exact Hc12 |].
      eapply ipv_eq_trans; [exact Hd5_2 |].
      eapply ipv_eq_trans; [exact Hin_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcc | exact Hd5_c]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    assert (Heq_res : fm_subst0 u phi =
      FmEq muC (TmMap (TyMu H) (TmMap (TyMu H) u bs1) bs2)
               (TmMap (TyMu H) u (comp_branches bs1 bs2))).
    { unfold phi, bc_1, bs1_1, bs2_1, fm_subst0.
      rewrite <- map_ren_up_S_comp_branches.
      change (fm_subst (scons u TmVar)
                (FmEq muC (TmMap (TyMu H) (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1))
                                          (map (tm_ren (up_ren S)) bs2))
                          (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (comp_branches bs1 bs2)))))
        with (FmEq muC
                (TmMap (TyMu H)
                  (tm_subst0 u (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)))
                  (map (tm_subst (up_tm (scons u TmVar))) (map (tm_ren (up_ren S)) bs2)))
                (tm_subst0 u (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (comp_branches bs1 bs2))))).
      rewrite !Hsub_m; do 2 f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs2); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    rewrite Heq_res in Hres; exact Hres.
Qed.

(** *** Partial Type-Substitution Law for [\mathsf{map}] and Monotone-Bound [\mathsf{iter}] Unfolding *)

Fixpoint iter_up_ty (m : nat) (sig : nat -> ty) : nat -> ty :=
  match m with
  | 0 => sig
  | S m' => up_ty (iter_up_ty m' sig)
  end.

Lemma iter_up_ty_closed_lt : forall m cs i,
  i < m ->
  iter_up_ty m (list_ty_subst cs) i = TyVar i.
Proof.
  induction m as [|m IH]; intros cs [|i] Hi; simpl in *; try lia; [reflexivity |].
  rewrite (IH cs i ltac:(lia)); reflexivity.
Qed.

Lemma iter_up_ty_closed_ge : forall m cs i,
  forallb is_closed cs = true ->
  m <= i ->
  i < m + length cs ->
  exists c,
    nth_error cs (i - m) = Some c /\
    is_closed c = true /\
    iter_up_ty m (list_ty_subst cs) i = c.
Proof.
  induction m as [|m IH]; intros cs i Hcs Hge Hlt.
  - replace (i - 0) with i by lia; simpl in *.
    destruct (nth_error cs i) as [c|] eqn:Ec; [| apply nth_error_None in Ec; lia].
    exists c; split; [reflexivity | split; [exact (forallb_closed_nth _ _ _ Hcs Ec) |]].
    unfold list_ty_subst; rewrite Ec; reflexivity.
  - destruct i as [|i']; [lia |].
    replace (S i' - S m) with (i' - m) by lia.
    destruct (IH cs i' Hcs ltac:(lia) ltac:(simpl in Hlt; lia)) as [c [Ec [Hcc Heq]]].
    exists c; split; [exact Ec | split; [exact Hcc |]].
    simpl; rewrite Heq; unfold ty_shift; apply ty_ren_closed; exact Hcc.
Qed.

Lemma wf_ty_iter_up_closed : forall K m cs,
  forallb is_closed cs = true ->
  wf_ty (m + length cs) K = true ->
  wf_ty m (ty_subst (iter_up_ty m (list_ty_subst cs)) K) = true.
Proof.
  intros K m cs Hcs Hwf.
  apply (wf_ty_subst K (m + length cs) m _ Hwf).
  intros i Hi.
  destruct (Nat.lt_ge_cases i m) as [Hlt | Hge].
  - rewrite (iter_up_ty_closed_lt m cs i Hlt); simpl; apply Nat.ltb_lt; exact Hlt.
  - destruct (iter_up_ty_closed_ge m cs i Hcs Hge Hi) as [c [_ [Hcc ->]]].
    apply is_closed_wf_ty; exact Hcc.
Qed.

Lemma ty_inst_iter_up_closed : forall K alphas cs,
  forallb is_closed cs = true ->
  wf_ty (length alphas + length cs) K = true ->
  ty_inst alphas (ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K) =
  ty_inst (alphas ++ cs) K.
Proof.
  intros K alphas cs Hcs Hwf.
  unfold ty_inst; rewrite ty_subst_comp.
  apply (ty_subst_ext_wf K (length alphas + length cs) _ _ Hwf).
  intros i Hi.
  destruct (Nat.lt_ge_cases i (length alphas)) as [Hlt | Hge].
  - rewrite (iter_up_ty_closed_lt (length alphas) cs i Hlt); simpl.
    unfold list_ty_subst; rewrite nth_error_app1 by exact Hlt.
    destruct (nth_error alphas i) eqn:E; [reflexivity | apply nth_error_None in E; lia].
  - destruct (iter_up_ty_closed_ge (length alphas) cs i Hcs Hge Hi) as [c [Ec [Hcc ->]]].
    rewrite (ty_subst_closed c _ Hcc).
    unfold list_ty_subst; rewrite nth_error_app2 by exact Hge; rewrite Ec; reflexivity.
Qed.

Fixpoint id_branches (cs : list ty) : list tm :=
  match cs with
  | [] => []
  | _ :: cs' => TmVar 0 :: id_branches cs'
  end.

Lemma map_ren_up_S_id_branches : forall r cs,
  map (tm_ren (up_ren r)) (id_branches cs) = id_branches cs.
Proof.
  intros r cs; induction cs as [|c cs IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma has_type_id_branches : forall G cs,
  wf_ctx G = true ->
  forallb is_closed cs = true ->
  has_type_branches G cs cs (id_branches cs).
Proof.
  intros G cs Hctx; induction cs as [|c cs IH]; intro Hcs; simpl in *.
  - apply TB_Nil.
  - apply andb_true_iff in Hcs as [Hc Hcs].
    apply TB_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply IH; exact Hcs].
Qed.

Lemma has_type_branches_app : forall G a1 b1 bs1 a2 b2 bs2,
  has_type_branches G a1 b1 bs1 ->
  has_type_branches G a2 b2 bs2 ->
  has_type_branches G (a1 ++ a2) (b1 ++ b2) (bs1 ++ bs2).
Proof.
  intros G a1 b1 bs1 a2 b2 bs2 H1 H2; induction H1; simpl; [exact H2 | apply TB_Cons; auto].
Qed.

Lemma nth_error_id_branches : forall cs k c,
  nth_error cs k = Some c ->
  nth_error (id_branches cs) k = Some (TmVar 0).
Proof.
  induction cs as [|c0 cs IH]; intros [|k] c Ec; simpl in *; try discriminate;
    [reflexivity | eapply IH; exact Ec].
Qed.

Lemma map_subst_closed_nd : forall K G Delta alphas betas cs bs u,
  wf_ty (length alphas + length cs) K = true ->
  forallb is_closed alphas = true ->
  forallb is_closed betas = true ->
  forallb is_closed cs = true ->
  length alphas = length betas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas betas bs ->
  has_type G u (ty_inst (alphas ++ cs) K) ->
  muIPV_nd G Delta
    (FmEq (ty_inst (betas ++ cs) K)
      (TmMap (ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K) u bs)
      (TmMap K u (bs ++ id_branches cs))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros G Delta alphas betas cs bs u Hwf Halp Hbet Hcs Hlen HDel Hbs Hu.
  - (* TyZero *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    change (ty_inst (alphas ++ cs) TyZero) with TyZero in Hu.
    change (ty_inst (betas ++ cs) TyZero) with TyZero.
    simpl ty_subst.
    apply ND_BotE.
    + apply WF_Eq.
      * apply (T_Map G TyZero alphas betas u bs Hctx eq_refl Halp Hbet Hlen Hu Hbs).
      * apply (T_Map G TyZero (alphas ++ cs) (betas ++ cs) u _ Hctx eq_refl Halp_cs Hbet_cs Hlen_cs Hu Hbapp).
    + apply ND_Ax; [exact HDel | apply (Ax_D1_Zero Intuitionistic G u Hu)].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    change (ty_inst (alphas ++ cs) TyOne) with TyOne in Hu.
    change (ty_inst (betas ++ cs) TyOne) with TyOne.
    simpl ty_subst.
    assert (Hm1 : has_type G (TmMap TyOne u bs) TyOne)
      by (apply (T_Map G TyOne alphas betas u bs Hctx eq_refl Halp Hbet Hlen Hu Hbs)).
    assert (Hm2 : has_type G (TmMap TyOne u (bs ++ id_branches cs)) TyOne)
      by (apply (T_Map G TyOne (alphas ++ cs) (betas ++ cs) u _ Hctx eq_refl Halp_cs Hbet_cs Hlen_cs Hu Hbapp)).
    eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G _ Hm1)]
      | apply ipv_eq_sym; apply ND_Ax; [exact HDel | apply (Ax_D1_One Intuitionistic G _ Hm2)] ].
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    pose proof (has_type_branches_length _ _ _ _ Hbs) as Hlen_bs.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (Nat.lt_ge_cases j (length alphas)) as [Hlt | Hge].
    + simpl ty_subst; rewrite (iter_up_ty_closed_lt (length alphas) cs j Hlt).
      destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
      destruct (nth_error betas j) as [bj|] eqn:Ebj; [| apply nth_error_None in Ebj; lia].
      destruct (has_type_branches_nth G alphas betas bs j aj bj Hbs Eaj Ebj) as [br [Ebr Hbr]].
      assert (Eaj' : nth_error (alphas ++ cs) j = Some aj) by (rewrite nth_error_app1 by exact Hlt; exact Eaj).
      assert (Ebj' : nth_error (betas ++ cs) j = Some bj) by (rewrite nth_error_app1 by lia; exact Ebj).
      assert (Ebr' : nth_error (bs ++ id_branches cs) j = Some br) by (rewrite nth_error_app1 by lia; exact Ebr).
      assert (HiA : ty_inst (alphas ++ cs) (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj'; reflexivity).
      assert (HiB : ty_inst (betas ++ cs) (TyVar j) = bj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Ebj'; reflexivity).
      rewrite HiA in Hu; rewrite HiB.
      eapply ipv_eq_trans;
        [ apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G alphas betas bs j aj bj br u Hctx Halp Hbet Hlen Hbs Eaj Ebj Ebr Hu)]
        | apply ipv_eq_sym; apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G (alphas ++ cs) (betas ++ cs) _ j aj bj br u Hctx Halp_cs Hbet_cs Hlen_cs Hbapp Eaj' Ebj' Ebr' Hu)] ].
    + simpl ty_subst.
      destruct (iter_up_ty_closed_ge (length alphas) cs j Hcs Hge Hwf) as [c [Ec [Hcc ->]]].
      assert (Eaj' : nth_error (alphas ++ cs) j = Some c) by (rewrite nth_error_app2 by exact Hge; exact Ec).
      assert (Ebj' : nth_error (betas ++ cs) j = Some c)
        by (rewrite nth_error_app2 by lia; replace (j - length betas) with (j - length alphas) by lia; exact Ec).
      assert (Ebr' : nth_error (bs ++ id_branches cs) j = Some (TmVar 0))
        by (rewrite nth_error_app2 by lia; replace (j - length bs) with (j - length alphas) by lia; eapply nth_error_id_branches; exact Ec).
      assert (HiA : ty_inst (alphas ++ cs) (TyVar j) = c) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj'; reflexivity).
      assert (HiB : ty_inst (betas ++ cs) (TyVar j) = c) by (unfold ty_inst, list_ty_subst; simpl; rewrite Ebj'; reflexivity).
      rewrite HiA in Hu; rewrite HiB.
      pose proof (map_closed_id_nd c G Delta alphas betas bs u Hcc Halp Hbet Hlen HDel Hbs Hu) as Hcid.
      assert (Hd2 : muIPV_nd G Delta (FmEq c (TmMap (TyVar j) u (bs ++ id_branches cs)) (tm_subst0 u (TmVar 0))))
        by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G (alphas ++ cs) (betas ++ cs) _ j c c (TmVar 0) u Hctx Halp_cs Hbet_cs Hlen_cs Hbapp Eaj' Ebj' Ebr' Hu)]).
      unfold tm_subst0 in Hd2; simpl in Hd2.
      eapply ipv_eq_trans; [exact Hcid | apply ipv_eq_sym; exact Hd2].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (J1 := ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K1).
    set (J2 := ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K2).
    assert (HwfJ1 : wf_ty (length alphas) J1 = true) by (apply wf_ty_iter_up_closed; auto).
    assert (HwfJ2 : wf_ty (length alphas) J2 = true) by (apply wf_ty_iter_up_closed; auto).
    assert (HwfK1 : wf_ty (length (alphas ++ cs)) K1 = true) by (rewrite app_length; exact Hwf1).
    assert (HwfK2 : wf_ty (length (alphas ++ cs)) K2 = true) by (rewrite app_length; exact Hwf2).
    set (sA1 := ty_inst (alphas ++ cs) K1); set (sA2 := ty_inst (alphas ++ cs) K2).
    set (sB1 := ty_inst (betas ++ cs) K1);  set (sB2 := ty_inst (betas ++ cs) K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsB1 : is_closed sB1 = true) by (apply is_closed_inst; [rewrite <- Hlen_cs; exact HwfK1 | exact Hbet_cs]).
    assert (HsB2 : is_closed sB2 = true) by (apply is_closed_inst; [rewrite <- Hlen_cs; exact HwfK2 | exact Hbet_cs]).
    assert (HeqJA1 : ty_inst alphas J1 = sA1) by (apply ty_inst_iter_up_closed; auto).
    assert (HeqJA2 : ty_inst alphas J2 = sA2) by (apply ty_inst_iter_up_closed; auto).
    assert (HeqJB1 : ty_inst betas J1 = sB1)
      by (unfold J1; rewrite Hlen; apply ty_inst_iter_up_closed; [exact Hcs | rewrite <- Hlen; exact Hwf1]).
    assert (HeqJB2 : ty_inst betas J2 = sB2)
      by (unfold J2; rewrite Hlen; apply ty_inst_iter_up_closed; [exact Hcs | rewrite <- Hlen; exact Hwf2]).
    change (ty_inst (alphas ++ cs) (TySum K1 K2)) with (TySum sA1 sA2) in Hu.
    change (ty_inst (betas ++ cs) (TySum K1 K2)) with (TySum sB1 sB2).
    change (ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) (TySum K1 K2)) with (TySum J1 J2).
    set (Goal := FmEq (TySum sB1 sB2)
                   (TmMap (TySum J1 J2) u bs)
                   (TmMap (TySum K1 K2) u (bs ++ id_branches cs))).
    assert (HwGoal : wf_fm G Goal).
    { apply WF_Eq.
      - replace (TySum sB1 sB2) with (ty_inst betas (TySum J1 J2))
          by (change (ty_inst betas (TySum J1 J2)) with (TySum (ty_inst betas J1) (ty_inst betas J2)); rewrite HeqJB1, HeqJB2; reflexivity).
        apply (T_Map G (TySum J1 J2) alphas betas u bs Hctx ltac:(simpl; rewrite HwfJ1, HwfJ2; reflexivity) Halp Hbet Hlen
                 ltac:(change (ty_inst alphas (TySum J1 J2)) with (TySum (ty_inst alphas J1) (ty_inst alphas J2)); rewrite HeqJA1, HeqJA2; exact Hu) Hbs).
      - change (TySum sB1 sB2) with (ty_inst (betas ++ cs) (TySum K1 K2)).
        apply (T_Map G (TySum K1 K2) (alphas ++ cs) (betas ++ cs) u _ Hctx ltac:(simpl; rewrite HwfK1, HwfK2; reflexivity) Halp_cs Hbet_cs Hlen_cs Hu Hbapp). }
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hsub_m : forall L bs' w,
      tm_subst0 w (TmMap L (TmVar 0) (map (tm_ren (up_ren S)) bs')) = TmMap L w bs').
    { intros L bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sA1 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsA1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sA1 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExL :: Delta) ExL Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
      set (G1 := sA1 :: G).
      set (D1 := FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sA1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv1 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas betas bs') by (apply has_type_branches_weaken; auto).
      assert (Hbapp' : has_type_branches G1 (alphas ++ cs) (betas ++ cs) (bs' ++ id_branches cs))
        by (apply has_type_branches_app; [exact Hbs' | apply has_type_id_branches; [solve_ctx | exact Hcs]]).
      change (fm_shift Goal)
        with (FmEq (TySum sB1 sB2)
                (TmMap (TySum J1 J2) (tm_shift u) bs')
                (TmMap (TySum K1 K2) (tm_shift u) (map (tm_ren (up_ren S)) (bs ++ id_branches cs)))).
      rewrite map_app, map_ren_up_S_id_branches; fold bs'.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_l : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum J1 J2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) (TySum sB1 sB2)).
      { replace (TySum sB1 sB2) with (ty_inst betas (TySum J1 J2))
          by (change (ty_inst betas (TySum J1 J2)) with (TySum (ty_inst betas J1) (ty_inst betas J2)); rewrite HeqJB1, HeqJB2; reflexivity).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum J1 J2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfJ1, HwfJ2; reflexivity) Halp Hbet Hlen
                 ltac:(change (ty_inst alphas (TySum J1 J2)) with (TySum (ty_inst alphas J1) (ty_inst alphas J2)); rewrite HeqJA1, HeqJA2; apply T_Var; [solve_ctx | reflexivity])
                 (has_type_branches_weaken G1 (TySum sA1 sA2) alphas betas bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs')). }
      assert (Hf_r : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) (bs' ++ id_branches cs))) (TySum sB1 sB2)).
      { change (TySum sB1 sB2) with (ty_inst (betas ++ cs) (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) (alphas ++ cs) (betas ++ cs) (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfK1, HwfK2; reflexivity) Halp_cs Hbet_cs Hlen_cs
                 (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sA1 sA2) (alphas ++ cs) (betas ++ cs) _ ltac:(solve_ctx) ltac:(solve_closed) Halp_cs Hbapp')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_l Heq_u) as Hcl; rewrite !Hsub_m in Hcl.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_r Heq_u) as Hcr; rewrite !Hsub_m in Hcr.
      assert (Hd5_l : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum J1 J2) (TmInl sA1 sA2 (TmVar 0)) bs')
                          (TmInl sB1 sB2 (TmMap J1 (TmVar 0) bs')))).
      { rewrite <- HeqJA1, <- HeqJA2, <- HeqJB1, <- HeqJB2.
        apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 J1 J2 alphas betas bs' (TmVar 0) ltac:(solve_ctx) HwfJ1 HwfJ2 Halp Hbet Hlen Hbs' ltac:(rewrite HeqJA1; exact Hv1))]. }
      assert (Hd5_r : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInl sA1 sA2 (TmVar 0)) (bs' ++ id_branches cs))
                          (TmInl sB1 sB2 (TmMap K1 (TmVar 0) (bs' ++ id_branches cs)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumL Intuitionistic G1 K1 K2 (alphas ++ cs) (betas ++ cs) _ (TmVar 0) ltac:(solve_ctx) HwfK1 HwfK2 Halp_cs Hbet_cs Hlen_cs Hbapp' Hv1)]).
      pose proof (IH1 G1 D1 alphas betas cs bs' (TmVar 0) Hwf1 Halp Hbet Hcs Hlen HD1 Hbs' Hv1) as HIH1.
      fold J1 sB1 in HIH1.
      assert (Hf_inl : has_type (sB1 :: G1) (TmInl sB1 sB2 (TmVar 0)) (TySum sB1 sB2))
        by (apply T_Inl; [exact HsB2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sB1 (TySum sB1 sB2) _ _ _ Hf_inl HIH1) as Hinl_eq; unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
      eapply ipv_eq_trans; [exact Hcl |].
      eapply ipv_eq_trans; [exact Hd5_l |].
      eapply ipv_eq_trans; [exact Hinl_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcr | exact Hd5_r].
    + set (ExR := FmBExistsSub sA2 (TySum sA1 sA2) u
                    (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsA2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sA2 (TySum sA1 sA2) u
                (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExR :: Delta) ExR Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
      set (G1 := sA2 :: G).
      set (D1 := FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0)) ::
                 map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sA2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv2 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas betas bs') by (apply has_type_branches_weaken; auto).
      assert (Hbapp' : has_type_branches G1 (alphas ++ cs) (betas ++ cs) (bs' ++ id_branches cs))
        by (apply has_type_branches_app; [exact Hbs' | apply has_type_id_branches; [solve_ctx | exact Hcs]]).
      change (fm_shift Goal)
        with (FmEq (TySum sB1 sB2)
                (TmMap (TySum J1 J2) (tm_shift u) bs')
                (TmMap (TySum K1 K2) (tm_shift u) (map (tm_ren (up_ren S)) (bs ++ id_branches cs)))).
      rewrite map_app, map_ren_up_S_id_branches; fold bs'.
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hf_l : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum J1 J2) (TmVar 0) (map (tm_ren (up_ren S)) bs')) (TySum sB1 sB2)).
      { replace (TySum sB1 sB2) with (ty_inst betas (TySum J1 J2))
          by (change (ty_inst betas (TySum J1 J2)) with (TySum (ty_inst betas J1) (ty_inst betas J2)); rewrite HeqJB1, HeqJB2; reflexivity).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum J1 J2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfJ1, HwfJ2; reflexivity) Halp Hbet Hlen
                 ltac:(change (ty_inst alphas (TySum J1 J2)) with (TySum (ty_inst alphas J1) (ty_inst alphas J2)); rewrite HeqJA1, HeqJA2; apply T_Var; [solve_ctx | reflexivity])
                 (has_type_branches_weaken G1 (TySum sA1 sA2) alphas betas bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs')). }
      assert (Hf_r : has_type (TySum sA1 sA2 :: G1)
                       (TmMap (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) (bs' ++ id_branches cs))) (TySum sB1 sB2)).
      { change (TySum sB1 sB2) with (ty_inst (betas ++ cs) (TySum K1 K2)).
        apply (T_Map (TySum sA1 sA2 :: G1) (TySum K1 K2) (alphas ++ cs) (betas ++ cs) (TmVar 0) _ ltac:(solve_ctx)
                 ltac:(simpl; rewrite HwfK1, HwfK2; reflexivity) Halp_cs Hbet_cs Hlen_cs
                 (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 (TySum sA1 sA2) (alphas ++ cs) (betas ++ cs) _ ltac:(solve_ctx) ltac:(solve_closed) Halp_cs Hbapp')). }
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_l Heq_u) as Hcl; rewrite !Hsub_m in Hcl.
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (TySum sB1 sB2) _ _ _ Hf_r Heq_u) as Hcr; rewrite !Hsub_m in Hcr.
      assert (Hd5_l : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum J1 J2) (TmInr sA1 sA2 (TmVar 0)) bs')
                          (TmInr sB1 sB2 (TmMap J2 (TmVar 0) bs')))).
      { rewrite <- HeqJA1, <- HeqJA2, <- HeqJB1, <- HeqJB2.
        apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 J1 J2 alphas betas bs' (TmVar 0) ltac:(solve_ctx) HwfJ1 HwfJ2 Halp Hbet Hlen Hbs' ltac:(rewrite HeqJA2; exact Hv2))]. }
      assert (Hd5_r : muIPV_nd G1 D1
                        (FmEq (TySum sB1 sB2)
                          (TmMap (TySum K1 K2) (TmInr sA1 sA2 (TmVar 0)) (bs' ++ id_branches cs))
                          (TmInr sB1 sB2 (TmMap K2 (TmVar 0) (bs' ++ id_branches cs)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_SumR Intuitionistic G1 K1 K2 (alphas ++ cs) (betas ++ cs) _ (TmVar 0) ltac:(solve_ctx) HwfK1 HwfK2 Halp_cs Hbet_cs Hlen_cs Hbapp' Hv2)]).
      pose proof (IH2 G1 D1 alphas betas cs bs' (TmVar 0) Hwf2 Halp Hbet Hcs Hlen HD1 Hbs' Hv2) as HIH2.
      fold J2 sB2 in HIH2.
      assert (Hf_inr : has_type (sB2 :: G1) (TmInr sB1 sB2 (TmVar 0)) (TySum sB1 sB2))
        by (apply T_Inr; [exact HsB1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sB2 (TySum sB1 sB2) _ _ _ Hf_inr HIH2) as Hinr_eq; unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
      eapply ipv_eq_trans; [exact Hcl |].
      eapply ipv_eq_trans; [exact Hd5_l |].
      eapply ipv_eq_trans; [exact Hinr_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcr | exact Hd5_r].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (J1 := ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K1).
    set (J2 := ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) K2).
    assert (HwfJ1 : wf_ty (length alphas) J1 = true) by (apply wf_ty_iter_up_closed; auto).
    assert (HwfJ2 : wf_ty (length alphas) J2 = true) by (apply wf_ty_iter_up_closed; auto).
    assert (HwfK1 : wf_ty (length (alphas ++ cs)) K1 = true) by (rewrite app_length; exact Hwf1).
    assert (HwfK2 : wf_ty (length (alphas ++ cs)) K2 = true) by (rewrite app_length; exact Hwf2).
    set (sA1 := ty_inst (alphas ++ cs) K1); set (sA2 := ty_inst (alphas ++ cs) K2).
    set (sB1 := ty_inst (betas ++ cs) K1);  set (sB2 := ty_inst (betas ++ cs) K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HeqJA1 : ty_inst alphas J1 = sA1) by (apply ty_inst_iter_up_closed; auto).
    assert (HeqJA2 : ty_inst alphas J2 = sA2) by (apply ty_inst_iter_up_closed; auto).
    assert (HeqJB1 : ty_inst betas J1 = sB1)
      by (unfold J1; rewrite Hlen; apply ty_inst_iter_up_closed; [exact Hcs | rewrite <- Hlen; exact Hwf1]).
    assert (HeqJB2 : ty_inst betas J2 = sB2)
      by (unfold J2; rewrite Hlen; apply ty_inst_iter_up_closed; [exact Hcs | rewrite <- Hlen; exact Hwf2]).
    change (ty_inst (alphas ++ cs) (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu.
    change (ty_inst (betas ++ cs) (TyProd K1 K2)) with (TyProd sB1 sB2).
    change (ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) (TyProd K1 K2)) with (TyProd J1 J2).
    assert (Hu1 : has_type G (TmFst u) sA1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sA2) by (eapply T_Snd; exact Hu).
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hsub_m : forall L bs' w,
      tm_subst0 w (TmMap L (TmVar 0) (map (tm_ren (up_ren S)) bs')) = TmMap L w bs').
    { intros L bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hf_l : has_type (TyProd sA1 sA2 :: G)
                     (TmMap (TyProd J1 J2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) (TyProd sB1 sB2)).
    { replace (TyProd sB1 sB2) with (ty_inst betas (TyProd J1 J2))
        by (change (ty_inst betas (TyProd J1 J2)) with (TyProd (ty_inst betas J1) (ty_inst betas J2)); rewrite HeqJB1, HeqJB2; reflexivity).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd J1 J2) alphas betas (TmVar 0) _ ltac:(solve_ctx)
               ltac:(simpl; rewrite HwfJ1, HwfJ2; reflexivity) Halp Hbet Hlen
               ltac:(change (ty_inst alphas (TyProd J1 J2)) with (TyProd (ty_inst alphas J1) (ty_inst alphas J2)); rewrite HeqJA1, HeqJA2; apply T_Var; [solve_ctx | reflexivity])
               (has_type_branches_weaken G (TyProd sA1 sA2) alphas betas bs Hctx ltac:(solve_closed) Halp Hbs)). }
    assert (Hf_r : has_type (TyProd sA1 sA2 :: G)
                     (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) (bs ++ id_branches cs))) (TyProd sB1 sB2)).
    { change (TyProd sB1 sB2) with (ty_inst (betas ++ cs) (TyProd K1 K2)).
      apply (T_Map (TyProd sA1 sA2 :: G) (TyProd K1 K2) (alphas ++ cs) (betas ++ cs) (TmVar 0) _ ltac:(solve_ctx)
               ltac:(simpl; rewrite HwfK1, HwfK2; reflexivity) Halp_cs Hbet_cs Hlen_cs
               (T_Var (TyProd sA1 sA2 :: G) 0 (TyProd sA1 sA2) ltac:(solve_ctx) eq_refl)
               (has_type_branches_weaken G (TyProd sA1 sA2) (alphas ++ cs) (betas ++ cs) _ Hctx ltac:(solve_closed) Halp_cs Hbapp)). }
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sB1 sB2) _ _ _ Hf_l Heta) as Hcl; rewrite !Hsub_m in Hcl.
    pose proof (ipv_eq_cong G Delta (TyProd sA1 sA2) (TyProd sB1 sB2) _ _ _ Hf_r Heta) as Hcr; rewrite !Hsub_m in Hcr.
    assert (Hd5_l : muIPV_nd G Delta
                      (FmEq (TyProd sB1 sB2)
                        (TmMap (TyProd J1 J2) (TmPair (TmFst u) (TmSnd u)) bs)
                        (TmPair (TmMap J1 (TmFst u) bs) (TmMap J2 (TmSnd u) bs)))).
    { rewrite <- HeqJB1, <- HeqJB2.
      apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G J1 J2 alphas betas bs (TmFst u) (TmSnd u) Hctx HwfJ1 HwfJ2 Halp Hbet Hlen Hbs ltac:(rewrite HeqJA1; exact Hu1) ltac:(rewrite HeqJA2; exact Hu2))]. }
    assert (Hd5_r : muIPV_nd G Delta
                      (FmEq (TyProd sB1 sB2)
                        (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) (bs ++ id_branches cs))
                        (TmPair (TmMap K1 (TmFst u) (bs ++ id_branches cs)) (TmMap K2 (TmSnd u) (bs ++ id_branches cs)))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D5_Prod Intuitionistic G K1 K2 (alphas ++ cs) (betas ++ cs) _ (TmFst u) (TmSnd u) Hctx HwfK1 HwfK2 Halp_cs Hbet_cs Hlen_cs Hbapp Hu1 Hu2)]).
    pose proof (IH1 G Delta alphas betas cs bs (TmFst u) Hwf1 Halp Hbet Hcs Hlen HDel Hbs Hu1) as HIH1; fold J1 sB1 in HIH1.
    pose proof (IH2 G Delta alphas betas cs bs (TmSnd u) Hwf2 Halp Hbet Hcs Hlen HDel Hbs Hu2) as HIH2; fold J2 sB2 in HIH2.
    eapply ipv_eq_trans; [exact Hcl |].
    eapply ipv_eq_trans; [exact Hd5_l |].
    eapply ipv_eq_trans; [apply ipv_pair_cong_nd; [exact HIH1 | exact HIH2] |].
    apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcr | exact Hd5_r].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_branches_app G alphas betas bs cs cs (id_branches cs) Hbs
                  (has_type_id_branches G cs Hctx Hcs)) as Hbapp.
    assert (Halp_cs : forallb is_closed (alphas ++ cs) = true) by (rewrite forallb_app, Halp, Hcs; reflexivity).
    assert (Hbet_cs : forallb is_closed (betas ++ cs) = true) by (rewrite forallb_app, Hbet, Hcs; reflexivity).
    assert (Hlen_cs : length (alphas ++ cs) = length (betas ++ cs)) by (rewrite !app_length; lia).
    simpl in Hwf.
    set (JH := ty_subst (iter_up_ty (S (length alphas)) (list_ty_subst cs)) H).
    assert (HwfJH : wf_ty (S (length alphas)) JH = true)
      by (apply (wf_ty_iter_up_closed H (S (length alphas)) cs Hcs Hwf)).
    assert (HwfKH : wf_ty (S (length (alphas ++ cs))) H = true) by (rewrite app_length; exact Hwf).
    assert (Heq_muA : ty_inst alphas (TyMu JH) = ty_inst (alphas ++ cs) (TyMu H))
      by (exact (ty_inst_iter_up_closed (TyMu H) alphas cs Hcs Hwf)).
    assert (Heq_muB : ty_inst betas (TyMu JH) = ty_inst (betas ++ cs) (TyMu H)).
    { unfold JH; rewrite Hlen.
      exact (ty_inst_iter_up_closed (TyMu H) betas cs Hcs ltac:(rewrite <- Hlen; exact Hwf)). }
    set (F_A := ty_subst (up_ty (list_ty_subst (alphas ++ cs))) H).
    set (F_B := ty_subst (up_ty (list_ty_subst (betas ++ cs))) H).
    set (F_JA := ty_subst (up_ty (list_ty_subst alphas)) JH).
    set (F_JB := ty_subst (up_ty (list_ty_subst betas)) JH).
    assert (HF_A : F_JA = F_A) by (injection Heq_muA; intro E; exact E).
    assert (HF_B : F_JB = F_B) by (injection Heq_muB; intro E; exact E).
    set (muA := TyMu F_A); set (muB := TyMu F_B).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst (alphas ++ cs) (TyMu H)); apply is_closed_inst; [simpl; exact HwfKH | exact Halp_cs]).
    assert (HcMuB : is_closed muB = true)
      by (change muB with (ty_inst (betas ++ cs) (TyMu H)); apply is_closed_inst; [simpl; rewrite <- Hlen_cs; exact HwfKH | exact Hbet_cs]).
    change (ty_inst (alphas ++ cs) (TyMu H)) with muA in Hu.
    change (ty_inst (betas ++ cs) (TyMu H)) with muB.
    change (ty_subst (iter_up_ty (length alphas) (list_ty_subst cs)) (TyMu H)) with (TyMu JH).
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muA :: G) alphas betas bs1)
      by (apply has_type_branches_weaken; auto).
    assert (Hbapp1 : has_type_branches (muA :: G) (alphas ++ cs) (betas ++ cs) (bs1 ++ id_branches cs))
      by (apply has_type_branches_app; [exact Hbs1 | apply has_type_id_branches; [solve_ctx | exact Hcs]]).
    set (phi := FmEq muB (TmMap (TyMu JH) (TmVar 0) bs1)
                         (TmMap (TyMu H) (TmVar 0) (bs1 ++ id_branches cs))).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_Eq.
      - replace muB with (ty_inst betas (TyMu JH)) by (symmetry; exact Heq_muB).
        apply (T_Map (muA :: G) (TyMu JH) alphas betas (TmVar 0) bs1 ltac:(solve_ctx) HwfJH Halp Hbet Hlen
                 ltac:(rewrite Heq_muA; apply T_Var; [solve_ctx | reflexivity]) Hbs1).
      - change muB with (ty_inst (betas ++ cs) (TyMu H)).
        apply (T_Map (muA :: G) (TyMu H) (alphas ++ cs) (betas ++ cs) (TmVar 0) _ ltac:(solve_ctx) HwfKH Halp_cs Hbet_cs Hlen_cs
                 (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbapp1). }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_Eq _ _ _))]).
    assert (Hsub_m : forall L bs' w,
      tm_subst0 w (TmMap L (TmVar 0) (map (tm_ren (up_ren S)) bs')) = TmMap L w bs').
    { intros L bs' w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
      rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity;
        [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hall : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hy : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hy).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hy | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (HIH : muIPV_nd G1 D1 IH_ante)
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hy)]).
      set (Ml := TmMap (TyMu JH) (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      set (Mr := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (bs1 ++ id_branches cs))).
      assert (HMl : has_type (muA :: G1) Ml muB).
      { replace muB with (ty_inst betas (TyMu JH)) by (symmetry; exact Heq_muB).
        apply (T_Map (muA :: G1) (TyMu JH) alphas betas (TmVar 0) _ ltac:(solve_ctx) HwfJH Halp Hbet Hlen
                 ltac:(rewrite Heq_muA; apply T_Var; [solve_ctx | reflexivity])
                 (has_type_branches_weaken G1 muA alphas betas bs1 ltac:(solve_ctx) HcMuA Halp Hbs1)). }
      assert (HMr : has_type (muA :: G1) Mr muB).
      { change muB with (ty_inst (betas ++ cs) (TyMu H)).
        apply (T_Map (muA :: G1) (TyMu H) (alphas ++ cs) (betas ++ cs) (TmVar 0) _ ltac:(solve_ctx) HwfKH Halp_cs Hbet_cs Hlen_cs
                 (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl)
                 (has_type_branches_weaken G1 muA (alphas ++ cs) (betas ++ cs) _ ltac:(solve_ctx) HcMuA Halp_cs Hbapp1)). }
      pose proof (ipv_eq_cong G1 D1 muA muB _ _ _ HMl (ipv_eq_sym _ _ _ _ _ Heta)) as Hcl;
        unfold Ml in Hcl; rewrite !Hsub_m in Hcl.
      pose proof (ipv_eq_cong G1 D1 muA muB _ _ _ HMr (ipv_eq_sym _ _ _ _ _ Heta)) as Hcr;
        unfold Mr in Hcr; rewrite !Hsub_m in Hcr.
      assert (Hd5_l : muIPV_nd G1 D1
                        (FmEq muB
                          (TmMap (TyMu JH) (TmIn F_A (TmOut (TmVar 0))) bs1)
                          (TmIn F_B (TmMap JH (TmOut (TmVar 0)) (Ml :: bs1))))).
      { unfold muB; rewrite <- HF_A, <- HF_B.
        apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 JH alphas betas bs1 (TmOut (TmVar 0)) ltac:(solve_ctx) HwfJH Halp Hbet Hlen Hbs1 ltac:(fold F_JA; rewrite HF_A; exact Hout))]. }
      assert (Hd5_r : muIPV_nd G1 D1
                        (FmEq muB
                          (TmMap (TyMu H) (TmIn F_A (TmOut (TmVar 0))) (bs1 ++ id_branches cs))
                          (TmIn F_B (TmMap H (TmOut (TmVar 0)) (Mr :: bs1 ++ id_branches cs)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D5_Mu Intuitionistic G1 H (alphas ++ cs) (betas ++ cs) _ (TmOut (TmVar 0)) ltac:(solve_ctx) HwfKH Halp_cs Hbet_cs Hlen_cs Hbapp1 Hout)]).
      pose proof (unfold_mu_cons_ty_inst (alphas ++ cs) H HwfKH Halp_cs) as HunfA;
        change (ty_inst (alphas ++ cs) (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      pose proof (unfold_mu_cons_ty_inst (betas ++ cs) H ltac:(rewrite <- Hlen_cs; exact HwfKH) Hbet_cs) as HunfB;
        change (ty_inst (betas ++ cs) (TyMu H)) with muB in HunfB; fold F_B in HunfB.
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst ((muA :: alphas) ++ cs) H))
        by (simpl app; rewrite <- HunfA; exact Hout).
      pose proof (IHH G1 D1 (muA :: alphas) (muB :: betas) cs (Ml :: bs1) (TmOut (TmVar 0))
                    Hwf ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                    ltac:(simpl; rewrite HcMuB, Hbet; reflexivity)
                    Hcs ltac:(simpl; lia) HD1
                    (TB_Cons G1 muA muB Ml alphas betas bs1 HMl Hbs1) Hout') as HIH_H.
      simpl app in HIH_H; fold JH in HIH_H.
      assert (Hext : muIPV_nd G1 D1
                       (FmEq (ty_inst (muB :: betas ++ cs) H)
                         (TmMap H (TmOut (TmVar 0)) (Ml :: bs1 ++ id_branches cs))
                         (TmMap H (TmOut (TmVar 0)) (Mr :: bs1 ++ id_branches cs)))).
      { apply (map_ext_nd H G1 D1 (muA :: alphas ++ cs) (muB :: betas ++ cs)
                 (Ml :: bs1 ++ id_branches cs) (Mr :: bs1 ++ id_branches cs) (TmOut (TmVar 0))
                 ltac:(simpl; exact HwfKH)
                 ltac:(simpl; rewrite HcMuA, Halp_cs; reflexivity)
                 ltac:(simpl; rewrite HcMuB, Hbet_cs; reflexivity)
                 ltac:(simpl; lia) HD1
                 (TB_Cons G1 muA muB Ml _ _ _ HMl Hbapp1)
                 (TB_Cons G1 muA muB Mr _ _ _ HMr Hbapp1) Hout').
        intros [|j] aj bj b_l b_r Eaj Ebj Ebl Ebr; simpl in *.
        - inversion Eaj; inversion Ebj; inversion Ebl; inversion Ebr; subst.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (ty_inst (muA :: alphas ++ cs) H) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact HcMuA | exact Hout']]
              | apply Forall_map_fm_shift; [exact HcMuA | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          assert (Hz : has_type G2 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
          assert (Hz_sub : muIPV_nd G2 D2 (FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))))
            by (rewrite HunfA; apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        Hz (has_type_weaken _ _ _ _ HcMuA Hout) HIH_w Hz_sub) as Hinst_z.
          rewrite fm_subst0_Var0_up_ren_S in Hinst_z.
          assert (Heq_fm : fm_ren (up_ren S) phi = FmEq muB Ml Mr).
          { unfold phi, Ml, Mr, bs1; cbn [fm_ren tm_ren up_ren scons].
            rewrite !map_app, !map_ren_up_S_id_branches, !map_up_up_S_eq; reflexivity. }
          rewrite Heq_fm in Hinst_z; exact Hinst_z.
        - rewrite Ebr in Ebl; inversion Ebl; subst.
          destruct (has_type_branches_nth G1 (alphas ++ cs) (betas ++ cs) (bs1 ++ id_branches cs) j aj bj Hbapp1 Eaj Ebj) as [br [Ebr' Hbr']].
          rewrite Ebr in Ebr'; inversion Ebr'; subst.
          set (G2 := aj :: G1).
          set (D2 := FmSub aj (ty_inst (muA :: alphas ++ cs) H) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp_cs Eaj)).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact Haj | exact Hout']]
              | apply Forall_map_fm_shift; [exact Haj | exact HD1] ]. }
          apply ND_EqI; [exact HD2 | exact Hbr']. }
      assert (Hf_inB : has_type (unfold_mu F_B :: G1) (TmIn F_B (TmVar 0)) muB)
        by (apply T_In; [exact HcMuB | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuB | solve_ctx] | reflexivity]]).
      assert (Hmid : muIPV_nd G1 D1
                       (FmEq (unfold_mu F_B)
                         (TmMap JH (TmOut (TmVar 0)) (Ml :: bs1))
                         (TmMap H (TmOut (TmVar 0)) (Mr :: bs1 ++ id_branches cs))))
        by (rewrite HunfB; eapply ipv_eq_trans; [exact HIH_H | exact Hext]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_B) muB _ _ _ Hf_inB Hmid) as Hin_eq; unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      eapply ipv_eq_trans; [exact Hcl |].
      eapply ipv_eq_trans; [exact Hd5_l |].
      eapply ipv_eq_trans; [exact Hin_eq |].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hcr | exact Hd5_r]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    assert (Heq_res : fm_subst0 u phi =
      FmEq muB (TmMap (TyMu JH) u bs) (TmMap (TyMu H) u (bs ++ id_branches cs))).
    { unfold phi, bs1, fm_subst0.
      replace (map (tm_ren (up_ren S)) bs ++ id_branches cs)
        with (map (tm_ren (up_ren S)) (bs ++ id_branches cs))
        by (rewrite map_app, map_ren_up_S_id_branches; reflexivity).
      change (fm_subst (scons u TmVar)
                (FmEq muB (TmMap (TyMu JH) (TmVar 0) (map (tm_ren (up_ren S)) bs))
                          (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (bs ++ id_branches cs)))))
        with (FmEq muB
                (tm_subst0 u (TmMap (TyMu JH) (TmVar 0) (map (tm_ren (up_ren S)) bs)))
                (tm_subst0 u (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (bs ++ id_branches cs))))).
      rewrite !Hsub_m; reflexivity. }
    rewrite Heq_res in Hres; exact Hres.
Qed.

(** *** General Monotone-Bound [\mathsf{TmIter}] Norm & Unconditional Unfolding Engine *)

Lemma ty_subst0_eq_ty_inst1 : forall a s,
  ty_subst0 a s = ty_inst [a] s.
Proof.
  intros a s; unfold ty_subst0, ty_inst.
  apply ty_subst_ext; intros [| [|i]]; unfold scons, list_ty_subst; simpl;
    [reflexivity | reflexivity | f_equal; lia].
Qed.

Section IterMonotoneBound.
  Variables (F sigma : ty) (step B : tm).
  Hypotheses
    (HcMu  : is_closed (TyMu F) = true)
    (HcSig : is_closed sigma = true)
    (Hstep : has_type [ty_subst0 sigma F] step sigma)
    (HB    : has_type [TyMu F] B TyN1)
    (HB_mono : forall G Delta w1 w2,
       Forall (wf_fm G) Delta ->
       has_type G w1 (TyMu F) ->
       has_type G w2 (TyMu F) ->
       muIPV_nd G Delta (FmSub (TyMu F) (TyMu F) w1 w2) ->
       muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 w1 B) (tm_subst0 w2 B)))
    (Hstep_bound : forall G Delta v g,
       Forall (wf_fm G) Delta ->
       has_type G v (unfold_mu F) ->
       has_type (TyMu F :: G) g sigma ->
       muIPV_nd (TyMu F :: G)
         (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift v) :: map fm_shift Delta)
         (FmSub TyN1 TyN1 (TmNorm g) (tm_subst0 (TmVar 0) B)) ->
       muIPV_nd G Delta
         (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmMap F v [g]) step)) (tm_subst0 (TmIn F v) B))).

  Local Lemma step_typed_any : forall G,
    wf_ctx G = true ->
    has_type (ty_subst0 sigma F :: G) step sigma.
  Proof.
    intros G Hctx.
    assert (HcFs : is_closed (ty_subst0 sigma F) = true)
      by (apply is_closed_subst0; [exact HcSig | exact HcMu]).
    rewrite <- (closed1_ren_up (ty_subst0 sigma F) sigma step S Hstep).
    eapply has_type_ren; [exact Hstep | apply wf_ctx_cons; auto |].
    intros [| [|i]] a Ha; simpl in *; try exact Ha; discriminate.
  Qed.

  Local Lemma B_subst0_typed : forall G w,
    has_type G w (TyMu F) ->
    has_type G (tm_subst0 w B) TyN1.
  Proof.
    intros G w Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    eapply has_type_subst; [exact HB | exact Hctx |].
    intros [| [|i]] a Ha; simpl in *; try discriminate; inversion Ha; subst; exact Hw.
  Qed.

  Local Lemma iter_fixed_typed : forall G w b0,
    has_type G w (TyMu F) ->
    has_type G b0 TyN1 ->
    has_type G (TmIter F sigma w step b0) sigma.
  Proof.
    intros G w b0 Hw Hb0; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    eapply T_Iter with (tau := TyN1);
      [exact HcSig | exact Hw | apply step_typed_any; exact Hctx | exact Hb0].
  Qed.

  Local Lemma iter_fixed_ren : forall xi w b0,
    tm_ren xi (TmIter F sigma w step b0) =
    TmIter F sigma (tm_ren xi w) step (tm_ren xi b0).
  Proof.
    intros xi w b0; simpl; rewrite (closed1_ren_up _ _ step xi Hstep); reflexivity.
  Qed.

  Local Lemma iter_fixed_subst : forall sig w b0,
    tm_subst sig (TmIter F sigma w step b0) =
    TmIter F sigma (tm_subst sig w) step (tm_subst sig b0).
  Proof.
    intros sig w b0; simpl; rewrite (closed1_subst_up _ _ step sig Hstep); reflexivity.
  Qed.

  Local Lemma iter_step_cand_eq : forall v b0,
    iter_step_cand F sigma v step b0 =
    tm_subst0 (TmMap F v [TmIter F sigma (TmVar 0) step (tm_shift b0)]) step.
  Proof.
    intros v b0; unfold iter_step_cand; rewrite (closed1_ren_up _ _ step S Hstep); reflexivity.
  Qed.

  Lemma iter_fixed_norm_and_unfold_nd : forall G Delta u b0,
    Forall (wf_fm G) Delta ->
    has_type G u (TyMu F) ->
    has_type G b0 TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u B) b0) ->
    muIPV_nd G Delta
      (FmBForallSub (TyMu F) (TyMu F) u
        (FmAnd
          (FmSub TyN1 TyN1
            (TmNorm (TmIter F sigma (TmVar 0) step (tm_shift b0)))
            (tm_subst0 (TmVar 0) B))
          (FmEq sigma
            (TmIter F sigma (TmVar 0) step (tm_shift b0))
            (tm_subst0
              (TmMap F (TmOut (TmVar 0))
                [TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b0))])
              step)))).
  Proof.
    intros G Delta u b0 HDel Hu Hb0 HBu.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    set (phi :=
      FmAnd
        (FmSub TyN1 TyN1
          (TmNorm (TmIter F sigma (TmVar 0) step (tm_shift b0)))
          (tm_subst0 (TmVar 0) B))
        (FmEq sigma
          (TmIter F sigma (TmVar 0) step (tm_shift b0))
          (tm_subst0
            (TmMap F (TmOut (TmVar 0))
              [TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b0))])
            step))).
    assert (HwPhi : wf_fm (TyMu F :: G) phi).
    { apply WF_And.
      - apply WF_Sub;
          [ eapply T_Norm; apply iter_fixed_typed;
              [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
          | apply B_subst0_typed; apply T_Var; [solve_ctx | reflexivity] ].
      - apply WF_Eq.
        + apply iter_fixed_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto].
        + eapply has_type_subst0_tm; [apply step_typed_any; solve_ctx |].
          rewrite (ty_subst0_eq_ty_inst1 sigma F).
          apply (T_Map (TyMu F :: G) F [TyMu F] [sigma] (TmOut (TmVar 0)) _
                   ltac:(solve_ctx) HwfF
                   ltac:(simpl; rewrite HcMu; reflexivity)
                   ltac:(simpl; rewrite HcSig; reflexivity) eq_refl
                   ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F);
                         exact (T_Out (TyMu F :: G) F (TmVar 0) (T_Var (TyMu F :: G) 0 (TyMu F) ltac:(solve_ctx) eq_refl)))).
          apply TB_Cons; [| apply TB_Nil].
          apply iter_fixed_typed;
            [ apply T_Var; [solve_ctx | reflexivity]
            | apply has_type_weaken; [exact HcMu | apply has_type_weaken; [exact HcMu | exact Hb0]] ]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic (TyMu F) (TyMu F) u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G (TyMu F) (TyMu F) u phi HcMu Hu HwPhi (D0_And _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _)))]).
    eapply ND_ImpE; [exact Hax_ind |].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HcMu | exact Hu | exact HDel |].
    set (G1 := TyMu F :: G).
    assert (Hw : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F)) by (apply T_Out; exact Hw).
    assert (Hb0_1 : has_type G1 (tm_shift b0) TyN1) by (apply has_type_weaken; auto).
    set (IH_ante := ind_hyp_ante Intuitionistic (TyMu F) phi).
    assert (HwIH : wf_fm G1 IH_ante).
    { simpl; eapply wf_fm_BForallSub; [exact HcMu | exact Hout |].
      apply (wf_fm_ren G1 (TyMu F :: G1) (up_ren S) phi HwPhi);
        [solve_ctx | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D1 := IH_ante :: FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u) :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
      apply Forall_map_fm_shift; [exact HcMu | exact HDel]. }
    assert (HIH : muIPV_nd G1 D1 IH_ante) by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
    assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u)))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    set (g_br := TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b0))).
    assert (Hg_br : has_type (TyMu F :: G1) g_br sigma)
      by (apply iter_fixed_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hbr_bound :
      muIPV_nd (TyMu F :: G1)
        (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1)
        (FmSub TyN1 TyN1 (TmNorm g_br) (tm_subst0 (TmVar 0) B))).
    { set (G2 := TyMu F :: G1).
      set (D2 := FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor;
          [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact HcMu | exact Hout]]
          | apply Forall_map_fm_shift; [exact HcMu | exact HD1] ]. }
      assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
        by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
      unfold IH_ante in HIH_w; simpl in HIH_w.
      change (muIPV_nd G2 D2
                (FmBForallSub (TyMu F) (unfold_mu F) (tm_shift (TmOut (TmVar 0)))
                  (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                    (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                    (T_Var G2 0 (TyMu F) ltac:(solve_ctx) eq_refl)
                    (has_type_weaken _ _ _ _ HcMu Hout) HIH_w
                    (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
      rewrite fm_subst0_Var0_up_ren_S in Hinst.
      assert (Heq_p1 :
        FmSub TyN1 TyN1 (TmNorm g_br) (tm_subst0 (TmVar 0) B) =
        match fm_ren (up_ren S) phi with FmAnd A _ => A | _ => FmBot end).
      { unfold phi, g_br; cbn [fm_ren]; rewrite tm_ren_Norm, iter_fixed_ren, (closed1_subst0_ren _ _ B (TmVar 0) (up_ren S) HB).
        cbn [tm_ren up_ren]; do 3 f_equal; unfold tm_shift; rewrite !tm_ren_comp;
          apply tm_ren_ext; intro k; reflexivity. }
      destruct (fm_ren (up_ren S) phi) eqn:Ep; try discriminate.
      rewrite Heq_p1; exact (ND_AndE1 _ _ _ _ _ _ Hinst). }
    pose proof (Hstep_bound G1 D1 (TmOut (TmVar 0)) g_br HD1 Hout Hg_br Hbr_bound) as Hcand_le_Bin.
    assert (Heta : muIPV_nd G1 D1 (FmEq (TyMu F) (TmIn F (TmOut (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F (TmVar 0) Hw)]).
    assert (Hf_B : has_type (TyMu F :: G1) (tm_subst0 (TmVar 0) B) TyN1)
      by (apply B_subst0_typed; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 (TyMu F) TyN1 _ _ _ Hf_B Heta) as HB_eta.
    unfold tm_subst0 in HB_eta at 1 3; rewrite !(closed1_subst0_subst _ _ B (TmVar 0) _ HB) in HB_eta.
    cbn [tm_subst scons] in HB_eta.
    assert (Hcand_le_Bw : muIPV_nd G1 D1
      (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmMap F (TmOut (TmVar 0)) [g_br]) step))
                       (tm_subst0 (TmVar 0) B)))
      by (eapply ipv_sub_eq_r; [exact HB_eta | exact Hcand_le_Bin]).
    assert (HBw_le_Bu : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (TmVar 0) B) (tm_subst0 (tm_shift u) B)))
      by (apply HB_mono; [exact HD1 | exact Hw | apply has_type_weaken; auto | exact Hw_sub_u]).
    assert (HBu_1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (tm_shift u) B) (tm_shift b0))).
    { pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu HBu) as Hsh.
      unfold fm_shift in Hsh at 2; cbn [fm_ren] in Hsh; rewrite (closed1_subst0_ren _ _ B u S HB) in Hsh.
      eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsh);
        [exact HD1 | intros p Hp; right; right; exact Hp]. }
    assert (Hcand_le_norm_b0 : muIPV_nd G1 D1
      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand F sigma (TmOut (TmVar 0)) step (tm_shift b0)))
                       (TmNorm (tm_shift b0)))).
    { rewrite iter_step_cand_eq; fold g_br.
      eapply ipv_sub_trans; [exact Hcand_le_Bw |].
      eapply ipv_sub_trans; [exact HBw_le_Bu |].
      eapply ipv_sub_trans; [exact HBu_1 | apply tally_le_own_norm_nd; [exact HD1 | exact Hb0_1]]. }
    assert (Hi1 : muIPV_nd G1 D1
      (FmEq sigma
        (TmIter F sigma (TmIn F (TmOut (TmVar 0))) step (tm_shift b0))
        (iter_step_cand F sigma (TmOut (TmVar 0)) step (tm_shift b0)))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_I1 Intuitionistic G1 F sigma TyN1 (TmOut (TmVar 0)) step (tm_shift b0)
                                             HcMu HcSig Hout (step_typed_any G1 ltac:(solve_ctx)) Hb0_1)]
        | exact Hcand_le_norm_b0 ]. }
    rewrite iter_step_cand_eq in Hi1; fold g_br in Hi1.
    assert (Hf_it : has_type (TyMu F :: G1) (TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b0))) sigma)
      by exact Hg_br.
    pose proof (ipv_eq_cong G1 D1 (TyMu F) sigma _ _ _ Hf_it (ipv_eq_sym _ _ _ _ _ Heta)) as Hcit.
    unfold tm_subst0 in Hcit; rewrite !iter_fixed_subst in Hcit; cbn [tm_subst scons] in Hcit.
    rewrite !tm_subst_scons_shift in Hcit.
    assert (Heq_unfold : muIPV_nd G1 D1
      (FmEq sigma
        (TmIter F sigma (TmVar 0) step (tm_shift b0))
        (tm_subst0 (TmMap F (TmOut (TmVar 0)) [g_br]) step)))
      by (eapply ipv_eq_trans; [exact Hcit | exact Hi1]).
    assert (Hf_norm : has_type (sigma :: G1) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 sigma TyN1 _ _ _ Hf_norm Heq_unfold) as Hneq;
      unfold tm_subst0 in Hneq at 1 2; cbn [tm_subst scons] in Hneq.
    apply ND_AndI;
      [ eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hneq | exact Hcand_le_Bw]
      | exact Heq_unfold ].
  Qed.

  Lemma iter_two_bounds_eq_nd : forall G Delta u b1 b2,
    Forall (wf_fm G) Delta ->
    has_type G u (TyMu F) ->
    has_type G b1 TyN1 ->
    has_type G b2 TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u B) b1) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u B) b2) ->
    muIPV_nd G Delta
      (FmEq sigma (TmIter F sigma u step b1) (TmIter F sigma u step b2)).
  Proof.
    intros G Delta u b1 b2 HDel Hu Hb1 Hb2 HBu1 HBu2.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    pose proof (iter_fixed_norm_and_unfold_nd G Delta u b1 HDel Hu Hb1 HBu1) as Hall1.
    pose proof (iter_fixed_norm_and_unfold_nd G Delta u b2 HDel Hu Hb2 HBu2) as Hall2.
    set (phi := FmEq sigma
                  (TmIter F sigma (TmVar 0) step (tm_shift b1))
                  (TmIter F sigma (TmVar 0) step (tm_shift b2))).
    assert (HwPhi : wf_fm (TyMu F :: G) phi).
    { apply WF_Eq; apply iter_fixed_typed;
        [ apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; auto
        | apply T_Var; [solve_ctx | reflexivity]
        | apply has_type_weaken; auto ]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic (TyMu F) (TyMu F) u phi))
      by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G (TyMu F) (TyMu F) u phi HcMu Hu HwPhi (D0_Eq _ _ _))]).
    assert (Hall : muIPV_nd G Delta (FmBForallSub (TyMu F) (TyMu F) u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMu | exact Hu | exact HDel |].
      set (G1 := TyMu F :: G).
      assert (Hw : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F)) by (apply T_Out; exact Hw).
      set (IH_ante := ind_hyp_ante Intuitionistic (TyMu F) phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMu | exact Hout |].
        apply (wf_fm_ren G1 (TyMu F :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMu | exact HDel]. }
      assert (HIH : muIPV_nd G1 D1 IH_ante) by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu Hall1) as H1_sh.
      pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu Hall2) as H2_sh.
      assert (H1_d1 : muIPV_nd G1 D1 (fm_shift (FmBForallSub (TyMu F) (TyMu F) u
                (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmIter F sigma (TmVar 0) step (tm_shift b1))) (tm_subst0 (TmVar 0) B))
                       (FmEq sigma (TmIter F sigma (TmVar 0) step (tm_shift b1))
                         (tm_subst0 (TmMap F (TmOut (TmVar 0)) [TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b1))]) step))))))
        by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H1_sh); [exact HD1 | intros p Hp; right; right; exact Hp]).
      assert (H2_d1 : muIPV_nd G1 D1 (fm_shift (FmBForallSub (TyMu F) (TyMu F) u
                (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmIter F sigma (TmVar 0) step (tm_shift b2))) (tm_subst0 (TmVar 0) B))
                       (FmEq sigma (TmIter F sigma (TmVar 0) step (tm_shift b2))
                         (tm_subst0 (TmMap F (TmOut (TmVar 0)) [TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b2))]) step))))))
        by (eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H2_sh); [exact HD1 | intros p Hp; right; right; exact Hp]).
      unfold fm_shift in H1_d1, H2_d1; rewrite !fm_ren_BForallSub in H1_d1, H2_d1.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G1 D1 (TyMu F) (TyMu F) (TmVar 0) (tm_shift u) _
                    Hw (has_type_weaken _ _ _ _ HcMu Hu) H1_d1 Hw_sub_u) as Hu1.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G1 D1 (TyMu F) (TyMu F) (TmVar 0) (tm_shift u) _
                    Hw (has_type_weaken _ _ _ _ HcMu Hu) H2_d1 Hw_sub_u) as Hu2.
      rewrite fm_subst0_Var0_up_ren_S in Hu1, Hu2.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hu1) as Heq1.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hu2) as Heq2.
      set (g1 := TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b1))).
      set (g2 := TmIter F sigma (TmVar 0) step (tm_shift (tm_shift b2))).
      assert (Hmap_eq : muIPV_nd G1 D1
        (FmEq (ty_inst [sigma] F) (TmMap F (TmOut (TmVar 0)) [g1]) (TmMap F (TmOut (TmVar 0)) [g2]))).
      { apply (map_ext_nd F G1 D1 [TyMu F] [sigma] [g1] [g2] (TmOut (TmVar 0))
                 HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcSig; reflexivity) eq_refl HD1
                 (TB_Cons _ _ _ _ _ _ _ (iter_fixed_typed _ _ _ (T_Var (TyMu F :: G1) 0 (TyMu F) ltac:(solve_ctx) eq_refl) (has_type_weaken _ _ _ _ HcMu (has_type_weaken _ _ _ _ HcMu Hb1))) (TB_Nil _))
                 (TB_Cons _ _ _ _ _ _ _ (iter_fixed_typed _ _ _ (T_Var (TyMu F :: G1) 0 (TyMu F) ltac:(solve_ctx) eq_refl) (has_type_weaken _ _ _ _ HcMu (has_type_weaken _ _ _ _ HcMu Hb2))) (TB_Nil _))
                 ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F); exact Hout)).
        intros [| [|j]] aj bj bl br Eaj Ebj Ebl Ebr; simpl in *; try discriminate.
        inversion Eaj; inversion Ebj; inversion Ebl; inversion Ebr; subst aj bj bl br.
        rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F).
        set (G2 := TyMu F :: G1).
        set (D2 := FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
        assert (HD2 : Forall (wf_fm G2) D2).
        { unfold D2; constructor;
            [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; [exact HcMu | exact Hout]]
            | apply Forall_map_fm_shift; [exact HcMu | exact HD1] ]. }
        assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
          by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
        unfold IH_ante in HIH_w; simpl in HIH_w.
        change (muIPV_nd G2 D2
                  (FmBForallSub (TyMu F) (unfold_mu F) (tm_shift (TmOut (TmVar 0)))
                    (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G2 D2 (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                      (T_Var G2 0 (TyMu F) ltac:(solve_ctx) eq_refl)
                      (has_type_weaken _ _ _ _ HcMu Hout) HIH_w
                      (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
        rewrite fm_subst0_Var0_up_ren_S in Hinst.
        assert (Heq_p : fm_ren (up_ren S) phi = FmEq sigma g1 g2).
        { unfold phi, g1, g2; cbn [fm_ren]; rewrite !iter_fixed_ren; cbn [tm_ren up_ren].
          f_equal; f_equal; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
        rewrite Heq_p in Hinst; exact Hinst. }
      rewrite <- (ty_subst0_eq_ty_inst1 sigma F) in Hmap_eq.
      pose proof (ipv_eq_cong G1 D1 (ty_subst0 sigma F) sigma step _ _
                    (step_typed_any G1 ltac:(solve_ctx)) Hmap_eq) as Hstep_eq.
      eapply ipv_eq_trans; [exact Heq1 | eapply ipv_eq_trans; [exact Hstep_eq | apply ipv_eq_sym; exact Heq2]]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (TyMu F) (TyMu F) u u phi Hu Hu Hall
                  (sub_refl_nd (TyMu F) G Delta u HcMu HDel Hu)) as Hres.
    unfold phi, fm_subst0 in Hres; cbn [fm_subst] in Hres; rewrite !iter_fixed_subst in Hres.
    cbn [tm_subst scons] in Hres; rewrite !tm_subst_scons_shift in Hres; exact Hres.
  Qed.

  Theorem iter_monotone_norm_le_nd : forall G Delta u,
    Forall (wf_fm G) Delta ->
    has_type G u (TyMu F) ->
    muIPV_nd G Delta
      (FmSub TyN1 TyN1
        (TmNorm (TmIter F sigma u step (tm_subst0 u B)))
        (tm_subst0 u B)).
  Proof.
    intros G Delta u HDel Hu.
    assert (HBu : has_type G (tm_subst0 u B) TyN1) by (apply B_subst0_typed; exact Hu).
    pose proof (iter_fixed_norm_and_unfold_nd G Delta u (tm_subst0 u B) HDel Hu HBu
                  (sub_refl_nd TyN1 G Delta _ eq_refl HDel HBu)) as Hall.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (TyMu F) (TyMu F) u u _ Hu Hu Hall
                  (sub_refl_nd (TyMu F) G Delta u HcMu HDel Hu)) as Hres.
    pose proof (ND_AndE1 _ _ _ _ _ _ Hres) as Hn.
    unfold fm_subst0 in Hn; cbn [fm_subst] in Hn; rewrite tm_subst_Norm in Hn.
    rewrite iter_fixed_subst, (closed1_subst0_subst _ _ B (TmVar 0) _ HB) in Hn.
    cbn [tm_subst scons] in Hn; rewrite tm_subst_scons_shift in Hn; exact Hn.
  Qed.

  Theorem iter_monotone_beta_nd : forall G Delta v,
    Forall (wf_fm G) Delta ->
    has_type G v (unfold_mu F) ->
    muIPV_nd G Delta
      (FmEq sigma
        (TmIter F sigma (TmIn F v) step (tm_subst0 (TmIn F v) B))
        (tm_subst0
          (TmMap F v [TmIter F sigma (TmVar 0) step (tm_subst0 (TmVar 0) B)])
          step)).
  Proof.
    intros G Delta v HDel Hv.
    pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    assert (Hin : has_type G (TmIn F v) (TyMu F)) by (apply T_In; [exact HcMu | exact Hv]).
    assert (HBin : has_type G (tm_subst0 (TmIn F v) B) TyN1) by (apply B_subst0_typed; exact Hin).
    pose proof (iter_fixed_norm_and_unfold_nd G Delta (TmIn F v) (tm_subst0 (TmIn F v) B) HDel Hin HBin
                  (sub_refl_nd TyN1 G Delta _ eq_refl HDel HBin)) as Hall.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (TyMu F) (TyMu F) (TmIn F v) (TmIn F v) _ Hin Hin Hall
                  (sub_refl_nd (TyMu F) G Delta _ HcMu HDel Hin)) as Hres.
    pose proof (ND_AndE2 _ _ _ _ _ _ Hres) as Heq0.
    unfold fm_subst0 in Heq0; cbn [fm_subst] in Heq0.
    rewrite iter_fixed_subst, (closed1_subst0_subst _ _ step _ _ Hstep) in Heq0.
    change (tm_subst (scons (TmIn F v) TmVar)
              (TmMap F (TmOut (TmVar 0))
                [TmIter F sigma (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) B)))]))
      with (TmMap F (TmOut (TmIn F v))
              [tm_subst (up_tm (scons (TmIn F v) TmVar))
                (TmIter F sigma (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) B))))]) in Heq0.
    change (tm_subst (scons (TmIn F v) TmVar) (TmVar 0)) with (TmIn F v) in Heq0.
    rewrite tm_subst_scons_shift in Heq0.
    assert (Hbr_sub :
      tm_subst (up_tm (scons (TmIn F v) TmVar))
        (TmIter F sigma (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) B)))) =
      TmIter F sigma (TmVar 0) step (tm_shift (tm_subst0 (TmIn F v) B))).
    { rewrite iter_fixed_subst; cbn [tm_subst up_tm]; f_equal.
      rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
    rewrite Hbr_sub in Heq0.
    assert (Hbeta_out : muIPV_nd G Delta (FmEq (unfold_mu F) (TmOut (TmIn F v)) v))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G F v HcMu Hv)]).
    set (g_big := TmIter F sigma (TmVar 0) step (tm_shift (tm_subst0 (TmIn F v) B))).
    set (g_self := TmIter F sigma (TmVar 0) step (tm_subst0 (TmVar 0) B)).
    assert (Hg_big : has_type (TyMu F :: G) g_big sigma)
      by (apply iter_fixed_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hg_self : has_type (TyMu F :: G) g_self sigma)
      by (apply iter_fixed_typed; [apply T_Var; [solve_ctx | reflexivity] | apply B_subst0_typed; apply T_Var; [solve_ctx | reflexivity]]).
    assert (Hf_out : has_type (unfold_mu F :: G)
                       (tm_subst0 (TmMap F (TmVar 0) [tm_ren (up_ren S) g_big]) step) sigma).
    { eapply has_type_subst0_tm; [apply step_typed_any; apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx] |].
      rewrite (ty_subst0_eq_ty_inst1 sigma F).
      apply (T_Map (unfold_mu F :: G) F [TyMu F] [sigma] (TmVar 0) _
               ltac:(apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx])
               HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcSig; reflexivity) eq_refl
               ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F);
                     exact (T_Var (unfold_mu F :: G) 0 (unfold_mu F)
                              ltac:(apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx]) eq_refl))
               (has_type_branches_weaken G (unfold_mu F) [TyMu F] [sigma] [g_big] Hctx
                  (is_closed_unfold_mu F HcMu) ltac:(simpl; rewrite HcMu; reflexivity)
                  (TB_Cons _ _ _ _ _ _ _ Hg_big (TB_Nil _)))). }
    pose proof (ipv_eq_cong G Delta (unfold_mu F) sigma _ _ _ Hf_out Hbeta_out) as Hcout.
    unfold tm_subst0 in Hcout at 1 3.
    rewrite !(closed1_subst0_subst _ _ step _ _ Hstep) in Hcout.
    change (tm_subst (scons (TmOut (TmIn F v)) TmVar) (TmMap F (TmVar 0) [tm_ren (up_ren S) g_big]))
      with (TmMap F (TmOut (TmIn F v)) [tm_subst (up_tm (scons (TmOut (TmIn F v)) TmVar)) (tm_ren (up_ren S) g_big)]) in Hcout.
    change (tm_subst (scons v TmVar) (TmMap F (TmVar 0) [tm_ren (up_ren S) g_big]))
      with (TmMap F v [tm_subst (up_tm (scons v TmVar)) (tm_ren (up_ren S) g_big)]) in Hcout.
    assert (Hren_gbig : forall w, tm_subst (up_tm (scons w TmVar)) (tm_ren (up_ren S) g_big) = g_big)
      by (intro w; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    rewrite !Hren_gbig in Hcout.
    assert (Hmap_eq : muIPV_nd G Delta
      (FmEq (ty_inst [sigma] F) (TmMap F v [g_big]) (TmMap F v [g_self]))).
    { apply (map_ext_nd F G Delta [TyMu F] [sigma] [g_big] [g_self] v
               HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcSig; reflexivity) eq_refl HDel
               (TB_Cons _ _ _ _ _ _ _ Hg_big (TB_Nil _))
               (TB_Cons _ _ _ _ _ _ _ Hg_self (TB_Nil _))
               ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F); exact Hv)).
      intros [| [|j]] aj bj bl br Eaj Ebj Ebl Ebr; simpl in *; try discriminate.
      inversion Eaj; inversion Ebj; inversion Ebl; inversion Ebr; subst aj bj bl br.
      rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F).
      set (G1 := TyMu F :: G).
      set (D1 := FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift v) :: map fm_shift Delta).
      assert (Hw : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor;
          [ apply WF_Sub; [exact Hw | apply has_type_weaken; auto]
          | apply Forall_map_fm_shift; [exact HcMu | exact HDel] ]. }
      assert (Hw_sub_v : muIPV_nd G1 D1 (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift v)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hv1 : has_type G1 (tm_shift v) (unfold_mu F)) by (apply has_type_weaken; auto).
      assert (Hin1 : has_type G1 (TmIn F (tm_shift v)) (TyMu F)) by (apply T_In; auto).
      assert (HS4 : muIPV_nd G1 D1
                      (FmIff (FmSub (TyMu F) (TyMu F) (TmVar 0) (TmIn F (tm_shift v)))
                             (FmOr (FmGuardEq (TyMu F) (TyMu F) (FmEq (TyMu F) (TmVar 0) (TmIn F (tm_shift v))))
                                   (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift v)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_S4 Intuitionistic G1 (TyMu F) F (TmVar 0) (tm_shift v) HcMu Hw Hv1)]).
      assert (Hw_sub_in : muIPV_nd G1 D1 (FmSub (TyMu F) (TyMu F) (TmVar 0) (TmIn F (tm_shift v)))).
      { eapply (nd_iff_r _ _ _ _ _ _ HS4).
        apply ND_OrI2;
          [ apply wf_fm_GuardEq; [solve_ctx | intro; apply WF_Eq; auto]
          | exact Hw_sub_v ]. }
      assert (HBw_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (TmVar 0) B) (tm_shift (tm_subst0 (TmIn F v) B)))).
      { unfold tm_shift at 1; rewrite (closed1_subst0_ren _ _ B (TmIn F v) S HB).
        apply HB_mono; [exact HD1 | exact Hw | exact Hin1 | exact Hw_sub_in]. }
      apply iter_two_bounds_eq_nd;
        [ exact HD1
        | exact Hw
        | apply has_type_weaken; auto
        | apply B_subst0_typed; exact Hw
        | exact HBw_le
        | apply sub_refl_nd; [reflexivity | exact HD1 | apply B_subst0_typed; exact Hw] ]. }
    rewrite <- (ty_subst0_eq_ty_inst1 sigma F) in Hmap_eq.
    pose proof (ipv_eq_cong G Delta (ty_subst0 sigma F) sigma step _ _
                  (step_typed_any G Hctx) Hmap_eq) as Hstep_eq.
    eapply ipv_eq_trans; [exact Heq0 | eapply ipv_eq_trans; [exact Hcout | exact Hstep_eq]].
  Qed.
End IterMonotoneBound.

