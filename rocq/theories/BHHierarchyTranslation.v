(** * BHHierarchyTranslation: Section 7.4: [(-)^*] on [\Sigma^\prec_i, \Pi^\prec_i] (Theorem 7.10(b)). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHClassicalTheories.

(* ========================================================================= *)
(** *** Theorem 7.10(b), Direction 2: [(-)^*] Maps [\Sigma^\prec_i, \Pi^\prec_i]
        into [\Sigma^b_i, \Pi^b_i] up to [\mathsf{PV}_1]-Equivalence          *)
(* ========================================================================= *)

Lemma count_lt_of_tal2bin_nd : forall G Delta k n,
  Forall (wf_fm G) Delta ->
  has_type G k TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 k n) ->
  muIPV_nd G Delta (FmEq TyN1 (TmCountLt n (TmTal2Bin k)) k).
Proof.
  intros G Delta k n HDel Hk Hn Hkn.
  pose proof (tal2bin_mono_nd G Delta k n HDel Hk Hn Hkn) as Hle.
  pose proof (count_lt_roundtrip_nd G Delta n (TmTal2Bin k) HDel Hn
                (has_type_Tal2Bin G k Hk) Hle) as Hrt.
  exact (tal2bin_inj_nd G Delta (TmCountLt n (TmTal2Bin k)) k HDel
           (has_type_CountLt G n (TmTal2Bin k) Hn (has_type_Tal2Bin G k Hk)) Hk Hrt).
Qed.

Definition nth_sub_tm (sigma tau : ty) (s_sh : tm) : tm :=
  TmHeadDef sigma (def_tm sigma)
    (TmDropList sigma (subs_list_ap sigma tau s_sh)
      (TmCountLt (TmNorm s_sh) (TmVar 0))).

Lemma has_type_nth_sub_tm : forall G sigma tau s,
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G s tau ->
  has_type (TyW2 :: G) (nth_sub_tm sigma tau (tm_shift s)) sigma.
Proof.
  intros G sigma tau s Hs Einh_s Ht Hs_ty.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hs1 : has_type (TyW2 :: G) (tm_shift s) tau)
    by (apply has_type_weaken; [reflexivity | exact Hs_ty]).
  unfold nth_sub_tm.
  apply has_type_HeadDef;
    [ exact Hs
    | exact (has_type_def_tm_ctx (TyW2 :: G) sigma Hc1 Hs Einh_s)
    | apply has_type_DropList;
        [ exact Hs
        | apply has_type_subs_list_ap; [exact Hs | exact Ht | exact Hs1]
        | apply has_type_CountLt;
            [ eapply T_Norm; exact Hs1
            | apply T_Var; [exact Hc1 | reflexivity] ] ] ].
Qed.

Lemma tm_subst0_nth_sub_tm : forall sigma tau s w,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_subst (scons w TmVar) (nth_sub_tm sigma tau (tm_shift s)) =
  TmHeadDef sigma (def_tm sigma)
    (TmDropList sigma (subs_list_ap sigma tau s)
      (TmCountLt (TmNorm s) w)).
Proof.
  intros sigma tau s w Hs Ht.
  unfold nth_sub_tm.
  rewrite tm_subst_HeadDef, tm_subst_def_tm, tm_subst_DropList,
          (tm_subst_subs_list_ap sigma tau _ _ Hs Ht), tm_subst_CountLt;
    cbn [tm_subst scons]; rewrite !tm_subst_scons_shift; reflexivity.
Qed.

Lemma tm_ren_up_nth_sub_tm : forall sigma tau s,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_ren (up_ren S) (nth_sub_tm sigma tau (tm_shift s)) =
  nth_sub_tm sigma tau (tm_shift (tm_shift s)).
Proof.
  intros sigma tau s Hs Ht.
  unfold nth_sub_tm.
  rewrite tm_ren_HeadDef, tm_ren_def_tm, tm_ren_DropList,
          (tm_ren_subs_list_ap sigma tau _ _ Hs Ht), tm_ren_CountLt;
    cbn [tm_ren up_ren]; rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma bexists_sub_indexed_iff_nd : forall G sigma tau s phi,
  is_inhabited sigma = true ->
  has_type G s tau ->
  wf_fm (sigma :: G) phi ->
  muIPV_nd G []
    (FmIff
      (FmBExistsSub sigma tau s phi)
      (FmExists TyW2
        (FmAnd
          (FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift s)))))
          (FmAnd
            (FmSub sigma tau (nth_sub_tm sigma tau (tm_shift s)) (tm_shift s))
            (fm_subst (scons (nth_sub_tm sigma tau (tm_shift s)) (fun j => TmVar (S j))) phi))))).
Proof.
  intros G sigma tau s phi Einh_s Hs_ty Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  pose proof (has_type_closed _ _ _ Hs_ty) as Ht.
  pose proof (wf_fm_wf_ctx _ _ Hwphi) as HcsG;
    unfold wf_ctx in HcsG; simpl in HcsG; apply andb_true_iff in HcsG as [Hs _].
  set (nv := nth_sub_tm sigma tau (tm_shift s)).
  assert (Hnv : has_type (TyW2 :: G) nv sigma)
    by exact (has_type_nth_sub_tm G sigma tau s Hs Einh_s Ht Hs_ty).
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hs1 : has_type (TyW2 :: G) (tm_shift s) tau)
    by (apply has_type_weaken; [reflexivity | exact Hs_ty]).
  set (sub_n := scons nv (fun j => TmVar (S j))).
  assert (Hsub_n : forall x a, nth_error (sigma :: G) x = Some a -> has_type (TyW2 :: G) (sub_n x) a).
  { intros [|x] a Hnth; simpl in *;
      [inversion Hnth; subst; exact Hnv | apply T_Var; [exact HcW | exact Hnth]]. }
  set (B1 := FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift s))))).
  set (B2 := FmSub sigma tau nv (tm_shift s)).
  set (B3 := fm_subst sub_n phi).
  assert (HwB1 : wf_fm (TyW2 :: G) B1)
    by (apply wf_fm_DyadicLe;
          [ apply T_Var; [exact HcW | reflexivity]
          | apply has_type_W2LenDyadic, has_type_TmUnaryW2; eapply T_Norm; exact Hs1 ]).
  assert (HwB2 : wf_fm (TyW2 :: G) B2) by (apply WF_Sub; [exact Hnv | exact Hs1]).
  assert (HwB3 : wf_fm (TyW2 :: G) B3) by (eapply wf_fm_subst; [exact Hwphi | exact HcW | exact Hsub_n]).
  assert (HwLHS : wf_fm G (FmBExistsSub sigma tau s phi))
    by (eapply wf_fm_BExistsSub; [exact Hs | exact Hs_ty | exact Hwphi]).
  assert (HwRHS : wf_fm G (FmExists TyW2 (FmAnd B1 (FmAnd B2 B3))))
    by (apply WF_Exists; [reflexivity | apply WF_And; [exact HwB1 | apply WF_And; [exact HwB2 | exact HwB3]]]).
  apply ipv_iff_intro; [exact HwLHS | exact HwRHS | |].
  - (* LHS -> RHS *)
    set (D1 := [FmBExistsSub sigma tau s phi]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwLHS | constructor]).
    apply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf _) G D1 sigma tau s phi (FmExists TyW2 (FmAnd B1 (FmAnd B2 B3)))
             HwRHS Hs_ty (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G D1 _ Hctx HD1 (or_introl eq_refl))).
    assert (HcS : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; [exact Hs | exact Hctx]).
    set (DS := FmSub sigma tau (TmVar 0) (tm_shift s) :: phi :: map fm_shift D1).
    assert (Hy : has_type (sigma :: G) (TmVar 0) sigma) by (apply T_Var; [exact HcS | reflexivity]).
    assert (HsS : has_type (sigma :: G) (tm_shift s) tau) by (apply has_type_weaken; [exact Hs | exact Hs_ty]).
    assert (HDS : Forall (wf_fm (sigma :: G)) DS)
      by (constructor; [apply WF_Sub; [exact Hy | exact HsS] | constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]]).
    set (ell := subs_list_ap sigma tau (tm_shift s)).
    assert (Hell : has_type (sigma :: G) ell (TyList sigma))
      by (apply has_type_subs_list_ap; [exact Hs | exact Ht | exact HsS]).
    pose proof (nd_iff_r _ _ _ _ _ _
                  (subs_list_mem_iff_nd sigma tau (sigma :: G) DS (TmVar 0) (tm_shift s) Hs Ht HDS Hy HsS)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) (sigma :: G) DS _ HcS HDS (or_introl eq_refl))) as Hmem.
    pose proof (ND_ImpE _ _ _ _ _ _
                  (memList_to_drop_head_nd sigma (sigma :: G) DS (def_tm sigma) (TmVar 0) ell
                     Hs HDS (has_type_def_tm_ctx _ _ HcS Hs Einh_s) Hy Hell)
                  Hmem) as Hex_k.
    set (GoalS := fm_shift (FmExists TyW2 (FmAnd B1 (FmAnd B2 B3)))).
    assert (HwGoalS : wf_fm (sigma :: G) GoalS) by (apply wf_fm_weaken; [exact Hs | exact HwRHS]).
    apply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf _) (sigma :: G) DS TyN1 TyN1 (TmListLen sigma ell)
             (FmEq sigma (TmHeadDef sigma (tm_shift (def_tm sigma)) (TmDropList sigma (tm_shift ell) (TmVar 0))) (TmVar 1))
             GoalS HwGoalS (has_type_ListLen _ _ _ Hell) Hex_k).
    set (G2 := TyN1 :: sigma :: G).
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact HcS]).
    assert (Hk : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hy2 : has_type G2 (TmVar 1) sigma) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hs2 : has_type G2 (tm_shift (tm_shift s)) tau) by (apply has_type_weaken; [reflexivity | exact HsS]).
    assert (Hell2 : has_type G2 (tm_shift ell) (TyList sigma)) by (apply has_type_weaken; [reflexivity | exact Hell]).
    set (Eq_hd := FmEq sigma (TmHeadDef sigma (tm_shift (def_tm sigma)) (TmDropList sigma (tm_shift ell) (TmVar 0))) (TmVar 1)).
    set (D2 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift (TmListLen sigma ell)) :: Eq_hd :: map fm_shift DS).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Sub; [exact Hk | apply has_type_weaken; [reflexivity | apply has_type_ListLen; exact Hell]] |].
      constructor.
      - apply WF_Eq;
          [ apply has_type_HeadDef;
              [ exact Hs
              | apply has_type_weaken; [reflexivity | exact (has_type_def_tm_ctx _ _ HcS Hs Einh_s)]
              | apply has_type_DropList; [exact Hs | exact Hell2 | exact Hk] ]
          | exact Hy2 ].
      - apply Forall_map_fm_shift; [reflexivity | exact HDS]. }
    assert (Hk_le_ns : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (tm_shift (tm_shift s))))).
    { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ Hc2 HD2 (or_introl eq_refl)) as Hk_len.
      unfold tm_shift in Hk_len at 1; rewrite tm_ren_ListLen in Hk_len;
        unfold ell in Hk_len; rewrite (tm_ren_subs_list_ap sigma tau S _ Hs Ht) in Hk_len.
      eapply ipv_sub_trans; [exact Hk_len |].
      exact (subs_list_len_le_nd sigma tau G2 D2 (tm_shift (tm_shift s)) Hs Ht HD2 Hs2). }
    set (w := TmTal2Bin (TmVar 0)).
    assert (Hw_ty : has_type G2 w TyW2) by (apply has_type_Tal2Bin; exact Hk).
    assert (HGoal2_eq :
      fm_shift GoalS =
      FmExists TyW2
        (FmAnd
          (FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift (tm_shift (tm_shift s)))))))
          (FmAnd
            (FmSub sigma tau (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s)))) (tm_shift (tm_shift (tm_shift s))))
            (fm_subst (scons (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s))))
                             (fun j => TmVar (S (S (S j))))) phi)))).
    { unfold GoalS, B1, B2, B3, sub_n, nv, fm_shift.
      cbn [fm_ren]; f_equal; f_equal.
      - unfold FmDyadicLe; cbn [fm_ren]; rewrite !tm_ren_DyadicLe, !tm_ren_W2LenDyadic,
          !tm_ren_TmUnaryW2, ?tm_ren_True; cbn [tm_ren up_ren]; rewrite !up_ren_tm_shift; reflexivity.
      - f_equal.
        + cbn [fm_ren]; rewrite !tm_ren_up_nth_sub_tm by assumption; rewrite !up_ren_tm_shift; reflexivity.
        + rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; cbn [scons];
            [rewrite !tm_ren_up_nth_sub_tm by assumption; reflexivity | reflexivity]. }
    rewrite HGoal2_eq.
    apply ND_ExistsI with (t := w).
    + assert (Hc3 : wf_ctx (TyW2 :: G2) = true) by (apply wf_ctx_cons; [reflexivity | exact Hc2]).
      assert (Hs3 : has_type (TyW2 :: G2) (tm_shift (tm_shift (tm_shift s))) tau)
        by (apply has_type_weaken; [reflexivity | exact Hs2]).
      apply WF_And.
      * apply wf_fm_DyadicLe;
          [ apply T_Var; [exact Hc3 | reflexivity]
          | apply has_type_W2LenDyadic, has_type_TmUnaryW2; eapply T_Norm; exact Hs3 ].
      * apply WF_And.
        -- apply WF_Sub; [exact (has_type_nth_sub_tm G2 sigma tau (tm_shift (tm_shift s)) Hs Einh_s Ht Hs2) | exact Hs3].
        -- eapply wf_fm_subst; [exact Hwphi | exact Hc3 |].
           intros [|j] a Ha; simpl in *;
             [ inversion Ha; subst a; exact (has_type_nth_sub_tm G2 sigma tau (tm_shift (tm_shift s)) Hs Einh_s Ht Hs2)
             | apply T_Var; [exact Hc3 | exact Ha] ].
    + exact Hw_ty.
    + unfold fm_subst0; cbn [fm_subst]; rewrite fm_subst_DyadicLe;
        cbn [tm_subst scons];
        rewrite !tm_subst_W2LenDyadic, !tm_subst_TmUnaryW2;
        cbn [tm_subst]; rewrite !tm_subst_scons_shift,
        (tm_subst0_nth_sub_tm sigma tau (tm_shift (tm_shift s)) w Hs Ht),
        fm_subst_comp.
      replace (fm_subst (fun x => tm_subst (scons w TmVar)
                          (scons (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s))))
                                 (fun j => TmVar (S (S (S j)))) x)) phi)
        with (fm_subst (scons (TmHeadDef sigma (def_tm sigma)
                                (TmDropList sigma (subs_list_ap sigma tau (tm_shift (tm_shift s)))
                                  (TmCountLt (TmNorm (tm_shift (tm_shift s))) w)))
                              (fun j => TmVar (S (S j)))) phi).
      * apply ND_AndI.
        -- pose proof (tal2bin_mono_nd G2 D2 (TmVar 0) (TmNorm (tm_shift (tm_shift s))) HD2
                         Hk (T_Norm _ _ _ Hs2) Hk_le_ns) as Hm1.
           pose proof (w2_len_dyadic_eq_tal2bin_nd G2 D2 (TmUnaryW2 (TmNorm (tm_shift (tm_shift s)))) HD2
                         (has_type_TmUnaryW2 G2 _ (T_Norm _ _ _ Hs2))) as Hwl.
           pose proof (unary_w2_len_eq_nd G2 D2 (TmNorm (tm_shift (tm_shift s))) HD2 (T_Norm _ _ _ Hs2)) as Hul.
           assert (Hft : has_type (TyN1 :: G2) (TmTal2Bin (TmVar 0)) TyW2)
             by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
           pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hft Hul) as Htul;
             unfold tm_subst0 in Htul; rewrite !tm_subst_Tal2Bin in Htul; cbn [tm_subst scons] in Htul.
           pose proof (ipv_eq_trans _ _ _ _ _ _ Hwl Htul) as Hrhs_eq.
           exact (ipv_FmDyadicLe_cong_nd G2 D2 w w _ _
                    (ND_EqI _ _ G2 D2 TyW2 w HD2 Hw_ty) (ipv_eq_sym _ _ _ _ _ Hrhs_eq) Hm1).
        -- pose proof (count_lt_of_tal2bin_nd G2 D2 (TmVar 0) (TmNorm (tm_shift (tm_shift s)))
                         HD2 Hk (T_Norm _ _ _ Hs2) Hk_le_ns) as Hcl_eq.
           set (hd_fn := TmHeadDef sigma (def_tm sigma)
                           (TmDropList sigma (subs_list_ap sigma tau (tm_shift (tm_shift (tm_shift s)))) (TmVar 0))).
           assert (Hhd_fn : has_type (TyN1 :: G2) hd_fn sigma).
           { unfold hd_fn; apply has_type_HeadDef;
               [ exact Hs
               | exact (has_type_def_tm_ctx (TyN1 :: G2) sigma (wf_ctx_cons TyN1 G2 eq_refl Hc2) Hs Einh_s)
               | apply has_type_DropList;
                   [ exact Hs
                   | apply has_type_subs_list_ap; [exact Hs | exact Ht | apply has_type_weaken; [reflexivity | exact Hs2]]
                   | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] ] ]. }
           pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hhd_fn Hcl_eq) as Hhd_cong;
             unfold hd_fn, tm_subst0 in Hhd_cong;
             rewrite !tm_subst_HeadDef, !tm_subst_def_tm, !tm_subst_DropList,
                     !(tm_subst_subs_list_ap sigma tau _ _ Hs Ht), !tm_subst_scons_shift in Hhd_cong;
             cbn [tm_subst scons] in Hhd_cong.
           assert (Heq_hd_hyp : muIPV_nd G2 D2 Eq_hd)
             by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; left; reflexivity]).
           unfold Eq_hd, tm_shift in Heq_hd_hyp;
             rewrite tm_ren_def_tm in Heq_hd_hyp;
             unfold ell in Heq_hd_hyp; rewrite (tm_ren_subs_list_ap sigma tau S _ Hs Ht) in Heq_hd_hyp;
             fold (tm_shift (tm_shift s)) in Heq_hd_hyp.
           pose proof (ipv_eq_trans _ _ _ _ _ _ Hhd_cong Heq_hd_hyp) as Hnth_eq_y.
           set (nth_w := TmHeadDef sigma (def_tm sigma)
                           (TmDropList sigma (subs_list_ap sigma tau (tm_shift (tm_shift s)))
                             (TmCountLt (TmNorm (tm_shift (tm_shift s))) w))).
           fold nth_w in Hnth_eq_y |- *.
           apply ND_AndI.
           ++ assert (Hy_sub : muIPV_nd G2 D2 (fm_shift (FmSub sigma tau (TmVar 0) (tm_shift s))))
                by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; right; left; reflexivity]).
              cbn [fm_shift fm_ren tm_ren] in Hy_sub; fold (tm_shift (tm_shift s)) in Hy_sub.
              set (Psub := FmSub sigma tau (TmVar 0) (tm_shift (tm_shift (tm_shift s)))).
              replace (FmSub sigma tau nth_w (tm_shift (tm_shift s))) with (fm_subst0 nth_w Psub)
                by (unfold Psub, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
              eapply ND_EqE with (s := TmVar 1);
                [ unfold Psub; apply WF_Sub;
                    [ apply T_Var; [apply wf_ctx_cons; [exact Hs | exact Hc2] | reflexivity]
                    | apply has_type_weaken; [exact Hs | exact Hs2] ]
                | apply ipv_eq_sym; exact Hnth_eq_y
                | unfold Psub, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift; exact Hy_sub ].
           ++ assert (Hphi_y : muIPV_nd G2 D2 (fm_shift phi))
                by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; right; right; left; reflexivity]).
              set (Pphi := fm_ren (scons 0 (fun j => S (S (S j)))) phi).
              assert (HwPphi : wf_fm (sigma :: G2) Pphi).
              { unfold Pphi; eapply wf_fm_ren; [exact Hwphi | apply wf_ctx_cons; [exact Hs | exact Hc2] |].
                intros [|j] a Ha; simpl in *; exact Ha. }
              assert (HP_at : forall u,
                fm_subst0 u Pphi = fm_subst (scons u (fun j => TmVar (S (S j)))) phi).
              { intro u; unfold Pphi, fm_subst0; rewrite fm_subst_ren;
                  apply fm_subst_ext; intros [|j]; reflexivity. }
              rewrite <- (HP_at nth_w).
              eapply ND_EqE with (s := TmVar 1);
                [ exact HwPphi
                | apply ipv_eq_sym; exact Hnth_eq_y
                | rewrite (HP_at (TmVar 1));
                    replace (fm_subst (scons (TmVar 1) (fun j => TmVar (S (S j)))) phi) with (fm_shift phi)
                      by (unfold fm_shift; rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|j]; reflexivity);
                    exact Hphi_y ].
      * apply fm_subst_ext; intros [|j]; cbn [scons tm_subst];
          [ symmetry; exact (tm_subst0_nth_sub_tm sigma tau (tm_shift (tm_shift s)) w Hs Ht)
          | reflexivity ].
  - (* RHS -> LHS *)
    set (D1 := [FmExists TyW2 (FmAnd B1 (FmAnd B2 B3))]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwRHS | constructor]).
    eapply ND_ExistsE; [exact HwLHS | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] |].
    set (DW := FmAnd B1 (FmAnd B2 B3) :: map fm_shift D1).
    assert (HDW : Forall (wf_fm (TyW2 :: G)) DW)
      by (constructor; [apply WF_And; [exact HwB1 | apply WF_And; [exact HwB2 | exact HwB3]] | apply Forall_map_fm_shift; auto]).
    pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) DW _ HcW HDW (or_introl eq_refl)) as Hh.
    pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh)) as HB2_h.
    pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh)) as HB3_h.
    unfold fm_shift; rewrite fm_ren_BExistsSub.
    apply (ipv_bexists_sub_intro (TyW2 :: G) DW sigma tau nv (tm_shift s) (fm_ren (up_ren S) phi)
             (wf_fm_ren (sigma :: G) (sigma :: TyW2 :: G) (up_ren S) phi Hwphi
                (wf_ctx_cons sigma (TyW2 :: G) Hs HcW)
                (fun x a Ha => match x as x0 return (nth_error (sigma :: G) x0 = Some a -> nth_error (sigma :: TyW2 :: G) (up_ren S x0) = Some a) with 0 => fun H0 => H0 | S j => fun Hj => Hj end Ha))
             Hnv Hs1 HB2_h).
    unfold fm_subst0; rewrite fm_subst_ren.
    replace (fm_subst (fun x => scons nv TmVar (up_ren S x)) phi) with B3; [exact HB3_h |].
    unfold B3, sub_n; apply fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma bforall_sub_indexed_iff_nd : forall G sigma tau s phi,
  is_inhabited sigma = true ->
  has_type G s tau ->
  wf_fm (sigma :: G) phi ->
  muIPV_nd G []
    (FmIff
      (FmBForallSub sigma tau s phi)
      (FmForall TyW2
        (FmImp
          (FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift s)))))
          (FmImp
            (FmSub sigma tau (nth_sub_tm sigma tau (tm_shift s)) (tm_shift s))
            (fm_subst (scons (nth_sub_tm sigma tau (tm_shift s)) (fun j => TmVar (S j))) phi))))).
Proof.
  intros G sigma tau s phi Einh_s Hs_ty Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  pose proof (has_type_closed _ _ _ Hs_ty) as Ht.
  pose proof (wf_fm_wf_ctx _ _ Hwphi) as HcsG;
    unfold wf_ctx in HcsG; simpl in HcsG; apply andb_true_iff in HcsG as [Hs _].
  set (nv := nth_sub_tm sigma tau (tm_shift s)).
  assert (Hnv : has_type (TyW2 :: G) nv sigma)
    by exact (has_type_nth_sub_tm G sigma tau s Hs Einh_s Ht Hs_ty).
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hs1 : has_type (TyW2 :: G) (tm_shift s) tau)
    by (apply has_type_weaken; [reflexivity | exact Hs_ty]).
  set (sub_n := scons nv (fun j => TmVar (S j))).
  assert (Hsub_n : forall x a, nth_error (sigma :: G) x = Some a -> has_type (TyW2 :: G) (sub_n x) a).
  { intros [|x] a Hnth; simpl in *;
      [inversion Hnth; subst; exact Hnv | apply T_Var; [exact HcW | exact Hnth]]. }
  set (B1 := FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift s))))).
  set (B2 := FmSub sigma tau nv (tm_shift s)).
  set (B3 := fm_subst sub_n phi).
  assert (HwB1 : wf_fm (TyW2 :: G) B1)
    by (apply wf_fm_DyadicLe;
          [ apply T_Var; [exact HcW | reflexivity]
          | apply has_type_W2LenDyadic, has_type_TmUnaryW2; eapply T_Norm; exact Hs1 ]).
  assert (HwB2 : wf_fm (TyW2 :: G) B2) by (apply WF_Sub; [exact Hnv | exact Hs1]).
  assert (HwB3 : wf_fm (TyW2 :: G) B3) by (eapply wf_fm_subst; [exact Hwphi | exact HcW | exact Hsub_n]).
  assert (HwLHS : wf_fm G (FmBForallSub sigma tau s phi))
    by (eapply wf_fm_BForallSub; [exact Hs | exact Hs_ty | exact Hwphi]).
  assert (HwRHS : wf_fm G (FmForall TyW2 (FmImp B1 (FmImp B2 B3))))
    by (apply WF_Forall; [reflexivity | apply WF_Imp; [exact HwB1 | apply WF_Imp; [exact HwB2 | exact HwB3]]]).
  apply ipv_iff_intro; [exact HwLHS | exact HwRHS | |].
  - (* LHS -> RHS *)
    set (D1 := [FmBForallSub sigma tau s phi]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwLHS | constructor]).
    apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    apply ND_ImpI; [exact HwB1 | apply ND_ImpI; [exact HwB2 |]].
    set (DW := B2 :: B1 :: map fm_shift D1).
    assert (HDW : Forall (wf_fm (TyW2 :: G)) DW)
      by (constructor; [exact HwB2 | constructor; [exact HwB1 | apply Forall_map_fm_shift; auto]]).
    assert (Hfa : muIPV_nd (TyW2 :: G) DW (fm_shift (FmBForallSub sigma tau s phi)))
      by (apply ND_Hyp; [exact HcW | exact HDW | right; right; left; reflexivity]).
    unfold fm_shift in Hfa; rewrite fm_ren_BForallSub in Hfa.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf _) (TyW2 :: G) DW sigma tau nv (tm_shift s)
                  (fm_ren (up_ren S) phi) Hnv Hs1 Hfa
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) (TyW2 :: G) DW _ HcW HDW (or_introl eq_refl))) as Hinst.
    unfold fm_subst0 in Hinst; rewrite fm_subst_ren in Hinst.
    replace B3 with (fm_subst (fun x => scons nv TmVar (up_ren S x)) phi); [exact Hinst |].
    unfold B3, sub_n; apply fm_subst_ext; intros [|j]; reflexivity.
  - (* RHS -> LHS *)
    set (D1 := [FmForall TyW2 (FmImp B1 (FmImp B2 B3))]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwRHS | constructor]).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf _)); [exact Hs | exact Hs_ty | exact HD1 |].
    assert (HcS : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; [exact Hs | exact Hctx]).
    set (DS := FmSub sigma tau (TmVar 0) (tm_shift s) :: map fm_shift D1).
    assert (Hy : has_type (sigma :: G) (TmVar 0) sigma) by (apply T_Var; [exact HcS | reflexivity]).
    assert (HsS : has_type (sigma :: G) (tm_shift s) tau) by (apply has_type_weaken; [exact Hs | exact Hs_ty]).
    assert (HDS : Forall (wf_fm (sigma :: G)) DS)
      by (constructor; [apply WF_Sub; [exact Hy | exact HsS] | apply Forall_map_fm_shift; auto]).
    set (ell := subs_list_ap sigma tau (tm_shift s)).
    assert (Hell : has_type (sigma :: G) ell (TyList sigma))
      by (apply has_type_subs_list_ap; [exact Hs | exact Ht | exact HsS]).
    pose proof (nd_iff_r _ _ _ _ _ _
                  (subs_list_mem_iff_nd sigma tau (sigma :: G) DS (TmVar 0) (tm_shift s) Hs Ht HDS Hy HsS)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) (sigma :: G) DS _ HcS HDS (or_introl eq_refl))) as Hmem.
    pose proof (ND_ImpE _ _ _ _ _ _
                  (memList_to_drop_head_nd sigma (sigma :: G) DS (def_tm sigma) (TmVar 0) ell
                     Hs HDS (has_type_def_tm_ctx _ _ HcS Hs Einh_s) Hy Hell)
                  Hmem) as Hex_k.
    apply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf _) (sigma :: G) DS TyN1 TyN1 (TmListLen sigma ell)
             (FmEq sigma (TmHeadDef sigma (tm_shift (def_tm sigma)) (TmDropList sigma (tm_shift ell) (TmVar 0))) (TmVar 1))
             phi Hwphi (has_type_ListLen _ _ _ Hell) Hex_k).
    set (G2 := TyN1 :: sigma :: G).
    assert (Hc2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact HcS]).
    assert (Hk : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hy2 : has_type G2 (TmVar 1) sigma) by (apply T_Var; [exact Hc2 | reflexivity]).
    assert (Hs2 : has_type G2 (tm_shift (tm_shift s)) tau) by (apply has_type_weaken; [reflexivity | exact HsS]).
    assert (Hell2 : has_type G2 (tm_shift ell) (TyList sigma)) by (apply has_type_weaken; [reflexivity | exact Hell]).
    set (Eq_hd := FmEq sigma (TmHeadDef sigma (tm_shift (def_tm sigma)) (TmDropList sigma (tm_shift ell) (TmVar 0))) (TmVar 1)).
    set (D2 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift (TmListLen sigma ell)) :: Eq_hd :: map fm_shift DS).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Sub; [exact Hk | apply has_type_weaken; [reflexivity | apply has_type_ListLen; exact Hell]] |].
      constructor.
      - apply WF_Eq;
          [ apply has_type_HeadDef;
              [ exact Hs
              | apply has_type_weaken; [reflexivity | exact (has_type_def_tm_ctx _ _ HcS Hs Einh_s)]
              | apply has_type_DropList; [exact Hs | exact Hell2 | exact Hk] ]
          | exact Hy2 ].
      - apply Forall_map_fm_shift; [reflexivity | exact HDS]. }
    assert (Hk_le_ns : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmVar 0) (TmNorm (tm_shift (tm_shift s))))).
    { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ Hc2 HD2 (or_introl eq_refl)) as Hk_len.
      unfold tm_shift in Hk_len at 1; rewrite tm_ren_ListLen in Hk_len;
        unfold ell in Hk_len; rewrite (tm_ren_subs_list_ap sigma tau S _ Hs Ht) in Hk_len.
      eapply ipv_sub_trans; [exact Hk_len |].
      exact (subs_list_len_le_nd sigma tau G2 D2 (tm_shift (tm_shift s)) Hs Ht HD2 Hs2). }
    set (w := TmTal2Bin (TmVar 0)).
    assert (Hw_ty : has_type G2 w TyW2) by (apply has_type_Tal2Bin; exact Hk).
    assert (Hfa2 : muIPV_nd G2 D2 (fm_shift (fm_shift (FmForall TyW2 (FmImp B1 (FmImp B2 B3))))))
      by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; right; right; left; reflexivity]).
    assert (Hfa2_eq :
      fm_shift (fm_shift (FmForall TyW2 (FmImp B1 (FmImp B2 B3)))) =
      FmForall TyW2
        (FmImp
          (FmDyadicLe (TmVar 0) (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift (tm_shift (tm_shift s)))))))
          (FmImp
            (FmSub sigma tau (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s)))) (tm_shift (tm_shift (tm_shift s))))
            (fm_subst (scons (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s))))
                             (fun j => TmVar (S (S (S j))))) phi)))).
    { unfold B1, B2, B3, sub_n, nv, fm_shift.
      cbn [fm_ren]; f_equal; f_equal.
      - unfold FmDyadicLe; cbn [fm_ren]; rewrite !tm_ren_DyadicLe, !tm_ren_W2LenDyadic,
          !tm_ren_TmUnaryW2, ?tm_ren_True; cbn [tm_ren up_ren]; rewrite !up_ren_tm_shift; reflexivity.
      - f_equal.
        + cbn [fm_ren]; rewrite !tm_ren_up_nth_sub_tm by assumption; rewrite !up_ren_tm_shift; reflexivity.
        + rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; cbn [scons tm_subst];
            [rewrite !tm_ren_up_nth_sub_tm by assumption; reflexivity | reflexivity]. }
    rewrite Hfa2_eq in Hfa2.
    pose proof (ND_ForallE _ _ G2 D2 TyW2 _ w Hw_ty Hfa2) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite fm_subst_DyadicLe in Hinst;
      cbn [tm_subst scons] in Hinst;
      rewrite !tm_subst_W2LenDyadic, !tm_subst_TmUnaryW2 in Hinst;
      cbn [tm_subst] in Hinst; rewrite !tm_subst_scons_shift,
      (tm_subst0_nth_sub_tm sigma tau (tm_shift (tm_shift s)) w Hs Ht),
      fm_subst_comp in Hinst.
    set (nth_w := TmHeadDef sigma (def_tm sigma)
                    (TmDropList sigma (subs_list_ap sigma tau (tm_shift (tm_shift s)))
                      (TmCountLt (TmNorm (tm_shift (tm_shift s))) w))).
    assert (HB1_w : muIPV_nd G2 D2 (FmDyadicLe w (TmW2LenDyadic (TmUnaryW2 (TmNorm (tm_shift (tm_shift s))))))).
    { pose proof (tal2bin_mono_nd G2 D2 (TmVar 0) (TmNorm (tm_shift (tm_shift s))) HD2
                    Hk (T_Norm _ _ _ Hs2) Hk_le_ns) as Hm1.
      pose proof (w2_len_dyadic_eq_tal2bin_nd G2 D2 (TmUnaryW2 (TmNorm (tm_shift (tm_shift s)))) HD2
                    (has_type_TmUnaryW2 G2 _ (T_Norm _ _ _ Hs2))) as Hwl.
      pose proof (unary_w2_len_eq_nd G2 D2 (TmNorm (tm_shift (tm_shift s))) HD2 (T_Norm _ _ _ Hs2)) as Hul.
      assert (Hft : has_type (TyN1 :: G2) (TmTal2Bin (TmVar 0)) TyW2)
        by (apply has_type_Tal2Bin, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hft Hul) as Htul;
        unfold tm_subst0 in Htul; rewrite !tm_subst_Tal2Bin in Htul; cbn [tm_subst scons] in Htul.
      pose proof (ipv_eq_trans _ _ _ _ _ _ Hwl Htul) as Hrhs_eq.
      exact (ipv_FmDyadicLe_cong_nd G2 D2 w w _ _
               (ND_EqI _ _ G2 D2 TyW2 w HD2 Hw_ty) (ipv_eq_sym _ _ _ _ _ Hrhs_eq) Hm1). }
    pose proof (count_lt_of_tal2bin_nd G2 D2 (TmVar 0) (TmNorm (tm_shift (tm_shift s)))
                  HD2 Hk (T_Norm _ _ _ Hs2) Hk_le_ns) as Hcl_eq.
    set (hd_fn := TmHeadDef sigma (def_tm sigma)
                    (TmDropList sigma (subs_list_ap sigma tau (tm_shift (tm_shift (tm_shift s)))) (TmVar 0))).
    assert (Hhd_fn : has_type (TyN1 :: G2) hd_fn sigma).
    { unfold hd_fn; apply has_type_HeadDef;
        [ exact Hs
        | exact (has_type_def_tm_ctx (TyN1 :: G2) sigma (wf_ctx_cons TyN1 G2 eq_refl Hc2) Hs Einh_s)
        | apply has_type_DropList;
            [ exact Hs
            | apply has_type_subs_list_ap; [exact Hs | exact Ht | apply has_type_weaken; [reflexivity | exact Hs2]]
            | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc2] | reflexivity] ] ]. }
    pose proof (ipv_eq_cong G2 D2 _ _ _ _ _ Hhd_fn Hcl_eq) as Hhd_cong;
      unfold hd_fn, tm_subst0 in Hhd_cong;
      rewrite !tm_subst_HeadDef, !tm_subst_def_tm, !tm_subst_DropList,
              !(tm_subst_subs_list_ap sigma tau _ _ Hs Ht), !tm_subst_scons_shift in Hhd_cong;
      cbn [tm_subst scons] in Hhd_cong; fold nth_w in Hhd_cong.
    assert (Heq_hd_hyp : muIPV_nd G2 D2 Eq_hd)
      by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; left; reflexivity]).
    unfold Eq_hd, tm_shift in Heq_hd_hyp;
      rewrite tm_ren_def_tm in Heq_hd_hyp;
      unfold ell in Heq_hd_hyp; rewrite (tm_ren_subs_list_ap sigma tau S _ Hs Ht) in Heq_hd_hyp;
      fold (tm_shift (tm_shift s)) in Heq_hd_hyp.
    pose proof (ipv_eq_trans _ _ _ _ _ _ Hhd_cong Heq_hd_hyp) as Hnth_eq_y.
    assert (HB2_w : muIPV_nd G2 D2 (FmSub sigma tau nth_w (tm_shift (tm_shift s)))).
    { assert (Hy_sub : muIPV_nd G2 D2 (fm_shift (FmSub sigma tau (TmVar 0) (tm_shift s))))
        by (apply ND_Hyp; [exact Hc2 | exact HD2 | right; right; left; reflexivity]).
      cbn [fm_shift fm_ren tm_ren] in Hy_sub; fold (tm_shift (tm_shift s)) in Hy_sub.
      set (Psub := FmSub sigma tau (TmVar 0) (tm_shift (tm_shift (tm_shift s)))).
      replace (FmSub sigma tau nth_w (tm_shift (tm_shift s))) with (fm_subst0 nth_w Psub)
        by (unfold Psub, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
      eapply ND_EqE with (s := TmVar 1);
        [ unfold Psub; apply WF_Sub;
            [ apply T_Var; [apply wf_ctx_cons; [exact Hs | exact Hc2] | reflexivity]
            | apply has_type_weaken; [exact Hs | exact Hs2] ]
        | apply ipv_eq_sym; exact Hnth_eq_y
        | unfold Psub, fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift; exact Hy_sub ]. }
    pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst HB1_w) HB2_w) as HB3_w.
    replace (fm_subst (fun x => tm_subst (scons w TmVar)
                        (scons (nth_sub_tm sigma tau (tm_shift (tm_shift (tm_shift s))))
                               (fun j => TmVar (S (S (S j)))) x)) phi)
      with (fm_subst (scons nth_w (fun j => TmVar (S (S j)))) phi) in HB3_w
      by (apply fm_subst_ext; intros [|j]; cbn [scons tm_subst];
            [symmetry; exact (tm_subst0_nth_sub_tm sigma tau (tm_shift (tm_shift s)) w Hs Ht) | reflexivity]).
    set (Pphi := fm_ren (scons 0 (fun j => S (S (S j)))) phi).
    assert (HwPphi : wf_fm (sigma :: G2) Pphi).
    { unfold Pphi; eapply wf_fm_ren; [exact Hwphi | apply wf_ctx_cons; [exact Hs | exact Hc2] |].
      intros [|j] a Ha; simpl in *; exact Ha. }
    assert (HP_at : forall u,
      fm_subst0 u Pphi = fm_subst (scons u (fun j => TmVar (S (S j)))) phi).
    { intro u; unfold Pphi, fm_subst0; rewrite fm_subst_ren;
        apply fm_subst_ext; intros [|j]; reflexivity. }
    replace (fm_shift phi) with (fm_subst0 (TmVar 1) Pphi)
      by (rewrite (HP_at (TmVar 1)); unfold fm_shift; rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|j]; reflexivity).
    eapply ND_EqE with (s := nth_w);
      [ exact HwPphi | exact Hnth_eq_y | rewrite (HP_at nth_w); exact HB3_w ].
Qed.

Lemma pv1_PVLe_w2_len_tr_iff : forall G u,
  forallb is_inhabited G = true ->
  has_type G u TyW2 ->
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
    (PVIff
      (tr_fm_pv (TyW2 :: G) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u))))
      (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift (tr_tm_pv G TyW2 u))))).
Proof.
  intros G u Einh Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (EinhW : forallb is_inhabited (TyW2 :: G) = true) by (simpl; exact Einh).
  assert (Hw_u_tr : wf_pv_tm (length G) (tr_tm_pv G TyW2 u)) by (apply wf_tr_tm_pv; exact Hu).
  assert (Hw_u_sh : wf_pv_tm (S (length G)) (pv_tm_shift (tr_tm_pv G TyW2 u)))
    by (eapply wf_pv_tm_ren; [exact Hw_u_tr | intros j Hj; lia]).
  set (L := tr_fm_pv (TyW2 :: G) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u)))).
  set (R := PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift (tr_tm_pv G TyW2 u)))).
  assert (HwF : wf_fm (TyW2 :: G) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u)))).
  { apply wf_fm_DyadicLe;
      [ apply T_Var; [exact HcW | reflexivity]
      | apply has_type_W2LenDyadic, has_type_weaken; [reflexivity | exact Hu] ]. }
  assert (HwL : wf_pv1_fm (S (length G)) L) by exact (wf_tr_fm_pv (TyW2 :: G) _ HwF).
  assert (HwR : wf_pv1_fm (S (length G)) R)
    by (unfold R, PVLe; apply WF_PVEq;
          [apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; exact Hw_u_sh] | apply wf_pv_w_tt]).
  apply (muPV_on_W2_hyps_to_pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G)) (PVIff L R));
    [ exact (wf_pv_dom_ctx (TyW2 :: G) HcW) | apply WF_PVAnd; apply WF_PVImp; assumption |].
  apply (ipv_to_any_nd Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H)).
  set (m := length G).
  set (D_dom := map pv1_fm_to_fm (pv_dom_ctx (TyW2 :: G))).
  assert (HD_dom : Forall (wf_fm (repeat TyW2 (S m))) D_dom).
  { pose proof (wf_pv_dom_ctx (TyW2 :: G) HcW) as H0.
    unfold D_dom; rewrite Forall_forall in H0 |- *; intros x Hx;
      apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H0; exact Hy. }
  pose proof (muIPV_circ_tr_iff_dec_subst_nd (TyW2 :: G) _ HwF EinhW) as H1; fold m D_dom L in H1.
  pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) D_dom (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift (tr_tm_pv G TyW2 u)))
                HD_dom (WF_PVVar (S m) 0 ltac:(lia)) (wf_pv_w2_len_dyadic _ _ Hw_u_sh)) as H2; fold R in H2.
  unfold pv_w2_len_dyadic in H2; cbn [pv_tm_to_tm map] in H2;
    rewrite !tm_subst_W2LenDyadic in H2; cbn [tm_subst list_tm_subst nth] in H2;
    rewrite (pv_tm_to_tm_shift_W2 m _ Hw_u_tr) in H2.
  assert (Hdec_eq :
    fm_subst (dec_ctx_subst (TyW2 :: G)) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u))) =
    FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift (tm_subst (dec_ctx_subst G) u)))).
  { unfold FmDyadicLe; cbn [fm_subst]; rewrite !tm_subst_DyadicLe, !tm_subst_W2LenDyadic, ?tm_subst_True;
      cbn [tm_subst dec_ctx_subst nth_error]; rewrite tilde_dec_ap_W2.
    f_equal; f_equal; f_equal.
    unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst.
    eapply (proj1 tm_subst_ext_wf_mut G _ _ Hu).
    intros i a Ha; unfold dec_ctx_subst; simpl; rewrite Ha, (tm_ren_tilde_dec_ap a S _ (forallb_nth_true is_closed G i a Hctx Ha) (forallb_nth_true is_inhabited G i a Einh Ha)); reflexivity. }
  rewrite Hdec_eq in H1.
  pose proof (muIPV_circ_tr_tm_eq_dec_subst_nd G TyW2 u Hctx Einh Hu) as Htm_eq;
    rewrite tilde_enc_ap_W2 in Htm_eq.
  pose proof (ND_Weak Intuitionistic _ (repeat TyW2 m) _ TyW2 _ eq_refl Htm_eq) as Htm_sh;
    cbn [fm_shift fm_ren] in Htm_sh.
  assert (HD_sh_incl : forall x, In x (map fm_shift (map pv1_fm_to_fm (pv_dom_ctx G))) -> In x D_dom).
  { intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map_iff in Hy as [z [<- Hz]].
    pose proof (wf_pv_dom_ctx G Hctx) as HwG; rewrite Forall_forall in HwG.
    unfold fm_shift; rewrite (fm_ren_pv1_fm_to_fm m (S m) z S (HwG z Hz) (fun j Hj => ltac:(lia))).
    unfold D_dom; cbn [pv_dom_ctx map]; right; apply in_map, in_map; exact Hz. }
  pose proof (ND_WeakHyp _ _ _ _ D_dom _ HD_dom HD_sh_incl Htm_sh) as Htm_eq1.
  assert (Hu_dec_ty : has_type (repeat TyW2 (S m)) (tm_shift (tm_subst (dec_ctx_subst G) u)) TyW2).
  { apply has_type_weaken; [reflexivity |].
    eapply has_type_subst; [exact Hu | apply wf_ctx_repeat_W2 |].
    intros i a Ha; exact (dec_ctx_subst_typed G i a Hctx Einh Ha). }
  assert (Hu_pv_ty : has_type (repeat TyW2 (S m)) (tm_shift (pv_tm_to_tm (tr_tm_pv G TyW2 u))) TyW2)
    by (apply has_type_weaken; [reflexivity | apply has_type_pv_tm_to_tm; exact Hw_u_tr]).
  assert (Hfw : has_type (TyW2 :: repeat TyW2 (S m)) (TmW2LenDyadic (TmVar 0)) TyW2)
    by (apply has_type_W2LenDyadic, T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]).
  pose proof (ipv_eq_cong (repeat TyW2 (S m)) D_dom _ _ _ _ _ Hfw (ipv_eq_sym _ _ _ _ _ Htm_eq1)) as Hwlen_eq;
    unfold tm_subst0 in Hwlen_eq; rewrite !tm_subst_W2LenDyadic in Hwlen_eq; cbn [tm_subst scons] in Hwlen_eq.
  assert (Hmid : muIPV_nd (repeat TyW2 (S m)) D_dom
                   (FmIff (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift (tm_subst (dec_ctx_subst G) u))))
                          (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift (pv_tm_to_tm (tr_tm_pv G TyW2 u))))))).
  { assert (Hv0 : has_type (repeat TyW2 (S m)) (TmVar 0) TyW2)
      by (apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | reflexivity]).
    apply ipv_iff_intro;
      [ apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_dec_ty]
      | apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_pv_ty]
      | eapply ipv_FmDyadicLe_cong_nd;
          [apply ND_EqI; [constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_dec_ty] | exact HD_dom] | exact Hv0]
          | apply (nd_weaken1 _ _ (muPV_axiom_wf _)); [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_dec_ty] | exact Hwlen_eq]
          | apply ND_Hyp; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_dec_ty] | exact HD_dom] | left; reflexivity] ]
      | eapply ipv_FmDyadicLe_cong_nd;
          [apply ND_EqI; [constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_pv_ty] | exact HD_dom] | exact Hv0]
          | apply ipv_eq_sym, (nd_weaken1 _ _ (muPV_axiom_wf _)); [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_pv_ty] | exact Hwlen_eq]
          | apply ND_Hyp; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_repeat_W2] | constructor; [apply wf_fm_DyadicLe; [exact Hv0 | apply has_type_W2LenDyadic; exact Hu_pv_ty] | exact HD_dom] | left; reflexivity] ] ]. }
  change (pv1_fm_to_fm (PVIff L R)) with (FmIff (pv1_fm_to_fm L) (pv1_fm_to_fm R)).
  eapply ipv_iff_trans_nd; [exact H1 | eapply ipv_iff_trans_nd; [exact Hmid | apply ipv_iff_sym_nd; exact H2]].
Qed.

Lemma pv1_PVLenLe_bound_imp : forall G sigma tau t,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G t tau ->
  let b_star := tr_tm_pv G TyW2 (TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t))) in
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G))
    (PVImp
      (tr_fm_pv (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
      (PVLenLe (PVVar 0) (pv_tm_shift b_star))).
Proof.
  intros G sigma tau t Einh Hs Einh_s Ht b_star.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (HcS : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; [exact Hs | exact Hctx]).
  assert (EinhS : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite Einh_s, Einh; reflexivity).
  set (b_tm := TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t))).
  assert (Hb_tm : has_type G b_tm TyW2)
    by (apply has_type_TmUnaryW2, T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Ht]).
  assert (Hw_bs : wf_pv_tm (length G) b_star) by (apply wf_tr_tm_pv; exact Hb_tm).
  assert (Hw_bs_sh : wf_pv_tm (S (length G)) (pv_tm_shift b_star))
    by (eapply wf_pv_tm_ren; [exact Hw_bs | intros j Hj; lia]).
  assert (HwPrec : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (apply (wf_fm_Prec _ sigma tau);
          [apply T_Var; [exact HcS | reflexivity] | apply has_type_weaken; [exact Hs | exact Ht]]).
  set (L := tr_fm_pv (sigma :: G) (FmPrec (TmVar 0) (tm_shift t))).
  set (R := PVLenLe (PVVar 0) (pv_tm_shift b_star)).
  assert (HwL : wf_pv1_fm (S (length G)) L) by exact (wf_tr_fm_pv (sigma :: G) _ HwPrec).
  assert (HwR : wf_pv1_fm (S (length G)) R)
    by (unfold R, PVLenLe; apply WF_PVEq;
          [apply wf_pv_len_le; [apply WF_PVVar; lia | exact Hw_bs_sh] | apply wf_pv_w_tt]).
  apply (muPV_on_W2_hyps_to_pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) (PVImp L R));
    [exact (wf_pv_dom_ctx (sigma :: G) HcS) | apply WF_PVImp; assumption |].
  apply (ipv_to_any_nd Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H)).
  set (m := length G).
  set (G1 := repeat TyW2 (S m)).
  assert (Hc1 : wf_ctx G1 = true) by apply wf_ctx_repeat_W2.
  set (D_dom := map pv1_fm_to_fm (pv_dom_ctx (sigma :: G))).
  assert (HD_dom : Forall (wf_fm G1) D_dom).
  { pose proof (wf_pv_dom_ctx (sigma :: G) HcS) as H0.
    unfold D_dom; rewrite Forall_forall in H0 |- *; intros x Hx;
      apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H0; exact Hy. }
  change (pv1_fm_to_fm (PVImp L R)) with (FmImp (pv1_fm_to_fm L) (pv1_fm_to_fm R)).
  apply ND_ImpI; [apply wf_fm_pv1_fm_to_fm; exact HwL |].
  set (D1 := pv1_fm_to_fm L :: D_dom).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (constructor; [apply wf_fm_pv1_fm_to_fm; exact HwL | exact HD_dom]).
  pose proof (muIPV_circ_tr_iff_dec_subst_nd (sigma :: G) _ HwPrec EinhS) as Htr_iff;
    fold m G1 D_dom L in Htr_iff.
  pose proof (nd_iff_l _ _ _ _ _ _
                (ND_WeakHyp _ _ G1 D_dom D1 _ HD1 (fun x Hx => or_intror Hx) Htr_iff)
                (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ Hc1 HD1 (or_introl eq_refl))) as Hprec_dec.
  set (t_dec := tm_subst (dec_ctx_subst G) t).
  assert (Ht_dec : has_type (repeat TyW2 m) t_dec tau).
  { unfold t_dec; eapply has_type_subst; [exact Ht | apply wf_ctx_repeat_W2 |].
    intros i a Ha; exact (dec_ctx_subst_typed G i a Hctx Einh Ha). }
  assert (Ht_sh_eq : tm_subst (dec_ctx_subst (sigma :: G)) (tm_shift t) = tm_shift t_dec).
  { unfold t_dec, tm_shift; rewrite tm_subst_ren, tm_ren_subst.
    eapply (proj1 tm_subst_ext_wf_mut G _ _ Ht).
    intros i a Ha; unfold dec_ctx_subst; simpl; rewrite Ha,
      (tm_ren_tilde_dec_ap a S _ (forallb_nth_true is_closed G i a Hctx Ha) (forallb_nth_true is_inhabited G i a Einh Ha));
      reflexivity. }
  unfold FmPrec in Hprec_dec; cbn [fm_subst tm_subst] in Hprec_dec;
    rewrite Ht_sh_eq in Hprec_dec; unfold dec_ctx_subst in Hprec_dec; cbn [nth_error] in Hprec_dec.
  assert (Hv0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hdec0 : has_type G1 (tilde_dec_ap sigma (TmVar 0)) sigma)
    by (apply has_type_tilde_dec_ap; [exact Hs | exact Einh_s | exact Hv0]).
  assert (Hdom0 : muIPV_nd G1 D1 (dom_circ_fm sigma (TmVar 0))).
  { replace (dom_circ_fm sigma (TmVar 0)) with (pv1_fm_to_fm (pv_dom sigma (PVVar 0)))
      by exact (pv1_fm_to_fm_pv_dom sigma (PVVar 0) Hs).
    apply ND_Hyp; [exact Hc1 | exact HD1 | right; left; reflexivity]. }
  pose proof (dom_tilde_enc_dec_id_nd sigma G1 D1 (TmVar 0) Hs Einh_s HD1 Hv0 Hdom0) as Henc_dec.
  assert (Hfn : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]).
  pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfn (ipv_eq_sym _ _ _ _ _ Henc_dec)) as Hnorm_v0;
    unfold tm_subst0 in Hnorm_v0; cbn [tm_subst scons] in Hnorm_v0.
  pose proof (tilde_enc_norm_bound_nd sigma G1 D1 (tilde_dec_ap sigma (TmVar 0)) Hs HD1 Hdec0) as Hnb.
  assert (Hv0_le_8d : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmMul (nat_tally 8) (TmNorm (tilde_dec_ap sigma (TmVar 0))))))
    by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnorm_v0 | exact Hnb]).
  assert (Ht_dec1 : has_type G1 (tm_shift t_dec) tau)
    by (apply has_type_weaken; [reflexivity | exact Ht_dec]).
  assert (H8_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmMul (nat_tally 8) (TmNorm (tilde_dec_ap sigma (TmVar 0))))
                                                  (TmMul (nat_tally 8) (TmNorm (tm_shift t_dec))))).
  { apply ipv_mul_le_mono_nd;
      [ apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; exact Hc1]
      | exact Hprec_dec ]. }
  pose proof (ipv_sub_trans G1 D1 TyN1 TyN1 TyN1 _ _ _ Hv0_le_8d H8_le) as Hv0_le_8t.
  set (N8 := TmMul (nat_tally 8) (TmNorm (tm_shift t_dec))).
  assert (HN8 : has_type G1 N8 TyN1)
    by (apply T_Mul; [apply has_type_nat_tally; exact Hc1 | eapply T_Norm; exact Ht_dec1]).
  pose proof (unary_w2_len_eq_nd G1 D1 N8 HD1 HN8) as Hu_len.
  pose proof (list_len_le_norm_W2_nd G1 D1 (TmUnaryW2 N8) HD1 (has_type_TmUnaryW2 G1 N8 HN8)) as Hlen_norm.
  assert (H8t_le_un : muIPV_nd G1 D1 (FmSub TyN1 TyN1 N8 (TmNorm (TmUnaryW2 N8))))
    by (eapply ipv_sub_eq_l; [exact Hu_len | exact Hlen_norm]).
  pose proof (ipv_sub_trans G1 D1 TyN1 TyN1 TyN1 _ _ _ Hv0_le_8t H8t_le_un) as Hv0_le_un.
  pose proof (muIPV_circ_tr_tm_eq_dec_subst_nd G TyW2 b_tm Hctx Einh Hb_tm) as Hb_eq;
    fold m b_star in Hb_eq; rewrite tilde_enc_ap_W2 in Hb_eq.
  unfold b_tm in Hb_eq; rewrite tm_subst_TmUnaryW2 in Hb_eq;
    cbn [tm_subst] in Hb_eq; rewrite tm_subst_nat_tally in Hb_eq; fold t_dec in Hb_eq.
  pose proof (ND_Weak Intuitionistic _ (repeat TyW2 m) _ TyW2 _ eq_refl Hb_eq) as Hb_sh;
    cbn [fm_shift fm_ren] in Hb_sh.
  assert (HD_sh_incl : forall x, In x (map fm_shift (map pv1_fm_to_fm (pv_dom_ctx G))) -> In x D1).
  { intros x Hx; right; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map_iff in Hy as [z [<- Hz]].
    pose proof (wf_pv_dom_ctx G Hctx) as HwG; rewrite Forall_forall in HwG.
    unfold fm_shift; rewrite (fm_ren_pv1_fm_to_fm m (S m) z S (HwG z Hz) (fun j Hj => ltac:(lia))).
    unfold D_dom; cbn [pv_dom_ctx map]; right; apply in_map, in_map; exact Hz. }
  pose proof (ND_WeakHyp _ _ _ _ D1 _ HD1 HD_sh_incl Hb_sh) as Hb_eq1.
  replace (tm_shift (TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t_dec)))) with (TmUnaryW2 N8) in Hb_eq1
    by (unfold tm_shift, N8; rewrite tm_ren_TmUnaryW2; cbn [tm_ren]; rewrite tm_ren_nat_tally; reflexivity).
  pose proof (ipv_eq_cong G1 D1 _ _ _ _ _ Hfn (ipv_eq_sym _ _ _ _ _ Hb_eq1)) as Hnb_eq;
    unfold tm_subst0 in Hnb_eq; cbn [tm_subst scons] in Hnb_eq.
  assert (Hprec_bs : muIPV_nd G1 D1 (FmPrec (TmVar 0) (tm_shift (pv_tm_to_tm b_star)))).
  { unfold FmPrec; set (P0 := FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (TmVar 0)).
    replace (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift (pv_tm_to_tm b_star))))
      with (fm_subst0 (TmNorm (tm_shift (pv_tm_to_tm b_star))) P0)
      by (unfold P0, fm_subst0; reflexivity).
    eapply ND_EqE with (sigma := TyN1) (s := TmNorm (TmUnaryW2 N8));
      [ unfold P0; apply WF_Sub;
          [ apply (T_Norm _ _ TyW2); apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hc1] | reflexivity] ]
      | exact Hnb_eq
      | unfold P0, fm_subst0; cbn [fm_subst tm_subst scons]; exact Hv0_le_un ]. }
  pose proof (pv1_fm_to_fm_PVLenLe_iff_nd (S m) D1 (PVVar 0) (pv_tm_shift b_star)
                HD1 (WF_PVVar (S m) 0 ltac:(lia)) Hw_bs_sh) as Hll_iff; fold R in Hll_iff.
  cbn [pv_tm_to_tm] in Hll_iff; rewrite (pv_tm_to_tm_shift_W2 m b_star Hw_bs) in Hll_iff.
  exact (nd_iff_r _ _ _ _ _ _ Hll_iff Hprec_bs).
Qed.

Lemma pv1_nth_sub_tr_iff : forall G sigma tau s phi Phi_b,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s tau ->
  wf_fm (sigma :: G) phi ->
  wf_pv1_fm (S (length G)) Phi_b ->
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G))
    (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b) ->
  let nv := nth_sub_tm sigma tau (tm_shift s) in
  let sub_0 := scons (tr_tm_pv (TyW2 :: G) sigma nv) (fun j => PVVar (S j)) in
  pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
    (PVIff
      (tr_fm_pv (TyW2 :: G) (fm_subst (scons nv (fun j => TmVar (S j))) phi))
      (pv1_fm_subst sub_0 Phi_b)).
Proof.
  intros G sigma tau s phi Phi_b Einh Hs Einh_s Hs_ty Hwphi HwPhib HIH nv sub_0.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  pose proof (has_type_closed _ _ _ Hs_ty) as Ht.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (EinhS : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite Einh_s, Einh; reflexivity).
  assert (EinhW : forallb is_inhabited (TyW2 :: G) = true) by (simpl; exact Einh).
  assert (Hnv : has_type (TyW2 :: G) nv sigma)
    by exact (has_type_nth_sub_tm G sigma tau s Hs Einh_s Ht Hs_ty).
  assert (Hw_nv_tr : wf_pv_tm (S (length G)) (tr_tm_pv (TyW2 :: G) sigma nv))
    by exact (wf_tr_tm_pv (TyW2 :: G) sigma nv Hnv).
  assert (Hsub0_wf : forall j, j < S (length G) -> wf_pv_tm (S (length G)) (sub_0 j)).
  { intros [|j] Hj; simpl; [exact Hw_nv_tr | apply WF_PVVar; lia]. }
  pose proof (pv1_nd_subst (S (length G)) (S (length G)) sub_0 _ _ HIH Hsub0_wf) as HIH_sub;
    cbn [pv1_fm_subst map pv_dom_ctx] in HIH_sub;
    rewrite pv1_fm_subst_pv_dom in HIH_sub; cbn [pv_tm_subst scons] in HIH_sub.
  assert (Htail_eq :
    map (pv1_fm_subst sub_0) (map pv1_fm_shift (pv_dom_ctx G)) =
    map pv1_fm_shift (pv_dom_ctx G)).
  { rewrite map_map; apply map_ext; intro A.
    unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, (pv1_fm_ren_as_subst S A);
      apply pv1_fm_subst_ext; intro j; reflexivity. }
  rewrite Htail_eq in HIH_sub.
  pose proof (wf_pv_dom_ctx (TyW2 :: G) HcW) as HDW.
  pose proof (pv1_tr_tm_in_dom (TyW2 :: G) (pv_dom_ctx (TyW2 :: G)) sigma nv EinhW HDW Hnv) as Hdom_nv.
  assert (HIH_W : pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
                    (PVIff (pv1_fm_subst sub_0 (tr_fm_pv (sigma :: G) phi))
                           (pv1_fm_subst sub_0 Phi_b))).
  { eapply PV1_ImpE; [| exact Hdom_nv].
    apply PV1_ImpI; [apply wf_pv_dom; [exact Hs | exact Hw_nv_tr] |].
    apply PV1_WeakHyp with (Delta1 := pv_dom sigma (tr_tm_pv (TyW2 :: G) sigma nv) :: map pv1_fm_shift (pv_dom_ctx G));
      [ constructor; [apply wf_pv_dom; [exact Hs | exact Hw_nv_tr] | exact HDW]
      | cbn [pv_dom_ctx]; intros X [<- | HX]; [left; reflexivity | right; right; exact HX]
      | exact HIH_sub ]. }
  set (sub_tm := scons nv (fun j => TmVar (S j))).
  assert (Hsub_tm : forall x a, nth_error (sigma :: G) x = Some a -> has_type (TyW2 :: G) (sub_tm x) a).
  { intros [|x] a Ha; simpl in *; [inversion Ha; subst a; exact Hnv | apply T_Var; [exact HcW | exact Ha]]. }
  pose proof (pv1_tr_fm_subst_all (sigma :: G) (TyW2 :: G) sub_tm phi EinhS EinhW HcW Hwphi Hsub_tm) as Htr_sub;
    cbn [length] in Htr_sub.
  assert (Hcong : pv1_nd (S (length G)) (pv_dom_ctx (TyW2 :: G))
                    (PVIff (pv1_fm_subst sub_0 (tr_fm_pv (sigma :: G) phi))
                           (pv1_fm_subst (tr_pv_sub (sigma :: G) (TyW2 :: G) sub_tm) (tr_fm_pv (sigma :: G) phi)))).
  { apply (pv1_fm_subst_eq_cong (S (length G)) (S (length G)) (pv_dom_ctx (TyW2 :: G)));
      [ exact HDW
      | exact (wf_tr_fm_pv (sigma :: G) phi Hwphi)
      | intros j Hj; split; [apply Hsub0_wf; exact Hj | exact (wf_tr_pv_sub (sigma :: G) (TyW2 :: G) sub_tm j Hsub_tm Hj)]
      | intros [|j] Hj;
          [ unfold sub_0, tr_pv_sub, sub_tm; simpl; apply PV1_EqI; [exact HDW | exact Hw_nv_tr]
          | destruct (nth_error G j) as [aj|] eqn:Ej; [| exfalso; apply nth_error_None in Ej; lia];
            unfold sub_0, tr_pv_sub, sub_tm; cbn [scons nth_error]; rewrite Ej;
            exact (pv1_tr_var_eq (TyW2 :: G) (S j) aj HcW EinhW Ej) ] ]. }
  exact (pv1_iff_trans _ _ _ _ _ (pv1_iff_sym _ _ _ _ Htr_sub)
           (pv1_iff_trans _ _ _ _ _ (pv1_iff_sym _ _ _ _ Hcong) HIH_W)).
Qed.

(** Shared quantifier translation combinators (handling empty context, uninhabited bound sort,
    and inhabited bound sort cleanly without repetition across [\Sigma^\prec] and [\Pi^\prec]). *)

Lemma pv1_bforall_sub_bridge : forall G sigma tau s phi Phi_b,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s tau ->
  wf_fm (sigma :: G) phi ->
  wf_pv1_fm (S (length G)) Phi_b ->
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b) ->
  let u_star := tr_tm_pv G TyW2 (TmUnaryW2 (TmNorm s)) in
  let nv := nth_sub_tm sigma tau (tm_shift s) in
  let nth_guard := tr_fm_pv (TyW2 :: G) (FmSub sigma tau nv (tm_shift s)) in
  let sub_0 := scons (tr_tm_pv (TyW2 :: G) sigma nv) (fun j => PVVar (S j)) in
  wf_pv1_fm (length G) (PVSharpForall u_star (PVImp nth_guard (pv1_fm_subst sub_0 Phi_b))) /\
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (tr_fm_pv G (FmBForallSub sigma tau s phi))
           (PVSharpForall u_star (PVImp nth_guard (pv1_fm_subst sub_0 Phi_b)))).
Proof.
  intros G sigma tau s phi Phi_b Einh Hs Einh_s Hs_ty Hwphi HwPhib HIH u_star nv nth_guard sub_0.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  pose proof (has_type_closed _ _ _ Hs_ty) as Ht.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  assert (HcW : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  set (u_tm := TmUnaryW2 (TmNorm s)).
  assert (Hu_tm : has_type G u_tm TyW2) by (apply has_type_TmUnaryW2; eapply T_Norm; exact Hs_ty).
  assert (Hw_us : wf_pv_tm (length G) u_star) by (apply wf_tr_tm_pv; exact Hu_tm).
  assert (Hnv : has_type (TyW2 :: G) nv sigma) by exact (has_type_nth_sub_tm G sigma tau s Hs Einh_s Ht Hs_ty).
  assert (Hw_ng : wf_pv1_fm (S (length G)) nth_guard)
    by (unfold nth_guard; exact (wf_tr_fm_pv (TyW2 :: G) _ (WF_Sub _ _ _ _ _ Hnv (has_type_weaken G TyW2 s tau eq_refl Hs_ty)))).
  assert (Hw_subP : wf_pv1_fm (S (length G)) (pv1_fm_subst sub_0 Phi_b)).
  { eapply wf_pv1_fm_subst; [exact HwPhib |].
    intros [|j] Hj; simpl; [exact (wf_tr_tm_pv (TyW2 :: G) sigma nv Hnv) | apply WF_PVVar; lia]. }
  assert (HwOut : wf_pv1_fm (length G) (PVSharpForall u_star (PVImp nth_guard (pv1_fm_subst sub_0 Phi_b)))).
  { unfold PVSharpForall; apply WF_PVForall, WF_PVImp; [| apply WF_PVImp; assumption].
    unfold PVLe; apply WF_PVEq; [| apply wf_pv_w_tt].
    apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hw_us | intros j Hj; lia]]. }
  split; [exact HwOut |].
  pose proof (muPV_to_pv1 G _ (muIPV_to_muPV G _ (ipv_to_prv _ _ (bforall_sub_indexed_iff_nd G sigma tau s phi Einh_s Hs_ty Hwphi)))) as Hidx.
  replace (TmUnaryW2 (TmNorm (tm_shift s))) with (tm_shift u_tm) in Hidx
    by (unfold u_tm, tm_shift; rewrite tm_ren_TmUnaryW2; reflexivity).
  eapply pv1_iff_trans; [exact Hidx |].
  unfold PVSharpForall; cbn [tr_fm_pv]; fold nth_guard.
  apply pv1_iff_forall_cong; [exact HDG |].
  pose proof (pv1_PVLe_w2_len_tr_iff G u_tm Einh Hu_tm) as Hle_iff; fold u_star in Hle_iff.
  pose proof (pv1_nth_sub_tr_iff G sigma tau s phi Phi_b Einh Hs Einh_s Hs_ty Hwphi HwPhib HIH) as Hsub_iff;
    fold nv sub_0 in Hsub_iff.
  set (DomW := pv_dom TyW2 (PVVar 0)).
  assert (HwDomW : wf_pv1_fm (S (length G)) DomW) by (apply wf_pv_dom; [reflexivity | apply WF_PVVar; lia]).
  assert (HD_sh : Forall (wf_pv1_fm (S (length G))) (map pv1_fm_shift (pv_dom_ctx G))).
  { rewrite Forall_forall in HDG |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
      eapply wf_pv1_fm_ren; [apply HDG; exact Hy | intros j Hj; lia]. }
  assert (HDomW_prv : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G)) DomW)
    by (unfold DomW, pv_dom; simpl; apply PV1_EqI; [exact HD_sh | apply WF_PVVar; lia]).
  assert (Hle_iff0 : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G))
                       (PVIff (tr_fm_pv (TyW2 :: G) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u_tm))))
                              (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift u_star)))))
    by (exact (PV1_ImpE _ _ _ _ (PV1_ImpI _ _ DomW _ HwDomW Hle_iff) HDomW_prv)).
  assert (Hsub_iff0 : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G))
                        (PVIff (tr_fm_pv (TyW2 :: G) (fm_subst (scons nv (fun j => TmVar (S j))) phi))
                               (pv1_fm_subst sub_0 Phi_b)))
    by (exact (PV1_ImpE _ _ _ _ (PV1_ImpI _ _ DomW _ HwDomW Hsub_iff) HDomW_prv)).
  pose proof (pv1_iff_imp_cong _ _ _ _ _ _ Hle_iff0
                (pv1_iff_imp_cong _ _ _ _ _ _ (pv1_iff_refl _ _ nth_guard HD_sh Hw_ng) Hsub_iff0)) as Hbody_iff.
  destruct (pv1_nd_wf _ _ _ Hbody_iff) as [_ HwBI]; inversion HwBI as [| | | ? ? ? HwImp1 HwImp2 | | |];
    inversion HwImp1 as [| | ? ? ? HwL0 HwR0 | | | |]; subst.
  apply pv1_iff_intro; [apply WF_PVImp; [exact HwDomW | exact HwL0] | exact HwR0 | |].
  - eapply pv1_iff_el;
      [ apply pv1_weaken1; [apply WF_PVImp; [exact HwDomW | exact HwL0] | exact Hbody_iff]
      | eapply PV1_ImpE;
          [ apply PV1_Hyp; [constructor; [apply WF_PVImp; [exact HwDomW | exact HwL0] | exact HD_sh] | left; reflexivity]
          | apply pv1_weaken1; [apply WF_PVImp; [exact HwDomW | exact HwL0] | exact HDomW_prv] ] ].
  - apply PV1_ImpI; [exact HwDomW |].
    apply pv1_weaken1; [exact HwDomW |].
    eapply pv1_iff_er;
      [ apply pv1_weaken1; [exact HwR0 | exact Hbody_iff]
      | apply PV1_Hyp; [constructor; [exact HwR0 | exact HD_sh] | left; reflexivity] ].
Qed.

Lemma pv1_bexists_sub_bridge : forall G sigma tau s phi Phi_b,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s tau ->
  wf_fm (sigma :: G) phi ->
  wf_pv1_fm (S (length G)) Phi_b ->
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b) ->
  let u_star := tr_tm_pv G TyW2 (TmUnaryW2 (TmNorm s)) in
  let nv := nth_sub_tm sigma tau (tm_shift s) in
  let nth_guard := tr_fm_pv (TyW2 :: G) (FmSub sigma tau nv (tm_shift s)) in
  let sub_0 := scons (tr_tm_pv (TyW2 :: G) sigma nv) (fun j => PVVar (S j)) in
  wf_pv1_fm (length G) (PVSharpExists u_star (PVAnd nth_guard (pv1_fm_subst sub_0 Phi_b))) /\
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (tr_fm_pv G (FmBExistsSub sigma tau s phi))
           (PVSharpExists u_star (PVAnd nth_guard (pv1_fm_subst sub_0 Phi_b)))).
Proof.
  intros G sigma tau s phi Phi_b Einh Hs Einh_s Hs_ty Hwphi HwPhib HIH u_star nv nth_guard sub_0.
  pose proof (has_type_wf_ctx _ _ _ Hs_ty) as Hctx.
  pose proof (has_type_closed _ _ _ Hs_ty) as Ht.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  set (u_tm := TmUnaryW2 (TmNorm s)).
  assert (Hu_tm : has_type G u_tm TyW2) by (apply has_type_TmUnaryW2; eapply T_Norm; exact Hs_ty).
  assert (Hw_us : wf_pv_tm (length G) u_star) by (apply wf_tr_tm_pv; exact Hu_tm).
  assert (Hnv : has_type (TyW2 :: G) nv sigma) by exact (has_type_nth_sub_tm G sigma tau s Hs Einh_s Ht Hs_ty).
  assert (Hw_ng : wf_pv1_fm (S (length G)) nth_guard)
    by (unfold nth_guard; exact (wf_tr_fm_pv (TyW2 :: G) _ (WF_Sub _ _ _ _ _ Hnv (has_type_weaken G TyW2 s tau eq_refl Hs_ty)))).
  assert (Hw_subP : wf_pv1_fm (S (length G)) (pv1_fm_subst sub_0 Phi_b)).
  { eapply wf_pv1_fm_subst; [exact HwPhib |].
    intros [|j] Hj; simpl; [exact (wf_tr_tm_pv (TyW2 :: G) sigma nv Hnv) | apply WF_PVVar; lia]. }
  assert (HwOut : wf_pv1_fm (length G) (PVSharpExists u_star (PVAnd nth_guard (pv1_fm_subst sub_0 Phi_b)))).
  { unfold PVSharpExists; apply WF_PVExists, WF_PVAnd; [| apply WF_PVAnd; assumption].
    unfold PVLe; apply WF_PVEq; [| apply wf_pv_w_tt].
    apply wf_pv_dyadic_le; [apply WF_PVVar; lia | apply wf_pv_w2_len_dyadic; eapply wf_pv_tm_ren; [exact Hw_us | intros j Hj; lia]]. }
  split; [exact HwOut |].
  pose proof (muPV_to_pv1 G _ (muIPV_to_muPV G _ (ipv_to_prv _ _ (bexists_sub_indexed_iff_nd G sigma tau s phi Einh_s Hs_ty Hwphi)))) as Hidx.
  replace (TmUnaryW2 (TmNorm (tm_shift s))) with (tm_shift u_tm) in Hidx
    by (unfold u_tm, tm_shift; rewrite tm_ren_TmUnaryW2; reflexivity).
  eapply pv1_iff_trans; [exact Hidx |].
  unfold PVSharpExists; cbn [tr_fm_pv]; fold nth_guard.
  apply pv1_iff_exists_cong; [exact HDG |].
  pose proof (pv1_PVLe_w2_len_tr_iff G u_tm Einh Hu_tm) as Hle_iff; fold u_star in Hle_iff.
  pose proof (pv1_nth_sub_tr_iff G sigma tau s phi Phi_b Einh Hs Einh_s Hs_ty Hwphi HwPhib HIH) as Hsub_iff;
    fold nv sub_0 in Hsub_iff.
  set (DomW := pv_dom TyW2 (PVVar 0)).
  assert (HwDomW : wf_pv1_fm (S (length G)) DomW) by (apply wf_pv_dom; [reflexivity | apply WF_PVVar; lia]).
  assert (HD_sh : Forall (wf_pv1_fm (S (length G))) (map pv1_fm_shift (pv_dom_ctx G))).
  { rewrite Forall_forall in HDG |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
      eapply wf_pv1_fm_ren; [apply HDG; exact Hy | intros j Hj; lia]. }
  assert (HDomW_prv : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G)) DomW)
    by (unfold DomW, pv_dom; simpl; apply PV1_EqI; [exact HD_sh | apply WF_PVVar; lia]).
  assert (Hle_iff0 : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G))
                       (PVIff (tr_fm_pv (TyW2 :: G) (FmDyadicLe (TmVar 0) (TmW2LenDyadic (tm_shift u_tm))))
                              (PVLe (PVVar 0) (pv_w2_len_dyadic (pv_tm_shift u_star)))))
    by (exact (PV1_ImpE _ _ _ _ (PV1_ImpI _ _ DomW _ HwDomW Hle_iff) HDomW_prv)).
  assert (Hsub_iff0 : pv1_nd (S (length G)) (map pv1_fm_shift (pv_dom_ctx G))
                        (PVIff (tr_fm_pv (TyW2 :: G) (fm_subst (scons nv (fun j => TmVar (S j))) phi))
                               (pv1_fm_subst sub_0 Phi_b)))
    by (exact (PV1_ImpE _ _ _ _ (PV1_ImpI _ _ DomW _ HwDomW Hsub_iff) HDomW_prv)).
  pose proof (pv1_iff_and_cong _ _ _ _ _ _ Hle_iff0
                (pv1_iff_and_cong _ _ _ _ _ _ (pv1_iff_refl _ _ nth_guard HD_sh Hw_ng) Hsub_iff0)) as Hbody_iff.
  destruct (pv1_nd_wf _ _ _ Hbody_iff) as [_ HwBI]; inversion HwBI as [| | | ? ? ? HwImp1 _ | | |];
    inversion HwImp1 as [| | ? ? ? HwL0 HwR0 | | | |]; subst.
  apply pv1_iff_intro; [apply WF_PVAnd; [exact HwDomW | exact HwL0] | exact HwR0 | |].
  - eapply pv1_iff_el;
      [ apply pv1_weaken1; [apply WF_PVAnd; [exact HwDomW | exact HwL0] | exact Hbody_iff]
      | eapply PV1_AndER, PV1_Hyp; [constructor; [apply WF_PVAnd; [exact HwDomW | exact HwL0] | exact HD_sh] | left; reflexivity] ].
  - apply PV1_AndI; [apply pv1_weaken1; [exact HwR0 | exact HDomW_prv] |].
    eapply pv1_iff_er;
      [ apply pv1_weaken1; [exact HwR0 | exact Hbody_iff]
      | apply PV1_Hyp; [constructor; [exact HwR0 | exact HD_sh] | left; reflexivity] ].
Qed.

Lemma pv1_bexists_prec_bridge : forall G sigma tau t phi Phi_b,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_pv1_fm (S (length G)) Phi_b ->
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b) ->
  let b_star := tr_tm_pv G TyW2 (TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t))) in
  let Dom0 := pv_dom sigma (PVVar 0) in
  let Prec0 := tr_fm_pv (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)) in
  wf_pv1_fm (length G) (PVBExistsLen b_star (PVAnd Dom0 (PVAnd Prec0 Phi_b))) /\
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (tr_fm_pv G (FmBExistsPrec sigma t phi))
           (PVBExistsLen b_star (PVAnd Dom0 (PVAnd Prec0 Phi_b)))).
Proof.
  intros G sigma tau t phi Phi_b Einh Hs Einh_s Ht Hwphi HwPhib HIH b_star Dom0 Prec0.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  assert (HcS : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; [exact Hs | exact Hctx]).
  assert (Hw_bs : wf_pv_tm (length G) b_star)
    by (apply wf_tr_tm_pv, has_type_TmUnaryW2, T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Ht]).
  assert (HwLL : wf_pv1_fm (S (length G)) (PVLenLe (PVVar 0) (pv_tm_shift b_star)))
    by (unfold PVLenLe; apply WF_PVEq; [apply wf_pv_len_le; [apply WF_PVVar; lia | eapply wf_pv_tm_ren; [exact Hw_bs | intros j Hj; lia]] | apply wf_pv_w_tt]).
  assert (HwDom0 : wf_pv1_fm (S (length G)) Dom0) by (apply wf_pv_dom; [exact Hs | apply WF_PVVar; lia]).
  assert (HwPrec0 : wf_pv1_fm (S (length G)) Prec0)
    by (unfold Prec0; exact (wf_tr_fm_pv (sigma :: G) _ (wf_fm_Prec _ sigma tau _ _ (T_Var _ 0 _ HcS eq_refl) (has_type_weaken _ _ _ _ Hs Ht)))).
  assert (HwPhiTr : wf_pv1_fm (S (length G)) (tr_fm_pv (sigma :: G) phi)) by exact (wf_tr_fm_pv (sigma :: G) phi Hwphi).
  split.
  - unfold PVBExistsLen; apply WF_PVExists, WF_PVAnd; [exact HwLL | apply WF_PVAnd; [exact HwDom0 | apply WF_PVAnd; assumption]].
  - unfold FmBExistsPrec, PVBExistsLen; cbn [tr_fm_pv]; fold Dom0 Prec0.
    apply pv1_iff_exists_cong; [exact HDG |].
    pose proof (pv1_PVLenLe_bound_imp G sigma tau t Einh Hs Einh_s Ht) as Hll_imp; fold b_star Prec0 in Hll_imp.
    set (DS := map pv1_fm_shift (pv_dom_ctx G)).
    assert (HDS : Forall (wf_pv1_fm (S (length G))) DS).
    { unfold DS; rewrite Forall_forall in HDG |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
        eapply wf_pv1_fm_ren; [apply HDG; exact Hy | intros j Hj; lia]. }
    set (LHS := PVAnd Dom0 (PVAnd Prec0 (tr_fm_pv (sigma :: G) phi))).
    set (RHS := PVAnd (PVLenLe (PVVar 0) (pv_tm_shift b_star)) (PVAnd Dom0 (PVAnd Prec0 Phi_b))).
    assert (HwLHS : wf_pv1_fm (S (length G)) LHS) by (unfold LHS; repeat (apply WF_PVAnd; auto)).
    assert (HwRHS : wf_pv1_fm (S (length G)) RHS) by (unfold RHS; repeat (apply WF_PVAnd; auto)).
    apply pv1_iff_intro; [exact HwLHS | exact HwRHS | |].
    + set (Hhyp := PV1_Hyp (S (length G)) (LHS :: DS) LHS (Forall_cons _ HwLHS HDS) (or_introl eq_refl)).
      pose proof (PV1_AndEL _ _ _ _ Hhyp) as Hd0.
      pose proof (PV1_AndEL _ _ _ _ (PV1_AndER _ _ _ _ Hhyp)) as Hp0.
      pose proof (PV1_AndER _ _ _ _ (PV1_AndER _ _ _ _ Hhyp)) as Htr0.
      assert (Hlift : forall Chi, pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) Chi -> pv1_nd (S (length G)) (LHS :: DS) Chi).
      { intros Chi Hc; eapply PV1_ImpE; [apply pv1_weaken1; [exact HwLHS | apply PV1_ImpI; [exact HwDom0 | exact Hc]] | exact Hd0]. }
      apply PV1_AndI; [exact (PV1_ImpE _ _ _ _ (Hlift _ Hll_imp) Hp0) |].
      apply PV1_AndI; [exact Hd0 | apply PV1_AndI; [exact Hp0 | exact (pv1_iff_el _ _ _ _ (Hlift _ HIH) Htr0)]].
    + set (Hhyp := PV1_Hyp (S (length G)) (RHS :: DS) RHS (Forall_cons _ HwRHS HDS) (or_introl eq_refl)).
      pose proof (PV1_AndER _ _ _ _ Hhyp) as Hrest.
      pose proof (PV1_AndEL _ _ _ _ Hrest) as Hd0.
      pose proof (PV1_AndEL _ _ _ _ (PV1_AndER _ _ _ _ Hrest)) as Hp0.
      pose proof (PV1_AndER _ _ _ _ (PV1_AndER _ _ _ _ Hrest)) as Hpb0.
      assert (Hlift : forall Chi, pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) Chi -> pv1_nd (S (length G)) (RHS :: DS) Chi).
      { intros Chi Hc; eapply PV1_ImpE; [apply pv1_weaken1; [exact HwRHS | apply PV1_ImpI; [exact HwDom0 | exact Hc]] | exact Hd0]. }
      apply PV1_AndI; [exact Hd0 | apply PV1_AndI; [exact Hp0 | exact (pv1_iff_er _ _ _ _ (Hlift _ HIH) Hpb0)]].
Qed.

Lemma pv1_bforall_prec_bridge : forall G sigma tau t phi Phi_b,
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_pv1_fm (S (length G)) Phi_b ->
  pv1_nd (S (length G)) (pv_dom_ctx (sigma :: G)) (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b) ->
  let b_star := tr_tm_pv G TyW2 (TmUnaryW2 (TmMul (nat_tally 8) (TmNorm t))) in
  let Dom0 := pv_dom sigma (PVVar 0) in
  let Prec0 := tr_fm_pv (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)) in
  wf_pv1_fm (length G) (PVBForallLen b_star (PVImp Dom0 (PVImp Prec0 Phi_b))) /\
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (tr_fm_pv G (FmBForallPrec sigma t phi))
           (PVBForallLen b_star (PVImp Dom0 (PVImp Prec0 Phi_b)))).
Proof.
  intros G sigma tau t phi Phi_b Einh Hs Einh_s Ht Hwphi HwPhib HIH b_star Dom0 Prec0.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  assert (HcS : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; [exact Hs | exact Hctx]).
  assert (Hw_bs : wf_pv_tm (length G) b_star)
    by (apply wf_tr_tm_pv, has_type_TmUnaryW2, T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Ht]).
  assert (HwLL : wf_pv1_fm (S (length G)) (PVLenLe (PVVar 0) (pv_tm_shift b_star)))
    by (unfold PVLenLe; apply WF_PVEq; [apply wf_pv_len_le; [apply WF_PVVar; lia | eapply wf_pv_tm_ren; [exact Hw_bs | intros j Hj; lia]] | apply wf_pv_w_tt]).
  assert (HwDom0 : wf_pv1_fm (S (length G)) Dom0) by (apply wf_pv_dom; [exact Hs | apply WF_PVVar; lia]).
  assert (HwPrec0 : wf_pv1_fm (S (length G)) Prec0)
    by (unfold Prec0; exact (wf_tr_fm_pv (sigma :: G) _ (wf_fm_Prec _ sigma tau _ _ (T_Var _ 0 _ HcS eq_refl) (has_type_weaken _ _ _ _ Hs Ht)))).
  assert (HwPhiTr : wf_pv1_fm (S (length G)) (tr_fm_pv (sigma :: G) phi)) by exact (wf_tr_fm_pv (sigma :: G) phi Hwphi).
  split.
  - unfold PVBForallLen; apply WF_PVForall, WF_PVImp; [exact HwLL | apply WF_PVImp; [exact HwDom0 | apply WF_PVImp; assumption]].
  - unfold FmBForallPrec, PVBForallLen; cbn [tr_fm_pv]; fold Dom0 Prec0.
    apply pv1_iff_forall_cong; [exact HDG |].
    pose proof (pv1_PVLenLe_bound_imp G sigma tau t Einh Hs Einh_s Ht) as Hll_imp; fold b_star Prec0 in Hll_imp.
    set (DS := map pv1_fm_shift (pv_dom_ctx G)).
    assert (HDS : Forall (wf_pv1_fm (S (length G))) DS).
    { unfold DS; rewrite Forall_forall in HDG |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
        eapply wf_pv1_fm_ren; [apply HDG; exact Hy | intros j Hj; lia]. }
    set (LHS := PVImp Dom0 (PVImp Prec0 (tr_fm_pv (sigma :: G) phi))).
    set (RHS := PVImp (PVLenLe (PVVar 0) (pv_tm_shift b_star)) (PVImp Dom0 (PVImp Prec0 Phi_b))).
    assert (HwLHS : wf_pv1_fm (S (length G)) LHS) by (unfold LHS; repeat (apply WF_PVImp; auto)).
    assert (HwRHS : wf_pv1_fm (S (length G)) RHS) by (unfold RHS; repeat (apply WF_PVImp; auto)).
    apply pv1_iff_intro; [exact HwLHS | exact HwRHS | |].
    + apply PV1_ImpI; [exact HwLL | apply PV1_ImpI; [exact HwDom0 | apply PV1_ImpI; [exact HwPrec0 |]]].
      set (D3 := Prec0 :: Dom0 :: PVLenLe (PVVar 0) (pv_tm_shift b_star) :: LHS :: DS).
      assert (HD3 : Forall (wf_pv1_fm (S (length G))) D3)
        by (repeat (constructor; [assumption |]); exact HDS).
      assert (HIH3 : pv1_nd (S (length G)) D3 (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b))
        by (apply PV1_WeakHyp with (Delta1 := pv_dom_ctx (sigma :: G)); [exact HD3 | cbn [pv_dom_ctx]; intros X [<- | HX]; [right; left; reflexivity | right; right; right; right; exact HX] | exact HIH]).
      eapply pv1_iff_el; [exact HIH3 |].
      eapply PV1_ImpE;
        [ eapply PV1_ImpE;
            [ apply PV1_Hyp; [exact HD3 | right; right; right; left; reflexivity]
            | apply PV1_Hyp; [exact HD3 | right; left; reflexivity] ]
        | apply PV1_Hyp; [exact HD3 | left; reflexivity] ].
    + apply PV1_ImpI; [exact HwDom0 | apply PV1_ImpI; [exact HwPrec0 |]].
      set (D3 := Prec0 :: Dom0 :: RHS :: DS).
      assert (HD3 : Forall (wf_pv1_fm (S (length G))) D3)
        by (repeat (constructor; [assumption |]); exact HDS).
      assert (Hincl3 : forall X, In X (pv_dom_ctx (sigma :: G)) -> In X D3)
        by (cbn [pv_dom_ctx]; intros X [<- | HX]; [right; left; reflexivity | right; right; right; exact HX]).
      assert (Hll3 : pv1_nd (S (length G)) D3 (PVLenLe (PVVar 0) (pv_tm_shift b_star)))
        by (eapply PV1_ImpE; [eapply PV1_WeakHyp; [exact HD3 | exact Hincl3 | exact Hll_imp] | apply PV1_Hyp; [exact HD3 | left; reflexivity]]).
      assert (HIH3 : pv1_nd (S (length G)) D3 (PVIff (tr_fm_pv (sigma :: G) phi) Phi_b))
        by (eapply PV1_WeakHyp; [exact HD3 | exact Hincl3 | exact HIH]).
      eapply pv1_iff_er; [exact HIH3 |].
      eapply PV1_ImpE;
        [ eapply PV1_ImpE;
            [ eapply PV1_ImpE;
                [ apply PV1_Hyp; [exact HD3 | right; right; left; reflexivity]
                | exact Hll3 ]
            | apply PV1_Hyp; [exact HD3 | right; left; reflexivity] ]
        | apply PV1_Hyp; [exact HD3 | left; reflexivity] ].
Qed.

Lemma pv1_empty_forall_top_iff : forall G sigma body,
  wf_ctx G = true ->
  is_inhabited sigma = false ->
  wf_pv1_fm (S (length G)) body ->
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (PVForall (PVImp (pv_dom sigma (PVVar 0)) body)) PVTop).
Proof.
  intros G sigma body Hctx Eis Hwb.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  unfold pv_dom; rewrite Eis; cbn [negb].
  assert (HwL : wf_pv1_fm (length G) (PVForall (PVImp PVBot body)))
    by (apply WF_PVForall, WF_PVImp; [apply WF_PVBot | exact Hwb]).
  assert (HwR : wf_pv1_fm (length G) PVTop) by (unfold PVTop; apply WF_PVImp; apply WF_PVBot).
  apply pv1_iff_intro; [exact HwL | exact HwR | |].
  - apply pv1_top_intro; constructor; [exact HwL | exact HDG].
  - apply PV1_ForallI; [constructor; [exact HwR | exact HDG] |].
    apply PV1_ImpI; [apply WF_PVBot |].
    apply PV1_BotE; [exact Hwb |].
    apply PV1_Hyp; [constructor; [apply WF_PVBot | constructor; [unfold PVTop; cbn [pv1_fm_shift pv1_fm_ren]; apply WF_PVImp; apply WF_PVBot | rewrite Forall_forall in HDG |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_ren; [apply HDG; exact Hy | intros j Hj; lia]]] | left; reflexivity].
Qed.

Lemma pv1_empty_exists_bot_iff : forall G sigma body,
  wf_ctx G = true ->
  is_inhabited sigma = false ->
  wf_pv1_fm (S (length G)) body ->
  pv1_nd (length G) (pv_dom_ctx G)
    (PVIff (PVExists (PVAnd (pv_dom sigma (PVVar 0)) body)) PVBot).
Proof.
  intros G sigma body Hctx Eis Hwb.
  pose proof (wf_pv_dom_ctx G Hctx) as HDG.
  unfold pv_dom; rewrite Eis; cbn [negb].
  assert (HwL : wf_pv1_fm (length G) (PVExists (PVAnd PVBot body)))
    by (apply WF_PVExists, WF_PVAnd; [apply WF_PVBot | exact Hwb]).
  apply pv1_iff_intro; [exact HwL | apply WF_PVBot | |].
  - set (D1 := PVExists (PVAnd PVBot body) :: pv_dom_ctx G).
    assert (HD1 : Forall (wf_pv1_fm (length G)) D1) by (constructor; [exact HwL | exact HDG]).
    eapply PV1_ExistsE; [apply WF_PVBot | apply PV1_Hyp; [exact HD1 | left; reflexivity] | cbn [pv1_fm_shift pv1_fm_ren]].
    eapply PV1_AndEL, PV1_Hyp;
      [ constructor; [apply WF_PVAnd; [apply WF_PVBot | exact Hwb] | rewrite Forall_forall in HD1 |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_ren; [apply HD1; exact Hy | intros j Hj; lia]]
      | left; reflexivity ].
  - apply PV1_BotE; [exact HwL | apply PV1_Hyp; [constructor; [apply WF_PVBot | exact HDG] | left; reflexivity]].
Qed.

Lemma pv1_uninhabited_ctx_bot_iff : forall G psi,
  wf_fm G psi ->
  forallb is_inhabited G = false ->
  pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) PVBot).
Proof.
  intros G psi Hwf Einh.
  pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
  pose proof (uninhabited_ctx_pv_dom_bot G Hctx Einh) as Hbot.
  pose proof (wf_tr_fm_pv G psi Hwf) as HwL.
  assert (HwB : wf_pv1_fm (length G) PVBot) by apply WF_PVBot.
  apply pv1_iff_intro; [exact HwL | exact HwB | |];
    (apply PV1_BotE; [assumption | apply pv1_weaken1; [assumption | exact Hbot]]).
Qed.

Lemma has_type_unshift_inhabited : forall G sigma tau s,
  wf_ctx G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type (sigma :: G) (tm_shift s) tau ->
  has_type G s tau.
Proof.
  intros G sigma tau s Hctx Hs Eis Hsh.
  pose proof (has_type_subst (sigma :: G) G (scons (def_tm sigma) TmVar) (tm_shift s) tau Hsh Hctx) as H0.
  rewrite tm_subst_scons_shift in H0; apply H0.
  intros [|x] a Ha; simpl in *;
    [inversion Ha; subst a; exact (has_type_def_tm_ctx G sigma Hctx Hs Eis) | apply T_Var; assumption].
Qed.

Lemma D0S : forall i Phi, is_pv_Delta0_b Phi -> is_pv_Sigma_b i Phi.
Proof. intros i Phi H; exact (proj1 (is_pv_Delta0_b_in_Sigma_Pi i Phi H)). Qed.

Lemma D0P : forall i Phi, is_pv_Delta0_b Phi -> is_pv_Pi_b i Phi.
Proof. intros i Phi H; exact (proj2 (is_pv_Delta0_b_in_Sigma_Pi i Phi H)). Qed.

Lemma has_type_Norm_inv : forall G t s,
  has_type G (TmNorm t) s -> exists tau, has_type G t tau.
Proof. intros G t s H; inversion H; subst; eauto. Qed.

Theorem PH_Prec_to_pv_PH_b :
  (forall i psi,
     is_SigmaPrec i psi ->
     forall G,
       wf_fm G psi ->
       exists Phi_b,
         is_pv_Sigma_b i Phi_b /\
         wf_pv1_fm (length G) Phi_b /\
         pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) Phi_b)) /\
  (forall i psi,
     is_PiPrec i psi ->
     forall G,
       wf_fm G psi ->
       exists Phi_b,
         is_pv_Pi_b i Phi_b /\
         wf_pv1_fm (length G) Phi_b /\
         pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) Phi_b)).
Proof.
  assert (HDelta0 : forall psi,
    is_Delta0 psi ->
    forall G,
      wf_fm G psi ->
      exists Phi_b,
        is_pv_Delta0_b Phi_b /\
        wf_pv1_fm (length G) Phi_b /\
        pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) Phi_b)).
  { intros psi HD0 G Hwf.
    pose proof (thm_5_2_char_iff psi G HD0 Hwf) as Hiff_ipv.
    pose proof (hilbert_wf Intuitionistic _ _ _ (muPV_axiom_wf _) Hiff_ipv) as HwIff;
      destruct (wf_fm_and_inv _ _ _ HwIff) as [HwImp _];
      destruct (wf_fm_imp_inv _ _ _ HwImp) as [_ HwEq].
    pose proof (muPV_to_pv1 G _ (muIPV_to_muPV G _ Hiff_ipv)) as Hiff_pv.
    exists (tr_fm_pv G (FmEq TyTwo (chi_Delta0 psi) TmTrue)).
    split; [cbn [tr_fm_pv]; apply PVD0_Eq | split; [apply wf_tr_fm_pv; exact HwEq | exact Hiff_pv]]. }
  apply is_PH_comb.
  - (* SP_Zero *)
    intros psi HD0 G Hwf; destruct (HDelta0 psi HD0 G Hwf) as [Phi_b [Hd [Hw Hiff]]].
    exists Phi_b; split; [apply PVSB_Zero; exact Hd | split; assumption].
  - (* SP_FromPrevSigma *)
    intros i psi _ IH G Hwf; destruct (IH G Hwf) as [Phi_b [Hs [Hw Hiff]]].
    exists Phi_b; split; [apply PVSB_FromPrevSigma; exact Hs | split; assumption].
  - (* SP_FromPrevPi *)
    intros i psi _ IH G Hwf; destruct (IH G Hwf) as [Phi_b [Hp [Hw Hiff]]].
    exists Phi_b; split; [apply PVSB_FromPrevPi; exact Hp | split; assumption].
  - (* SP_And *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_and_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVAnd A B); split; [apply PVSB_And; auto | split; [apply WF_PVAnd; auto | apply pv1_iff_and_cong; auto]].
  - (* SP_Or *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_or_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVOr A B); split; [apply PVSB_Or; auto | split; [apply WF_PVOr; auto | apply pv1_iff_or_cong; auto]].
  - (* SP_Imp *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVImp A B); split; [apply PVSB_Imp; auto | split; [apply WF_PVImp; auto | apply pv1_iff_imp_cong; auto]].
  - (* SP_BForallSub *)
    intros i sigma tau s phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0S (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [_ [Hs_ty Hwphi]]]; destruct (wf_fm_forall_inv _ _ _ Hwf) as [_ HwImp].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVTop; split;
           [ exact (D0S (S i) _ (PVD0_Imp _ _ PVD0_Bot PVD0_Bot))
           | split; [unfold PVTop; apply WF_PVImp; apply WF_PVBot | exact (pv1_empty_forall_top_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwImp))] ] ].
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bforall_sub_bridge G sigma tau s phi Phi_b Einh Hs Eis Hs_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVSB_SharpForall, PVSB_Imp;
      [ exact (D0P (S i) _ (PVD0_Eq _ _))
      | exact (proj1 is_pv_PH_b_subst (S i) Phi_b HPhib _) ].
  - (* SP_BExistsSub *)
    intros i sigma tau s phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0S (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [_ [Hs_ty Hwphi]]]; destruct (wf_fm_exists_inv _ _ _ Hwf) as [_ HwAnd].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVBot; split;
           [ exact (D0S (S i) _ PVD0_Bot)
           | split; [apply WF_PVBot | exact (pv1_empty_exists_bot_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwAnd))] ] ].
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bexists_sub_bridge G sigma tau s phi Phi_b Einh Hs Eis Hs_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVSB_SharpExists, PVSB_And;
      [ exact (D0S (S i) _ (PVD0_Eq _ _))
      | exact (proj1 is_pv_PH_b_subst (S i) Phi_b HPhib _) ].
  - (* SP_BExistsPrec *)
    intros i sigma t phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0S (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_exists_inv _ _ _ Hwf) as [Hs HwAnd].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVBot; split;
           [ exact (D0S (S i) _ PVD0_Bot)
           | split; [apply WF_PVBot | exact (pv1_empty_exists_bot_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwAnd))] ] ].
    destruct (wf_fm_and_inv _ _ _ HwAnd) as [HwPrec Hwphi].
    destruct (wf_fm_sub_inv _ _ _ _ _ HwPrec) as [_ Hnorm_t].
    destruct (has_type_Norm_inv _ _ _ Hnorm_t) as [tau Ht_sh].
    pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht_ty.
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bexists_prec_bridge G sigma tau t phi Phi_b Einh Hs Eis Ht_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVSB_BExistsLen, PVSB_And;
      [ exact (D0S (S i) _ (is_pv_Delta0_b_pv_dom sigma (PVVar 0)))
      | apply PVSB_And;
          [ exact (D0S (S i) _ (PVD0_Eq _ _))
          | exact HPhib ] ].
  - (* PP_Zero *)
    intros psi HD0 G Hwf; destruct (HDelta0 psi HD0 G Hwf) as [Phi_b [Hd [Hw Hiff]]].
    exists Phi_b; split; [apply PVPB_Zero; exact Hd | split; assumption].
  - (* PP_FromPrevSigma *)
    intros i psi _ IH G Hwf; destruct (IH G Hwf) as [Phi_b [Hs [Hw Hiff]]].
    exists Phi_b; split; [apply PVPB_FromPrevSigma; exact Hs | split; assumption].
  - (* PP_FromPrevPi *)
    intros i psi _ IH G Hwf; destruct (IH G Hwf) as [Phi_b [Hp [Hw Hiff]]].
    exists Phi_b; split; [apply PVPB_FromPrevPi; exact Hp | split; assumption].
  - (* PP_And *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_and_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVAnd A B); split; [apply PVPB_And; auto | split; [apply WF_PVAnd; auto | apply pv1_iff_and_cong; auto]].
  - (* PP_Or *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_or_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVOr A B); split; [apply PVPB_Or; auto | split; [apply WF_PVOr; auto | apply pv1_iff_or_cong; auto]].
  - (* PP_Imp *)
    intros i a b _ IHa _ IHb G Hwf; destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hwa Hwb].
    destruct (IHa G Hwa) as [A [HA [HwA HiffA]]], (IHb G Hwb) as [B [HB [HwB HiffB]]].
    exists (PVImp A B); split; [apply PVPB_Imp; auto | split; [apply WF_PVImp; auto | apply pv1_iff_imp_cong; auto]].
  - (* PP_BForallSub *)
    intros i sigma tau s phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0P (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [_ [Hs_ty Hwphi]]]; destruct (wf_fm_forall_inv _ _ _ Hwf) as [_ HwImp].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVTop; split;
           [ exact (D0P (S i) _ (PVD0_Imp _ _ PVD0_Bot PVD0_Bot))
           | split; [unfold PVTop; apply WF_PVImp; apply WF_PVBot | exact (pv1_empty_forall_top_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwImp))] ] ].
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bforall_sub_bridge G sigma tau s phi Phi_b Einh Hs Eis Hs_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVPB_SharpForall, PVPB_Imp;
      [ exact (D0S (S i) _ (PVD0_Eq _ _))
      | exact (proj2 is_pv_PH_b_subst (S i) Phi_b HPhib _) ].
  - (* PP_BExistsSub *)
    intros i sigma tau s phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0P (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [_ [Hs_ty Hwphi]]]; destruct (wf_fm_exists_inv _ _ _ Hwf) as [_ HwAnd].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVBot; split;
           [ exact (D0P (S i) _ PVD0_Bot)
           | split; [apply WF_PVBot | exact (pv1_empty_exists_bot_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwAnd))] ] ].
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bexists_sub_bridge G sigma tau s phi Phi_b Einh Hs Eis Hs_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVPB_SharpExists, PVPB_And;
      [ exact (D0P (S i) _ (PVD0_Eq _ _))
      | exact (proj2 is_pv_PH_b_subst (S i) Phi_b HPhib _) ].
  - (* PP_BForallPrec *)
    intros i sigma t phi _ IH G Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (forallb is_inhabited G) eqn:Einh;
      [| exists PVBot; split; [exact (D0P (S i) _ PVD0_Bot) | split; [apply WF_PVBot | exact (pv1_uninhabited_ctx_bot_iff G _ Hwf Einh)]] ].
    destruct (wf_fm_forall_inv _ _ _ Hwf) as [Hs HwImp].
    destruct (is_inhabited sigma) eqn:Eis;
      [| exists PVTop; split;
           [ exact (D0P (S i) _ (PVD0_Imp _ _ PVD0_Bot PVD0_Bot))
           | split; [unfold PVTop; apply WF_PVImp; apply WF_PVBot | exact (pv1_empty_forall_top_iff G sigma _ Hctx Eis (wf_tr_fm_pv _ _ HwImp))] ] ].
    destruct (wf_fm_imp_inv _ _ _ HwImp) as [HwPrec Hwphi].
    destruct (wf_fm_sub_inv _ _ _ _ _ HwPrec) as [_ Hnorm_t].
    destruct (has_type_Norm_inv _ _ _ Hnorm_t) as [tau Ht_sh].
    pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht_ty.
    destruct (IH (sigma :: G) Hwphi) as [Phi_b [HPhib [HwPhib HIH]]]; cbn [length] in HwPhib, HIH.
    destruct (pv1_bforall_prec_bridge G sigma tau t phi Phi_b Einh Hs Eis Ht_ty Hwphi HwPhib HIH) as [HwOut HiffOut].
    eexists; split; [| split; [exact HwOut | exact HiffOut]].
    apply PVPB_BForallLen, PVPB_Imp;
      [ exact (D0S (S i) _ (is_pv_Delta0_b_pv_dom sigma (PVVar 0)))
      | apply PVPB_Imp;
          [ exact (D0S (S i) _ (PVD0_Eq _ _))
          | exact HPhib ] ].
Qed.

(** ** Theorem 7.10(b): Hierarchy Translation between [(\Sigma^b_i, \Pi^b_i)]
       and [(\Sigma^\prec_i, \Pi^\prec_i)] via [(-)^\circ] and [(-)^*] *)

Theorem thm_7_10_b_hierarchy_translation : forall i : nat,
  (forall m Phi,
     wf_pv1_fm m Phi ->
     is_pv_Sigma_b i Phi ->
     exists phi,
       is_SigmaPrec i phi /\
       wf_fm (repeat TyW2 m) phi /\
       muIPV_prv (repeat TyW2 m) (FmIff (pv1_fm_to_fm Phi) phi)) /\
  (forall m Phi,
     wf_pv1_fm m Phi ->
     is_pv_Pi_b i Phi ->
     exists phi,
       is_PiPrec i phi /\
       wf_fm (repeat TyW2 m) phi /\
       muIPV_prv (repeat TyW2 m) (FmIff (pv1_fm_to_fm Phi) phi)) /\
  (forall G psi,
     wf_fm G psi ->
     is_SigmaPrec i psi ->
     exists Phi_b,
       is_pv_Sigma_b i Phi_b /\
       wf_pv1_fm (length G) Phi_b /\
       pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) Phi_b)) /\
  (forall G psi,
     wf_fm G psi ->
     is_PiPrec i psi ->
     exists Phi_b,
       is_pv_Pi_b i Phi_b /\
       wf_pv1_fm (length G) Phi_b /\
       pv1_nd (length G) (pv_dom_ctx G) (PVIff (tr_fm_pv G psi) Phi_b)).
Proof.
  intro i; repeat split.
  - intros m Phi Hwf Hs; destruct (proj1 pv_PH_b_to_PH_Prec i Phi Hs m Hwf) as [phi [H1 [H2 H3]]].
    exists phi; split; [exact H1 | split; [exact H2 | apply ipv_to_prv; exact H3]].
  - intros m Phi Hwf Hp; destruct (proj2 pv_PH_b_to_PH_Prec i Phi Hp m Hwf) as [phi [H1 [H2 H3]]].
    exists phi; split; [exact H1 | split; [exact H2 | apply ipv_to_prv; exact H3]].
  - intros G psi Hwf Hs; exact (proj1 PH_Prec_to_pv_PH_b i psi Hs G Hwf).
  - intros G psi Hwf Hp; exact (proj2 PH_Prec_to_pv_PH_b i psi Hp G Hwf).
Qed.

