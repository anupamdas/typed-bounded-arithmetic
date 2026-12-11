(** * BHSi2 (Section 7.2):
    [\mu\mathsf{IPV}] Laws of Association Lists, Unconditional Substructure Supremum [\mathsf{TmSupSub}],
    Strict Prenex Theories [\mu\hat{S}^i_2], Coding-Free Bounded Collection and Prenex Normal Form
    (Proposition 7.5), and Equivalent Characterizations of [\mu S^i_2] (Theorem 7.6). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export BHPolyHierarchy.
Import Types.

Local Opaque find_tm sub_tm tilde_enc_ap tilde_dec_ap eq_tm w2_norm_word TmListLen TmDyadicLe TmW2LenDyadic dec_tm enc_tm enc_ap chi_Delta0 size_poly subs_list_tm subs_list_ap TmMemList.

Local Ltac bh2_ctx :=
  repeat (apply wf_ctx_cons; [try assumption; try reflexivity; try (apply is_closed_Prod; assumption); try (apply is_closed_Sum; assumption); try (apply is_closed_TyList; assumption) |]);
  try assumption; try reflexivity.

(* ========================================================================= *)
(** ** Section 7.2.A: [\mu\mathsf{IPV}] Laws of Native Association-List Lookup [\mathsf{TmAssoc}] *)
(* ========================================================================= *)

Lemma pair_sub_fst_nd : forall G Delta s1 s2 x y,
  Forall (wf_fm G) Delta ->
  has_type G x s1 ->
  has_type G y s2 ->
  muIPV_nd G Delta (FmSub s1 (TyProd s1 s2) x (TmPair x y)).
Proof.
  intros G Delta s1 s2 x y HDel Hx Hy.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub s1 (TyProd s1 s2) x (TmPair x y))
                         (FmOr (FmOr (FmGuardEq s1 (TyProd s1 s2) (FmEq s1 x (TmPair x y)))
                                     (FmSub s1 s1 x x))
                               (FmSub s1 s2 x y))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G s1 s1 s2 x x y Hx Hx Hy)]).
  eapply (nd_iff_r _ _ _ _ _ _ HS2).
  apply ND_OrI1; [apply WF_Sub; auto |].
  apply ND_OrI2;
    [ apply wf_fm_GuardEq; [exact Hctx | intro Heq; pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia]
    | apply sub_refl_nd; [exact (has_type_closed _ _ _ Hx) | exact HDel | exact Hx] ].
Qed.

Lemma pair_sub_snd_nd : forall G Delta s1 s2 x y,
  Forall (wf_fm G) Delta ->
  has_type G x s1 ->
  has_type G y s2 ->
  muIPV_nd G Delta (FmSub s2 (TyProd s1 s2) y (TmPair x y)).
Proof.
  intros G Delta s1 s2 x y HDel Hx Hy.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub s2 (TyProd s1 s2) y (TmPair x y))
                         (FmOr (FmOr (FmGuardEq s2 (TyProd s1 s2) (FmEq s2 y (TmPair x y)))
                                     (FmSub s2 s1 y x))
                               (FmSub s2 s2 y y))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G s2 s1 s2 y x y Hy Hx Hy)]).
  eapply (nd_iff_r _ _ _ _ _ _ HS2).
  apply ND_OrI2;
    [ apply WF_Or;
        [ apply wf_fm_GuardEq; [exact Hctx | intro Heq; pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia]
        | apply WF_Sub; auto ]
    | apply sub_refl_nd; [exact (has_type_closed _ _ _ Hy) | exact HDel | exact Hy] ].
Qed.

Lemma fst_sub_self_nd : forall G Delta s1 s2 p,
  Forall (wf_fm G) Delta ->
  has_type G p (TyProd s1 s2) ->
  muIPV_nd G Delta (FmSub s1 (TyProd s1 s2) (TmFst p) p).
Proof.
  intros G Delta s1 s2 p HDel Hp.
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) p (TmPair (TmFst p) (TmSnd p))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 p Hp)]).
  eapply ipv_sub_eq_r;
    [ apply ipv_eq_sym; exact Heta
    | apply pair_sub_fst_nd; [exact HDel | eapply T_Fst; exact Hp | eapply T_Snd; exact Hp] ].
Qed.

Lemma snd_sub_self_nd : forall G Delta s1 s2 p,
  Forall (wf_fm G) Delta ->
  has_type G p (TyProd s1 s2) ->
  muIPV_nd G Delta (FmSub s2 (TyProd s1 s2) (TmSnd p) p).
Proof.
  intros G Delta s1 s2 p HDel Hp.
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd s1 s2) p (TmPair (TmFst p) (TmSnd p))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Eta Intuitionistic G s1 s2 p Hp)]).
  eapply ipv_sub_eq_r;
    [ apply ipv_eq_sym; exact Heta
    | apply pair_sub_snd_nd; [exact HDel | eapply T_Fst; exact Hp | eapply T_Snd; exact Hp] ].
Qed.

Lemma assoc_step_subst0_eq_nd : forall rho sigma G Delta z p r,
  is_closed rho = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z rho ->
  has_type G p (TyProd rho sigma) ->
  has_type G r sigma ->
  muIPV_nd G Delta
    (FmEq sigma
      (tm_subst0 (TmPair p r) (assoc_step_tm rho z))
      (TmIfB (eq_tm rho (TmFst p) z) (TmSnd p) r)).
Proof.
  intros rho sigma G Delta z p r Hrho Hsig HDel Hz Hp Hr.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  set (P := TyProd rho sigma).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  unfold assoc_step_tm, tm_subst0;
    rewrite tm_subst_IfB, (tm_subst_eq_tm rho _ _ _ Hrho);
    cbn [tm_subst scons]; rewrite tm_subst_scons_shift.
  assert (Hfst_pr : muIPV_nd G Delta (FmEq P (TmFst (TmPair p r)) p))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G P sigma p r Hp Hr)]).
  assert (Hsnd_pr : muIPV_nd G Delta (FmEq sigma (TmSnd (TmPair p r)) r))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G P sigma p r Hp Hr)]).
  assert (Hf1 : has_type (P :: G)
    (TmIfB (eq_tm rho (TmFst (TmVar 0)) (tm_shift z))
           (TmSnd (TmVar 0))
           (tm_shift (TmSnd (TmPair p r)))) sigma).
  { assert (Hctx1 : wf_ctx (P :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hv0 : has_type (P :: G) (TmVar 0) P) by (apply T_Var; [exact Hctx1 | reflexivity]).
    apply has_type_IfB;
      [ apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hv0 | apply has_type_weaken; [exact HcP | exact Hz]]
      | eapply T_Snd; exact Hv0
      | apply has_type_weaken; [exact HcP | eapply T_Snd; apply T_Pair; [exact Hp | exact Hr]] ]. }
  pose proof (ipv_eq_cong G Delta P sigma _ _ _ Hf1 Hfst_pr) as H1.
  unfold tm_subst0 in H1; repeat rewrite tm_subst_IfB in H1;
    repeat rewrite (tm_subst_eq_tm rho _ _ _ Hrho) in H1;
    cbn [tm_subst scons] in H1; repeat rewrite tm_subst_scons_shift in H1.
  assert (Hf2 : has_type (sigma :: G)
    (TmIfB (tm_shift (eq_tm rho (TmFst p) z)) (tm_shift (TmSnd p)) (TmVar 0)) sigma).
  { assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    apply has_type_IfB;
      [ apply has_type_weaken; [exact Hsig | apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hp | exact Hz]]
      | apply has_type_weaken; [exact Hsig | eapply T_Snd; exact Hp]
      | apply T_Var; [exact Hctx1 | reflexivity] ]. }
  pose proof (ipv_eq_cong G Delta sigma sigma _ _ _ Hf2 Hsnd_pr) as H2.
  unfold tm_subst0 in H2; repeat rewrite tm_subst_IfB in H2;
    cbn [tm_subst scons] in H2; repeat rewrite tm_subst_scons_shift in H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

(** Core invariant for [\mathsf{TmAssocB}\;\rho\;\sigma\;b\;w\;z] whenever
    [\|\langle L, \mathsf{def}_\sigma \rangle\| \sqsubseteq \|b\|] and [w \sqsubseteq L]:
    [\mathsf{TmAssocB}\;\rho\;\sigma\;b\;w\;z \sqsubseteq_{\sigma, P^* \times \sigma} \langle L, \mathsf{def}_\sigma \rangle]. *)
Lemma assocB_sub_pair_nd : forall rho sigma G Delta rho_b b L w z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G L (TyList (TyProd rho sigma)) ->
  has_type G w (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair L (def_tm sigma))) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub (TyList (TyProd rho sigma)) (TyList (TyProd rho sigma)) w L) ->
  muIPV_nd G Delta
    (FmSub sigma (TyProd (TyList (TyProd rho sigma)) sigma)
      (TmAssocB rho sigma b w z)
      (TmPair L (def_tm sigma))).
Proof.
  intros rho sigma G Delta rho_b b L w z Hrho Hsig Hisig HDel Hb HL Hw Hz Hbnd HwL.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  set (P := TyProd rho sigma).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  pose proof (is_closed_TyList P HcP) as HcLP.
  set (Bpair := TmPair L (def_tm sigma)).
  assert (Hdef : has_type G (def_tm sigma) sigma) by exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig).
  assert (HBpair : has_type G Bpair (TyProd (TyList P) sigma)) by (apply T_Pair; auto).
  set (Psi :=
    FmImp (FmSub (TyList P) (TyList P) (TmVar 0) (tm_shift L))
      (FmSub sigma (TyProd (TyList P) sigma)
        (TmAssocB rho sigma (tm_shift b) (TmVar 0) (tm_shift z))
        (tm_shift Bpair))).
  assert (HwPsi : wf_fm (TyList P :: G) Psi).
  { assert (Hctx1 : wf_ctx (TyList P :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Imp;
      [ apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]
      | apply WF_Sub;
          [ eapply has_type_AssocB;
              [ exact Hrho | exact Hsig | exact Hisig
              | apply has_type_weaken; [exact HcLP | exact Hb]
              | apply T_Var; [exact Hctx1 | reflexivity]
              | apply has_type_weaken; [exact HcLP | exact Hz] ]
          | apply has_type_weaken; [exact HcLP | exact HBpair] ] ]. }
  assert (Hd0Psi : is_Delta0 Psi) by (apply D0_Imp; apply D0_Sub).
  assert (Hind : muIPV_nd G Delta (fm_subst0 w Psi)).
  { apply (ipv_list_ind_nd G Delta P w Psi HcP HDel Hw HwPsi Hd0Psi).
    - (* Base case w = [] *)
      unfold Psi, fm_subst0; cbn [fm_subst];
        rewrite (tm_subst_AssocB rho sigma _ _ _ _ Hrho);
        cbn [tm_subst scons]; repeat rewrite tm_subst_scons_shift.
      assert (HwSub0 : wf_fm G (FmSub (TyList P) (TyList P) (TmNil P) L))
        by (apply WF_Sub; [apply has_type_Nil; auto | exact HL]).
      apply ND_ImpI; [exact HwSub0 |].
      set (D0 := FmSub (TyList P) (TyList P) (TmNil P) L :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwSub0 | exact HDel]).
      assert (Hdef_sub : muIPV_nd G D0 (FmSub sigma (TyProd (TyList P) sigma) (def_tm sigma) Bpair))
        by (apply pair_sub_snd_nd; [exact HD0 | exact HL | exact Hdef]).
      assert (Hdef_le_b : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (def_tm sigma)) (TmNorm b))).
      { eapply ipv_sub_trans;
          [ exact (ipv_norm_mono G D0 _ _ _ _ Hdef_sub)
          | apply ipv_weaken1; [exact HwSub0 | exact Hbnd] ]. }
      assert (HcSt : is_closed (TyProd P sigma) = true) by (apply is_closed_Prod; auto).
      assert (HctxSt : wf_ctx (TyProd P sigma :: G) = true) by (apply wf_ctx_cons; auto).
      assert (Hg_cons : has_type (TyProd P sigma :: G) (assoc_step_tm rho z) sigma).
      { unfold assoc_step_tm; apply has_type_IfB;
          [ apply (has_type_eq_tm rho);
              [ exact Hrho
              | eapply T_Fst; eapply T_Fst; apply T_Var; [exact HctxSt | reflexivity]
              | apply has_type_weaken; [exact HcSt | exact Hz] ]
          | eapply T_Snd; eapply T_Fst; apply T_Var; [exact HctxSt | reflexivity]
          | eapply T_Snd; apply T_Var; [exact HctxSt | reflexivity] ]. }
      pose proof (list_cata_beta_nil_nd G D0 P sigma rho_b (def_tm sigma) (assoc_step_tm rho z) b
                    HcP Hsig HD0 Hdef Hg_cons Hb Hdef_le_b) as Hbeta0.
      fold (TmAssocB rho sigma b (TmNil P) z) in Hbeta0.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hbeta0 | exact Hdef_sub].
    - (* Step case: in G2 := TyList P :: P :: G, Var 1 = p, Var 0 = w' *)
      set (G2 := TyList P :: P :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (unfold G2; bh2_ctx).
      assert (Hsh2 : forall t, tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t))
        by exact tm_ren_up_S_shift.
      assert (Hsub2 : forall t,
        tm_subst (scons (TmCons P (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift t) =
        tm_shift (tm_shift t))
        by (intro t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_comp, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity).
      unfold Psi; cbn [fm_ren fm_subst];
        rewrite !(tm_ren_AssocB rho sigma _ _ _ _ Hrho), !(tm_subst_AssocB rho sigma _ _ _ _ Hrho);
        cbn [tm_ren tm_subst up_ren scons]; rewrite !Hsh2, !Hsub2.
      set (L2 := tm_shift (tm_shift L)).
      set (b2 := tm_shift (tm_shift b)).
      set (z2 := tm_shift (tm_shift z)).
      set (Bp2 := tm_shift (tm_shift Bpair)).
      assert (HL2 : has_type G2 L2 (TyList P)) by (unfold L2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hb2 : has_type G2 b2 rho_b) by (unfold b2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hz2 : has_type G2 z2 rho) by (unfold z2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (HBp2 : has_type G2 Bp2 (TyProd (TyList P) sigma)) by (unfold Bp2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hp : has_type G2 (TmVar 1) P) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList P)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      set (IH_fm := FmImp (FmSub (TyList P) (TyList P) (TmVar 0) L2)
                      (FmSub sigma (TyProd (TyList P) sigma) (TmAssocB rho sigma b2 (TmVar 0) z2) Bp2)).
      assert (HwConsSub : wf_fm G2 (FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2))
        by (apply WF_Sub; [apply has_type_Cons; auto | exact HL2]).
      apply ND_ImpI; [exact HwConsSub |].
      set (D2 := FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2
                 :: IH_fm :: map fm_shift (map fm_shift Delta)).
      assert (HwIH : wf_fm G2 IH_fm).
      { apply WF_Imp; [apply WF_Sub; auto | apply WF_Sub; [eapply has_type_AssocB; eauto | exact HBp2]]. }
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [exact HwConsSub | constructor; [exact HwIH | apply Forall_map_fm_shift; [exact HcLP | apply Forall_map_fm_shift; auto]]]).
      assert (Hcons_sub : muIPV_nd G2 D2 (FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hw'_sub : muIPV_nd G2 D2 (FmSub (TyList P) (TyList P) (TmVar 0) L2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Hp | exact Hw'] | exact Hcons_sub]).
      assert (Hp_sub_L : muIPV_nd G2 D2 (FmSub P (TyList P) (TmVar 1) L2))
        by (eapply ipv_sub_trans; [apply hd_sub_cons_nd; [exact HD2 | exact Hp | exact Hw'] | exact Hcons_sub]).
      assert (Hr'_sub : muIPV_nd G2 D2 (FmSub sigma (TyProd (TyList P) sigma) (TmAssocB rho sigma b2 (TmVar 0) z2) Bp2)).
      { eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]
          | exact Hw'_sub ]. }
      set (r' := TmAssocB rho sigma b2 (TmVar 0) z2) in *.
      assert (Hr' : has_type G2 r' sigma) by (eapply has_type_AssocB; eauto).
      set (cond := eq_tm rho (TmFst (TmVar 1)) z2).
      assert (Hcond : has_type G2 cond TyTwo)
        by (apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hp | exact Hz2]).
      set (step_if := TmIfB cond (TmSnd (TmVar 1)) r').
      assert (Hstep_if : has_type G2 step_if sigma)
        by (apply has_type_IfB; [exact Hcond | eapply T_Snd; exact Hp | exact Hr']).
      assert (Hstep_sub_Bp2 : muIPV_nd G2 D2 (FmSub sigma (TyProd (TyList P) sigma) step_if Bp2)).
      { assert (Hexh : muIPV_nd G2 D2 (FmOr (FmEq TyTwo cond TmFalse) (FmEq TyTwo cond TmTrue)))
          by exact (two_exhaust_nd G2 D2 cond HD2 Hcond).
        eapply ND_OrE; [exact Hexh | |].
        - (* cond = TmFalse => step_if = r' *)
          set (Df := FmEq TyTwo cond TmFalse :: D2).
          assert (HDf : Forall (wf_fm G2) Df)
            by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx2] | exact HD2]).
          assert (Hf_if : has_type (TyTwo :: G2) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmVar 1))) (tm_shift r')) sigma)
            by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact Hr']]).
          pose proof (ipv_eq_cong G2 Df TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx2 HDf (or_introl eq_refl))) as Hc1;
            unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
          pose proof (ifB_false_nd G2 Df sigma (TmSnd (TmVar 1)) r' HDf (T_Snd G2 _ rho sigma Hp) Hr') as Hc2.
          eapply ipv_sub_eq_l;
            [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2]
            | apply ipv_weaken1; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx2] | exact Hr'_sub] ].
        - (* cond = TmTrue => step_if = TmSnd (TmVar 1) \sqsubseteq TmVar 1 \sqsubseteq L2 \sqsubseteq Bp2 *)
          set (Dt := FmEq TyTwo cond TmTrue :: D2).
          assert (HDt : Forall (wf_fm G2) Dt)
            by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_True; exact Hctx2] | exact HD2]).
          assert (Hf_if : has_type (TyTwo :: G2) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmVar 1))) (tm_shift r')) sigma)
            by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact Hr']]).
          pose proof (ipv_eq_cong G2 Dt TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx2 HDt (or_introl eq_refl))) as Hc1;
            unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
          pose proof (ifB_true_nd G2 Dt sigma (TmSnd (TmVar 1)) r' HDt (T_Snd G2 _ rho sigma Hp) Hr') as Hc2.
          assert (Hsnd_Bp2 : muIPV_nd G2 Dt (FmSub sigma (TyProd (TyList P) sigma) (TmSnd (TmVar 1)) Bp2)).
          { assert (HBp2_eq : Bp2 = TmPair L2 (def_tm sigma))
              by (unfold Bp2, Bpair, L2; cbn [tm_shift tm_ren]; rewrite !tm_ren_def_tm; reflexivity).
            rewrite HBp2_eq.
            eapply ipv_sub_trans;
              [ apply snd_sub_self_nd; [exact HDt | exact Hp]
              | eapply ipv_sub_trans;
                  [ apply ipv_weaken1; [apply WF_Eq; [exact Hcond | apply has_type_True; exact Hctx2] | exact Hp_sub_L]
                  | apply pair_sub_fst_nd; [exact HDt | exact HL2 | exact (has_type_def_tm_ctx G2 sigma Hctx2 Hsig Hisig)] ] ]. }
          eapply ipv_sub_eq_l;
            [ apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2]
            | exact Hsnd_Bp2 ]. }
      pose proof (assoc_step_subst0_eq_nd rho sigma G2 D2 z2 (TmVar 1) r' Hrho Hsig HD2 Hz2 Hp Hr') as Hstep_eq.
      assert (Hbnd2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm Bp2) (TmNorm b2))).
      { pose proof (ND_Weak _ _ _ _ (TyList P) _ HcLP (ND_Weak _ _ _ _ P _ HcP Hbnd)) as Hw_bnd.
        change (fm_shift (fm_shift (FmSub TyN1 TyN1 (TmNorm Bpair) (TmNorm b))))
          with (FmSub TyN1 TyN1 (TmNorm Bp2) (TmNorm b2)) in Hw_bnd.
        eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact Hw_bnd]. }
      assert (Hcand_sub_Bp2 : muIPV_nd G2 D2 (FmSub sigma (TyProd (TyList P) sigma) (tm_subst0 (TmPair (TmVar 1) r') (assoc_step_tm rho z2)) Bp2))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hstep_eq | exact Hstep_sub_Bp2]).
      assert (Hcand_le_b2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r') (assoc_step_tm rho z2))) (TmNorm b2)))
        by (eapply ipv_sub_trans; [exact (ipv_norm_mono G2 D2 _ _ _ _ Hcand_sub_Bp2) | exact Hbnd2]).
      assert (HcSt : is_closed (TyProd P sigma) = true) by (apply is_closed_Prod; auto).
      assert (Hg_cons2 : has_type (TyProd P sigma :: G2) (assoc_step_tm rho z2) sigma).
      { unfold assoc_step_tm; apply has_type_IfB;
          [ apply (has_type_eq_tm rho);
              [ exact Hrho
              | eapply T_Fst; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
              | apply has_type_weaken; [exact HcSt | exact Hz2] ]
          | eapply T_Snd; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
      pose proof (list_cata_beta_cons_nd G2 D2 P sigma rho_b (def_tm sigma) (assoc_step_tm rho z2) b2 (TmVar 1) (TmVar 0)
                    HcP Hsig HD2 (has_type_def_tm_ctx G2 sigma Hctx2 Hsig Hisig) Hg_cons2 Hb2 Hp Hw' Hcand_le_b2) as Hbetac.
      fold (TmAssocB rho sigma b2 (TmCons P (TmVar 1) (TmVar 0)) z2) in Hbetac; fold r' in Hbetac.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hbetac | exact Hcand_sub_Bp2]. }
  unfold Psi, fm_subst0 in Hind; cbn [fm_subst] in Hind;
    rewrite (tm_subst_AssocB rho sigma _ _ _ _ Hrho) in Hind;
    cbn [tm_subst scons] in Hind; repeat rewrite tm_subst_scons_shift in Hind.
  exact (ND_ImpE _ _ _ _ _ _ Hind HwL).
Qed.

Lemma assoc_sub_bound_nd : forall rho sigma G Delta L z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G L (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta
    (FmSub sigma (TyProd (TyList (TyProd rho sigma)) sigma)
      (TmAssoc rho sigma L z)
      (TmPair L (def_tm sigma))).
Proof.
  intros rho sigma G Delta L z Hrho Hsig Hisig HDel HL Hz.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  pose proof (is_closed_TyList (TyProd rho sigma) (is_closed_Prod _ _ Hrho Hsig)) as HcLP.
  unfold TmAssoc; eapply assocB_sub_pair_nd;
    [ exact Hrho | exact Hsig | exact Hisig | exact HDel
    | apply T_Pair; [exact HL | exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig)]
    | exact HL | exact HL | exact Hz
    | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; apply T_Pair; [exact HL | exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig)]]
    | apply sub_refl_nd; [exact HcLP | exact HDel | exact HL] ].
Qed.

Lemma assocB_bound_indep_nd : forall rho sigma G Delta rho_b b L z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G L (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair L (def_tm sigma))) (TmNorm b)) ->
  muIPV_nd G Delta
    (FmEq sigma (TmAssocB rho sigma b L z) (TmAssoc rho sigma L z)).
Proof.
  intros rho sigma G Delta rho_b b L z Hrho Hsig Hisig HDel Hb HL Hz Hbnd.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  set (P := TyProd rho sigma).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  pose proof (is_closed_TyList P HcP) as HcLP.
  set (B0 := TmPair L (def_tm sigma)).
  assert (Hdef : has_type G (def_tm sigma) sigma) by exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig).
  assert (HB0 : has_type G B0 (TyProd (TyList P) sigma)) by (apply T_Pair; auto).
  set (Phi :=
    FmImp (FmSub (TyList P) (TyList P) (TmVar 0) (tm_shift L))
      (FmEq sigma
        (TmAssocB rho sigma (tm_shift b) (TmVar 0) (tm_shift z))
        (TmAssocB rho sigma (tm_shift B0) (TmVar 0) (tm_shift z)))).
  assert (HwPhi : wf_fm (TyList P :: G) Phi).
  { assert (Hctx1 : wf_ctx (TyList P :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Imp; [apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto] |].
    apply WF_Eq;
      [ eapply has_type_AssocB; [exact Hrho | exact Hsig | exact Hisig | apply has_type_weaken; [exact HcLP | exact Hb] | apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; [exact HcLP | exact Hz]]
      | eapply has_type_AssocB; [exact Hrho | exact Hsig | exact Hisig | apply has_type_weaken; [exact HcLP | exact HB0] | apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; [exact HcLP | exact Hz]] ]. }
  assert (Hd0Phi : is_Delta0 Phi) by (apply D0_Imp; [apply D0_Sub | apply D0_Eq]).
  assert (HcSt : is_closed (TyProd P sigma) = true) by (apply is_closed_Prod; auto).
  assert (Hg_cons_ty : forall Gx zx, wf_ctx Gx = true -> has_type Gx zx rho -> has_type (TyProd P sigma :: Gx) (assoc_step_tm rho zx) sigma).
  { intros Gx zx Hctxx Hzx; unfold assoc_step_tm; apply has_type_IfB;
      [ apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [exact HcSt | exact Hzx]]
      | eapply T_Snd; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  assert (Hind : muIPV_nd G Delta (fm_subst0 L Phi)).
  { apply (ipv_list_ind_nd G Delta P L Phi HcP HDel HL HwPhi Hd0Phi).
    - unfold Phi, fm_subst0; cbn [fm_subst];
        rewrite !(tm_subst_AssocB rho sigma _ _ _ _ Hrho);
        cbn [tm_subst scons]; repeat rewrite tm_subst_scons_shift.
      assert (HwSub0 : wf_fm G (FmSub (TyList P) (TyList P) (TmNil P) L))
        by (apply WF_Sub; [apply has_type_Nil; auto | exact HL]).
      apply ND_ImpI; [exact HwSub0 |].
      set (D0 := FmSub (TyList P) (TyList P) (TmNil P) L :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwSub0 | exact HDel]).
      assert (Hdef_B0 : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (def_tm sigma)) (TmNorm B0)))
        by (eapply ipv_norm_mono; apply pair_sub_snd_nd; [exact HD0 | exact HL | exact Hdef]).
      assert (Hdef_b : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (def_tm sigma)) (TmNorm b)))
        by (eapply ipv_sub_trans; [exact Hdef_B0 | apply ipv_weaken1; [exact HwSub0 | exact Hbnd]]).
      pose proof (list_cata_beta_nil_nd G D0 P sigma rho_b (def_tm sigma) (assoc_step_tm rho z) b HcP Hsig HD0 Hdef (Hg_cons_ty G z Hctx Hz) Hb Hdef_b) as H1.
      pose proof (list_cata_beta_nil_nd G D0 P sigma _ (def_tm sigma) (assoc_step_tm rho z) B0 HcP Hsig HD0 Hdef (Hg_cons_ty G z Hctx Hz) HB0 Hdef_B0) as H2.
      fold (TmAssocB rho sigma b (TmNil P) z) in H1; fold (TmAssocB rho sigma B0 (TmNil P) z) in H2.
      eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; exact H2].
    - set (G2 := TyList P :: P :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (unfold G2; bh2_ctx).
      assert (Hsh2 : forall t, tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t)) by exact tm_ren_up_S_shift.
      assert (Hsub2 : forall t, tm_subst (scons (TmCons P (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift t) = tm_shift (tm_shift t))
        by (intro t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_comp, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity).
      unfold Phi; cbn [fm_ren fm_subst];
        rewrite !(tm_ren_AssocB rho sigma _ _ _ _ Hrho), !(tm_subst_AssocB rho sigma _ _ _ _ Hrho);
        cbn [tm_ren tm_subst up_ren scons]; rewrite !Hsh2, !Hsub2.
      set (L2 := tm_shift (tm_shift L)); set (b2 := tm_shift (tm_shift b)); set (B02 := tm_shift (tm_shift B0)); set (z2 := tm_shift (tm_shift z)).
      assert (HL2 : has_type G2 L2 (TyList P)) by (unfold L2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hb2 : has_type G2 b2 rho_b) by (unfold b2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (HB02 : has_type G2 B02 (TyProd (TyList P) sigma)) by (unfold B02, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hz2 : has_type G2 z2 rho) by (unfold z2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hp : has_type G2 (TmVar 1) P) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList P)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      set (IH_fm := FmImp (FmSub (TyList P) (TyList P) (TmVar 0) L2)
                      (FmEq sigma (TmAssocB rho sigma b2 (TmVar 0) z2) (TmAssocB rho sigma B02 (TmVar 0) z2))).
      assert (HwConsSub : wf_fm G2 (FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2))
        by (apply WF_Sub; [apply has_type_Cons; auto | exact HL2]).
      apply ND_ImpI; [exact HwConsSub |].
      set (D2 := FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2
                 :: IH_fm :: map fm_shift (map fm_shift Delta)).
      assert (HwIH : wf_fm G2 IH_fm)
        by (apply WF_Imp; [apply WF_Sub; auto | apply WF_Eq; eapply has_type_AssocB; eauto]).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [exact HwConsSub | constructor; [exact HwIH | apply Forall_map_fm_shift; [exact HcLP | apply Forall_map_fm_shift; auto]]]).
      assert (Hcons_sub : muIPV_nd G2 D2 (FmSub (TyList P) (TyList P) (TmCons P (TmVar 1) (TmVar 0)) L2))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hw'_sub : muIPV_nd G2 D2 (FmSub (TyList P) (TyList P) (TmVar 0) L2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Hp | exact Hw'] | exact Hcons_sub]).
      assert (Heq_ih : muIPV_nd G2 D2 (FmEq sigma (TmAssocB rho sigma b2 (TmVar 0) z2) (TmAssocB rho sigma B02 (TmVar 0) z2)))
        by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] | exact Hw'_sub]).
      assert (HB02_eq : B02 = TmPair L2 (def_tm sigma))
        by (unfold B02, B0, L2; cbn [tm_shift tm_ren]; rewrite !tm_ren_def_tm; reflexivity).
      assert (Hbnd2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmPair L2 (def_tm sigma))) (TmNorm b2))).
      { rewrite <- HB02_eq.
        pose proof (ND_Weak _ _ _ _ (TyList P) _ HcLP (ND_Weak _ _ _ _ P _ HcP Hbnd)) as Hw_bnd.
        change (fm_shift (fm_shift (FmSub TyN1 TyN1 (TmNorm B0) (TmNorm b))))
          with (FmSub TyN1 TyN1 (TmNorm B02) (TmNorm b2)) in Hw_bnd.
        eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact Hw_bnd]. }
      pose proof (assocB_sub_pair_nd rho sigma G2 D2 _ b2 L2 (TmCons P (TmVar 1) (TmVar 0)) z2
                    Hrho Hsig Hisig HD2 Hb2 HL2 (has_type_Cons G2 P _ _ Hp Hw') Hz2 Hbnd2 Hcons_sub) as Hsub_c1.
      (* Rather than re-deriving step bounds separately, check step candidate norm directly via [assocB_sub_pair_nd] on [w']! *)
      pose proof (assocB_sub_pair_nd rho sigma G2 D2 _ B02 L2 (TmVar 0) z2
                    Hrho Hsig Hisig HD2 HB02 HL2 Hw' Hz2
                    ltac:(rewrite HB02_eq; apply sub_refl_nd; [reflexivity | exact HD2 | eapply T_Norm; rewrite <- HB02_eq; exact HB02])
                    Hw'_sub) as Hr2_sub.
      set (r1 := TmAssocB rho sigma b2 (TmVar 0) z2) in *; set (r2 := TmAssocB rho sigma B02 (TmVar 0) z2) in *.
      assert (Hr1 : has_type G2 r1 sigma) by (eapply has_type_AssocB; eauto).
      assert (Hr2 : has_type G2 r2 sigma) by (eapply has_type_AssocB; eauto).
      assert (Hp_sub_L : muIPV_nd G2 D2 (FmSub P (TyList P) (TmVar 1) L2))
        by (eapply ipv_sub_trans; [apply hd_sub_cons_nd; [exact HD2 | exact Hp | exact Hw'] | exact Hcons_sub]).
      (* Step candidate for r2 is bounded by B02 *)
      assert (Hcand2_sub : muIPV_nd G2 D2 (FmSub sigma (TyProd (TyList P) sigma) (tm_subst0 (TmPair (TmVar 1) r2) (assoc_step_tm rho z2)) (TmPair L2 (def_tm sigma)))).
      { pose proof (assoc_step_subst0_eq_nd rho sigma G2 D2 z2 (TmVar 1) r2 Hrho Hsig HD2 Hz2 Hp Hr2) as Hse2.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hse2 |].
        set (cond := eq_tm rho (TmFst (TmVar 1)) z2).
        assert (Hcond : has_type G2 cond TyTwo) by (apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hp | exact Hz2]).
        eapply ND_OrE; [exact (two_exhaust_nd G2 D2 cond HD2 Hcond) | |].
        - set (Df := FmEq TyTwo cond TmFalse :: D2).
          assert (HDf : Forall (wf_fm G2) Df) by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx2] | exact HD2]).
          assert (Hf_if : has_type (TyTwo :: G2) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmVar 1))) (tm_shift r2)) sigma)
            by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact Hr2]]).
          pose proof (ipv_eq_cong G2 Df TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx2 HDf (or_introl eq_refl))) as Hc1;
            unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
          pose proof (ifB_false_nd G2 Df sigma (TmSnd (TmVar 1)) r2 HDf (T_Snd G2 _ rho sigma Hp) Hr2) as Hc2.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2] | apply ipv_weaken1; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx2] | exact Hr2_sub]].
        - set (Dt := FmEq TyTwo cond TmTrue :: D2).
          assert (HDt : Forall (wf_fm G2) Dt) by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_True; exact Hctx2] | exact HD2]).
          assert (Hf_if : has_type (TyTwo :: G2) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmVar 1))) (tm_shift r2)) sigma)
            by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact Hr2]]).
          pose proof (ipv_eq_cong G2 Dt TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx2 HDt (or_introl eq_refl))) as Hc1;
            unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
          pose proof (ifB_true_nd G2 Dt sigma (TmSnd (TmVar 1)) r2 HDt (T_Snd G2 _ rho sigma Hp) Hr2) as Hc2.
          eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2] |].
          eapply ipv_sub_trans; [apply snd_sub_self_nd; [exact HDt | exact Hp] | eapply ipv_sub_trans; [apply ipv_weaken1; [apply WF_Eq; [exact Hcond | apply has_type_True; exact Hctx2] | exact Hp_sub_L] | apply pair_sub_fst_nd; [exact HDt | exact HL2 | exact (has_type_def_tm_ctx G2 sigma Hctx2 Hsig Hisig)]]]. }
      assert (Hf_cand : has_type (sigma :: G2) (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) (tm_ren (up_ren S) (assoc_step_tm rho z2))) sigma).
      { eapply has_type_subst0_tm;
          [ apply (has_type_ren (TyProd P sigma :: G2) (TyProd P sigma :: sigma :: G2) (up_ren S) _ sigma (Hg_cons_ty G2 z2 Hctx2 Hz2));
              [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
          | apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] ]. }
      pose proof (ipv_eq_cong G2 D2 sigma sigma _ _ _ Hf_cand Heq_ih) as Hcand_eq.
      assert (Hcand_subst_simpl : forall rx,
        tm_subst0 rx (tm_subst0 (TmPair (TmVar 2) (TmVar 0)) (tm_ren (up_ren S) (assoc_step_tm rho z2))) =
        tm_subst0 (TmPair (TmVar 1) rx) (assoc_step_tm rho z2)).
      { intro rx; unfold tm_subst0; rewrite tm_subst_comp, tm_subst_ren; apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hcand_subst_simpl in Hcand_eq.
      assert (Hcand2_le_B02 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r2) (assoc_step_tm rho z2))) (TmNorm B02)))
        by (rewrite HB02_eq; exact (ipv_norm_mono G2 D2 _ _ _ _ Hcand2_sub)).
      assert (Hcand1_le_b2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r1) (assoc_step_tm rho z2))) (TmNorm b2))).
      { assert (Hfn : has_type (sigma :: G2) (TmNorm (TmVar 0)) TyN1) by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (ipv_eq_cong G2 D2 sigma TyN1 _ _ _ Hfn Hcand_eq) as Hn_eq; unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
        eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_eq | eapply ipv_sub_trans; [rewrite <- HB02_eq in Hbnd2; exact Hcand2_le_B02 | rewrite <- HB02_eq in Hbnd2; exact Hbnd2]]. }
      pose proof (list_cata_beta_cons_nd G2 D2 P sigma rho_b (def_tm sigma) (assoc_step_tm rho z2) b2 (TmVar 1) (TmVar 0)
                    HcP Hsig HD2 (has_type_def_tm_ctx G2 sigma Hctx2 Hsig Hisig) (Hg_cons_ty G2 z2 Hctx2 Hz2) Hb2 Hp Hw' Hcand1_le_b2) as Hbeta1.
      pose proof (list_cata_beta_cons_nd G2 D2 P sigma _ (def_tm sigma) (assoc_step_tm rho z2) B02 (TmVar 1) (TmVar 0)
                    HcP Hsig HD2 (has_type_def_tm_ctx G2 sigma Hctx2 Hsig Hisig) (Hg_cons_ty G2 z2 Hctx2 Hz2) HB02 Hp Hw' Hcand2_le_B02) as Hbeta2.
      fold (TmAssocB rho sigma b2 (TmCons P (TmVar 1) (TmVar 0)) z2) in Hbeta1; fold r1 in Hbeta1.
      fold (TmAssocB rho sigma B02 (TmCons P (TmVar 1) (TmVar 0)) z2) in Hbeta2; fold r2 in Hbeta2.
      eapply ipv_eq_trans; [exact Hbeta1 | eapply ipv_eq_trans; [exact Hcand_eq | apply ipv_eq_sym; exact Hbeta2]]. }
  unfold Phi, fm_subst0 in Hind; cbn [fm_subst] in Hind;
    rewrite !(tm_subst_AssocB rho sigma _ _ _ _ Hrho) in Hind;
    cbn [tm_subst scons] in Hind; repeat rewrite tm_subst_scons_shift in Hind.
  unfold TmAssoc; fold B0.
  exact (ND_ImpE _ _ _ _ _ _ Hind (sub_refl_nd (TyList P) G Delta L HcLP HDel HL)).
Qed.

Lemma assoc_nil_nd : forall rho sigma G Delta z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z rho ->
  muIPV_nd G Delta
    (FmEq sigma (TmAssoc rho sigma (TmNil (TyProd rho sigma)) z) (def_tm sigma)).
Proof.
  intros rho sigma G Delta z Hrho Hsig Hisig HDel Hz.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  set (P := TyProd rho sigma).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (Hdef : has_type G (def_tm sigma) sigma) by exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig).
  assert (Hnil : has_type G (TmNil P) (TyList P)) by (apply has_type_Nil; auto).
  set (B0 := TmPair (TmNil P) (def_tm sigma)).
  assert (HB0 : has_type G B0 (TyProd (TyList P) sigma)) by (apply T_Pair; auto).
  assert (HcSt : is_closed (TyProd P sigma) = true) by (apply is_closed_Prod; auto).
  assert (Hg_cons : has_type (TyProd P sigma :: G) (assoc_step_tm rho z) sigma).
  { unfold assoc_step_tm; apply has_type_IfB;
      [ apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [exact HcSt | exact Hz]]
      | eapply T_Snd; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  assert (Hle : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (def_tm sigma)) (TmNorm B0)))
    by (eapply ipv_norm_mono; apply pair_sub_snd_nd; [exact HDel | exact Hnil | exact Hdef]).
  unfold TmAssoc, TmAssocB; fold P B0.
  exact (list_cata_beta_nil_nd G Delta P sigma _ (def_tm sigma) (assoc_step_tm rho z) B0 HcP Hsig HDel Hdef Hg_cons HB0 Hle).
Qed.

Lemma assoc_cons_nd : forall rho sigma G Delta p L' z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G p (TyProd rho sigma) ->
  has_type G L' (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmAssoc rho sigma (TmCons (TyProd rho sigma) p L') z)
      (TmIfB (eq_tm rho (TmFst p) z) (TmSnd p) (TmAssoc rho sigma L' z))).
Proof.
  intros rho sigma G Delta p L' z Hrho Hsig Hisig HDel Hp HL' Hz.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  set (P := TyProd rho sigma).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (Hdef : has_type G (def_tm sigma) sigma) by exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig).
  set (L := TmCons P p L').
  assert (HL : has_type G L (TyList P)) by (apply has_type_Cons; auto).
  set (B := TmPair L (def_tm sigma)).
  assert (HB : has_type G B (TyProd (TyList P) sigma)) by (apply T_Pair; auto).
  (* First show ||<L', def>|| <= ||<p :: L', def>|| *)
  assert (HL'_le_L : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm L') (TmNorm L)))
    by (eapply ipv_norm_mono; apply tl_sub_cons_nd; [exact HDel | exact Hp | exact HL']).
  assert (HB'_le_B : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair L' (def_tm sigma))) (TmNorm B))).
  { assert (Hn1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair L' (def_tm sigma))) (TmSucc (TmAdd (TmNorm L') (TmNorm (def_tm sigma))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G (TyList P) sigma L' (def_tm sigma) HL' Hdef)]).
    assert (Hn2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm B) (TmSucc (TmAdd (TmNorm L) (TmNorm (def_tm sigma))))))
      by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G (TyList P) sigma L (def_tm sigma) HL Hdef)]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn1 |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn2 |].
    apply ipv_succ_mono, ipv_add_le_mono_nd;
      [ exact HL'_le_L
      | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact Hdef] ]. }
  pose proof (assocB_bound_indep_nd rho sigma G Delta _ B L' z Hrho Hsig Hisig HDel HB HL' Hz HB'_le_B) as Hindep.
  set (rB := TmAssocB rho sigma B L' z) in *.
  assert (HrB : has_type G rB sigma) by (eapply has_type_AssocB; eauto).
  assert (HrB_sub : muIPV_nd G Delta (FmSub sigma (TyProd (TyList P) sigma) rB B))
    by (eapply assocB_sub_pair_nd; [exact Hrho | exact Hsig | exact Hisig | exact HDel | exact HB | exact HL | exact HL' | exact Hz | apply sub_refl_nd; [reflexivity | exact HDel | eapply T_Norm; exact HB] | apply tl_sub_cons_nd; [exact HDel | exact Hp | exact HL']]).
  assert (Hcand_sub_B : muIPV_nd G Delta (FmSub sigma (TyProd (TyList P) sigma) (tm_subst0 (TmPair p rB) (assoc_step_tm rho z)) B)).
  { pose proof (assoc_step_subst0_eq_nd rho sigma G Delta z p rB Hrho Hsig HDel Hz Hp HrB) as Hse.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hse |].
    set (cond := eq_tm rho (TmFst p) z).
    assert (Hcond : has_type G cond TyTwo) by (apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hp | exact Hz]).
    eapply ND_OrE; [exact (two_exhaust_nd G Delta cond HDel Hcond) | |].
    - set (Df := FmEq TyTwo cond TmFalse :: Delta).
      assert (HDf : Forall (wf_fm G) Df) by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx] | exact HDel]).
      assert (Hf_if : has_type (TyTwo :: G) (TmIfB (TmVar 0) (tm_shift (TmSnd p)) (tm_shift rB)) sigma)
        by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact HrB]]).
      pose proof (ipv_eq_cong G Df TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx HDf (or_introl eq_refl))) as Hc1;
        unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
      pose proof (ifB_false_nd G Df sigma (TmSnd p) rB HDf (T_Snd G p rho sigma Hp) HrB) as Hc2.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2] | apply ipv_weaken1; [apply WF_Eq; [exact Hcond | apply has_type_False; exact Hctx] | exact HrB_sub]].
    - set (Dt := FmEq TyTwo cond TmTrue :: Delta).
      assert (HDt : Forall (wf_fm G) Dt) by (constructor; [apply WF_Eq; [exact Hcond | apply has_type_True; exact Hctx] | exact HDel]).
      assert (Hf_if : has_type (TyTwo :: G) (TmIfB (TmVar 0) (tm_shift (TmSnd p)) (tm_shift rB)) sigma)
        by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; exact Hp] | apply has_type_weaken; [reflexivity | exact HrB]]).
      pose proof (ipv_eq_cong G Dt TyTwo sigma _ _ _ Hf_if (ND_Hyp _ _ _ _ _ Hctx HDt (or_introl eq_refl))) as Hc1;
        unfold tm_subst0 in Hc1; rewrite !tm_subst_IfB in Hc1; cbn [tm_subst scons] in Hc1; rewrite !tm_subst_scons_shift in Hc1.
      pose proof (ifB_true_nd G Dt sigma (TmSnd p) rB HDt (T_Snd G p rho sigma Hp) HrB) as Hc2.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hc1 | exact Hc2] |].
      eapply ipv_sub_trans; [apply snd_sub_self_nd; [exact HDt | exact Hp] | eapply ipv_sub_trans; [apply hd_sub_cons_nd; [exact HDt | exact Hp | exact HL'] | apply pair_sub_fst_nd; [exact HDt | exact HL | exact Hdef]]]. }
  assert (HcSt : is_closed (TyProd P sigma) = true) by (apply is_closed_Prod; auto).
  assert (Hg_cons : has_type (TyProd P sigma :: G) (assoc_step_tm rho z) sigma).
  { unfold assoc_step_tm; apply has_type_IfB;
      [ apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [exact HcSt | exact Hz]]
      | eapply T_Snd; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  pose proof (list_cata_beta_cons_nd G Delta P sigma _ (def_tm sigma) (assoc_step_tm rho z) B p L'
                HcP Hsig HDel Hdef Hg_cons HB Hp HL' (ipv_norm_mono G Delta _ _ _ _ Hcand_sub_B)) as Hbetac.
  change (TmListCata P sigma (TmCons P p L') (def_tm sigma) (assoc_step_tm rho z) B)
    with (TmAssoc rho sigma (TmCons P p L') z) in Hbetac; fold rB in Hbetac.
  eapply ipv_eq_trans; [exact Hbetac |].
  eapply ipv_eq_trans; [exact (assoc_step_subst0_eq_nd rho sigma G Delta z p rB Hrho Hsig HDel Hz Hp HrB) |].
  assert (Hf_r : has_type (sigma :: G) (TmIfB (tm_shift (eq_tm rho (TmFst p) z)) (tm_shift (TmSnd p)) (TmVar 0)) sigma)
    by (apply has_type_IfB;
          [ apply has_type_weaken; [exact Hsig | apply (has_type_eq_tm rho); [exact Hrho | eapply T_Fst; exact Hp | exact Hz]]
          | apply has_type_weaken; [exact Hsig | eapply T_Snd; exact Hp]
          | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]).
  pose proof (ipv_eq_cong G Delta sigma sigma _ _ _ Hf_r Hindep) as Hcr;
    unfold tm_subst0 in Hcr; rewrite !tm_subst_IfB in Hcr; cbn [tm_subst scons] in Hcr; rewrite !tm_subst_scons_shift in Hcr.
  exact Hcr.
Qed.

Lemma assoc_cons_pair_hit_nd : forall rho sigma G Delta z0 y0 L' z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z0 rho ->
  has_type G y0 sigma ->
  has_type G L' (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta (FmEq rho z0 z) ->
  muIPV_nd G Delta
    (FmEq sigma (TmAssoc rho sigma (TmCons (TyProd rho sigma) (TmPair z0 y0) L') z) y0).
Proof.
  intros rho sigma G Delta z0 y0 L' z Hrho Hsig Hisig HDel Hz0 Hy0 HL' Hz Heq.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  pose proof (assoc_cons_nd rho sigma G Delta (TmPair z0 y0) L' z Hrho Hsig Hisig HDel (T_Pair _ _ _ _ _ Hz0 Hy0) HL' Hz) as Hc.
  assert (Hfst : muIPV_nd G Delta (FmEq rho (TmFst (TmPair z0 y0)) z0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G rho sigma z0 y0 Hz0 Hy0)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq sigma (TmSnd (TmPair z0 y0)) y0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G rho sigma z0 y0 Hz0 Hy0)]).
  assert (Heq_fst_z : muIPV_nd G Delta (FmEq rho (TmFst (TmPair z0 y0)) z))
    by (eapply ipv_eq_trans; [exact Hfst | exact Heq]).
  pose proof (ND_ImpE _ _ _ _ _ _
                (ND_AndE2 _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd rho G Delta (TmFst (TmPair z0 y0)) z Hrho HDel (T_Fst _ _ _ _ (T_Pair _ _ _ _ _ Hz0 Hy0)) Hz))
                Heq_fst_z) as Heq_tt.
  set (r' := TmAssoc rho sigma L' z).
  assert (Hr' : has_type G r' sigma) by (apply has_type_Assoc; auto).
  assert (Hf1 : has_type (TyTwo :: G) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmPair z0 y0))) (tm_shift r')) sigma)
    by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; [exact Hz0 | exact Hy0]] | apply has_type_weaken; [reflexivity | exact Hr']]).
  pose proof (ipv_eq_cong G Delta TyTwo sigma _ _ _ Hf1 Heq_tt) as H1;
    unfold tm_subst0 in H1; rewrite !tm_subst_IfB in H1; cbn [tm_subst scons] in H1; rewrite !tm_subst_scons_shift in H1.
  pose proof (ifB_true_nd G Delta sigma (TmSnd (TmPair z0 y0)) r' HDel (T_Snd _ _ _ _ (T_Pair _ _ _ _ _ Hz0 Hy0)) Hr') as H2.
  eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | exact Hsnd]]].
Qed.

Lemma assoc_cons_pair_miss_nd : forall rho sigma G Delta z0 y0 L' z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z0 rho ->
  has_type G y0 sigma ->
  has_type G L' (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  muIPV_nd G Delta (FmEq TyTwo (eq_tm rho z0 z) TmFalse) ->
  muIPV_nd G Delta
    (FmEq sigma
      (TmAssoc rho sigma (TmCons (TyProd rho sigma) (TmPair z0 y0) L') z)
      (TmAssoc rho sigma L' z)).
Proof.
  intros rho sigma G Delta z0 y0 L' z Hrho Hsig Hisig HDel Hz0 Hy0 HL' Hz Hmiss.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  pose proof (assoc_cons_nd rho sigma G Delta (TmPair z0 y0) L' z Hrho Hsig Hisig HDel (T_Pair _ _ _ _ _ Hz0 Hy0) HL' Hz) as Hc.
  assert (Hfst : muIPV_nd G Delta (FmEq rho (TmFst (TmPair z0 y0)) z0))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G rho sigma z0 y0 Hz0 Hy0)]).
  assert (Hf_eq : has_type (rho :: G) (eq_tm rho (TmVar 0) (tm_shift z)) TyTwo)
    by (apply (has_type_eq_tm rho); [exact Hrho | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto]).
  pose proof (ipv_eq_cong G Delta rho TyTwo _ _ _ Hf_eq Hfst) as Heq_c;
    unfold tm_subst0 in Heq_c; rewrite !(tm_subst_eq_tm rho _ _ _ Hrho) in Heq_c;
    cbn [tm_subst scons] in Heq_c; rewrite !tm_subst_scons_shift in Heq_c.
  assert (Heq_ff : muIPV_nd G Delta (FmEq TyTwo (eq_tm rho (TmFst (TmPair z0 y0)) z) TmFalse))
    by (eapply ipv_eq_trans; [exact Heq_c | exact Hmiss]).
  set (r' := TmAssoc rho sigma L' z).
  assert (Hr' : has_type G r' sigma) by (apply has_type_Assoc; auto).
  assert (Hf1 : has_type (TyTwo :: G) (TmIfB (TmVar 0) (tm_shift (TmSnd (TmPair z0 y0))) (tm_shift r')) sigma)
    by (apply has_type_IfB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | eapply T_Snd; apply T_Pair; [exact Hz0 | exact Hy0]] | apply has_type_weaken; [reflexivity | exact Hr']]).
  pose proof (ipv_eq_cong G Delta TyTwo sigma _ _ _ Hf1 Heq_ff) as H1;
    unfold tm_subst0 in H1; rewrite !tm_subst_IfB in H1; cbn [tm_subst scons] in H1; rewrite !tm_subst_scons_shift in H1.
  pose proof (ifB_false_nd G Delta sigma (TmSnd (TmPair z0 y0)) r' HDel (T_Snd _ _ _ _ (T_Pair _ _ _ _ _ Hz0 Hy0)) Hr') as H2.
  eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [exact H1 | exact H2]].
Qed.

Local Opaque TmAssocB TmAssoc.

(* ========================================================================= *)
(** ** Section 7.2.B: Unconditional Substructure-Supremum Term [\mathsf{TmSupSub}] via [\mathsf{TmMap}] *)
(* ========================================================================= *)

Definition H_List_body : ty := TySum TyOne (TyProd (TyVar 1) (TyVar 0)).
Definition G_List_ty : ty := TyMu H_List_body.

Definition TmListMap (ell f_elem : tm) : tm :=
  TmMap G_List_ty ell [f_elem].

Lemma has_type_ListMap : forall rho tau G ell f_elem,
  is_closed rho = true ->
  is_closed tau = true ->
  has_type G ell (TyList rho) ->
  has_type (rho :: G) f_elem tau ->
  has_type G (TmListMap ell f_elem) (TyList tau).
Proof.
  intros rho tau G ell f_elem Hrho Htau Hell Hf.
  unfold TmListMap.
  change (TyList tau) with (ty_inst [tau] G_List_ty).
  eapply (T_Map G G_List_ty [rho] [tau] ell [f_elem]).
  - exact (has_type_wf_ctx _ _ _ Hell).
  - reflexivity.
  - simpl; rewrite Hrho; reflexivity.
  - simpl; rewrite Htau; reflexivity.
  - reflexivity.
  - change (ty_inst [rho] G_List_ty) with (TyList rho); exact Hell.
  - apply TB_Cons; [exact Hf | apply TB_Nil; exact (has_type_wf_ctx _ _ _ Hell)].
Qed.

Lemma tm_ren_ListMap : forall xi ell f_elem,
  tm_ren xi (TmListMap ell f_elem) = TmListMap (tm_ren xi ell) (tm_ren (up_ren xi) f_elem).
Proof.
  intros xi ell f_elem; reflexivity.
Qed.

Lemma tm_subst_ListMap : forall sub ell f_elem,
  tm_subst sub (TmListMap ell f_elem) = TmListMap (tm_subst sub ell) (tm_subst (up_tm sub) f_elem).
Proof.
  intros sub ell f_elem; reflexivity.
Qed.

Lemma list_map_nil_nd : forall rho tau G Delta f_elem,
  is_closed rho = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type (rho :: G) f_elem tau ->
  muIPV_nd G Delta
    (FmEq (TyList tau) (TmListMap (TmNil rho) f_elem) (TmNil tau)).
Proof.
  intros rho tau G Delta f_elem Hrho Htau HDel Hf.
  pose proof (has_type_wf_ctx _ _ _ Hf) as Hctx1.
  assert (Hctx : wf_ctx G = true) by (unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ H]; exact H).
  pose proof (is_closed_TyList rho Hrho) as HcLr.
  pose proof (is_closed_TyList tau Htau) as HcLt.
  assert (Halp : forallb is_closed [rho] = true) by (simpl; rewrite Hrho; reflexivity).
  assert (Hbet : forallb is_closed [tau] = true) by (simpl; rewrite Htau; reflexivity).
  assert (Hbs : has_type_branches G [rho] [tau] [f_elem])
    by (apply TB_Cons; [exact Hf | apply TB_Nil; exact Hctx]).
  assert (Hv : has_type G (TmInl TyOne (TyProd rho (TyList rho)) TmUnit)
                          (unfold_mu (ty_subst (up_ty (list_ty_subst [rho])) H_List_body))).
  { change (ty_subst (up_ty (list_ty_subst [rho])) H_List_body) with (FList rho).
    rewrite unfold_mu_FList; apply T_Inl; [apply is_closed_Prod; auto | apply T_Unit; exact Hctx]. }
  pose proof (Ax_D5_Mu Intuitionistic G H_List_body [rho] [tau] [f_elem]
                (TmInl TyOne (TyProd rho (TyList rho)) TmUnit)
                Hctx eq_refl Halp Hbet eq_refl Hbs Hv) as Hmu_ax.
  set (rec_b := TmMap G_List_ty (TmVar 0) [tm_ren (up_ren S) f_elem]).
  assert (Hrec_b : has_type (TyList rho :: G) rec_b (TyList tau)).
  { apply (has_type_ListMap rho tau (TyList rho :: G) (TmVar 0) (tm_ren (up_ren S) f_elem) Hrho Htau);
      [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply (has_type_ren (rho :: G) (rho :: TyList rho :: G) (up_ren S) f_elem tau Hf);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk] ]. }
  set (bs2 := [rec_b; f_elem]).
  assert (Halp2 : forallb is_closed [TyList rho; rho] = true)
    by (simpl; rewrite HcLr, Hrho; reflexivity).
  assert (Hbet2 : forallb is_closed [TyList tau; tau] = true)
    by (simpl; rewrite HcLt, Htau; reflexivity).
  assert (Hbs2 : has_type_branches G [TyList rho; rho] [TyList tau; tau] bs2)
    by (apply TB_Cons; [exact Hrec_b | apply TB_Cons; [exact Hf | apply TB_Nil; exact Hctx]]).
  assert (Hty1_r : ty_inst [TyList rho; rho] TyOne = TyOne) by reflexivity.
  assert (Hty2_r : ty_inst [TyList rho; rho] (TyProd (TyVar 1) (TyVar 0)) = TyProd rho (TyList rho)) by reflexivity.
  assert (Hty1_t : ty_inst [TyList tau; tau] TyOne = TyOne) by reflexivity.
  assert (Hty2_t : ty_inst [TyList tau; tau] (TyProd (TyVar 1) (TyVar 0)) = TyProd tau (TyList tau)) by reflexivity.
  pose proof (Ax_D5_SumL Intuitionistic G TyOne (TyProd (TyVar 1) (TyVar 0))
                [TyList rho; rho] [TyList tau; tau] bs2 TmUnit
                Hctx eq_refl eq_refl Halp2 Hbet2 eq_refl Hbs2 (T_Unit G Hctx)) as Hsum_ax.
  pose proof (Ax_D5_One Intuitionistic G [TyList rho; rho] [TyList tau; tau] bs2
                Hctx Halp2 Hbet2 eq_refl Hbs2) as Hone_ax.
  assert (H1 : muIPV_nd G Delta
                 (FmEq (TyList tau)
                   (TmListMap (TmNil rho) f_elem)
                   (TmIn (FList tau) (TmMap H_List_body (TmInl TyOne (TyProd rho (TyList rho)) TmUnit) bs2))))
    by (apply ND_Ax; [exact HDel | exact Hmu_ax]).
  assert (H2_in : muIPV_nd G Delta
                    (FmEq (TySum TyOne (TyProd tau (TyList tau)))
                      (TmMap H_List_body (TmInl TyOne (TyProd rho (TyList rho)) TmUnit) bs2)
                      (TmInl TyOne (TyProd tau (TyList tau)) TmUnit))).
  { assert (Hf_inl : has_type (TyOne :: G) (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))
                              (TySum TyOne (TyProd tau (TyList tau))))
      by (apply T_Inl; [apply is_closed_Prod; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G Delta TyOne _ _ _ _ Hf_inl (ND_Ax _ _ _ _ _ HDel Hone_ax)) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | exact Hsum_ax] | exact Hc]. }
  assert (Hf_inF : has_type (unfold_mu (FList tau) :: G) (TmIn (FList tau) (TmVar 0)) (TyList tau))
    by (apply T_In; [exact HcLt | apply T_Var; [apply wf_ctx_cons; [rewrite unfold_mu_FList; apply is_closed_Sum; [reflexivity | apply is_closed_Prod; auto] | exact Hctx] | reflexivity]]).
  assert (H2_in' : muIPV_nd G Delta
                     (FmEq (unfold_mu (FList tau))
                       (TmMap H_List_body (TmInl TyOne (TyProd rho (TyList rho)) TmUnit) bs2)
                       (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))
    by (rewrite unfold_mu_FList; exact H2_in).
  pose proof (ipv_eq_cong G Delta (unfold_mu (FList tau)) (TyList tau) _ _ _ Hf_inF H2_in') as H2;
    unfold tm_subst0 in H2; simpl in H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Lemma list_map_cons_nd : forall rho tau G Delta a w f_elem,
  is_closed rho = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G a rho ->
  has_type G w (TyList rho) ->
  has_type (rho :: G) f_elem tau ->
  muIPV_nd G Delta
    (FmEq (TyList tau)
      (TmListMap (TmCons rho a w) f_elem)
      (TmCons tau (tm_subst0 a f_elem) (TmListMap w f_elem))).
Proof.
  intros rho tau G Delta a w f_elem Hrho Htau HDel Ha Hw Hf.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcLr.
  pose proof (is_closed_TyList tau Htau) as HcLt.
  assert (Halp : forallb is_closed [rho] = true) by (simpl; rewrite Hrho; reflexivity).
  assert (Hbet : forallb is_closed [tau] = true) by (simpl; rewrite Htau; reflexivity).
  assert (Hbs : has_type_branches G [rho] [tau] [f_elem])
    by (apply TB_Cons; [exact Hf | apply TB_Nil; exact Hctx]).
  assert (Hv : has_type G (TmInr TyOne (TyProd rho (TyList rho)) (TmPair a w))
                          (unfold_mu (ty_subst (up_ty (list_ty_subst [rho])) H_List_body))).
  { change (ty_subst (up_ty (list_ty_subst [rho])) H_List_body) with (FList rho).
    rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]. }
  pose proof (Ax_D5_Mu Intuitionistic G H_List_body [rho] [tau] [f_elem]
                (TmInr TyOne (TyProd rho (TyList rho)) (TmPair a w))
                Hctx eq_refl Halp Hbet eq_refl Hbs Hv) as Hmu_ax.
  set (rec_b := TmMap G_List_ty (TmVar 0) [tm_ren (up_ren S) f_elem]).
  assert (Hrec_b : has_type (TyList rho :: G) rec_b (TyList tau)).
  { apply (has_type_ListMap rho tau (TyList rho :: G) (TmVar 0) (tm_ren (up_ren S) f_elem) Hrho Htau);
      [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply (has_type_ren (rho :: G) (rho :: TyList rho :: G) (up_ren S) f_elem tau Hf);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk] ]. }
  set (bs2 := [rec_b; f_elem]).
  assert (Halp2 : forallb is_closed [TyList rho; rho] = true) by (simpl; rewrite HcLr, Hrho; reflexivity).
  assert (Hbet2 : forallb is_closed [TyList tau; tau] = true) by (simpl; rewrite HcLt, Htau; reflexivity).
  assert (Hbs2 : has_type_branches G [TyList rho; rho] [TyList tau; tau] bs2)
    by (apply TB_Cons; [exact Hrec_b | apply TB_Cons; [exact Hf | apply TB_Nil; exact Hctx]]).
  pose proof (Ax_D5_SumR Intuitionistic G TyOne (TyProd (TyVar 1) (TyVar 0))
                [TyList rho; rho] [TyList tau; tau] bs2 (TmPair a w)
                Hctx eq_refl eq_refl Halp2 Hbet2 eq_refl Hbs2 (T_Pair _ _ _ _ _ Ha Hw)) as Hsum_ax.
  pose proof (Ax_D5_Prod Intuitionistic G (TyVar 1) (TyVar 0)
                [TyList rho; rho] [TyList tau; tau] bs2 a w
                Hctx eq_refl eq_refl Halp2 Hbet2 eq_refl Hbs2 Ha Hw) as Hprod_ax.
  pose proof (Ax_D5_Var Intuitionistic G [TyList rho; rho] [TyList tau; tau] bs2
                1 rho tau f_elem a Hctx Halp2 Hbet2 eq_refl Hbs2 eq_refl eq_refl eq_refl Ha) as Hvar1_ax.
  pose proof (Ax_D5_Var Intuitionistic G [TyList rho; rho] [TyList tau; tau] bs2
                0 (TyList rho) (TyList tau) rec_b w Hctx Halp2 Hbet2 eq_refl Hbs2 eq_refl eq_refl eq_refl Hw) as Hvar0_ax.
  assert (Hrec_sub : tm_subst0 w rec_b = TmListMap w f_elem).
  { unfold rec_b, TmListMap, tm_subst0; cbn [tm_subst scons map]; f_equal; f_equal.
    rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
  rewrite Hrec_sub in Hvar0_ax.
  assert (H1 : muIPV_nd G Delta
                 (FmEq (TyList tau)
                   (TmListMap (TmCons rho a w) f_elem)
                   (TmIn (FList tau) (TmMap H_List_body (TmInr TyOne (TyProd rho (TyList rho)) (TmPair a w)) bs2))))
    by (apply ND_Ax; [exact HDel | exact Hmu_ax]).
  assert (Hpair_eq : muIPV_nd G Delta
                       (FmEq (TyProd tau (TyList tau))
                         (TmPair (TmMap (TyVar 1) a bs2) (TmMap (TyVar 0) w bs2))
                         (TmPair (tm_subst0 a f_elem) (TmListMap w f_elem)))).
  { assert (Hf_p1 : has_type (tau :: G) (TmPair (TmVar 0) (tm_shift (TmMap (TyVar 0) w bs2))) (TyProd tau (TyList tau)))
      by (apply T_Pair; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [exact Htau | exact (T_Map G (TyVar 0) [TyList rho; rho] [TyList tau; tau] w bs2 Hctx eq_refl Halp2 Hbet2 eq_refl Hw Hbs2)]]).
    assert (Hf_p2 : has_type (TyList tau :: G) (TmPair (tm_shift (tm_subst0 a f_elem)) (TmVar 0)) (TyProd tau (TyList tau)))
      by (apply T_Pair; [apply has_type_weaken; [exact HcLt | eapply has_type_subst0_tm; eauto] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G Delta tau _ _ _ _ Hf_p1 (ND_Ax _ _ _ _ _ HDel Hvar1_ax)) as Hp1;
      unfold tm_subst0 in Hp1 at 1 2; cbn [tm_subst scons] in Hp1; rewrite !tm_subst_scons_shift in Hp1.
    pose proof (ipv_eq_cong G Delta (TyList tau) _ _ _ _ Hf_p2 (ND_Ax _ _ _ _ _ HDel Hvar0_ax)) as Hp2;
      unfold tm_subst0 in Hp2 at 1 3; cbn [tm_subst scons] in Hp2; rewrite !tm_subst_scons_shift in Hp2.
    eapply ipv_eq_trans; [exact Hp1 | exact Hp2]. }
  assert (Hinr_eq : muIPV_nd G Delta
                      (FmEq (unfold_mu (FList tau))
                        (TmMap H_List_body (TmInr TyOne (TyProd rho (TyList rho)) (TmPair a w)) bs2)
                        (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (tm_subst0 a f_elem) (TmListMap w f_elem))))).
  { rewrite unfold_mu_FList.
    assert (Hf_inr : has_type (TyProd tau (TyList tau) :: G) (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                              (TySum TyOne (TyProd tau (TyList tau))))
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; auto | exact Hctx] | reflexivity]]).
    pose proof (ipv_eq_cong G Delta (TyProd tau (TyList tau)) _ _ _ _ Hf_inr
                  (ipv_eq_trans _ _ _ _ _ _ (ND_Ax _ _ _ _ _ HDel Hprod_ax) Hpair_eq)) as Hci;
      unfold tm_subst0 in Hci; simpl in Hci.
    eapply ipv_eq_trans; [apply ND_Ax; [exact HDel | exact Hsum_ax] | exact Hci]. }
  assert (Hf_inF : has_type (unfold_mu (FList tau) :: G) (TmIn (FList tau) (TmVar 0)) (TyList tau))
    by (apply T_In; [exact HcLt | apply T_Var; [apply wf_ctx_cons; [rewrite unfold_mu_FList; apply is_closed_Sum; [reflexivity | apply is_closed_Prod; auto] | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (unfold_mu (FList tau)) (TyList tau) _ _ _ Hf_inF Hinr_eq) as H2;
    unfold tm_subst0 in H2 at 1 2; simpl in H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Local Opaque TmListMap.

(** Every list member [z] of [\ell : \rho^*] maps into a [\tau]-substructure of [\mathsf{TmListMap}(\ell, f)]. *)
Lemma memList_implies_sub_list_map_nd : forall rho tau G Delta ell f_elem z,
  is_closed rho = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  has_type (rho :: G) f_elem tau ->
  has_type G z rho ->
  muIPV_nd G Delta
    (FmImp (FmEq TyTwo (TmMemList rho z ell) TmTrue)
           (FmSub tau (TyList tau) (tm_subst0 z f_elem) (TmListMap ell f_elem))).
Proof.
  intros rho tau G Delta ell f_elem z Hrho Htau HDel Hell Hf Hz.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList rho Hrho) as HcLr.
  pose proof (is_closed_TyList tau Htau) as HcLt.
  assert (Hfz : has_type G (tm_subst0 z f_elem) tau) by (eapply has_type_subst0_tm; eauto).
  set (f1 := tm_ren (up_ren S) f_elem).
  assert (Hf1 : has_type (rho :: TyList rho :: G) f1 tau).
  { apply (has_type_ren (rho :: G) (rho :: TyList rho :: G) (up_ren S) f_elem tau Hf);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (Psi :=
    FmImp (FmEq TyTwo (TmMemList rho (tm_shift z) (TmVar 0)) TmTrue)
          (FmSub tau (TyList tau) (tm_shift (tm_subst0 z f_elem)) (TmListMap (TmVar 0) f1))).
  assert (HwPsi : wf_fm (TyList rho :: G) Psi).
  { assert (Hctx1 : wf_ctx (TyList rho :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Imp;
      [ apply WF_Eq; [apply has_type_MemList; [exact Hrho | eapply has_type_weaken; eauto | apply T_Var; [exact Hctx1 | reflexivity]] | apply has_type_True; exact Hctx1]
      | apply WF_Sub; [eapply has_type_weaken; eauto | apply (has_type_ListMap rho tau); [exact Hrho | exact Htau | apply T_Var; [exact Hctx1 | reflexivity] | exact Hf1]] ]. }
  assert (Hd0Psi : is_Delta0 Psi) by (apply D0_Imp; [apply D0_Eq | apply D0_Sub]).
  assert (Hf1_sub0 : forall arg, tm_subst (up_tm (scons arg TmVar)) f1 = f_elem).
  { intro arg; unfold f1; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
  assert (Hind : muIPV_nd G Delta (fm_subst0 ell Psi)).
  { apply (ipv_list_ind_nd G Delta rho ell Psi Hrho HDel Hell HwPsi Hd0Psi).
    - (* nil *)
      unfold Psi, fm_subst0; cbn [fm_subst];
        rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_ListMap, Hf1_sub0;
        cbn [tm_subst scons]; rewrite !tm_subst_scons_shift.
      assert (HwM0 : wf_fm G (FmEq TyTwo (TmMemList rho z (TmNil rho)) TmTrue))
        by (apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Nil; auto] | apply has_type_True; exact Hctx]).
      apply ND_ImpI; [exact HwM0 |].
      set (D0 := FmEq TyTwo (TmMemList rho z (TmNil rho)) TmTrue :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwM0 | exact HDel]).
      apply ND_BotE; [apply WF_Sub; [exact Hfz | apply (has_type_ListMap rho tau); [exact Hrho | exact Htau | apply has_type_Nil; auto | exact Hf]] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD0] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym, memList_nil_nd; [exact Hrho | exact HD0 | exact Hz] | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity]].
    - (* cons a w' in G2 := TyList rho :: rho :: G *)
      set (G2 := TyList rho :: rho :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (unfold G2; bh2_ctx).
      assert (Hsh2 : forall t, tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t)) by exact tm_ren_up_S_shift.
      assert (Hsub2 : forall t, tm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift t) = tm_shift (tm_shift t))
        by (intro t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_comp, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity).
      set (f2 := tm_ren (up_ren (fun i => S (S i))) f_elem).
      assert (Hf1_r2 : tm_ren (up_ren (up_ren S)) f1 = f2)
        by (unfold f1, f2; rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity).
      assert (Hf1_s2 : tm_subst (up_tm (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i))))) f1 = f2)
        by (unfold f1, f2; rewrite tm_subst_ren, tm_ren_to_subst; apply tm_subst_ext; intros [|k]; reflexivity).
      unfold Psi; cbn [fm_ren fm_subst];
        rewrite !(tm_ren_MemList rho _ _ _ Hrho), !(tm_subst_MemList rho _ _ _ Hrho),
                !tm_ren_ListMap, !tm_subst_ListMap, Hf1_r2, Hf1_s2;
        cbn [tm_ren tm_subst up_ren scons]; rewrite !Hsh2, !Hsub2.
      set (z2 := tm_shift (tm_shift z)); set (fz2 := tm_shift (tm_shift (tm_subst0 z f_elem))).
      assert (Hz2 : has_type G2 z2 rho) by (unfold z2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Hfz2 : has_type G2 fz2 tau) by (unfold fz2, G2; repeat (eapply has_type_weaken; eauto)).
      assert (Ha : has_type G2 (TmVar 1) rho) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw' : has_type G2 (TmVar 0) (TyList rho)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hf2 : has_type (rho :: G2) f2 tau).
      { apply (has_type_ren (rho :: G) (rho :: G2) (up_ren (fun i => S (S i))) f_elem tau Hf);
          [apply wf_ctx_cons; auto | intros [|k] ty Hk; exact Hk]. }
      set (IH_fm := FmImp (FmEq TyTwo (TmMemList rho z2 (TmVar 0)) TmTrue)
                          (FmSub tau (TyList tau) fz2 (TmListMap (TmVar 0) f2))).
      assert (HwMc : wf_fm G2 (FmEq TyTwo (TmMemList rho z2 (TmCons rho (TmVar 1) (TmVar 0))) TmTrue))
        by (apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz2 | apply has_type_Cons; auto] | apply has_type_True; exact Hctx2]).
      apply ND_ImpI; [exact HwMc |].
      set (D2 := FmEq TyTwo (TmMemList rho z2 (TmCons rho (TmVar 1) (TmVar 0))) TmTrue
                 :: IH_fm :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { constructor; [exact HwMc |].
        constructor;
          [ apply WF_Imp; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx2] | apply WF_Sub; [exact Hfz2 | apply (has_type_ListMap rho tau); auto]]
          | apply Forall_map_fm_shift; [exact HcLr | apply Forall_map_fm_shift; auto] ]. }
      pose proof (list_map_cons_nd rho tau G2 D2 (TmVar 1) (TmVar 0) f2 Hrho Htau HD2 Ha Hw' Hf2) as Hmc.
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hmc |].
      pose proof (memList_cons_nd rho G2 D2 z2 (TmVar 1) (TmVar 0) Hrho HD2 Hz2 Ha Hw') as Hmem_c.
      assert (Hor_tt : muIPV_nd G2 D2 (FmEq TyTwo (TmOrB (eq_tm rho z2 (TmVar 1)) (TmMemList rho z2 (TmVar 0))) TmTrue))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmem_c | apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]]).
      pose proof (ND_ImpE _ _ _ _ _ _
                    (ND_AndE1 _ _ _ _ _ _ (orB_true_iff_nd G2 D2 (eq_tm rho z2 (TmVar 1)) (TmMemList rho z2 (TmVar 0))
                                             HD2 (has_type_eq_tm rho G2 _ _ Hrho Hz2 Ha) (has_type_MemList rho G2 _ _ Hrho Hz2 Hw')))
                    Hor_tt) as Hor.
      eapply ND_OrE; [exact Hor | |].
      + (* z2 = TmVar 1 *)
        set (Dl := FmEq TyTwo (eq_tm rho z2 (TmVar 1)) TmTrue :: D2).
        assert (HDl : Forall (wf_fm G2) Dl)
          by (constructor; [apply WF_Eq; [apply (has_type_eq_tm rho); auto | apply has_type_True; exact Hctx2] | exact HD2]).
        pose proof (ND_ImpE _ _ _ _ _ _
                      (ND_AndE1 _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd rho G2 Dl z2 (TmVar 1) Hrho HDl Hz2 Ha))
                      (ND_Hyp _ _ _ _ _ Hctx2 HDl (or_introl eq_refl))) as Hz_eq_a.
        pose proof (ipv_eq_cong G2 Dl rho tau f2 z2 (TmVar 1) Hf2 Hz_eq_a) as Hfa_eq.
        assert (Hfz2_eq : tm_subst0 z2 f2 = fz2).
        { unfold f2, z2, fz2, tm_subst0, tm_shift; rewrite !tm_subst_ren, !tm_ren_subst, !tm_ren_comp.
          apply tm_subst_ext; intros [|k]; simpl; [symmetry; apply tm_ren_comp | reflexivity]. }
        rewrite Hfz2_eq in Hfa_eq.
        eapply ipv_sub_eq_l;
          [ apply ipv_eq_sym; exact Hfa_eq
          | apply hd_sub_cons_nd; [exact HDl | eapply has_type_subst0_tm; [exact Hf2 | exact Ha] | apply (has_type_ListMap rho tau); auto] ].
      + (* Mem(z2, w') = TmTrue *)
        set (Dr := FmEq TyTwo (TmMemList rho z2 (TmVar 0)) TmTrue :: D2).
        assert (HDr : Forall (wf_fm G2) Dr)
          by (constructor; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx2] | exact HD2]).
        assert (Hih : muIPV_nd G2 Dr (FmSub tau (TyList tau) fz2 (TmListMap (TmVar 0) f2))).
        { eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hctx2 | exact HDr | right; right; left; reflexivity]
            | apply ND_Hyp; [exact Hctx2 | exact HDr | left; reflexivity] ]. }
        eapply ipv_sub_trans;
          [ exact Hih
          | apply tl_sub_cons_nd; [exact HDr | eapply has_type_subst0_tm; [exact Hf2 | exact Ha] | apply (has_type_ListMap rho tau); auto] ]. }
  unfold Psi, fm_subst0 in Hind; cbn [fm_subst] in Hind;
    rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_ListMap, Hf1_sub0 in Hind;
    cbn [tm_subst scons] in Hind; rewrite !tm_subst_scons_shift in Hind; exact Hind.
Qed.

(** [\mathsf{TmSupSub}(\rho, \eta, s, f) : \tau^*] maps [f(z)] across [\mathsf{subs}_{\rho,\eta}(s)],
    so [\mu\mathsf{IPV} \vdash z \sqsubseteq_{\rho,\eta} s \to f(z) \preceq_{\tau, \tau^*} \mathsf{TmSupSub}(\rho, \eta, s, f)]
    unconditionally for EVERY term [z : \rho, \Gamma \vdash f : \tau]! *)
Definition TmSupSub (rho eta : ty) (s f_elem : tm) : tm :=
  TmListMap (subs_list_ap rho eta s) f_elem.

Lemma has_type_SupSub : forall rho eta tau G s f_elem,
  is_closed rho = true ->
  is_closed eta = true ->
  is_closed tau = true ->
  has_type G s eta ->
  has_type (rho :: G) f_elem tau ->
  has_type G (TmSupSub rho eta s f_elem) (TyList tau).
Proof.
  intros rho eta tau G s f_elem Hrho Heta Htau Hs Hf.
  apply (has_type_ListMap rho tau G (subs_list_ap rho eta s) f_elem Hrho Htau);
    [apply has_type_subs_list_ap; auto | exact Hf].
Qed.

Lemma sup_sub_prec_nd : forall rho eta tau G Delta s f_elem z,
  is_closed rho = true ->
  is_closed eta = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G s eta ->
  has_type (rho :: G) f_elem tau ->
  has_type G z rho ->
  muIPV_nd G Delta
    (FmImp (FmSub rho eta z s)
           (FmPrec (tm_subst0 z f_elem) (TmSupSub rho eta s f_elem))).
Proof.
  intros rho eta tau G Delta s f_elem z Hrho Heta Htau HDel Hs Hf Hz.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (HwSub : wf_fm G (FmSub rho eta z s)) by (apply WF_Sub; auto).
  apply ND_ImpI; [exact HwSub |].
  set (D1 := FmSub rho eta z s :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwSub | exact HDel]).
  pose proof (ND_ImpE _ _ _ _ _ _
                (ND_AndE2 _ _ _ _ _ _ (subs_list_mem_iff_nd rho eta G D1 z s Hrho Heta HD1 Hz Hs))
                (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hmem.
  pose proof (ND_ImpE _ _ _ _ _ _
                (memList_implies_sub_list_map_nd rho tau G D1 (subs_list_ap rho eta s) f_elem z
                   Hrho Htau HD1 (has_type_subs_list_ap rho eta G s Hrho Heta Hs) Hf Hz)
                Hmem) as Hsub_map.
  exact (ipv_norm_mono G D1 _ _ _ _ Hsub_map).
Qed.

Local Opaque TmSupSub.

(* ========================================================================= *)
(** ** Section 7.2.C: Strict Prenex Theories [\mu\hat{S}^i_2], Classical ND Combinators,
       and Block Characterizations of [\hat{\Sigma}^\prec_i / \hat{\Pi}^\prec_i] *)
(* ========================================================================= *)

Inductive muHatSi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_HatSi2_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muHatSi2_axiom i G phi
| Ax_HatSi2_Ind : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    is_HatSigmaPrec i phi ->
    muHatSi2_axiom i G (SubInd_fm Classical tau rho u phi).

Definition muHatSi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muHatSi2_axiom i).

Definition muHatSi2_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muHatSi2_axiom i).

Lemma muHatSi2_axiom_wf : forall i G phi,
  muHatSi2_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi Hax; destruct Hax.
  - exact (muPV_axiom_wf Classical G phi H).
  - exact (wf_fm_SubInd Classical G tau rho u phi H H0 H1).
Qed.

Lemma muHatSi2_nd_iff_prv : forall i G phi,
  muHatSi2_nd i G [] phi <-> muHatSi2_prv i G phi.
Proof.
  intros i G phi; apply (prop_A_2_hilbert_nd_nil Classical (muHatSi2_axiom i) (muHatSi2_axiom_wf i)).
Qed.

Lemma muHatSi2_to_muSi2 : forall i G phi,
  muHatSi2_prv i G phi ->
  muSi2_prv i G phi.
Proof.
  intros i G phi Hprv; eapply hilbert_ax_mono; [| exact Hprv].
  intros G0 psi [G1 p0 Hb | G1 tau rho u p0 Ht Hu Hw Hhat].
  - apply Ax_Si2_Base; exact Hb.
  - apply Ax_Si2_Ind; [exact Ht | exact Hu | exact Hw | exact (proj1 is_HatPH_in_PH i p0 Hhat)].
Qed.

Lemma muPV_to_muHatSi2 : forall i G phi,
  muPV_prv G phi ->
  muHatSi2_prv i G phi.
Proof.
  intros i G phi Hprv; eapply hilbert_ax_mono; [| exact Hprv].
  intros G0 psi Hb; apply Ax_HatSi2_Base; exact Hb.
Qed.

Lemma muIPV_to_muHatSi2 : forall i G phi,
  muIPV_prv G phi ->
  muHatSi2_prv i G phi.
Proof.
  intros i G phi Hprv; apply muPV_to_muHatSi2, muIPV_to_muPV; exact Hprv.
Qed.

Lemma muHatSi2_mono : forall i j G phi,
  i <= j ->
  muHatSi2_prv i G phi ->
  muHatSi2_prv j G phi.
Proof.
  intros i j G phi Hle Hprv; eapply hilbert_ax_mono; [| exact Hprv].
  intros G0 psi [G1 p0 Hb | G1 tau rho u p0 Ht Hu Hw Hhat].
  - apply Ax_HatSi2_Base; exact Hb.
  - apply Ax_HatSi2_Ind; [exact Ht | exact Hu | exact Hw | apply (proj1 (is_HatPH_mono i j p0 Hle)); exact Hhat].
Qed.

(** Generic classical ND combinators parameterized over any well-formed axiom set [Ax]
    extending [muPV_axiom Classical]. *)
Section ClassicalNDHelpers.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.
  Hypothesis HAx_base : forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi.

  Lemma cl_from_muIPV_prv : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    muIPV_prv G phi ->
    nd_prv Classical Ax G Delta phi.
  Proof.
    intros G Delta phi HDel Hipv.
    apply ND_WeakHyp with (Delta1 := []); [exact HDel | intros _ [] |].
    apply (hilbert_to_nd_nil Classical Ax HAx_wf).
    apply (hilbert_ax_mono Classical (muPV_axiom Classical) Ax G phi HAx_base).
    exact (muIPV_to_muPV G phi Hipv).
  Qed.

  Lemma cl_from_muIPV_nd : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    muIPV_nd G Delta phi ->
    nd_prv Classical Ax G Delta phi.
  Proof.
    intros G Delta phi HDel Hnd.
    pose proof (nd_to_hilbert Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta phi Hnd) as Hhil.
    pose proof (hilbert_wf Intuitionistic _ _ _ (muPV_axiom_wf Intuitionistic) Hhil) as Hwimp.
    pose proof (wf_fm_wf_ctx _ _ Hwimp) as Hctx.
    apply (hilbert_to_nd Classical Ax HAx_wf G Delta phi Hctx HDel).
    apply (hilbert_ax_mono Classical (muPV_axiom Classical) Ax G _ HAx_base).
    exact (muIPV_to_muPV G _ Hhil).
  Qed.

  Lemma cl_from_muPV_prv : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    muPV_prv G phi ->
    nd_prv Classical Ax G Delta phi.
  Proof.
    intros G Delta phi HDel Hpv.
    apply ND_WeakHyp with (Delta1 := []); [exact HDel | intros _ [] |].
    apply (hilbert_to_nd_nil Classical Ax HAx_wf).
    exact (hilbert_ax_mono Classical (muPV_axiom Classical) Ax G phi HAx_base Hpv).
  Qed.

  Lemma cl_dne_nd : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    wf_fm G phi ->
    nd_prv Classical Ax G Delta (FmNot (FmNot phi)) ->
    nd_prv Classical Ax G Delta phi.
  Proof.
    intros G Delta phi HDel Hwf Hnn.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    eapply ND_OrE; [apply (ND_LEM Classical Ax G Delta phi eq_refl HDel Hwf) | |].
    - apply ND_Hyp; [exact Hctx | constructor; [exact Hwf | exact HDel] | left; reflexivity].
    - apply ND_BotE; [exact Hwf |].
      eapply ND_ImpE;
        [ apply (nd_weaken1 Classical Ax HAx_wf G Delta (FmNot phi) _ (wf_fm_Not _ _ Hwf) Hnn)
        | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; exact Hwf | exact HDel] | left; reflexivity] ].
  Qed.

  Lemma cl_by_contra_nd : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    wf_fm G phi ->
    nd_prv Classical Ax G (FmNot phi :: Delta) FmBot ->
    nd_prv Classical Ax G Delta phi.
  Proof.
    intros G Delta phi HDel Hwf Hbot.
    apply cl_dne_nd; [exact HDel | exact Hwf |].
    apply ND_ImpI; [apply wf_fm_Not; exact Hwf | exact Hbot].
  Qed.

  Lemma cl_iff_refl_nd : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    wf_fm G phi ->
    nd_prv Classical Ax G Delta (FmIff phi phi).
  Proof.
    intros G Delta phi HDel Hwf.
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    apply ND_AndI;
      (apply ND_ImpI; [exact Hwf | apply ND_Hyp; [exact Hctx | constructor; [exact Hwf | exact HDel] | left; reflexivity]]).
  Qed.

  Lemma cl_iff_sym_nd : forall G Delta phi psi,
    nd_prv Classical Ax G Delta (FmIff phi psi) ->
    nd_prv Classical Ax G Delta (FmIff psi phi).
  Proof.
    intros G Delta phi psi H.
    exact (ND_AndI _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ H) (ND_AndE1 _ _ _ _ _ _ H)).
  Qed.

  Lemma cl_iff_trans_nd : forall G Delta a b c,
    nd_prv Classical Ax G Delta (FmIff a b) ->
    nd_prv Classical Ax G Delta (FmIff b c) ->
    nd_prv Classical Ax G Delta (FmIff a c).
  Proof.
    intros G Delta a b c Hab Hbc.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hab) as [Hctx [HDel Hwab]].
    destruct (wf_fm_and_inv _ _ _ Hwab) as [Hwimp_ab _].
    destruct (wf_fm_imp_inv _ _ _ Hwimp_ab) as [Hwa Hwb].
    destruct (nd_wf _ _ _ _ _ HAx_wf Hbc) as [_ [_ Hwbc]].
    destruct (wf_fm_and_inv _ _ _ Hwbc) as [Hwimp_bc _].
    destruct (wf_fm_imp_inv _ _ _ Hwimp_bc) as [_ Hwc].
    apply ND_AndI.
    - apply ND_ImpI; [exact Hwa |].
      eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta a _ Hwa (ND_AndE1 _ _ _ _ _ _ Hbc)) |].
      eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta a _ Hwa (ND_AndE1 _ _ _ _ _ _ Hab)) |].
      apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel] | left; reflexivity].
    - apply ND_ImpI; [exact Hwc |].
      eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta c _ Hwc (ND_AndE2 _ _ _ _ _ _ Hab)) |].
      eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta c _ Hwc (ND_AndE2 _ _ _ _ _ _ Hbc)) |].
      apply ND_Hyp; [exact Hctx | constructor; [exact Hwc | exact HDel] | left; reflexivity].
  Qed.

  Lemma cl_not_cong_nd : forall G Delta a b,
    nd_prv Classical Ax G Delta (FmIff a b) ->
    nd_prv Classical Ax G Delta (FmIff (FmNot a) (FmNot b)).
  Proof.
    intros G Delta a b Hab.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hab) as [Hctx [HDel Hwab]].
    destruct (wf_fm_and_inv _ _ _ Hwab) as [Hwimp _].
    destruct (wf_fm_imp_inv _ _ _ Hwimp) as [Hwa Hwb].
    apply ND_AndI.
    - apply ND_ImpI; [apply wf_fm_Not; exact Hwa | apply ND_ImpI; [exact Hwb |]].
      set (D2 := b :: FmNot a :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwb | constructor; [apply wf_fm_Not; exact Hwa | exact HDel]]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE;
        [ eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Hab)]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
    - apply ND_ImpI; [apply wf_fm_Not; exact Hwb | apply ND_ImpI; [exact Hwa |]].
      set (D2 := a :: FmNot b :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwa | constructor; [apply wf_fm_Not; exact Hwb | exact HDel]]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE;
        [ eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Hab)]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
  Qed.

  Lemma cl_and_cong_nd : forall G Delta a1 a2 b1 b2,
    nd_prv Classical Ax G Delta (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff b1 b2) ->
    nd_prv Classical Ax G Delta (FmIff (FmAnd a1 b1) (FmAnd a2 b2)).
  Proof.
    intros G Delta a1 a2 b1 b2 Ha Hb.
    destruct (nd_wf _ _ _ _ _ HAx_wf Ha) as [Hctx [HDel Hwa]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwa))) as [Hwa1 Hwa2].
    destruct (nd_wf _ _ _ _ _ HAx_wf Hb) as [_ [_ Hwb]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwb))) as [Hwb1 Hwb2].
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_And; auto |].
      set (D1 := FmAnd a1 b1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; auto | exact HDel]).
      assert (Hh : nd_prv Classical Ax G D1 (FmAnd a1 b1)) by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
      apply ND_AndI;
        [ eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta _ _ (WF_And G a1 b1 Hwa1 Hwb1) (ND_AndE1 _ _ _ _ _ _ Ha)) | exact (ND_AndE1 _ _ _ _ _ _ Hh)]
        | eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta _ _ (WF_And G a1 b1 Hwa1 Hwb1) (ND_AndE1 _ _ _ _ _ _ Hb)) | exact (ND_AndE2 _ _ _ _ _ _ Hh)] ].
    - apply ND_ImpI; [apply WF_And; auto |].
      set (D2 := FmAnd a2 b2 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_And; auto | exact HDel]).
      assert (Hh : nd_prv Classical Ax G D2 (FmAnd a2 b2)) by (apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]).
      apply ND_AndI;
        [ eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta _ _ (WF_And G a2 b2 Hwa2 Hwb2) (ND_AndE2 _ _ _ _ _ _ Ha)) | exact (ND_AndE1 _ _ _ _ _ _ Hh)]
        | eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf G Delta _ _ (WF_And G a2 b2 Hwa2 Hwb2) (ND_AndE2 _ _ _ _ _ _ Hb)) | exact (ND_AndE2 _ _ _ _ _ _ Hh)] ].
  Qed.

  Lemma cl_or_cong_nd : forall G Delta a1 a2 b1 b2,
    nd_prv Classical Ax G Delta (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff b1 b2) ->
    nd_prv Classical Ax G Delta (FmIff (FmOr a1 b1) (FmOr a2 b2)).
  Proof.
    intros G Delta a1 a2 b1 b2 Ha Hb.
    destruct (nd_wf _ _ _ _ _ HAx_wf Ha) as [Hctx [HDel Hwa]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwa))) as [Hwa1 Hwa2].
    destruct (nd_wf _ _ _ _ _ HAx_wf Hb) as [_ [_ Hwb]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwb))) as [Hwb1 Hwb2].
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_Or; auto |].
      set (D1 := FmOr a1 b1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HDel]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
      + apply ND_OrI1; [exact Hwb2 |].
        eapply ND_ImpE;
          [ eapply ND_WeakHyp; [constructor; [exact Hwa1 | exact HD1] | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Ha)]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa1 | exact HD1] | left; reflexivity] ].
      + apply ND_OrI2; [exact Hwa2 |].
        eapply ND_ImpE;
          [ eapply ND_WeakHyp; [constructor; [exact Hwb1 | exact HD1] | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Hb)]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb1 | exact HD1] | left; reflexivity] ].
    - apply ND_ImpI; [apply WF_Or; auto |].
      set (D2 := FmOr a2 b2 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Or; auto | exact HDel]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] | |].
      + apply ND_OrI1; [exact Hwb1 |].
        eapply ND_ImpE;
          [ eapply ND_WeakHyp; [constructor; [exact Hwa2 | exact HD2] | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Ha)]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa2 | exact HD2] | left; reflexivity] ].
      + apply ND_OrI2; [exact Hwa1 |].
        eapply ND_ImpE;
          [ eapply ND_WeakHyp; [constructor; [exact Hwb2 | exact HD2] | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Hb)]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb2 | exact HD2] | left; reflexivity] ].
  Qed.

  Lemma cl_imp_cong_nd : forall G Delta a1 a2 b1 b2,
    nd_prv Classical Ax G Delta (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff b1 b2) ->
    nd_prv Classical Ax G Delta (FmIff (FmImp a1 b1) (FmImp a2 b2)).
  Proof.
    intros G Delta a1 a2 b1 b2 Ha Hb.
    destruct (nd_wf _ _ _ _ _ HAx_wf Ha) as [Hctx [HDel Hwa]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwa))) as [Hwa1 Hwa2].
    destruct (nd_wf _ _ _ _ _ HAx_wf Hb) as [_ [_ Hwb]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwb))) as [Hwb1 Hwb2].
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_Imp; auto | apply ND_ImpI; [exact Hwa2 |]].
      set (D2 := a2 :: FmImp a1 b1 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwa2 | constructor; [apply WF_Imp; auto | exact HDel]]).
      eapply ND_ImpE; [eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Hb)] |].
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE; [eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Ha)] |].
      apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity].
    - apply ND_ImpI; [apply WF_Imp; auto | apply ND_ImpI; [exact Hwa1 |]].
      set (D2 := a1 :: FmImp a2 b2 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwa1 | constructor; [apply WF_Imp; auto | exact HDel]]).
      eapply ND_ImpE; [eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Hb)] |].
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE; [eapply ND_WeakHyp; [exact HD2 | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Ha)] |].
      apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity].
  Qed.

  Lemma cl_forall_cong_nd : forall G Delta sigma a1 a2,
    is_closed sigma = true ->
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmForall sigma a1) (FmForall sigma a2)).
  Proof.
    intros G Delta sigma a1 a2 Hsig Hctx HDel Hiff.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hiff) as [Hctx1 [_ Hwab]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwab))) as [Hwa1 Hwa2].
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_Forall; auto |].
      set (D1 := FmForall sigma a1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Forall; auto | exact HDel]).
      apply ND_ForallI; [exact Hsig | exact Hctx | exact HD1 |].
      cbn [map].
      assert (Hfa : nd_prv Classical Ax (sigma :: G) (fm_shift (FmForall sigma a1) :: map fm_shift Delta) (FmForall sigma (fm_ren (up_ren S) a1)))
        by (apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_weaken; [exact Hsig | apply WF_Forall; auto] | apply Forall_map_fm_shift; auto] | left; reflexivity]).
      pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var _ 0 sigma Hctx1 eq_refl) Hfa) as Ha1_0.
      rewrite fm_subst0_Var0_up_ren_S in Ha1_0.
      eapply ND_ImpE;
        [ apply (nd_weaken1 Classical Ax HAx_wf (sigma :: G) (map fm_shift Delta) (fm_shift (FmForall sigma a1)) _
                   (wf_fm_weaken G sigma _ Hsig (WF_Forall G sigma a1 Hsig Hwa1)) (ND_AndE1 _ _ _ _ _ _ Hiff))
        | exact Ha1_0 ].
    - apply ND_ImpI; [apply WF_Forall; auto |].
      set (D2 := FmForall sigma a2 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Forall; auto | exact HDel]).
      apply ND_ForallI; [exact Hsig | exact Hctx | exact HD2 |].
      cbn [map].
      assert (Hfa : nd_prv Classical Ax (sigma :: G) (fm_shift (FmForall sigma a2) :: map fm_shift Delta) (FmForall sigma (fm_ren (up_ren S) a2)))
        by (apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_weaken; [exact Hsig | apply WF_Forall; auto] | apply Forall_map_fm_shift; auto] | left; reflexivity]).
      pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var _ 0 sigma Hctx1 eq_refl) Hfa) as Ha2_0.
      rewrite fm_subst0_Var0_up_ren_S in Ha2_0.
      eapply ND_ImpE;
        [ apply (nd_weaken1 Classical Ax HAx_wf (sigma :: G) (map fm_shift Delta) (fm_shift (FmForall sigma a2)) _
                   (wf_fm_weaken G sigma _ Hsig (WF_Forall G sigma a2 Hsig Hwa2)) (ND_AndE2 _ _ _ _ _ _ Hiff))
        | exact Ha2_0 ].
  Qed.

  Lemma cl_exists_cong_nd : forall G Delta sigma a1 a2,
    is_closed sigma = true ->
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmExists sigma a1) (FmExists sigma a2)).
  Proof.
    intros G Delta sigma a1 a2 Hsig Hctx HDel Hiff.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hiff) as [Hctx1 [_ Hwab]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hwab))) as [Hwa1 Hwa2].
    assert (Hw2_sh : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) a2)).
    { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) a2 Hwa2);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
    assert (Hw1_sh : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) a1)).
    { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) a1 Hwa1);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_Exists; auto |].
      set (D1 := FmExists sigma a1 :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Exists; auto | exact HDel]).
      eapply ND_ExistsE;
        [ apply WF_Exists; auto
        | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
        |].
      cbn [map fm_shift]; apply ND_ExistsI with (t := TmVar 0);
        [ exact Hw2_sh | apply T_Var; [exact Hctx1 | reflexivity] |].
      rewrite fm_subst0_Var0_up_ren_S.
      set (D1' := a1 :: fm_shift (FmExists sigma a1) :: map fm_shift Delta).
      assert (HD1' : Forall (wf_fm (sigma :: G)) D1')
        by (constructor; [exact Hwa1 | constructor; [apply wf_fm_weaken; [exact Hsig | apply WF_Exists; auto] | apply Forall_map_fm_shift; auto]]).
      eapply ND_ImpE;
        [ eapply ND_WeakHyp; [exact HD1' | intros f Hf; right; right; exact Hf | exact (ND_AndE1 _ _ _ _ _ _ Hiff)]
        | apply ND_Hyp; [exact Hctx1 | exact HD1' | left; reflexivity] ].
    - apply ND_ImpI; [apply WF_Exists; auto |].
      set (D2 := FmExists sigma a2 :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Exists; auto | exact HDel]).
      eapply ND_ExistsE;
        [ apply WF_Exists; auto
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
        |].
      cbn [map fm_shift]; apply ND_ExistsI with (t := TmVar 0);
        [ exact Hw1_sh | apply T_Var; [exact Hctx1 | reflexivity] |].
      rewrite fm_subst0_Var0_up_ren_S.
      set (D2' := a2 :: fm_shift (FmExists sigma a2) :: map fm_shift Delta).
      assert (HD2' : Forall (wf_fm (sigma :: G)) D2')
        by (constructor; [exact Hwa2 | constructor; [apply wf_fm_weaken; [exact Hsig | apply WF_Exists; auto] | apply Forall_map_fm_shift; auto]]).
      eapply ND_ImpE;
        [ eapply ND_WeakHyp; [exact HD2' | intros f Hf; right; right; exact Hf | exact (ND_AndE2 _ _ _ _ _ _ Hiff)]
        | apply ND_Hyp; [exact Hctx1 | exact HD2' | left; reflexivity] ].
  Qed.

  Lemma cl_bforall_prec_cong_nd : forall G Delta sigma tau t a1 a2,
    is_closed sigma = true ->
    has_type G t tau ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmBForallPrec sigma t a1) (FmBForallPrec sigma t a2)).
  Proof.
    intros G Delta sigma tau t a1 a2 Hsig Ht HDel Hiff.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HwPr : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
      by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
    apply cl_forall_cong_nd; [exact Hsig | exact Hctx | exact HDel |].
    apply cl_imp_cong_nd; [apply cl_iff_refl_nd; [apply Forall_map_fm_shift; auto | exact HwPr] | exact Hiff].
  Qed.

  Lemma cl_bexists_prec_cong_nd : forall G Delta sigma tau t a1 a2,
    is_closed sigma = true ->
    has_type G t tau ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmBExistsPrec sigma t a1) (FmBExistsPrec sigma t a2)).
  Proof.
    intros G Delta sigma tau t a1 a2 Hsig Ht HDel Hiff.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HwPr : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
      by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
    apply cl_exists_cong_nd; [exact Hsig | exact Hctx | exact HDel |].
    apply cl_and_cong_nd; [apply cl_iff_refl_nd; [apply Forall_map_fm_shift; auto | exact HwPr] | exact Hiff].
  Qed.

  Lemma cl_bforall_sub_cong_nd : forall G Delta sigma tau s a1 a2,
    is_closed sigma = true ->
    has_type G s tau ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmBForallSub sigma tau s a1) (FmBForallSub sigma tau s a2)).
  Proof.
    intros G Delta sigma tau s a1 a2 Hsig Hs HDel Hiff.
    pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HwSub : wf_fm (sigma :: G) (FmSub sigma tau (TmVar 0) (tm_shift s)))
      by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
    apply cl_forall_cong_nd; [exact Hsig | exact Hctx | exact HDel |].
    apply cl_imp_cong_nd; [apply cl_iff_refl_nd; [apply Forall_map_fm_shift; auto | exact HwSub] | exact Hiff].
  Qed.

  Lemma cl_bexists_sub_cong_nd : forall G Delta sigma tau s a1 a2,
    is_closed sigma = true ->
    has_type G s tau ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (map fm_shift Delta) (FmIff a1 a2) ->
    nd_prv Classical Ax G Delta (FmIff (FmBExistsSub sigma tau s a1) (FmBExistsSub sigma tau s a2)).
  Proof.
    intros G Delta sigma tau s a1 a2 Hsig Hs HDel Hiff.
    pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HwSub : wf_fm (sigma :: G) (FmSub sigma tau (TmVar 0) (tm_shift s)))
      by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
    apply cl_exists_cong_nd; [exact Hsig | exact Hctx | exact HDel |].
    apply cl_and_cong_nd; [apply cl_iff_refl_nd; [apply Forall_map_fm_shift; auto | exact HwSub] | exact Hiff].
  Qed.

  (** Equivalence invariance of [SubInd_fm Classical]: if [(tau :: G) |- phi <-> phi_hat]
      (with empty hypotheses) and [G |- SubInd_fm Classical tau rho u phi_hat],
      then [G |- SubInd_fm Classical tau rho u phi]. *)
  Lemma cl_subind_iff_transfer_nd : forall G Delta tau rho u phi phi_hat,
    is_closed tau = true ->
    has_type G u rho ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (tau :: G) [] (FmIff phi phi_hat) ->
    nd_prv Classical Ax G Delta (SubInd_fm Classical tau rho u phi_hat) ->
    nd_prv Classical Ax G Delta (SubInd_fm Classical tau rho u phi).
  Proof.
    intros G Delta tau rho u phi phi_hat Htau Hu HDel Hiff Hind_hat.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hiff) as [Hctx1 [_ Hw_iff]].
    destruct (wf_fm_imp_inv _ _ _ (proj1 (wf_fm_and_inv _ _ _ Hw_iff))) as [Hwphi Hwhat].
    assert (Hiff_D1 : nd_prv Classical Ax (tau :: G) (map fm_shift Delta) (FmIff phi phi_hat))
      by (apply ND_WeakHyp with (Delta1 := []); [apply Forall_map_fm_shift; auto | intros _ [] | exact Hiff]).
    (* Lift Hiff to (tau :: tau :: G) under up_ren S *)
    assert (Hiff_up : nd_prv Classical Ax (tau :: tau :: G) [] (FmIff (fm_ren (up_ren S) phi) (fm_ren (up_ren S) phi_hat))).
    { pose proof (nd_to_hilbert Classical Ax HAx_wf (tau :: G) [] (FmIff phi phi_hat) Hiff) as Hhil; simpl in Hhil.
      assert (Hctx2 : wf_ctx (tau :: tau :: G) = true) by (apply wf_ctx_cons; auto).
      pose proof (hilbert_ren Classical Ax HAx_wf (tau :: G) (tau :: tau :: G) (up_ren S) _
                    Hhil Hctx2 ltac:(intros [|k] ty Hk; exact Hk)) as Hhil2.
      exact (hilbert_to_nd Classical Ax HAx_wf (tau :: tau :: G) [] _ Hctx2 (Forall_nil _) Hhil2). }
    assert (Hiff_strict : nd_prv Classical Ax (tau :: G) (map fm_shift Delta)
                            (FmIff (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi))
                                   (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi_hat)))).
    { assert (HwStr : wf_fm (tau :: tau :: G) (FmStrictSub tau tau (TmVar 0) (TmVar 1)))
        by (apply wf_fm_StrictSub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      apply cl_forall_cong_nd; [exact Htau | exact Hctx1 | apply Forall_map_fm_shift; auto |].
      apply cl_imp_cong_nd;
        [ apply cl_iff_refl_nd; [apply Forall_map_fm_shift; [exact Htau | apply Forall_map_fm_shift; auto] | exact HwStr]
        | apply ND_WeakHyp with (Delta1 := []); [apply Forall_map_fm_shift; [exact Htau | apply Forall_map_fm_shift; auto] | intros _ [] | exact Hiff_up] ]. }
    assert (Hiff_subind : nd_prv Classical Ax G Delta
                            (FmIff (SubInd_fm Classical tau rho u phi)
                                   (SubInd_fm Classical tau rho u phi_hat))).
    { unfold SubInd_fm; simpl ind_hyp_ante.
      apply cl_imp_cong_nd.
      - apply cl_bforall_sub_cong_nd; [exact Htau | exact Hu | exact HDel |].
        apply cl_imp_cong_nd; [exact Hiff_strict | exact Hiff_D1].
      - apply cl_bforall_sub_cong_nd; [exact Htau | exact Hu | exact HDel | exact Hiff_D1]. }
    exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hiff_subind) Hind_hat).
  Qed.
End ClassicalNDHelpers.

(** ** Structural List-Case Disjunction in [\mu\mathsf{IPV}] and Bounded List Induction in Any Classical Extension *)

Lemma list_cases_strict_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [TyList tau]
    (FmOr (FmEq (TyList tau) (TmVar 0) (TmNil tau))
          (FmExists tau
            (FmExists (TyList tau)
              (FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
                     (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                            (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2))))))).
Proof.
  intros tau Htau; apply ipv_to_prv.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (G0 := [TyList tau]).
  assert (Hctx0 : wf_ctx G0 = true) by (unfold G0; bh2_ctx).
  assert (Hv0 : has_type G0 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx0 | reflexivity]).
  set (R_ex :=
    FmExists tau
      (FmExists (TyList tau)
        (FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
               (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                      (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))))).
  assert (HwR : wf_fm G0 R_ex).
  { apply WF_Exists; [exact Htau | apply WF_Exists; [exact HcL |]].
    assert (Hctx2 : wf_ctx (TyList tau :: tau :: G0) = true) by (unfold G0; bh2_ctx).
    assert (Hu2 : has_type (TyList tau :: tau :: G0) (TmVar 2) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Ha1 : has_type (TyList tau :: tau :: G0) (TmVar 1) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hw0 : has_type (TyList tau :: tau :: G0) (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    apply WF_And; [apply WF_Eq; [exact Hu2 | apply has_type_Cons; auto] |].
    apply WF_And; [apply WF_Sub; auto | apply wf_fm_StrictSub; auto]. }
  set (chi := FmOr (FmEq (TyList tau) (TmVar 0) (TmNil tau)) R_ex).
  assert (Hwchi : wf_fm G0 chi) by (apply WF_Or; [apply WF_Eq; [exact Hv0 | apply has_type_Nil; auto] | exact HwR]).
  apply (ipv_list_exhaust_nd G0 [] tau (TmVar 0) chi Htau (Forall_nil _) Hv0 Hwchi).
  - apply ND_OrI1; [exact HwR | apply ND_Hyp; [exact Hctx0 | constructor; [apply WF_Eq; [exact Hv0 | apply has_type_Nil; auto] | constructor] | left; reflexivity]].
  - set (G2 := TyList tau :: tau :: G0).
    assert (Hctx2 : wf_ctx G2 = true) by (unfold G2, G0; bh2_ctx).
    assert (Hu2 : has_type G2 (TmVar 2) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Ha1 : has_type G2 (TmVar 1) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hw0 : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    set (D2 := [FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0));
                FmSub tau (TyList tau) (TmVar 1) (TmVar 2);
                FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Eq; [exact Hu2 | apply has_type_Cons; auto] | constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | constructor]]]).
    change (muIPV_nd G2 D2 (fm_shift (fm_shift chi))).
    unfold chi; cbn [fm_shift fm_ren].
    apply ND_OrI2; [apply WF_Eq; [exact Hu2 | apply has_type_Nil; auto] |].
    (* In G2, build the witness (TmVar 1, TmVar 0) for shifted R_ex *)
    set (body_in :=
      FmExists (TyList tau)
        (FmAnd (FmEq (TyList tau) (TmVar 4) (TmCons tau (TmVar 1) (TmVar 0)))
               (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 4))
                      (fm_ren (up_ren (up_ren (fun i => S (S i))))
                              (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))))).
    assert (Hw_body_in : wf_fm (tau :: G2) body_in).
    { apply WF_Exists; [exact HcL |].
      assert (Hctx4 : wf_ctx (TyList tau :: tau :: G2) = true) by (unfold G2, G0; bh2_ctx).
      apply WF_And; [apply WF_Eq; [apply T_Var; [exact Hctx4 | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hctx4 | reflexivity | exact Hctx4 | reflexivity]] |].
      apply WF_And; [apply WF_Sub; apply T_Var; [exact Hctx4 | reflexivity | exact Hctx4 | reflexivity] |].
      apply (wf_fm_ren (TyList tau :: tau :: G0) (TyList tau :: tau :: G2) _ _
               (wf_fm_StrictSub _ _ _ _ _
                 (T_Var (TyList tau :: tau :: G0) 0 (TyList tau) Hctx2 eq_refl)
                 (T_Var (TyList tau :: tau :: G0) 2 (TyList tau) Hctx2 eq_refl))
               Hctx4);
        intros [|[|[|k]]] ty Hk; simpl in *; try exact Hk; discriminate. }
    assert (Hgoal_eq : fm_shift (fm_shift R_ex) = FmExists tau body_in).
    { unfold R_ex, body_in, fm_shift; rewrite fm_ren_comp; reflexivity. }
    change (fm_ren S (fm_ren S R_ex)) with (fm_shift (fm_shift R_ex)); rewrite Hgoal_eq.
    apply ND_ExistsI with (t := TmVar 1); [exact Hw_body_in | exact Ha1 |].
    set (body_in2 :=
      FmAnd (FmEq (TyList tau) (TmVar 3) (TmCons tau (TmVar 2) (TmVar 0)))
            (FmAnd (FmSub tau (TyList tau) (TmVar 2) (TmVar 3))
                   (fm_ren (up_ren (fun i => S (S i)))
                           (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1))))).
    assert (Hsub1_eq : fm_subst0 (TmVar 1) body_in = FmExists (TyList tau) body_in2).
    { unfold body_in, body_in2, fm_subst0, FmStrictSub;
      destruct (ty_eqb (TyList tau) (TyList tau)); cbn [fm_subst fm_ren tm_subst tm_ren up_ren up_tm scons];
      rewrite !tm_subst_Cons; reflexivity. }
    rewrite Hsub1_eq.
    assert (Hw_body_in2 : wf_fm (TyList tau :: G2) body_in2).
    { assert (Hctx3 : wf_ctx (TyList tau :: G2) = true) by (unfold G2, G0; bh2_ctx).
      apply WF_And; [apply WF_Eq; [apply T_Var; [exact Hctx3 | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity]] |].
      apply WF_And; [apply WF_Sub; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity] |].
      apply (wf_fm_ren [TyList tau; TyList tau] (TyList tau :: G2) _ _
               (wf_fm_StrictSub [TyList tau; TyList tau] (TyList tau) (TyList tau) (TmVar 0) (TmVar 1)
                 (T_Var [TyList tau; TyList tau] 0 (TyList tau) ltac:(bh2_ctx) eq_refl)
                 (T_Var [TyList tau; TyList tau] 1 (TyList tau) ltac:(bh2_ctx) eq_refl))
               Hctx3);
        intros [|[|[|k]]] ty Hk; simpl in *; try exact Hk; discriminate. }
    apply ND_ExistsI with (t := TmVar 0); [exact Hw_body_in2 | exact Hw0 |].
    assert (Hsub2_eq : fm_subst0 (TmVar 0) body_in2 =
      FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
            (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                   (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))).
    { unfold body_in2, fm_subst0, FmStrictSub;
      destruct (ty_eqb (TyList tau) (TyList tau)); cbn [fm_subst fm_ren tm_subst tm_ren up_ren up_tm scons];
      rewrite !tm_subst_Cons; reflexivity. }
    rewrite Hsub2_eq.
    apply ND_AndI; [apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity] |].
    apply ND_AndI; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity] |].
    (* Prove StrictSub (TmVar 0) (TmVar 2) from TmVar 2 = Cons (TmVar 1) (TmVar 0) via norm! *)
    unfold FmStrictSub; rewrite ty_eqb_refl.
    apply ND_AndI; [apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; left; reflexivity] |].
    apply ND_ImpI; [apply WF_Eq; [exact Hw0 | exact Hu2] |].
    set (D3 := FmEq (TyList tau) (TmVar 0) (TmVar 2) :: D2).
    assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hw0 | exact Hu2] | exact HD2]).
    (* ||Cons a w0|| = S (S (S (||a|| + ||w0||))), so S ||w0|| <= ||Cons a w0|| = ||u2|| = ||w0||, contradicting succ_not_sub_self_nd! *)
    assert (Heq_w_cons : muIPV_nd G2 D3 (FmEq (TyList tau) (TmVar 0) (TmCons tau (TmVar 1) (TmVar 0)))).
    { eapply ipv_eq_trans;
        [ apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]
        | apply ND_Hyp; [exact Hctx2 | exact HD3 | right; left; reflexivity] ]. }
    assert (Hfn : has_type (TyList tau :: G2) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G2 D3 (TyList tau) TyN1 _ _ _ Hfn Heq_w_cons) as Hn_eq;
      unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
    pose proof (norm_Cons_eq_nd G2 D3 tau (TmVar 1) (TmVar 0) HD3 Ha1 Hw0) as Hnc.
    assert (Hw_eq_sss : muIPV_nd G2 D3 (FmEq TyN1 (TmNorm (TmVar 0)) (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))))
      by (eapply ipv_eq_trans; [exact Hn_eq | exact Hnc]).
    assert (Hsw_le : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 0)))).
    { eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hw_eq_sss |].
      apply ipv_succ_mono.
      eapply ipv_sub_trans; [apply ipv_le_add_l_nd; [exact HD3 | eapply T_Norm; exact Ha1 | eapply T_Norm; exact Hw0] |].
      eapply ipv_sub_trans;
        [ apply n_sub_succ_n_nd; [exact HD3 | apply T_Add; [eapply T_Norm; exact Ha1 | eapply T_Norm; exact Hw0]]
        | apply n_sub_succ_n_nd; [exact HD3 | apply has_type_Succ, T_Add; [eapply T_Norm; exact Ha1 | eapply T_Norm; exact Hw0]] ]. }
    eapply nd_not_elim;
      [ apply succ_not_sub_self_nd; [exact HD3 | eapply T_Norm; exact Hw0]
      | exact Hsw_le ].
Qed.

(** Bounded list induction along [\ell \sqsubseteq u : \tau^*] in any classical theory [Ax]
    that proves [SubInd_fm Classical (TyList tau) (TyList tau) u phi]. *)
Lemma cl_bounded_list_ind_nd : forall Ax G Delta tau u phi,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi) ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u (TyList tau) ->
  wf_fm (TyList tau :: G) phi ->
  nd_prv Classical Ax G Delta (SubInd_fm Classical (TyList tau) (TyList tau) u phi) ->
  nd_prv Classical Ax G (FmSub (TyList tau) (TyList tau) (TmNil tau) u :: Delta) (fm_subst0 (TmNil tau) phi) ->
  nd_prv Classical Ax (TyList tau :: tau :: G)
    (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u))
     :: fm_ren (up_ren S) phi
     :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
  nd_prv Classical Ax G Delta (fm_subst0 u phi).
Proof.
  intros Ax G Delta tau u phi HAx_wf HAx_base Htau HDel Hu Hwphi Hsubind Hnil Hcons.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hstep_all : nd_prv Classical Ax G Delta
                        (FmBForallSub (TyList tau) (TyList tau) u
                          (FmImp (FmBForallStrictSub (TyList tau) (TyList tau) (TmVar 0) (fm_ren (up_ren S) phi)) phi))).
  { apply (nd_bforall_sub_intro Classical Ax HAx_wf); [exact HcL | exact Hu | exact HDel |].
    set (G1 := TyList tau :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hwphi_up : wf_fm (TyList tau :: G1) (fm_ren (up_ren S) phi)).
    { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: G1) (up_ren S) phi Hwphi);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
    set (IH1 := FmBForallStrictSub (TyList tau) (TyList tau) (TmVar 0) (fm_ren (up_ren S) phi)).
    assert (HwIH1 : wf_fm G1 IH1) by (eapply wf_fm_BForallStrictSub; [exact HcL | exact Hx | exact Hwphi_up]).
    apply ND_ImpI; [exact HwIH1 |].
    set (D1 := IH1 :: FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u) :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [exact HwIH1 | constructor; [apply WF_Sub; [exact Hx | eapply has_type_weaken; eauto] | apply Forall_map_fm_shift; auto]]).
    (* Apply list_cases_strict_prv instantiated at TmVar 0 in G1 *)
    pose proof (hilbert_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  [TyList tau] G1 TmVar _
                  (list_cases_strict_prv tau Htau) Hctx1
                  ltac:(intros [|[|k]] ty Hk; simpl in Hk; try discriminate; inversion Hk; subst; exact Hx)) as Hcases_hil.
    pose proof (cl_from_muIPV_prv Ax HAx_wf HAx_base G1 D1 _ HD1 Hcases_hil) as Hcases.
    rewrite fm_subst_id in Hcases.
    eapply ND_OrE; [exact Hcases | |].
    - (* Case TmVar 0 = TmNil tau *)
      set (D_nil := FmEq (TyList tau) (TmVar 0) (TmNil tau) :: D1).
      assert (HD_nil : Forall (wf_fm G1) D_nil)
        by (constructor; [apply WF_Eq; [exact Hx | apply has_type_Nil; auto] | exact HD1]).
      assert (Heq0 : nd_prv Classical Ax G1 D_nil (FmEq (TyList tau) (TmVar 0) (TmNil tau)))
        by (apply ND_Hyp; [exact Hctx1 | exact HD_nil | left; reflexivity]).
      assert (Hx_sub_u : nd_prv Classical Ax G1 D_nil (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [exact Hctx1 | exact HD_nil | right; right; left; reflexivity]).
      assert (Hnil_sub_u : nd_prv Classical Ax G1 D_nil (FmSub (TyList tau) (TyList tau) (TmNil tau) (tm_shift u)))
        by (apply (nd_sub_eq_l Classical Ax HAx_wf G1 D_nil (TyList tau) (TyList tau) (TmVar 0) (TmNil tau) (tm_shift u) Hx (has_type_Nil G1 tau Htau Hctx1) (has_type_weaken G _ u _ HcL Hu) Heq0 Hx_sub_u)).
      pose proof (ND_Weak _ _ _ _ (TyList tau) _ HcL Hnil) as Hnil_w; cbn [map] in Hnil_w.
      assert (Hnil_sh : fm_shift (FmSub (TyList tau) (TyList tau) (TmNil tau) u) =
                        FmSub (TyList tau) (TyList tau) (TmNil tau) (tm_shift u))
        by (unfold fm_shift; cbn [fm_ren]; rewrite tm_ren_Nil; reflexivity).
      rewrite Hnil_sh in Hnil_w.
      assert (Hphi_nil1 : nd_prv Classical Ax G1 D_nil (fm_shift (fm_subst0 (TmNil tau) phi))).
      { eapply (nd_cut Classical Ax HAx_wf G1 D_nil (FmSub (TyList tau) (TyList tau) (TmNil tau) (tm_shift u)));
          [ exact Hnil_sub_u
          | apply (nd_weaken_hyps Classical Ax _ _ _ HAx_wf Hnil_w);
              [ constructor; [apply WF_Sub; [apply has_type_Nil; auto | eapply has_type_weaken; eauto] | exact HD_nil]
              | intros f [<- | Hf]; [left; reflexivity | right; right; right; right; exact Hf] ] ]. }
      assert (Hsub_nil_eq : fm_shift (fm_subst0 (TmNil tau) phi) = fm_subst0 (TmNil tau) (fm_ren (up_ren S) phi)).
      { unfold fm_shift, fm_subst0; rewrite fm_ren_subst, fm_subst_ren;
          apply fm_subst_ext; intros [|k]; simpl; [apply (tm_ren_Nil S tau) | reflexivity]. }
      rewrite Hsub_nil_eq in Hphi_nil1.
      rewrite <- (fm_subst0_Var0_up_ren_S phi).
      eapply ND_EqE;
        [ exact Hwphi_up
        | apply (nd_eq_sym Classical Ax HAx_wf G1 D_nil (TyList tau) _ _ Hx (has_type_Nil G1 tau Htau Hctx1) Heq0)
        | exact Hphi_nil1 ].
    - (* Case exists a, exists w', TmVar 2 = Cons a w' /\ a <= TmVar 2 /\ w' < TmVar 2 *)
      set (Ex1 := FmExists tau
                    (FmExists (TyList tau)
                      (FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
                             (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                                    (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))))).
      assert (HwEx1 : wf_fm G1 Ex1).
      { apply WF_Exists; [exact Htau | apply WF_Exists; [exact HcL |]].
        assert (Hctx3 : wf_ctx (TyList tau :: tau :: G1) = true) by (unfold G1; bh2_ctx).
        apply WF_And; [apply WF_Eq; [apply T_Var; [exact Hctx3 | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity]] |].
        apply WF_And; [apply WF_Sub; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity] | apply wf_fm_StrictSub; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity]]. }
      set (D_ex1 := Ex1 :: D1).
      assert (HD_ex1 : Forall (wf_fm G1) D_ex1) by (constructor; [exact HwEx1 | exact HD1]).
      eapply ND_ExistsE; [exact Hwphi | apply ND_Hyp; [exact Hctx1 | exact HD_ex1 | left; reflexivity] |].
      set (G2 := tau :: G1).
      set (Ex2 := FmExists (TyList tau)
                    (FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
                           (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                                  (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2))))).
      assert (Hctx2 : wf_ctx G2 = true) by (unfold G2, G1; bh2_ctx).
      assert (HwEx2 : wf_fm G2 Ex2).
      { apply WF_Exists; [exact HcL |].
        assert (Hctx3 : wf_ctx (TyList tau :: G2) = true) by (unfold G2, G1; bh2_ctx).
        apply WF_And; [apply WF_Eq; [apply T_Var; [exact Hctx3 | reflexivity] | apply has_type_Cons; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity]] |].
        apply WF_And; [apply WF_Sub; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity] | apply wf_fm_StrictSub; apply T_Var; [exact Hctx3 | reflexivity | exact Hctx3 | reflexivity]]. }
      set (D2 := Ex2 :: map fm_shift D_ex1).
      assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [exact HwEx2 | apply Forall_map_fm_shift; auto]).
      eapply ND_ExistsE; [apply wf_fm_weaken; auto | apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity] |].
      (* In G3 := TyList tau :: tau :: TyList tau :: G: Var 0 = w', Var 1 = a, Var 2 = x *)
      set (G3 := TyList tau :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (unfold G3, G2, G1; bh2_ctx).
      assert (Hw' : has_type G3 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha : has_type G3 (TmVar 1) tau) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 2) (TyList tau)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      set (B3 := FmAnd (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0)))
                       (FmAnd (FmSub tau (TyList tau) (TmVar 1) (TmVar 2))
                              (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))).
      set (D3 := B3 :: map fm_shift D2).
      assert (HwB3 : wf_fm G3 B3)
        by (apply WF_And; [apply WF_Eq; [exact Hx3 | apply has_type_Cons; auto] | apply WF_And; [apply WF_Sub; auto | apply wf_fm_StrictSub; auto]]).
      assert (HD3 : Forall (wf_fm G3) D3) by (constructor; [exact HwB3 | apply Forall_map_fm_shift; auto]).
      assert (HB3 : nd_prv Classical Ax G3 D3 B3) by (apply ND_Hyp; [exact Hctx3 | exact HD3 | left; reflexivity]).
      assert (Heq_x : nd_prv Classical Ax G3 D3 (FmEq (TyList tau) (TmVar 2) (TmCons tau (TmVar 1) (TmVar 0))))
        by exact (ND_AndE1 _ _ _ _ _ _ HB3).
      assert (Hw'_strict : nd_prv Classical Ax G3 D3 (FmStrictSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 2)))
        by exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HB3)).
      (* Extract IH1 from D1 (shifted twice into D3): D3 = B3 :: shift Ex2 :: shift^2 Ex1 :: shift^2 IH1 :: shift^2 (x <= shift u) :: shift^3 Delta *)
      assert (HIH3 : nd_prv Classical Ax G3 D3 (fm_shift (fm_shift IH1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; left; reflexivity]).
      assert (Hx_sub_u3 : nd_prv Classical Ax G3 D3 (fm_shift (fm_shift (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u)))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; left; reflexivity]).
      change (fm_shift (fm_shift (FmSub (TyList tau) (TyList tau) (TmVar 0) (tm_shift u))))
        with (FmSub (TyList tau) (TyList tau) (TmVar 2) (tm_shift (tm_shift (tm_shift u)))) in Hx_sub_u3.
      assert (Hcons_sub_u3 : nd_prv Classical Ax G3 D3
                               (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift (tm_shift u)))))
        by (apply (nd_sub_eq_l Classical Ax HAx_wf G3 D3 (TyList tau) (TyList tau) (TmVar 2) _ _ Hx3 (has_type_Cons G3 tau _ _ Ha Hw')
                     (has_type_weaken _ _ _ _ HcL (has_type_weaken _ _ _ _ Htau (has_type_weaken _ _ _ _ HcL Hu))) Heq_x Hx_sub_u3)).
      (* Instantiate HIH3 at TmVar 0 < TmVar 2 *)
      unfold IH1, fm_shift in HIH3; rewrite !fm_ren_BForallStrictSub in HIH3; cbn [tm_ren] in HIH3.
      pose proof (nd_bforall_strict_elim Classical Ax HAx_wf G3 D3 (TyList tau) (TyList tau) (TmVar 0) (TmVar 2) _
                    Hw' Hx3 HIH3 Hw'_strict) as Hphi_w'.
      assert (Hphi_w'_eq :
        fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) (fm_ren (up_ren S) phi))) =
        fm_ren (up_ren (fun i => match i with 0 => 0 | S k => S (S k) end)) (fm_ren (up_ren S) phi)).
      { unfold fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst;
          apply fm_subst_ext; intros [|k]; reflexivity. }
      (* Rename Hcons from (TyList tau :: tau :: G) to G3 = (TyList tau :: tau :: TyList tau :: G) via r_ins := up_ren (up_ren S) *)
      set (r_ins := up_ren (up_ren S)).
      pose proof (nd_to_hilbert Classical Ax HAx_wf _ _ _ Hcons) as Hcons_hil.
      pose proof (hilbert_ren Classical Ax HAx_wf (TyList tau :: tau :: G) G3 r_ins _
                    Hcons_hil Hctx3 ltac:(intros [|[|k]] ty Hk; exact Hk)) as Hcons_hil3.
      assert (Hphi_w'_eq2 :
        fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) (fm_ren (up_ren S) phi))) =
        fm_ren r_ins (fm_ren (up_ren S) phi))
        by (unfold r_ins, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity).
      rewrite Hphi_w'_eq2 in Hphi_w'.
      assert (Hcons_sub_eq :
        fm_ren r_ins (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u))) =
        FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift (tm_shift u)))).
      { unfold r_ins; cbn [fm_ren]; rewrite tm_ren_Cons; cbn [tm_ren]; f_equal.
        unfold tm_shift; rewrite !tm_ren_comp; reflexivity. }
      assert (Hw_phi_ins : wf_fm G3 (fm_ren r_ins (fm_ren (up_ren S) phi)))
        by (rewrite fm_ren_comp; apply (wf_fm_ren (TyList tau :: G) G3 _ phi Hwphi Hctx3); intros [|k] ty Hk; exact Hk).
      set (D_target := map (fm_ren r_ins)
             (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u))
              :: fm_ren (up_ren S) phi
              :: map fm_shift (map fm_shift Delta))).
      assert (HD_target : Forall (wf_fm G3) D_target).
      { unfold D_target; cbn [map]; rewrite Hcons_sub_eq.
        constructor; [apply WF_Sub; [apply has_type_Cons; auto | repeat (eapply has_type_weaken; eauto)] |].
        constructor;
          [ exact Hw_phi_ins
          | rewrite !map_map; rewrite Forall_forall in HDel |- *; intros f Hf; rewrite in_map_iff in Hf; destruct Hf as [f0 [<- Hf0]];
            unfold fm_shift; rewrite !fm_ren_comp;
            apply (wf_fm_ren G G3 _ f0 (HDel f0 Hf0) Hctx3); intros k ty Hk; exact Hk ]. }
      pose proof (hilbert_to_nd Classical Ax HAx_wf G3 D_target
                    (fm_ren r_ins (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi))
                    Hctx3 HD_target
                    ltac:(cbn [fm_ren] in Hcons_hil3; rewrite fm_ren_conj_list in Hcons_hil3; exact Hcons_hil3)) as Hcons3.
      unfold D_target in Hcons3; cbn [map] in Hcons3; rewrite Hcons_sub_eq in Hcons3.
      (* Cut the two premises Hcons_sub_u3 and Hphi_w' into D3 *)
      assert (Hstep_res : nd_prv Classical Ax G3 D3
                            (fm_ren r_ins (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi))).
      { eapply (nd_cut Classical Ax HAx_wf G3 D3 (fm_ren r_ins (fm_ren (up_ren S) phi)));
          [ exact Hphi_w' |].
        eapply (nd_cut Classical Ax HAx_wf G3 (fm_ren r_ins (fm_ren (up_ren S) phi) :: D3)
                  (FmSub (TyList tau) (TyList tau) (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift (tm_shift u)))));
          [ apply (nd_weaken1 Classical Ax HAx_wf G3 D3 _ _ Hw_phi_ins Hcons_sub_u3) |].
        apply (nd_weaken_hyps Classical Ax _ _ _ HAx_wf Hcons3);
          [ constructor; [apply WF_Sub; [apply has_type_Cons; auto | repeat (eapply has_type_weaken; eauto)] | constructor; [exact Hw_phi_ins | exact HD3]]
          | intros f [<- | [<- | Hf]];
              [ left; reflexivity
              | right; left; reflexivity
              | right; right;
                rewrite !map_map in Hf; rewrite in_map_iff in Hf; destruct Hf as [f0 [<- Hf0]];
                assert (Hren_eq : fm_ren r_ins (fm_shift (fm_shift f0)) = fm_shift (fm_shift (fm_shift f0)))
                  by (unfold r_ins, fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro k; reflexivity);
                rewrite Hren_eq; right; right; right; right; right;
                repeat (apply in_map); exact Hf0 ] ]. }
      (* Now rewrite TmCons tau (TmVar 1) (TmVar 0) = TmVar 2 to obtain fm_shift (fm_shift phi) *)
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyList tau :: G3) P3)
        by (apply (wf_fm_ren (TyList tau :: G) (TyList tau :: G3) _ phi Hwphi);
              [apply wf_ctx_cons; auto | intros [|k] ty Hk; exact Hk]).
      assert (HP3_cons : fm_subst0 (TmCons tau (TmVar 1) (TmVar 0)) P3 =
                         fm_ren r_ins (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi)).
      { unfold P3, r_ins, fm_subst0; rewrite fm_subst_ren, fm_ren_subst;
          apply fm_subst_ext; intros [|k]; reflexivity. }
      assert (HP3_x : fm_subst0 (TmVar 2) P3 = fm_shift (fm_shift phi)).
      { unfold P3, fm_subst0, fm_shift; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst;
          apply fm_subst_ext; intros [|k]; reflexivity. }
      change (nd_prv Classical Ax G3 D3 (fm_shift (fm_shift phi))); rewrite <- HP3_x.
      eapply ND_EqE;
        [ exact HwP3
        | apply (nd_eq_sym Classical Ax HAx_wf G3 D3 (TyList tau) _ _ Hx3 (has_type_Cons G3 tau _ _ Ha Hw') Heq_x)
        | rewrite HP3_cons; exact Hstep_res ]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hsubind Hstep_all) as Hall.
  exact (nd_bforall_sub_elim Classical Ax HAx_wf G Delta (TyList tau) (TyList tau) u u phi
           Hu Hu Hall (cl_from_muIPV_nd Ax HAx_wf HAx_base G Delta _ HDel (sub_refl_nd (TyList tau) G Delta u HcL HDel Hu))).
Qed.

(* ========================================================================= *)
(** ** Section 7.2.D: Block Characterization of [\hat{\Sigma}^\prec_i / \hat{\Pi}^\prec_i]
       and Strict Prenex Closure under [\neg, \land, \lor, \to, \forall\sqsubseteq, \exists\sqsubseteq] in [\mu\mathsf{PV}] *)
(* ========================================================================= *)

Inductive is_SigmaBlock (P : fm -> Prop) : fm -> Prop :=
| SB_Base : forall phi, P phi -> is_SigmaBlock P phi
| SB_Step : forall sigma t phi, is_SigmaBlock P phi -> is_SigmaBlock P (FmBExistsPrec sigma t phi).

Inductive is_PiBlock (P : fm -> Prop) : fm -> Prop :=
| PB_Base : forall phi, P phi -> is_PiBlock P phi
| PB_Step : forall sigma t phi, is_PiBlock P phi -> is_PiBlock P (FmBForallPrec sigma t phi).

Lemma is_HatPH_zero_iff : forall phi,
  (is_HatSigmaPrec 0 phi <-> is_Delta0 phi) /\
  (is_HatPiPrec 0 phi <-> is_Delta0 phi).
Proof.
  intro phi; split; (split; [intro H; inversion H; assumption | constructor; assumption]).
Qed.

Lemma is_HatPH_succ_iff_Block : forall i phi,
  (is_HatSigmaPrec (S i) phi <-> is_SigmaBlock (is_HatPiPrec i) phi) /\
  (is_HatPiPrec (S i) phi <-> is_PiBlock (is_HatSigmaPrec i) phi).
Proof.
  assert (Hfwd :
    (forall k phi, is_HatSigmaPrec k phi ->
       match k with
       | 0 => is_Delta0 phi
       | S i => is_SigmaBlock (is_HatPiPrec i) phi
       end) /\
    (forall k phi, is_HatPiPrec k phi ->
       match k with
       | 0 => is_Delta0 phi
       | S i => is_PiBlock (is_HatSigmaPrec i) phi
       end)).
  { apply is_HatPH_comb.
    - intros phi H0; exact H0.
    - intros [|i'] phi _ IH;
        [ apply SB_Base, HPP_Zero; exact IH
        | induction IH as [p Hp | s t p _ IHb]; [apply SB_Base, HPP_FromPrevPi; exact Hp | apply SB_Step; exact IHb] ].
    - intros i phi Hpi _; apply SB_Base; exact Hpi.
    - intros i sigma t phi _ IH; apply SB_Step; exact IH.
    - intros phi H0; exact H0.
    - intros i phi Hsig _; apply PB_Base; exact Hsig.
    - intros [|i'] phi _ IH;
        [ apply PB_Base, HSP_Zero; exact IH
        | induction IH as [p Hp | s t p _ IHb]; [apply PB_Base, HSP_FromPrevSigma; exact Hp | apply PB_Step; exact IHb] ].
    - intros i sigma t phi _ IH; apply PB_Step; exact IH. }
  intros i phi; split.
  - split; [apply (proj1 Hfwd (S i) phi) |].
    intro H; induction H as [p Hp | sigma t p _ IH];
      [apply HSP_FromPrevPi; exact Hp | apply HSP_Step; exact IH].
  - split; [apply (proj2 Hfwd (S i) phi) |].
    intro H; induction H as [p Hp | sigma t p _ IH];
      [apply HPP_FromPrevSigma; exact Hp | apply HPP_Step; exact IH].
Qed.

Lemma is_SigmaBlock_ren : forall (P : fm -> Prop),
  (forall phi xi, P phi -> P (fm_ren xi phi)) ->
  forall phi xi, is_SigmaBlock P phi -> is_SigmaBlock P (fm_ren xi phi).
Proof.
  intros P HP phi xi H; revert xi; induction H as [p Hp | sigma t p _ IH]; intro xi.
  - apply SB_Base, HP; exact Hp.
  - rewrite fm_ren_BExistsPrec; apply SB_Step, IH.
Qed.

Lemma is_SigmaBlock_subst : forall (P : fm -> Prop),
  (forall phi sub, P phi -> P (fm_subst sub phi)) ->
  forall phi sub, is_SigmaBlock P phi -> is_SigmaBlock P (fm_subst sub phi).
Proof.
  intros P HP phi sub H; revert sub; induction H as [p Hp | sigma t p _ IH]; intro sub.
  - apply SB_Base, HP; exact Hp.
  - rewrite fm_subst_BExistsPrec; apply SB_Step, IH.
Qed.

(** Classical quantifier-negation laws in [muPV_prv]:
    [\neg(\exists x^\sigma \preceq t.\,\varphi) \leftrightarrow \forall x^\sigma \preceq t.\,\neg\varphi]
    and [\neg(\forall x^\sigma \preceq t.\,\psi) \leftrightarrow \exists x^\sigma \preceq t.\,\neg\psi]. *)
Lemma muPV_not_bexists_prec_iff : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  muPV_prv G (FmIff (FmNot (FmBExistsPrec sigma t phi))
                    (FmBForallPrec sigma t (FmNot phi))).
Proof.
  intros G sigma tau t phi Hsig Ht Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (HwPr : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
  assert (HwEx : wf_fm G (FmBExistsPrec sigma t phi)) by (eapply wf_fm_BExistsPrec; eauto).
  assert (HwFa : wf_fm G (FmBForallPrec sigma t (FmNot phi))) by (eapply wf_fm_BForallPrec; [exact Hsig | exact Ht | apply wf_fm_Not; exact Hwphi]).
  assert (HwBody_up : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi))).
  { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) _ (WF_And _ _ _ HwPr Hwphi));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
  apply ND_AndI.
  - apply ND_ImpI; [apply wf_fm_Not; exact HwEx |].
    set (D0 := [FmNot (FmBExistsPrec sigma t phi)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply wf_fm_Not; exact HwEx | constructor]).
    apply ND_ForallI; [exact Hsig | exact Hctx | exact HD0 |].
    apply ND_ImpI; [exact HwPr | apply ND_ImpI; [exact Hwphi |]].
    set (D1 := phi :: FmPrec (TmVar 0) (tm_shift t) :: [fm_shift (FmNot (FmBExistsPrec sigma t phi))]).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [exact Hwphi | constructor; [exact HwPr | constructor; [apply wf_fm_weaken; [exact Hsig | apply wf_fm_Not; exact HwEx] | constructor]]]).
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]
      | change (muPV_nd (sigma :: G) D1 (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi))));
        apply ND_ExistsI with (t := TmVar 0);
          [ exact HwBody_up | apply T_Var; [exact Hctx1 | reflexivity]
          | rewrite fm_subst0_Var0_up_ren_S;
            apply ND_AndI;
              [ apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]
              | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity] ] ] ].
  - apply ND_ImpI; [exact HwFa | apply ND_ImpI; [exact HwEx |]].
    set (D0 := [FmBExistsPrec sigma t phi; FmBForallPrec sigma t (FmNot phi)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwEx | constructor; [exact HwFa | constructor]]).
    eapply ND_ExistsE; [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
    cbn [map fm_shift].
    set (D1 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [apply WF_And; auto | apply Forall_map_fm_shift; auto]).
    assert (Hand : muPV_nd (sigma :: G) D1 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hfa1 : muPV_nd (sigma :: G) D1 (FmForall sigma (fm_ren (up_ren S) (FmImp (FmPrec (TmVar 0) (tm_shift t)) (FmNot phi)))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var _ 0 sigma Hctx1 eq_refl) Hfa1) as Hfa0.
    rewrite fm_subst0_Var0_up_ren_S in Hfa0.
    exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hfa0 (ND_AndE1 _ _ _ _ _ _ Hand)) (ND_AndE2 _ _ _ _ _ _ Hand)).
Qed.

Lemma muPV_not_bforall_prec_iff : forall G sigma tau t psi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) psi ->
  muPV_prv G (FmIff (FmNot (FmBForallPrec sigma t psi))
                    (FmBExistsPrec sigma t (FmNot psi))).
Proof.
  intros G sigma tau t psi Hsig Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (HwPr : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
  assert (HwFa : wf_fm G (FmBForallPrec sigma t psi)) by (eapply wf_fm_BForallPrec; eauto).
  assert (HwEx : wf_fm G (FmBExistsPrec sigma t (FmNot psi)))
    by (eapply wf_fm_BExistsPrec; [exact Hsig | exact Ht | apply wf_fm_Not; exact Hwpsi]).
  pose proof (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                (muPV_not_bexists_prec_iff G sigma tau t (FmNot psi) Hsig Ht (wf_fm_Not _ _ Hwpsi))) as Hnb.
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
  (* ~(forall x <= t, psi) <-> ~(forall x <= t, ~~psi) <-> ~~(exists x <= t, ~psi) <-> exists x <= t, ~psi *)
  assert (Hdne1 : muPV_nd (sigma :: G) [] (FmIff psi (FmNot (FmNot psi)))).
  { apply ND_AndI.
    - apply ND_ImpI; [exact Hwpsi | apply ND_ImpI; [apply wf_fm_Not; exact Hwpsi |]].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_Not; exact Hwpsi | constructor; [exact Hwpsi | constructor]] | left; reflexivity]
        | apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_Not; exact Hwpsi | constructor; [exact Hwpsi | constructor]] | right; left; reflexivity] ].
    - apply ND_ImpI; [apply wf_fm_Not, wf_fm_Not; exact Hwpsi |].
      apply (cl_dne_nd (muPV_axiom Classical) (muPV_axiom_wf Classical));
        [ constructor; [apply wf_fm_Not, wf_fm_Not; exact Hwpsi | constructor]
        | exact Hwpsi
        | apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_Not, wf_fm_Not; exact Hwpsi | constructor] | left; reflexivity] ]. }
  pose proof (cl_bforall_prec_cong_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G [] sigma tau t psi (FmNot (FmNot psi))
                Hsig Ht (Forall_nil _) Hdne1) as Hfa_cong.
  pose proof (cl_not_cong_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G [] _ _ Hfa_cong) as Hnfa_cong.
  pose proof (cl_not_cong_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G [] _ _ Hnb) as Hnnb.
  assert (Hdne_ex : muPV_nd G [] (FmIff (FmNot (FmNot (FmBExistsPrec sigma t (FmNot psi))))
                                        (FmBExistsPrec sigma t (FmNot psi)))).
  { apply ND_AndI.
    - apply ND_ImpI; [apply wf_fm_Not, wf_fm_Not; exact HwEx |].
      apply (cl_dne_nd (muPV_axiom Classical) (muPV_axiom_wf Classical));
        [ constructor; [apply wf_fm_Not, wf_fm_Not; exact HwEx | constructor]
        | exact HwEx
        | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not, wf_fm_Not; exact HwEx | constructor] | left; reflexivity] ].
    - apply ND_ImpI; [exact HwEx | apply ND_ImpI; [apply wf_fm_Not; exact HwEx |]].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; exact HwEx | constructor; [exact HwEx | constructor]] | left; reflexivity]
        | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; exact HwEx | constructor; [exact HwEx | constructor]] | right; left; reflexivity] ]. }
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact Hnfa_cong |].
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
    [ exact (cl_iff_sym_nd _ _ _ _ _ Hnnb)
    | exact Hdne_ex ].
Qed.

(** Negation of any strict prenex [\hat{\Sigma}^\prec_i] (resp. [\hat{\Pi}^\prec_i]) formula
    is provably equivalent in [\mu\mathsf{PV}] to a [\hat{\Pi}^\prec_i] (resp. [\hat{\Sigma}^\prec_i]) formula! *)
Lemma HatPH_neg_muPV : forall i,
  (forall phi G,
     is_HatSigmaPrec i phi ->
     wf_fm G phi ->
     exists psi, is_HatPiPrec i psi /\ wf_fm G psi /\ muPV_prv G (FmIff (FmNot phi) psi)) /\
  (forall psi G,
     is_HatPiPrec i psi ->
     wf_fm G psi ->
     exists phi, is_HatSigmaPrec i phi /\ wf_fm G phi /\ muPV_prv G (FmIff (FmNot psi) phi)).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros phi G Hhat Hwf; pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    + apply (proj1 (is_HatPH_zero_iff phi)) in Hhat.
      exists (FmNot phi); split; [apply HPP_Zero, is_Delta0_Not; exact Hhat | split; [apply wf_fm_Not; exact Hwf |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      apply (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (wf_fm_Not _ _ Hwf)).
    + apply (proj2 (is_HatPH_zero_iff phi)) in Hhat.
      exists (FmNot phi); split; [apply HSP_Zero, is_Delta0_Not; exact Hhat | split; [apply wf_fm_Not; exact Hwf |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      apply (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (wf_fm_Not _ _ Hwf)).
  - split.
    + intros phi G Hhat Hwf; apply (proj1 (is_HatPH_succ_iff_Block i phi)) in Hhat.
      revert G Hwf; induction Hhat as [p Hp | sigma t body _ IH]; intros G Hwf.
      * destruct (IHP p G Hp Hwf) as [q [Hq [Hwq Hiff]]].
        exists q; split; [apply HPP_FromPrevSigma; exact Hq | exact (conj Hwq Hiff)].
      * destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwf) as [tau [Hs [_ [Ht Hwb]]]].
        destruct (IH (sigma :: G) Hwb) as [q [Hq [Hwq Hiff]]].
        exists (FmBForallPrec sigma t q); split; [apply HPP_Step; exact Hq | split; [eapply wf_fm_BForallPrec; eauto |]].
        pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
        eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                     (muPV_not_bexists_prec_iff G sigma tau t body Hs Ht Hwb))
          | apply (cl_bforall_prec_cong_nd _ (muPV_axiom_wf Classical) G [] sigma tau t (FmNot body) q Hs Ht (Forall_nil _));
            exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (sigma :: G) _ Hiff) ].
    + intros psi G Hhat Hwf; apply (proj2 (is_HatPH_succ_iff_Block i psi)) in Hhat.
      revert G Hwf; induction Hhat as [p Hp | sigma t body _ IH]; intros G Hwf.
      * destruct (IHS p G Hp Hwf) as [q [Hq [Hwq Hiff]]].
        exists q; split; [apply HSP_FromPrevPi; exact Hq | exact (conj Hwq Hiff)].
      * destruct (wf_fm_BForallPrec_inv _ _ _ _ Hwf) as [tau [Hs [_ [Ht Hwb]]]].
        destruct (IH (sigma :: G) Hwb) as [q [Hq [Hwq Hiff]]].
        exists (FmBExistsPrec sigma t q); split; [apply HSP_Step; exact Hq | split; [eapply wf_fm_BExistsPrec; eauto |]].
        pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
        eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                     (muPV_not_bforall_prec_iff G sigma tau t body Hs Ht Hwb))
          | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] sigma tau t (FmNot body) q Hs Ht (Forall_nil _));
            exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (sigma :: G) _ Hiff) ].
Qed.

(** Pulling [\exists x^\sigma \preceq t] out of [\land] and [\lor] in [\mu\mathsf{IPV}] (hence in [\mu\mathsf{PV}]). *)
Lemma muIPV_bexists_prec_and_l : forall G sigma tau t body psi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) body ->
  wf_fm G psi ->
  muIPV_prv G (FmIff (FmAnd (FmBExistsPrec sigma t body) psi)
                     (FmBExistsPrec sigma t (FmAnd body (fm_shift psi)))).
Proof.
  intros G sigma tau t body psi Hsig Ht Hwb Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (HwPr : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
  assert (HwEx1 : wf_fm G (FmBExistsPrec sigma t body)) by (eapply wf_fm_BExistsPrec; eauto).
  assert (HwEx2 : wf_fm G (FmBExistsPrec sigma t (FmAnd body (fm_shift psi))))
    by (eapply wf_fm_BExistsPrec; [exact Hsig | exact Ht | apply WF_And; [exact Hwb | apply wf_fm_weaken; auto]]).
  assert (HwUp2 : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) (FmAnd body (fm_shift psi))))).
  { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) _
             (WF_And _ _ _ HwPr (WF_And _ _ _ Hwb (wf_fm_weaken G sigma psi Hsig Hwpsi))));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  assert (HwUp1 : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))).
  { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) _ (WF_And _ _ _ HwPr Hwb));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  apply ipv_to_prv; apply ND_AndI.
  - apply ND_ImpI; [apply WF_And; auto |].
    set (D0 := [FmAnd (FmBExistsPrec sigma t body) psi]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply WF_And; auto | constructor]).
    assert (Hh0 : muIPV_nd G D0 (FmAnd (FmBExistsPrec sigma t body) psi))
      by (apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity]).
    eapply ND_ExistsE; [exact HwEx2 | exact (ND_AndE1 _ _ _ _ _ _ Hh0) |].
    cbn [map].
    set (D1 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) body :: [fm_shift (FmAnd (FmBExistsPrec sigma t body) psi)]).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [apply WF_And; auto | constructor; [apply wf_fm_weaken; [exact Hsig | apply WF_And; auto] | constructor]]).
    assert (Hsh_ex : fm_shift (FmBExistsPrec sigma t (FmAnd body (fm_shift psi))) =
                     FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) (FmAnd body (fm_shift psi)))))
      by reflexivity.
    rewrite Hsh_ex; apply ND_ExistsI with (t := TmVar 0);
      [exact HwUp2 | apply T_Var; [exact Hctx1 | reflexivity] |].
    rewrite fm_subst0_Var0_up_ren_S.
    assert (Hb1 : muIPV_nd (sigma :: G) D1 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hpsi1 : muIPV_nd (sigma :: G) D1 (fm_shift psi))
      by (exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl))))).
    apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ Hb1) | apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ Hb1) | exact Hpsi1]].
  - apply ND_ImpI; [exact HwEx2 |].
    set (D0 := [FmBExistsPrec sigma t (FmAnd body (fm_shift psi))]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwEx2 | constructor]).
    eapply ND_ExistsE; [apply WF_And; auto | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
    cbn [map fm_shift].
    set (D1 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) (FmAnd body (fm_shift psi)) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [apply WF_And; [exact HwPr | apply WF_And; [exact Hwb | apply wf_fm_weaken; auto]] | apply Forall_map_fm_shift; auto]).
    assert (Hb1 : muIPV_nd (sigma :: G) D1 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) (FmAnd body (fm_shift psi))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    apply ND_AndI; [| exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hb1))].
    change (muIPV_nd (sigma :: G) D1 (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body)))).
    apply ND_ExistsI with (t := TmVar 0);
      [exact HwUp1 | apply T_Var; [exact Hctx1 | reflexivity] |].
    rewrite fm_subst0_Var0_up_ren_S.
    apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ Hb1) | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hb1))].
Qed.

Lemma muIPV_bexists_prec_or_l_inh : forall G sigma tau t body psi,
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) body ->
  wf_fm G psi ->
  muIPV_prv G
    (FmIff (FmOr (FmBExistsPrec sigma t body) psi)
           (FmBExistsPrec sigma (TmPair t (def_tm sigma))
             (FmOr (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body)
                   (fm_shift psi)))).
Proof.
  intros G sigma tau t body psi Hsig Hisig Ht Hwb Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hdef : has_type G (def_tm sigma) sigma) by exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig).
  set (B := TmPair t (def_tm sigma)).
  assert (HB : has_type G B (TyProd tau sigma)) by (apply T_Pair; auto).
  assert (HwPr_t : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
  assert (HwPr_B : wf_fm (sigma :: G) (FmPrec (TmVar 0) (tm_shift B)))
    by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
  assert (HwEx1 : wf_fm G (FmBExistsPrec sigma t body)) by (eapply wf_fm_BExistsPrec; eauto).
  set (M := FmOr (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body) (fm_shift psi)).
  assert (HwM : wf_fm (sigma :: G) M) by (apply WF_Or; [apply WF_And; auto | apply wf_fm_weaken; auto]).
  assert (HwEx2 : wf_fm G (FmBExistsPrec sigma B M)) by (eapply wf_fm_BExistsPrec; eauto).
  assert (HwUp2 : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift B)) M))).
  { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) _ (WF_And _ _ _ HwPr_B HwM));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  assert (HwUp1 : wf_fm (sigma :: sigma :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))).
  { apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) _ (WF_And _ _ _ HwPr_t Hwb));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  apply ipv_to_prv; apply ND_AndI.
  - apply ND_ImpI; [apply WF_Or; auto |].
    set (D0 := [FmOr (FmBExistsPrec sigma t body) psi]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply WF_Or; auto | constructor]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] | |].
    + (* Left: exists x <= t, body *)
      set (Dl := FmBExistsPrec sigma t body :: D0).
      assert (HDl : Forall (wf_fm G) Dl) by (constructor; [exact HwEx1 | exact HD0]).
      eapply ND_ExistsE; [exact HwEx2 | apply ND_Hyp; [exact Hctx | exact HDl | left; reflexivity] |].
      cbn [map].
      set (Dl1 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) body :: map fm_shift Dl).
      assert (HDl1 : Forall (wf_fm (sigma :: G)) Dl1)
        by (constructor; [apply WF_And; auto | apply Forall_map_fm_shift; auto]).
      change (muIPV_nd (sigma :: G) Dl1 (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift B)) M)))).
      apply ND_ExistsI with (t := TmVar 0); [exact HwUp2 | apply T_Var; [exact Hctx1 | reflexivity] |].
      rewrite fm_subst0_Var0_up_ren_S.
      assert (Hh : muIPV_nd (sigma :: G) Dl1 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))
        by (apply ND_Hyp; [exact Hctx1 | exact HDl1 | left; reflexivity]).
      apply ND_AndI.
      * eapply ipv_sub_trans;
          [ exact (ND_AndE1 _ _ _ _ _ _ Hh)
          | unfold B; cbn [tm_shift tm_ren];
            eapply ipv_norm_mono; apply pair_sub_fst_nd;
              [exact HDl1 | eapply has_type_weaken; eauto | rewrite tm_ren_def_tm; exact (has_type_def_tm_ctx _ sigma Hctx1 Hsig Hisig)] ].
      * unfold M; apply ND_OrI1; [apply wf_fm_weaken; auto | exact Hh].
    + (* Right: psi -> witness def_tm sigma <= B *)
      set (Dr := psi :: D0).
      assert (HDr : Forall (wf_fm G) Dr) by (constructor; [exact Hwpsi | exact HD0]).
      apply ND_ExistsI with (t := def_tm sigma); [apply WF_And; [exact HwPr_B | exact HwM] | exact Hdef |].
      unfold fm_subst0, M; cbn [fm_subst];
        unfold FmPrec; cbn [fm_subst tm_subst scons]; rewrite !tm_subst_scons_shift.
      assert (Hsh_sub : fm_subst (scons (def_tm sigma) TmVar) (fm_shift psi) = psi)
        by (unfold fm_shift; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intro k; reflexivity).
      rewrite Hsh_sub.
      apply ND_AndI.
      * eapply ipv_norm_mono; apply pair_sub_snd_nd; [exact HDr | exact Ht | exact Hdef].
      * apply ND_OrI2;
          [ apply WF_And;
              [ apply WF_Sub; eapply T_Norm; [exact Hdef | exact Ht]
              | eapply wf_fm_subst0; [exact Hwb | exact Hdef] ]
          | apply ND_Hyp; [exact Hctx | exact HDr | left; reflexivity] ].
  - apply ND_ImpI; [exact HwEx2 |].
    set (D0 := [FmBExistsPrec sigma B M]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwEx2 | constructor]).
    eapply ND_ExistsE; [apply WF_Or; auto | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
    cbn [map].
    set (D1 := FmAnd (FmPrec (TmVar 0) (tm_shift B)) M :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [apply WF_And; [exact HwPr_B | exact HwM] | apply Forall_map_fm_shift; auto]).
    assert (Hh : muIPV_nd (sigma :: G) D1 (FmAnd (FmPrec (TmVar 0) (tm_shift B)) M))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    eapply ND_OrE; [exact (ND_AndE2 _ _ _ _ _ _ Hh) | |].
    + apply ND_OrI1; [apply wf_fm_weaken; auto |].
      change (muIPV_nd (sigma :: G) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body :: D1)
        (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body)))).
      apply ND_ExistsI with (t := TmVar 0); [exact HwUp1 | apply T_Var; [exact Hctx1 | reflexivity] |].
      rewrite fm_subst0_Var0_up_ren_S.
      apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_And; auto | exact HD1] | left; reflexivity].
    + apply ND_OrI2; [apply wf_fm_weaken; auto |].
      apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_weaken; auto | exact HD1] | left; reflexivity].
Qed.

Lemma muIPV_bexists_prec_uninhabited_bot : forall G sigma tau t body,
  is_closed sigma = true ->
  is_inhabited sigma = false ->
  has_type G t tau ->
  wf_fm (sigma :: G) body ->
  muIPV_prv G (FmIff (FmBExistsPrec sigma t body) FmBot).
Proof.
  intros G sigma tau t body Hsig Hninh Ht Hwb.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (HwEx : wf_fm G (FmBExistsPrec sigma t body)) by (eapply wf_fm_BExistsPrec; eauto).
  assert (Hbot1 : muIPV_prv (sigma :: G) FmBot)
    by (apply uninhabited_ctx_proves_bot; [exact Hctx1 | simpl; rewrite Hninh; reflexivity]).
  apply ipv_to_prv; apply ND_AndI.
  - apply ND_ImpI; [exact HwEx |].
    set (D0 := [FmBExistsPrec sigma t body]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwEx | constructor]).
    eapply ND_ExistsE; [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
    apply prv_to_ipv;
      [ constructor; [apply WF_And; [eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto] | exact Hwb] | apply Forall_map_fm_shift; auto]
      | exact Hbot1 ].
  - apply ND_ImpI; [apply WF_Bot; exact Hctx |].
    apply ND_BotE; [exact HwEx | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Bot; exact Hctx | constructor] | left; reflexivity]].
Qed.

(** Depth-indexed [\Sigma]-blocks [is_SigmaBlockN P n phi] (tracking the exact number [n]
    of leading [\exists^\sigma \preceq] quantifiers). *)
Inductive is_SigmaBlockN (P : fm -> Prop) : nat -> fm -> Prop :=
| SBN_Base : forall phi, P phi -> is_SigmaBlockN P 0 phi
| SBN_Step : forall n sigma t phi,
    is_SigmaBlockN P n phi -> is_SigmaBlockN P (S n) (FmBExistsPrec sigma t phi).

Lemma is_SigmaBlockN_to_Block : forall (P : fm -> Prop) n phi,
  is_SigmaBlockN P n phi -> is_SigmaBlock P phi.
Proof.
  intros P n phi H; induction H as [p Hp | n s t p _ IH];
    [apply SB_Base; exact Hp | apply SB_Step; exact IH].
Qed.

Lemma is_SigmaBlock_to_BlockN : forall (P : fm -> Prop) phi,
  is_SigmaBlock P phi -> exists n, is_SigmaBlockN P n phi.
Proof.
  intros P phi H; induction H as [p Hp | s t p _ [n IH]];
    [exists 0; apply SBN_Base; exact Hp | exists (S n); apply SBN_Step; exact IH].
Qed.

Lemma is_SigmaBlockN_ren : forall (P : fm -> Prop),
  (forall phi xi, P phi -> P (fm_ren xi phi)) ->
  forall n phi xi, is_SigmaBlockN P n phi -> is_SigmaBlockN P n (fm_ren xi phi).
Proof.
  intros P HP n phi xi H; revert xi; induction H as [p Hp | n s t p _ IH]; intro xi.
  - apply SBN_Base, HP; exact Hp.
  - rewrite fm_ren_BExistsPrec; apply SBN_Step, IH.
Qed.

Lemma is_SigmaBlockN_subst : forall (P : fm -> Prop),
  (forall phi sub, P phi -> P (fm_subst sub phi)) ->
  forall n phi sub, is_SigmaBlockN P n phi -> is_SigmaBlockN P n (fm_subst sub phi).
Proof.
  intros P HP n phi sub H; revert sub; induction H as [p Hp | n s t p _ IH]; intro sub.
  - apply SBN_Base, HP; exact Hp.
  - rewrite fm_subst_BExistsPrec; apply SBN_Step, IH.
Qed.

(** Propositional classical equivalences in [muPV_nd] for De Morgan duality. *)
Lemma muPV_dne_iff_nd : forall G a,
  wf_fm G a ->
  muPV_nd G [] (FmIff (FmNot (FmNot a)) a).
Proof.
  intros G a Hwa; pose proof (wf_fm_wf_ctx _ _ Hwa) as Hctx.
  apply ND_AndI.
  - apply ND_ImpI; [apply wf_fm_Not, wf_fm_Not; exact Hwa |].
    apply (cl_dne_nd (muPV_axiom Classical) (muPV_axiom_wf Classical));
      [ constructor; [apply wf_fm_Not, wf_fm_Not; exact Hwa | constructor]
      | exact Hwa
      | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not, wf_fm_Not; exact Hwa | constructor] | left; reflexivity] ].
  - apply ND_ImpI; [exact Hwa | apply ND_ImpI; [apply wf_fm_Not; exact Hwa |]].
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; exact Hwa | constructor; [exact Hwa | constructor]] | left; reflexivity]
      | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; exact Hwa | constructor; [exact Hwa | constructor]] | right; left; reflexivity] ].
Qed.

Lemma muPV_demorgan_and_iff_nd : forall G a b,
  wf_fm G a -> wf_fm G b ->
  muPV_nd G [] (FmIff (FmAnd a b) (FmNot (FmOr (FmNot a) (FmNot b)))).
Proof.
  intros G a b Hwa Hwb; pose proof (wf_fm_wf_ctx _ _ Hwa) as Hctx.
  assert (Hwna : wf_fm G (FmNot a)) by (apply wf_fm_Not; exact Hwa).
  assert (Hwnb : wf_fm G (FmNot b)) by (apply wf_fm_Not; exact Hwb).
  assert (Hwor : wf_fm G (FmOr (FmNot a) (FmNot b))) by (apply WF_Or; auto).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_And; auto | apply ND_ImpI; [exact Hwor |]].
    set (D := [FmOr (FmNot a) (FmNot b); FmAnd a b]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact Hwor | constructor; [apply WF_And; auto | constructor]]).
    assert (Hab : muPV_nd G D (FmAnd a b)) by (apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity] | |].
    + eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | left; reflexivity]
        | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical) G D (FmNot a) a Hwna (ND_AndE1 _ _ _ _ _ _ Hab)) ].
    + eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwnb | exact HD] | left; reflexivity]
        | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical) G D (FmNot b) b Hwnb (ND_AndE2 _ _ _ _ _ _ Hab)) ].
  - apply ND_ImpI; [apply wf_fm_Not; exact Hwor |].
    set (D := [FmNot (FmOr (FmNot a) (FmNot b))]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [apply wf_fm_Not; exact Hwor | constructor]).
    apply ND_AndI.
    + apply (cl_by_contra_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G D a HD Hwa).
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | right; left; reflexivity]
        | apply ND_OrI1; [exact Hwnb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | left; reflexivity]] ].
    + apply (cl_by_contra_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G D b HD Hwb).
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwnb | exact HD] | right; left; reflexivity]
        | apply ND_OrI2; [exact Hwna | apply ND_Hyp; [exact Hctx | constructor; [exact Hwnb | exact HD] | left; reflexivity]] ].
Qed.

Lemma muPV_demorgan_or_iff_nd : forall G a b,
  wf_fm G a -> wf_fm G b ->
  muPV_nd G [] (FmIff (FmOr a b) (FmNot (FmAnd (FmNot a) (FmNot b)))).
Proof.
  intros G a b Hwa Hwb; pose proof (wf_fm_wf_ctx _ _ Hwa) as Hctx.
  assert (Hwna : wf_fm G (FmNot a)) by (apply wf_fm_Not; exact Hwa).
  assert (Hwnb : wf_fm G (FmNot b)) by (apply wf_fm_Not; exact Hwb).
  assert (Hwand : wf_fm G (FmAnd (FmNot a) (FmNot b))) by (apply WF_And; auto).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Or; auto | apply ND_ImpI; [exact Hwand |]].
    set (D := [FmAnd (FmNot a) (FmNot b); FmOr a b]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact Hwand | constructor; [apply WF_Or; auto | constructor]]).
    assert (Hnab : muPV_nd G D (FmAnd (FmNot a) (FmNot b))) by (apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity] | |].
    + eapply ND_ImpE;
        [ apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical) G D a _ Hwa (ND_AndE1 _ _ _ _ _ _ Hnab))
        | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HD] | left; reflexivity] ].
    + eapply ND_ImpE;
        [ apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical) G D b _ Hwb (ND_AndE2 _ _ _ _ _ _ Hnab))
        | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HD] | left; reflexivity] ].
  - apply ND_ImpI; [apply wf_fm_Not; exact Hwand |].
    set (D := [FmNot (FmAnd (FmNot a) (FmNot b))]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [apply wf_fm_Not; exact Hwand | constructor]).
    apply (cl_by_contra_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G D (FmOr a b) HD (WF_Or G a b Hwa Hwb)).
    set (D1 := FmNot (FmOr a b) :: D).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not, WF_Or; auto | exact HD]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity] |].
    apply ND_AndI.
    + apply ND_ImpI; [exact Hwa |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HD1] | right; left; reflexivity]
        | apply ND_OrI1; [exact Hwb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HD1] | left; reflexivity]] ].
    + apply ND_ImpI; [exact Hwb |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HD1] | right; left; reflexivity]
        | apply ND_OrI2; [exact Hwa | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HD1] | left; reflexivity]] ].
Qed.

Lemma muPV_imp_to_or_iff_nd : forall G a b,
  wf_fm G a -> wf_fm G b ->
  muPV_nd G [] (FmIff (FmImp a b) (FmOr (FmNot a) b)).
Proof.
  intros G a b Hwa Hwb; pose proof (wf_fm_wf_ctx _ _ Hwa) as Hctx.
  assert (Hwna : wf_fm G (FmNot a)) by (apply wf_fm_Not; exact Hwa).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Imp; auto |].
    set (D := [FmImp a b]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [apply WF_Imp; auto | constructor]).
    eapply ND_OrE; [apply (ND_LEM Classical _ G D a eq_refl HD Hwa) | |].
    + apply ND_OrI2; [exact Hwna |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HD] | right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HD] | left; reflexivity] ].
    + apply ND_OrI1; [exact Hwb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | left; reflexivity]].
  - apply ND_ImpI; [apply WF_Or; auto | apply ND_ImpI; [exact Hwa |]].
    set (D := [a; FmOr (FmNot a) b]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact Hwa | constructor; [apply WF_Or; auto | constructor]]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity] | |].
    + apply ND_BotE; [exact Hwb |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | left; reflexivity]
        | apply ND_Hyp; [exact Hctx | constructor; [exact Hwna | exact HD] | right; left; reflexivity] ].
    + apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HD] | left; reflexivity].
Qed.

(** Full [\mu\mathsf{PV}] closure of [\hat{\Sigma}^\prec_i] and [\hat{\Pi}^\prec_i]
    under [\land, \lor] at every level [i >= 0]! *)
Lemma HatPH_and_or_muPV : forall i,
  (forall phi1 phi2 G,
     is_HatSigmaPrec i phi1 ->
     is_HatSigmaPrec i phi2 ->
     wf_fm G phi1 ->
     wf_fm G phi2 ->
     (exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmAnd phi1 phi2) q)) /\
     (exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmOr phi1 phi2) q))) /\
  (forall psi1 psi2 G,
     is_HatPiPrec i psi1 ->
     is_HatPiPrec i psi2 ->
     wf_fm G psi1 ->
     wf_fm G psi2 ->
     (exists q, is_HatPiPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmAnd psi1 psi2) q)) /\
     (exists q, is_HatPiPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmOr psi1 psi2) q))).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros p1 p2 G H1 H2 Hw1 Hw2.
    + apply (proj1 (is_HatPH_zero_iff p1)) in H1; apply (proj1 (is_HatPH_zero_iff p2)) in H2.
      split.
      * exists (FmAnd p1 p2); split; [apply HSP_Zero, D0_And; auto | split; [apply WF_And; auto |]].
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)),
              (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (WF_And G p1 p2 Hw1 Hw2)).
      * exists (FmOr p1 p2); split; [apply HSP_Zero, D0_Or; auto | split; [apply WF_Or; auto |]].
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)),
              (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (WF_Or G p1 p2 Hw1 Hw2)).
    + apply (proj2 (is_HatPH_zero_iff p1)) in H1; apply (proj2 (is_HatPH_zero_iff p2)) in H2.
      split.
      * exists (FmAnd p1 p2); split; [apply HPP_Zero, D0_And; auto | split; [apply WF_And; auto |]].
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)),
              (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (WF_And G p1 p2 Hw1 Hw2)).
      * exists (FmOr p1 p2); split; [apply HPP_Zero, D0_Or; auto | split; [apply WF_Or; auto |]].
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)),
              (cl_iff_refl_nd _ _ _ _ (Forall_nil _) (WF_Or G p1 p2 Hw1 Hw2)).
  - (* Depth-preserving [FmAnd] on [is_SigmaBlockN (is_HatPiPrec i)] *)
    assert (HSBN_and : forall n1 phi1,
      is_SigmaBlockN (is_HatPiPrec i) n1 phi1 ->
      forall n2 phi2 G,
        is_SigmaBlockN (is_HatPiPrec i) n2 phi2 ->
        wf_fm G phi1 -> wf_fm G phi2 ->
        exists q, is_SigmaBlockN (is_HatPiPrec i) (n1 + n2) q /\ wf_fm G q /\
                  muPV_prv G (FmIff (FmAnd phi1 phi2) q)).
    { intros n1 phi1 H1; induction H1 as [p1 Hp1 | n1' s1 t1 b1 _ IH1].
      - intros n2 phi2 G H2; revert p1 Hp1 G; induction H2 as [p2 Hp2 | n2' s2 t2 b2 _ IH2]; intros p1 Hp1 G Hw1 Hw2.
        + destruct (proj1 (IHP p1 p2 G Hp1 Hp2 Hw1 Hw2)) as [q [Hq [Hwq Hiff]]].
          exists q; exact (conj (SBN_Base _ _ Hq) (conj Hwq Hiff)).
        + destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hw2) as [tau2 [Hs2 [_ [Ht2 Hwb2]]]].
          pose proof (wf_fm_wf_ctx _ _ Hw1) as Hctx.
          destruct (IH2 (fm_shift p1) (proj2 is_HatPH_ren i p1 Hp1 S) (s2 :: G) (wf_fm_weaken G s2 p1 Hs2 Hw1) Hwb2) as [q [Hq [Hwq Hiff]]].
          exists (FmBExistsPrec s2 t2 q); split; [simpl; apply SBN_Step; exact Hq | split; [eapply wf_fm_BExistsPrec; eauto |]].
          apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
          assert (Hcomm : muPV_nd G [] (FmIff (FmAnd p1 (FmBExistsPrec s2 t2 b2)) (FmAnd (FmBExistsPrec s2 t2 b2) p1))).
          { apply ND_AndI;
              [ apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx | constructor; [apply WF_And; auto | constructor] | left; reflexivity])]
              | apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx | constructor; [apply WF_And; auto | constructor] | left; reflexivity])] ]. }
          assert (Hcomm_in : muPV_nd (s2 :: G) [] (FmIff (FmAnd b2 (fm_shift p1)) (FmAnd (fm_shift p1) b2))).
          { assert (Hctx1 : wf_ctx (s2 :: G) = true) by (apply wf_ctx_cons; auto).
            assert (Hwp1s : wf_fm (s2 :: G) (fm_shift p1)) by (apply wf_fm_weaken; auto).
            apply ND_AndI;
              [ apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_And; auto | constructor] | left; reflexivity])]
              | apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_And; auto | constructor] | left; reflexivity])] ]. }
          eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact Hcomm |].
          eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
            [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                       (muIPV_to_muPV _ _ (muIPV_bexists_prec_and_l G s2 tau2 t2 b2 p1 Hs2 Ht2 Hwb2 Hw1)))
            | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] s2 tau2 t2 _ q Hs2 Ht2 (Forall_nil _));
              eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
                [ exact Hcomm_in
                | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s2 :: G) _ Hiff) ] ].
      - intros n2 phi2 G H2 Hw1 Hw2.
        destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hw1) as [tau1 [Hs1 [_ [Ht1 Hwb1]]]].
        pose proof (wf_fm_wf_ctx _ _ Hw1) as Hctx.
        assert (H2_sh : is_SigmaBlockN (is_HatPiPrec i) n2 (fm_shift phi2))
          by (apply is_SigmaBlockN_ren; [intros p xi Hp; apply (proj2 is_HatPH_ren i p Hp xi) | exact H2]).
        destruct (IH1 n2 (fm_shift phi2) (s1 :: G) H2_sh Hwb1 (wf_fm_weaken G s1 phi2 Hs1 Hw2)) as [q [Hq [Hwq Hiff]]].
        exists (FmBExistsPrec s1 t1 q); split; [simpl; apply SBN_Step; exact Hq | split; [eapply wf_fm_BExistsPrec; eauto |]].
        apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
        eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                     (muIPV_to_muPV _ _ (muIPV_bexists_prec_and_l G s1 tau1 t1 b1 phi2 Hs1 Ht1 Hwb1 Hw2)))
          | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] s1 tau1 t1 _ q Hs1 Ht1 (Forall_nil _));
            exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s1 :: G) _ Hiff) ]. }
    (* Total-depth induction on [m >= n1 + n2] for [FmOr] on [is_SigmaBlockN (is_HatPiPrec i)] *)
    assert (Hor_comm_nd : forall G a b, wf_fm G a -> wf_fm G b -> muPV_nd G [] (FmIff (FmOr a b) (FmOr b a))).
    { intros G a b Hwa Hwb; pose proof (wf_fm_wf_ctx _ _ Hwa) as Hctx; apply ND_AndI;
        [ apply ND_ImpI; [apply WF_Or; auto | eapply ND_OrE; [apply ND_Hyp; [exact Hctx | constructor; [apply WF_Or; auto | constructor] | left; reflexivity] | apply ND_OrI2; [exact Hwb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity]] | apply ND_OrI1; [exact Hwa | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity]]]]
        | apply ND_ImpI; [apply WF_Or; auto | eapply ND_OrE; [apply ND_Hyp; [exact Hctx | constructor; [apply WF_Or; auto | constructor] | left; reflexivity] | apply ND_OrI2; [exact Hwa | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity]] | apply ND_OrI1; [exact Hwb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity]]]] ]. }
    assert (HSBN_or : forall m n1 n2 phi1 phi2 G,
      n1 + n2 <= m ->
      is_SigmaBlockN (is_HatPiPrec i) n1 phi1 ->
      is_SigmaBlockN (is_HatPiPrec i) n2 phi2 ->
      wf_fm G phi1 -> wf_fm G phi2 ->
      exists q, is_SigmaBlock (is_HatPiPrec i) q /\ wf_fm G q /\
                muPV_prv G (FmIff (FmOr phi1 phi2) q)).
    { induction m as [|m IHm]; intros n1 n2 phi1 phi2 G Hle H1 H2 Hw1 Hw2.
      - assert (En1 : n1 = 0) by lia; assert (En2 : n2 = 0) by lia; subst n1 n2.
        inversion H1 as [p1 Hp1 |]; subst; inversion H2 as [p2 Hp2 |]; subst.
        destruct (proj2 (IHP phi1 phi2 G Hp1 Hp2 Hw1 Hw2)) as [q [Hq [Hwq Hiff]]].
        exists q; exact (conj (SB_Base _ _ Hq) (conj Hwq Hiff)).
      - (* Helper when the left disjunct is a step [FmBExistsPrec s1 t1 b1] of depth [S n1'] with [n1' + n2 <= m] *)
        assert (Hstep_l : forall n1' s1 t1 b1 p2 n2',
          n1' + n2' <= m ->
          is_SigmaBlockN (is_HatPiPrec i) n1' b1 ->
          is_SigmaBlockN (is_HatPiPrec i) n2' p2 ->
          wf_fm G (FmBExistsPrec s1 t1 b1) ->
          wf_fm G p2 ->
          exists q, is_SigmaBlock (is_HatPiPrec i) q /\ wf_fm G q /\
                    muPV_prv G (FmIff (FmOr (FmBExistsPrec s1 t1 b1) p2) q)).
        { intros n1' s1 t1 b1 p2 n2' Hle' Hb1 Hp2 HwEx1 Hwp2.
          destruct (wf_fm_BExistsPrec_inv _ _ _ _ HwEx1) as [tau1 [Hs1 [_ [Ht1 Hwb1]]]].
          pose proof (wf_fm_wf_ctx _ _ HwEx1) as Hctx.
          destruct (is_inhabited s1) eqn:His1.
          - assert (Hctx1 : wf_ctx (s1 :: G) = true) by (apply wf_ctx_cons; auto).
            assert (HwPr1 : wf_fm (s1 :: G) (FmPrec (TmVar 0) (tm_shift t1)))
              by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
            assert (HPr0 : is_SigmaBlockN (is_HatPiPrec i) 0 (FmPrec (TmVar 0) (tm_shift t1)))
              by (apply SBN_Base, (proj2 (is_Delta0_in_HatPH i _ (is_Delta0_Prec _ _)))).
            destruct (HSBN_and 0 _ HPr0 n1' b1 (s1 :: G) Hb1 HwPr1 Hwb1) as [b1' [Hb1' [Hwb1' Hiff_b1]]].
            simpl in Hb1'.
            assert (Hp2_sh : is_SigmaBlockN (is_HatPiPrec i) n2' (fm_shift p2))
              by (apply is_SigmaBlockN_ren; [intros p xi Hp; apply (proj2 is_HatPH_ren i p Hp xi) | exact Hp2]).
            assert (Hwp2_sh : wf_fm (s1 :: G) (fm_shift p2)) by (apply wf_fm_weaken; auto).
            destruct (IHm n1' n2' b1' (fm_shift p2) (s1 :: G) Hle' Hb1' Hp2_sh Hwb1' Hwp2_sh) as [q' [Hq' [Hwq' Hiff_q']]].
            set (B := TmPair t1 (def_tm s1)).
            assert (HB : has_type G B (TyProd tau1 s1))
              by (apply T_Pair; [exact Ht1 | exact (has_type_def_tm_ctx G s1 Hctx Hs1 His1)]).
            exists (FmBExistsPrec s1 B q'); split; [apply SB_Step; exact Hq' | split; [eapply wf_fm_BExistsPrec; eauto |]].
            apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
            eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
              [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                         (muIPV_to_muPV _ _ (muIPV_bexists_prec_or_l_inh G s1 tau1 t1 b1 p2 Hs1 His1 Ht1 Hwb1 Hwp2)))
              | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] s1 (TyProd tau1 s1) B _ q' Hs1 HB (Forall_nil _));
                eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
                  [ apply (cl_or_cong_nd _ (muPV_axiom_wf Classical));
                      [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s1 :: G) _ Hiff_b1)
                      | exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwp2_sh) ]
                  | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s1 :: G) _ Hiff_q') ] ].
          - exists p2; split; [exact (is_SigmaBlockN_to_Block _ _ _ Hp2) | split; [exact Hwp2 |]].
            apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
            pose proof (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                          (muIPV_to_muPV _ _ (muIPV_bexists_prec_uninhabited_bot G s1 tau1 t1 b1 Hs1 His1 Ht1 Hwb1))) as Hbot.
            apply ND_AndI.
            + apply ND_ImpI; [apply WF_Or; auto |].
              eapply ND_OrE; [apply ND_Hyp; [exact Hctx | constructor; [apply WF_Or; auto | constructor] | left; reflexivity] | |].
              * apply ND_BotE; [exact Hwp2 |].
                eapply ND_ImpE;
                  [ apply ND_WeakHyp with (Delta1 := []); [constructor; [exact HwEx1 | constructor; [apply WF_Or; auto | constructor]] | intros _ [] | exact (ND_AndE1 _ _ _ _ _ _ Hbot)]
                  | apply ND_Hyp; [exact Hctx | constructor; [exact HwEx1 | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity] ].
              * apply ND_Hyp; [exact Hctx | constructor; [exact Hwp2 | constructor; [apply WF_Or; auto | constructor]] | left; reflexivity].
            + apply ND_ImpI; [exact Hwp2 | apply ND_OrI2; [exact HwEx1 | apply ND_Hyp; [exact Hctx | constructor; [exact Hwp2 | constructor] | left; reflexivity]]]. }
        inversion H1 as [p1 Hp1 | n1' s1 t1 b1 Hb1].
        + subst n1 p1.
          inversion H2 as [p2 Hp2 | n2' s2 t2 b2 Hb2].
          * subst n2 p2.
            destruct (proj2 (IHP phi1 phi2 G Hp1 Hp2 Hw1 Hw2)) as [q [Hq [Hwq Hiff]]].
            exists q; exact (conj (SB_Base _ _ Hq) (conj Hwq Hiff)).
          * subst n2 phi2.
            assert (Hle' : n2' + 0 <= m) by lia.
            destruct (Hstep_l n2' s2 t2 b2 phi1 0 Hle' Hb2 (SBN_Base _ _ Hp1) Hw2 Hw1) as [q [Hq [Hwq Hiff]]].
            pose proof (wf_fm_wf_ctx _ _ Hw1) as Hctx.
            exists q; split; [exact Hq | split; [exact Hwq |]].
            apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
            eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
              [ exact (Hor_comm_nd G phi1 (FmBExistsPrec s2 t2 b2) Hw1 Hw2)
              | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff) ].
        + subst n1 phi1.
          assert (Hle' : n1' + n2 <= m) by lia.
          exact (Hstep_l n1' s1 t1 b1 phi2 n2 Hle' Hb1 H2 Hw1 Hw2). }
    assert (HSig : forall phi1 phi2 G,
      is_HatSigmaPrec (S i) phi1 -> is_HatSigmaPrec (S i) phi2 ->
      wf_fm G phi1 -> wf_fm G phi2 ->
      (exists q, is_HatSigmaPrec (S i) q /\ wf_fm G q /\ muPV_prv G (FmIff (FmAnd phi1 phi2) q)) /\
      (exists q, is_HatSigmaPrec (S i) q /\ wf_fm G q /\ muPV_prv G (FmIff (FmOr phi1 phi2) q))).
    { intros phi1 phi2 G H1 H2 Hw1 Hw2.
      apply (proj1 (is_HatPH_succ_iff_Block i phi1)) in H1;
      apply (proj1 (is_HatPH_succ_iff_Block i phi2)) in H2.
      destruct (is_SigmaBlock_to_BlockN _ _ H1) as [n1 Hn1].
      destruct (is_SigmaBlock_to_BlockN _ _ H2) as [n2 Hn2].
      split.
      - destruct (HSBN_and n1 phi1 Hn1 n2 phi2 G Hn2 Hw1 Hw2) as [q [Hq [Hwq Hiff]]].
        exists q; split;
          [ apply (proj2 (proj1 (is_HatPH_succ_iff_Block i q))), (is_SigmaBlockN_to_Block _ _ _ Hq)
          | exact (conj Hwq Hiff) ].
      - destruct (HSBN_or (n1 + n2) n1 n2 phi1 phi2 G (Nat.le_refl _) Hn1 Hn2 Hw1 Hw2) as [q [Hq [Hwq Hiff]]].
        exists q; split;
          [ apply (proj2 (proj1 (is_HatPH_succ_iff_Block i q))); exact Hq
          | exact (conj Hwq Hiff) ]. }
    split; [exact HSig |].
    (* Dual [is_HatPiPrec (S i)] closure via De Morgan + [HatPH_neg_muPV (S i)] + [HSig]! *)
    intros psi1 psi2 G H1 H2 Hw1 Hw2.
    pose proof (wf_fm_wf_ctx _ _ Hw1) as Hctx.
    destruct (proj2 (HatPH_neg_muPV (S i)) psi1 G H1 Hw1) as [phi1 [Hphi1 [Hwphi1 Hiff1]]].
    destruct (proj2 (HatPH_neg_muPV (S i)) psi2 G H2 Hw2) as [phi2 [Hphi2 [Hwphi2 Hiff2]]].
    destruct (HSig phi1 phi2 G Hphi1 Hphi2 Hwphi1 Hwphi2) as [[q_and [Hq_and [Hwq_and Hiff_and]]]
                                                              [q_or  [Hq_or  [Hwq_or  Hiff_or]]]].
    split.
    + (* psi1 /\ psi2 <-> ~(~psi1 \/ ~psi2) <-> ~(phi1 \/ phi2) <-> ~q_or <-> q *)
      destruct (proj1 (HatPH_neg_muPV (S i)) q_or G Hq_or Hwq_or) as [q [Hq [Hwq Hiff_q]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ exact (muPV_demorgan_and_iff_nd G psi1 psi2 Hw1 Hw2) |].
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
          apply (cl_or_cong_nd _ (muPV_axiom_wf Classical));
            [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff2) ] |].
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
          exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_or)
        | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_q) ].
    + (* psi1 \/ psi2 <-> ~(~psi1 /\ ~psi2) <-> ~(phi1 /\ phi2) <-> ~q_and <-> q *)
      destruct (proj1 (HatPH_neg_muPV (S i)) q_and G Hq_and Hwq_and) as [q [Hq [Hwq Hiff_q]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ exact (muPV_demorgan_or_iff_nd G psi1 psi2 Hw1 Hw2) |].
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
          apply (cl_and_cong_nd _ (muPV_axiom_wf Classical));
            [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff2) ] |].
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
          exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_and)
        | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_q) ].
Qed.

(** Implication closure of [\hat{\Sigma}^\prec_i] and [\hat{\Pi}^\prec_i] in [\mu\mathsf{PV}]:
    [(\psi \to \varphi) \in \hat{\Sigma}^\prec_i] when [\psi \in \hat{\Pi}^\prec_i, \varphi \in \hat{\Sigma}^\prec_i],
    and [(\varphi \to \psi) \in \hat{\Pi}^\prec_i] when [\varphi \in \hat{\Sigma}^\prec_i, \psi \in \hat{\Pi}^\prec_i]. *)
Lemma HatPH_imp_muPV : forall i,
  (forall psi phi G,
     is_HatPiPrec i psi ->
     is_HatSigmaPrec i phi ->
     wf_fm G psi ->
     wf_fm G phi ->
     exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmImp psi phi) q)) /\
  (forall phi psi G,
     is_HatSigmaPrec i phi ->
     is_HatPiPrec i psi ->
     wf_fm G phi ->
     wf_fm G psi ->
     exists q, is_HatPiPrec i q /\ wf_fm G q /\ muPV_prv G (FmIff (FmImp phi psi) q)).
Proof.
  intro i; split.
  - intros psi phi G Hpsi Hphi Hwpsi Hwphi.
    pose proof (wf_fm_wf_ctx _ _ Hwpsi) as Hctx.
    destruct (proj2 (HatPH_neg_muPV i) psi G Hpsi Hwpsi) as [npsi [Hnpsi [Hwnpsi Hiff_n]]].
    destruct (proj2 (proj1 (HatPH_and_or_muPV i) npsi phi G Hnpsi Hphi Hwnpsi Hwphi)) as [q [Hq [Hwq Hiff_q]]].
    exists q; split; [exact Hq | split; [exact Hwq |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ exact (muPV_imp_to_or_iff_nd G psi phi Hwpsi Hwphi) |].
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ apply (cl_or_cong_nd _ (muPV_axiom_wf Classical));
          [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_n)
          | exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwphi) ]
      | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_q) ].
  - intros phi psi G Hphi Hpsi Hwphi Hwpsi.
    pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx.
    destruct (proj1 (HatPH_neg_muPV i) phi G Hphi Hwphi) as [nphi [Hnphi [Hwnphi Hiff_n]]].
    destruct (proj2 (proj2 (HatPH_and_or_muPV i) nphi psi G Hnphi Hpsi Hwnphi Hwpsi)) as [q [Hq [Hwq Hiff_q]]].
    exists q; split; [exact Hq | split; [exact Hwq |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ exact (muPV_imp_to_or_iff_nd G phi psi Hwphi Hwpsi) |].
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ apply (cl_or_cong_nd _ (muPV_axiom_wf Classical));
          [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_n)
          | exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwpsi) ]
      | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_q) ].
Qed.

(** Sharp universal quantification on [\hat{\Pi}^\prec_i] and sharp existential quantification
    on [\hat{\Sigma}^\prec_i] stay in [\hat{\Pi}^\prec_i] / [\hat{\Sigma}^\prec_i] ALREADY in [\mu\mathsf{PV}]
    at EVERY level [i >= 0] (via [x \sqsubseteq s \to x \preceq s])! *)
Lemma muIPV_bforall_sub_to_prec : forall G rho eta s psi,
  is_closed rho = true ->
  has_type G s eta ->
  wf_fm (rho :: G) psi ->
  muIPV_prv G (FmIff (FmBForallSub rho eta s psi)
                     (FmBForallPrec rho s (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi))).
Proof.
  intros G rho eta s psi Hrho Hs Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hv0 : has_type (rho :: G) (TmVar 0) rho) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hs1 : has_type (rho :: G) (tm_shift s) eta) by (eapply has_type_weaken; eauto).
  assert (HwSub : wf_fm (rho :: G) (FmSub rho eta (TmVar 0) (tm_shift s))) by (apply WF_Sub; auto).
  assert (HwPr : wf_fm (rho :: G) (FmPrec (TmVar 0) (tm_shift s))) by (eapply wf_fm_Prec; eauto).
  assert (HwL : wf_fm G (FmBForallSub rho eta s psi)) by (apply WF_Forall; [exact Hrho | apply WF_Imp; auto]).
  assert (HwR : wf_fm G (FmBForallPrec rho s (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi)))
    by (eapply wf_fm_BForallPrec; [exact Hrho | exact Hs | apply WF_Imp; auto]).
  apply ipv_to_prv; apply ND_AndI.
  - apply ND_ImpI; [exact HwL |].
    set (D0 := [FmBForallSub rho eta s psi]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwL | constructor]).
    apply ND_ForallI; [exact Hrho | exact Hctx | exact HD0 |].
    apply ND_ImpI; [exact HwPr | apply ND_ImpI; [exact HwSub |]].
    set (D1 := FmSub rho eta (TmVar 0) (tm_shift s) :: FmPrec (TmVar 0) (tm_shift s) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (rho :: G)) D1)
      by (constructor; [exact HwSub | constructor; [exact HwPr | apply Forall_map_fm_shift; auto]]).
    assert (Hfa : muIPV_nd (rho :: G) D1 (FmForall rho (fm_ren (up_ren S) (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hv0 Hfa) as Hinst.
    rewrite fm_subst0_Var0_up_ren_S in Hinst.
    eapply ND_ImpE; [exact Hinst | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]].
  - apply ND_ImpI; [exact HwR |].
    set (D0 := [FmBForallPrec rho s (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwR | constructor]).
    apply ND_ForallI; [exact Hrho | exact Hctx | exact HD0 |].
    apply ND_ImpI; [exact HwSub |].
    set (D1 := FmSub rho eta (TmVar 0) (tm_shift s) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (rho :: G)) D1)
      by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
    assert (Hsub : muIPV_nd (rho :: G) D1 (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hfa : muIPV_nd (rho :: G) D1 (FmForall rho (fm_ren (up_ren S) (FmImp (FmPrec (TmVar 0) (tm_shift s)) (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi)))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hv0 Hfa) as Hinst.
    rewrite fm_subst0_Var0_up_ren_S in Hinst.
    exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hinst (ipv_norm_mono _ _ _ _ _ _ Hsub)) Hsub).
Qed.

Lemma HatPi_bforall_sub_muPV : forall i rho eta s psi G,
  is_closed rho = true ->
  has_type G s eta ->
  is_HatPiPrec i psi ->
  wf_fm (rho :: G) psi ->
  exists q, is_HatPiPrec i q /\ wf_fm G q /\
            muPV_prv G (FmIff (FmBForallSub rho eta s psi) q).
Proof.
  intros [|i'] rho eta s psi G Hrho Hs Hpsi Hwpsi.
  - apply (proj2 (is_HatPH_zero_iff psi)) in Hpsi.
    assert (Hw : wf_fm G (FmBForallSub rho eta s psi))
      by (apply WF_Forall; [exact Hrho | apply WF_Imp; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; [exact Hrho | eapply has_type_wf_ctx; exact Hs] | reflexivity] | eapply has_type_weaken; eauto] | exact Hwpsi]]).
    exists (FmBForallSub rho eta s psi); split; [apply HPP_Zero, D0_BForallSub; exact Hpsi | split; [exact Hw |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)),
          (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hw).
  - pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HwSub : wf_fm (rho :: G) (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
    assert (HSub_sig : is_HatSigmaPrec (S i') (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply (proj1 (is_Delta0_in_HatPH (S i') _ (D0_Sub _ _ _ _)))).
    destruct (proj2 (HatPH_imp_muPV (S i')) _ psi (rho :: G) HSub_sig Hpsi HwSub Hwpsi) as [q' [Hq' [Hwq' Hiff']]].
    exists (FmBForallPrec rho s q'); split; [apply HPP_Step; exact Hq' | split; [eapply wf_fm_BForallPrec; eauto |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                 (muIPV_to_muPV _ _ (muIPV_bforall_sub_to_prec G rho eta s psi Hrho Hs Hwpsi)))
      | apply (cl_bforall_prec_cong_nd _ (muPV_axiom_wf Classical) G [] rho eta s _ q' Hrho Hs (Forall_nil _));
        exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (rho :: G) _ Hiff') ].
Qed.

Lemma muPV_not_bforall_sub_iff_nd : forall G rho eta s psi,
  is_closed rho = true ->
  has_type G s eta ->
  wf_fm (rho :: G) psi ->
  muPV_nd G [] (FmIff (FmNot (FmBForallSub rho eta s psi))
                      (FmBExistsSub rho eta s (FmNot psi))).
Proof.
  intros G rho eta s psi Hrho Hs Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hv0 : has_type (rho :: G) (TmVar 0) rho) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (HwSub : wf_fm (rho :: G) (FmSub rho eta (TmVar 0) (tm_shift s)))
    by (apply WF_Sub; [exact Hv0 | eapply has_type_weaken; eauto]).
  assert (HwFa : wf_fm G (FmBForallSub rho eta s psi)) by (apply WF_Forall; [exact Hrho | apply WF_Imp; auto]).
  assert (HwEx : wf_fm G (FmBExistsSub rho eta s (FmNot psi)))
    by (apply WF_Exists; [exact Hrho | apply WF_And; [exact HwSub | apply wf_fm_Not; exact Hwpsi]]).
  assert (HwUp : wf_fm (rho :: rho :: G) (fm_ren (up_ren S) (FmAnd (FmSub rho eta (TmVar 0) (tm_shift s)) (FmNot psi)))).
  { apply (wf_fm_ren (rho :: G) (rho :: rho :: G) (up_ren S) _ (WF_And _ _ _ HwSub (wf_fm_Not _ _ Hwpsi)));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  apply ND_AndI.
  - apply ND_ImpI; [apply wf_fm_Not; exact HwFa |].
    set (D0 := [FmNot (FmBForallSub rho eta s psi)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply wf_fm_Not; exact HwFa | constructor]).
    apply (cl_by_contra_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) G D0 _ HD0 HwEx).
    set (D1 := FmNot (FmBExistsSub rho eta s (FmNot psi)) :: D0).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwEx | exact HD0]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity] |].
    apply ND_ForallI; [exact Hrho | exact Hctx | exact HD1 |].
    apply ND_ImpI; [exact HwSub |].
    set (D2 := FmSub rho eta (TmVar 0) (tm_shift s) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (rho :: G)) D2) by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
    apply (cl_by_contra_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (rho :: G) D2 psi HD2 Hwpsi).
    set (D3 := FmNot psi :: D2).
    assert (HD3 : Forall (wf_fm (rho :: G)) D3) by (constructor; [apply wf_fm_Not; exact Hwpsi | exact HD2]).
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx1 | exact HD3 | right; right; left; reflexivity]
      | change (muPV_nd (rho :: G) D3 (FmExists rho (fm_ren (up_ren S) (FmAnd (FmSub rho eta (TmVar 0) (tm_shift s)) (FmNot psi)))));
        apply ND_ExistsI with (t := TmVar 0); [exact HwUp | exact Hv0 |];
        rewrite fm_subst0_Var0_up_ren_S;
        apply ND_AndI;
          [ apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]
          | apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity] ] ].
  - apply ND_ImpI; [exact HwEx | apply ND_ImpI; [exact HwFa |]].
    set (D0 := [FmBForallSub rho eta s psi; FmBExistsSub rho eta s (FmNot psi)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwFa | constructor; [exact HwEx | constructor]]).
    eapply ND_ExistsE; [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD0 | right; left; reflexivity] |].
    cbn [map].
    set (D1 := FmAnd (FmSub rho eta (TmVar 0) (tm_shift s)) (FmNot psi) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (rho :: G)) D1)
      by (constructor; [apply WF_And; [exact HwSub | apply wf_fm_Not; exact Hwpsi] | apply Forall_map_fm_shift; auto]).
    assert (Hh : muPV_nd (rho :: G) D1 (FmAnd (FmSub rho eta (TmVar 0) (tm_shift s)) (FmNot psi)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hfa : muPV_nd (rho :: G) D1 (FmForall rho (fm_ren (up_ren S) (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) psi))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hv0 Hfa) as Hinst.
    rewrite fm_subst0_Var0_up_ren_S in Hinst.
    exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh) (ND_ImpE _ _ _ _ _ _ Hinst (ND_AndE1 _ _ _ _ _ _ Hh))).
Qed.

Lemma HatSigma_bexists_sub_muPV : forall i rho eta s phi G,
  is_closed rho = true ->
  has_type G s eta ->
  is_HatSigmaPrec i phi ->
  wf_fm (rho :: G) phi ->
  exists q, is_HatSigmaPrec i q /\ wf_fm G q /\
            muPV_prv G (FmIff (FmBExistsSub rho eta s phi) q).
Proof.
  intros i rho eta s phi G Hrho Hs Hphi Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
  destruct (proj1 (HatPH_neg_muPV i) phi (rho :: G) Hphi Hwphi) as [psi [Hpsi [Hwpsi Hiff_psi]]].
  destruct (HatPi_bforall_sub_muPV i rho eta s psi G Hrho Hs Hpsi Hwpsi) as [q_pi [Hq_pi [Hwq_pi Hiff_pi]]].
  destruct (proj2 (HatPH_neg_muPV i) q_pi G Hq_pi Hwq_pi) as [q [Hq [Hwq Hiff_q]]].
  exists q; split; [exact Hq | split; [exact Hwq |]].
  apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
  assert (Hsub_cong : muPV_nd G [] (FmIff (FmBExistsSub rho eta s phi) (FmBExistsSub rho eta s (FmNot (FmNot phi))))).
  { apply (cl_bexists_sub_cong_nd _ (muPV_axiom_wf Classical) G [] rho eta s phi (FmNot (FmNot phi)) Hrho Hs (Forall_nil _)).
    exact (cl_iff_sym_nd _ _ _ _ _ (muPV_dne_iff_nd (rho :: G) phi Hwphi)). }
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact Hsub_cong |].
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
    [ exact (cl_iff_sym_nd _ _ _ _ _ (muPV_not_bforall_sub_iff_nd G rho eta s (FmNot phi) Hrho Hs (wf_fm_Not _ _ Hwphi))) |].
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
    [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
      apply (cl_bforall_sub_cong_nd _ (muPV_axiom_wf Classical) G [] rho eta s (FmNot phi) psi Hrho Hs (Forall_nil _));
      exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (rho :: G) _ Hiff_psi) |].
  eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
    [ apply (cl_not_cong_nd _ (muPV_axiom_wf Classical));
      exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_pi)
    | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _ Hiff_q) ].
Qed.


(* ========================================================================= *)
(** ** Section 7.2.E: Proposition 7.5(a)-(b) — Coding-Free Bounded Collection
       ([\Sigma^\prec_i\text{-}\mathsf{BB}]) and Strict Prenex Normal Form *)
(* ========================================================================= *)

(** Native association-list norm bounds (Proposition 7.5, eqs. 1025 and 1036):
    [B_\ell(s, t) := \underline{3} \oplus (\mathsf{len}_\rho(\ell) \otimes (\underline{4} \oplus \|s\|_\eta \oplus \|t\|_\tau))]
    [B(s, t)      := \underline{3} \oplus (\|s\|_\eta \otimes (\underline{4} \oplus \|s\|_\eta \oplus \|t\|_\tau))]. *)
Definition B_assoc_list (rho : ty) (ell s t : tm) : tm :=
  TmAdd (nat_tally 3)
        (TmMul (TmListLen rho ell)
               (TmAdd (nat_tally 4) (TmAdd (TmNorm s) (TmNorm t)))).

Definition B_assoc_bound (s t : tm) : tm :=
  TmAdd (nat_tally 3)
        (TmMul (TmNorm s)
               (TmAdd (nat_tally 4) (TmAdd (TmNorm s) (TmNorm t)))).

Lemma has_type_B_assoc_list : forall rho eta tau G ell s t,
  is_closed rho = true ->
  has_type G ell (TyList rho) ->
  has_type G s eta ->
  has_type G t tau ->
  has_type G (B_assoc_list rho ell s t) TyN1.
Proof.
  intros rho eta tau G ell s t Hrho Hell Hs Ht.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  unfold B_assoc_list.
  apply T_Add; [apply has_type_nat_tally; exact Hctx |].
  apply T_Mul; [apply has_type_ListLen; auto |].
  apply T_Add; [apply has_type_nat_tally; exact Hctx |].
  apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht].
Qed.

Lemma has_type_B_assoc_bound : forall eta tau G s t,
  has_type G s eta ->
  has_type G t tau ->
  has_type G (B_assoc_bound s t) TyN1.
Proof.
  intros eta tau G s t Hs Ht.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  unfold B_assoc_bound.
  apply T_Add; [apply has_type_nat_tally; exact Hctx |].
  apply T_Mul; [eapply T_Norm; exact Hs |].
  apply T_Add; [apply has_type_nat_tally; exact Hctx |].
  apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht].
Qed.

Lemma tm_ren_B_assoc_list : forall xi rho ell s t,
  tm_ren xi (B_assoc_list rho ell s t) =
  B_assoc_list rho (tm_ren xi ell) (tm_ren xi s) (tm_ren xi t).
Proof.
  intros xi rho ell s t; unfold B_assoc_list; cbn [tm_ren];
    rewrite !tm_ren_nat_tally, !tm_ren_ListLen; reflexivity.
Qed.

Lemma tm_subst_B_assoc_list : forall sub rho ell s t,
  tm_subst sub (B_assoc_list rho ell s t) =
  B_assoc_list rho (tm_subst sub ell) (tm_subst sub s) (tm_subst sub t).
Proof.
  intros sub rho ell s t; unfold B_assoc_list; cbn [tm_subst];
    rewrite !tm_subst_nat_tally, !tm_subst_ListLen; reflexivity.
Qed.

Lemma tm_ren_B_assoc_bound : forall xi s t,
  tm_ren xi (B_assoc_bound s t) = B_assoc_bound (tm_ren xi s) (tm_ren xi t).
Proof.
  intros xi s t; unfold B_assoc_bound; cbn [tm_ren];
    rewrite !tm_ren_nat_tally; reflexivity.
Qed.

Lemma tm_subst_B_assoc_bound : forall sub s t,
  tm_subst sub (B_assoc_bound s t) = B_assoc_bound (tm_subst sub s) (tm_subst sub t).
Proof.
  intros sub s t; unfold B_assoc_bound; cbn [tm_subst];
    rewrite !tm_subst_nat_tally; reflexivity.
Qed.

(** Base norm bound: [\|\varepsilon_{\rho \times \sigma}\| = \underline{3} \sqsubseteq B_{\varepsilon_\rho}(s, t)]. *)
Lemma B_assoc_list_nil_norm_le_nd : forall rho sigma eta tau G Delta s t,
  is_closed rho = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G s eta ->
  has_type G t tau ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmNorm (TmNil (TyProd rho sigma)))
                     (B_assoc_list rho (TmNil rho) s t)).
Proof.
  intros rho sigma eta tau G Delta s t Hrho Hsig HDel Hs Ht.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (HcP : is_closed (TyProd rho sigma) = true) by (apply is_closed_Prod; auto).
  pose proof (norm_Nil_3_nd (TyProd rho sigma) G Delta HcP Hctx HDel) as Hnil3.
  unfold B_assoc_list.
  set (M := TmAdd (nat_tally 4) (TmAdd (TmNorm s) (TmNorm t))).
  assert (HM : has_type G M TyN1)
    by (apply T_Add; [apply has_type_nat_tally; exact Hctx | apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht]]).
  assert (HL0 : has_type G (TmListLen rho (TmNil rho)) TyN1)
    by (apply has_type_ListLen, has_type_Nil; auto).
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnil3 |].
  apply ipv_le_add_r_nd; [exact HDel | apply has_type_nat_tally; exact Hctx | apply T_Mul; [exact HL0 | exact HM]].
Qed.

(** Monotonicity of [B_\ell(s, t)] under [z_0 :: \ell']:
    [B_{\ell'}(s, t) \sqsubseteq B_{z_0 :: \ell'}(s, t)]. *)
Lemma B_assoc_list_cons_mono_nd : forall rho eta tau G Delta z0 ell' s t,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G z0 rho ->
  has_type G ell' (TyList rho) ->
  has_type G s eta ->
  has_type G t tau ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (B_assoc_list rho ell' s t)
                     (B_assoc_list rho (TmCons rho z0 ell') s t)).
Proof.
  intros rho eta tau G Delta z0 ell' s t Hrho HDel Hz0 Hell' Hs Ht.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  unfold B_assoc_list.
  set (K3 := nat_tally 3).
  set (M := TmAdd (nat_tally 4) (TmAdd (TmNorm s) (TmNorm t))).
  assert (HK3 : has_type G K3 TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (HM : has_type G M TyN1)
    by (apply T_Add; [apply has_type_nat_tally; exact Hctx | apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht]]).
  assert (HL' : has_type G (TmListLen rho ell') TyN1) by (apply has_type_ListLen; auto).
  pose proof (list_len_cons_nd G Delta rho z0 ell' HDel Hz0 Hell') as Hlc.
  apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | exact HK3] |].
  apply ipv_mul_le_mono_nd; [| apply sub_refl_nd; [reflexivity | exact HDel | exact HM]].
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hlc | apply n_sub_succ_n_nd; [exact HDel | exact HL']].
Qed.

(** Step norm bound: if [\|z_0\| \sqsubseteq \|s\|], [\|y_0\| \sqsubseteq \|t\|], and
    [\|L'\| \sqsubseteq B_{\ell'}(s, t)], then
    [\|\langle z_0, y_0\rangle :: L'\| \sqsubseteq B_{z_0 :: \ell'}(s, t)]. *)
Lemma B_assoc_list_cons_pair_norm_le_nd : forall rho sigma eta tau G Delta z0 y0 L' ell' s t,
  is_closed rho = true ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z0 rho ->
  has_type G y0 sigma ->
  has_type G L' (TyList (TyProd rho sigma)) ->
  has_type G ell' (TyList rho) ->
  has_type G s eta ->
  has_type G t tau ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm z0) (TmNorm s)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm y0) (TmNorm t)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm L') (B_assoc_list rho ell' s t)) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (TmCons (TyProd rho sigma) (TmPair z0 y0) L'))
      (B_assoc_list rho (TmCons rho z0 ell') s t)).
Proof.
  intros rho sigma eta tau G Delta z0 y0 L' ell' s t Hrho Hsig HDel Hz0 Hy0 HL' Hell' Hs Ht Hz_s Hy_t HL'_B.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (P := TyProd rho sigma).
  assert (Hp0 : has_type G (TmPair z0 y0) P) by (apply T_Pair; auto).
  (* 1. ||<z0, y0> :: L'|| = 4 + (||z0|| + ||y0||) + ||L'|| *)
  pose proof (norm_Cons_eq_nd G Delta P (TmPair z0 y0) L' HDel Hp0 HL') as Hnc.
  assert (Hnp : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair z0 y0)) (TmSucc (TmAdd (TmNorm z0) (TmNorm y0)))))
    by (apply ND_Ax; [exact HDel | exact (Ax_N2_Pair Intuitionistic G rho sigma z0 y0 Hz0 Hy0)]).
  assert (Hzy : has_type G (TmAdd (TmNorm z0) (TmNorm y0)) TyN1)
    by (apply T_Add; [eapply T_Norm; exact Hz0 | eapply T_Norm; exact Hy0]).
  assert (HnL' : has_type G (TmNorm L') TyN1) by (eapply T_Norm; exact HL').
  assert (Hf_add_r : has_type (TyN1 :: G) (TmSucc (TmSucc (TmSucc (TmAdd (TmVar 0) (tm_shift (TmNorm L')))))) TyN1)
    by (repeat apply has_type_Succ; apply T_Add; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_add_r Hnp) as Hnc2;
    unfold tm_subst0 in Hnc2; simpl in Hnc2; rewrite !tm_subst_scons_shift in Hnc2.
  assert (Hsucc_l : muIPV_nd G Delta
    (FmEq TyN1 (TmAdd (TmSucc (TmAdd (TmNorm z0) (TmNorm y0))) (TmNorm L'))
               (TmSucc (TmAdd (TmAdd (TmNorm z0) (TmNorm y0)) (TmNorm L')))))
    by (apply ND_Ax; [exact HDel | exact (Ax_N1_AddSucc Intuitionistic G _ _ Hzy HnL')]).
  assert (Hf_sss : has_type (TyN1 :: G) (TmSucc (TmSucc (TmSucc (TmVar 0)))) TyN1)
    by (repeat apply has_type_Succ; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 _ _ _ Hf_sss Hsucc_l) as Hnc3;
    unfold tm_subst0 in Hnc3; simpl in Hnc3.
  pose proof (add_nat_tally_l_nd 4 G Delta (TmAdd (TmAdd (TmNorm z0) (TmNorm y0)) (TmNorm L'))
                HDel (T_Add _ _ _ Hzy HnL')) as H4_l; simpl in H4_l.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 4) (TmAdd (TmNorm z0) (TmNorm y0)) (TmNorm L') _
                HDel (has_type_nat_tally 4 G Hctx) Hzy HnL' add_assoc_prv) as Ha_lhs;
    cbn [fm_subst tm_subst scons] in Ha_lhs.
  assert (Hlhs_eq : muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmCons P (TmPair z0 y0) L'))
               (TmAdd (TmAdd (nat_tally 4) (TmAdd (TmNorm z0) (TmNorm y0))) (TmNorm L')))).
  { eapply ipv_eq_trans; [exact Hnc |].
    eapply ipv_eq_trans; [exact Hnc2 |].
    eapply ipv_eq_trans; [exact Hnc3 |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact H4_l | apply ipv_eq_sym; exact Ha_lhs]. }
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlhs_eq |].
  (* 2. Rewrite RHS: B_{z0 :: ell'}(s,t) = (4 + (||s|| + ||t||)) + B_{ell'}(s,t) *)
  unfold B_assoc_list in HL'_B |- *.
  set (K3 := nat_tally 3); set (K4 := nat_tally 4).
  set (M := TmAdd K4 (TmAdd (TmNorm s) (TmNorm t))).
  set (Len := TmListLen rho ell').
  assert (HK3 : has_type G K3 TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (HK4 : has_type G K4 TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (HM  : has_type G M TyN1)
    by (apply T_Add; [exact HK4 | apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht]]).
  assert (HLen : has_type G Len TyN1) by (apply has_type_ListLen; auto).
  pose proof (list_len_cons_nd G Delta rho z0 ell' HDel Hz0 Hell') as Hlc; fold Len in Hlc.
  pose proof (ipv_mul_cong_nd G Delta _ _ M M Hlc (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HDel HM)) as Hml1.
  assert (HsuccL_M : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc Len) M) (TmAdd M (TmMul Len M))))
    by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulSucc Intuitionistic G Len M HLen HM)]).
  pose proof (ipv_add_cong_nd G Delta K3 K3 _ _
                (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HDel HK3)
                (ipv_eq_trans _ _ _ _ _ _ Hml1 HsuccL_M)) as Hrhs1.
  assert (Hswap : muIPV_nd G Delta
    (FmEq TyN1 (TmAdd K3 (TmAdd M (TmMul Len M)))
               (TmAdd M (TmAdd K3 (TmMul Len M))))).
  { pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 K3 M (TmMul Len M) _ HDel HK3 HM (T_Mul _ _ _ HLen HM) add_assoc_prv) as Ha1;
      cbn [fm_subst tm_subst scons] in Ha1.
    pose proof (ipv_inst2 G Delta TyN1 TyN1 K3 M _ HDel HK3 HM add_comm_prv) as Hcm;
      cbn [fm_subst tm_subst scons] in Hcm.
    pose proof (ipv_add_cong_nd G Delta _ _ (TmMul Len M) (TmMul Len M) Hcm
                  (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HDel (T_Mul _ _ _ HLen HM))) as Ha2.
    pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 M K3 (TmMul Len M) _ HDel HM HK3 (T_Mul _ _ _ HLen HM) add_assoc_prv) as Ha3;
      cbn [fm_subst tm_subst scons] in Ha3.
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 | eapply ipv_eq_trans; [exact Ha2 | exact Ha3]]. }
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hrhs1 | exact Hswap] |].
  (* 3. Monotonicity: (4 + (||z0|| + ||y0||)) + ||L'|| <= M + (3 + Len * M) *)
  apply ipv_add_le_mono_nd; [| exact HL'_B].
  apply ipv_add_le_mono_nd;
    [ apply sub_refl_nd; [reflexivity | exact HDel | exact HK4]
    | apply ipv_add_le_mono_nd; [exact Hz_s | exact Hy_t] ].
Qed.

(** Full-enumeration bound: [B_{\mathsf{subs}_{\rho,\eta}(s)}(s, t) \sqsubseteq B(s, t)]. *)
Lemma B_assoc_list_subs_le_bound_nd : forall rho eta tau G Delta s t,
  is_closed rho = true ->
  is_closed eta = true ->
  Forall (wf_fm G) Delta ->
  has_type G s eta ->
  has_type G t tau ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (B_assoc_list rho (subs_list_ap rho eta s) s t)
                     (B_assoc_bound s t)).
Proof.
  intros rho eta tau G Delta s t Hrho Heta HDel Hs Ht.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  unfold B_assoc_list, B_assoc_bound.
  apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] |].
  apply ipv_mul_le_mono_nd;
    [ exact (subs_list_len_le_nd rho eta G Delta s Hrho Heta HDel Hs)
    | apply sub_refl_nd; [reflexivity | exact HDel | apply T_Add; [apply has_type_nat_tally; exact Hctx | apply T_Add; [eapply T_Norm; exact Hs | eapply T_Norm; exact Ht]]] ].
Qed.

(** Membership inversion on [z_0 :: \ell'] in [\mu\mathsf{IPV}]. *)
Lemma memList_cons_true_iff_nd : forall rho G Delta z z0 ell',
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G z rho ->
  has_type G z0 rho ->
  has_type G ell' (TyList rho) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList rho z (TmCons rho z0 ell')) TmTrue)
           (FmOr (FmEq rho z z0) (FmEq TyTwo (TmMemList rho z ell') TmTrue))).
Proof.
  intros rho G Delta z z0 ell' Hrho HDel Hz Hz0 Hell'.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  pose proof (memList_cons_nd rho G Delta z z0 ell' Hrho HDel Hz Hz0 Hell') as Hmc.
  assert (Heqb : has_type G (eq_tm rho z z0) TyTwo) by (apply (has_type_eq_tm rho); auto).
  assert (Hmemb : has_type G (TmMemList rho z ell') TyTwo) by (apply has_type_MemList; auto).
  assert (Hmc_iff : muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList rho z (TmCons rho z0 ell')) TmTrue)
           (FmEq TyTwo (TmOrB (eq_tm rho z z0) (TmMemList rho z ell')) TmTrue))).
  { assert (Hf : wf_fm (TyTwo :: G) (FmEq TyTwo (TmVar 0) TmTrue))
      by (apply WF_Eq; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_True; apply wf_ctx_cons; auto]).
    apply ND_AndI.
    - apply ND_ImpI; [apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; auto] |].
      set (D1 := FmEq TyTwo (TmMemList rho z (TmCons rho z0 ell')) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; auto] | exact HDel]).
      change (muIPV_nd G D1 (fm_subst0 (TmOrB (eq_tm rho z z0) (TmMemList rho z ell')) (FmEq TyTwo (TmVar 0) TmTrue))).
      eapply ND_EqE; [exact Hf | apply ipv_weaken1; [apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; auto] | exact Hmc] |].
      apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity].
    - apply ND_ImpI; [apply WF_Eq; [apply has_type_OrB; auto | apply has_type_True; auto] |].
      set (D1 := FmEq TyTwo (TmOrB (eq_tm rho z z0) (TmMemList rho z ell')) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; [apply has_type_OrB; auto | apply has_type_True; auto] | exact HDel]).
      change (muIPV_nd G D1 (fm_subst0 (TmMemList rho z (TmCons rho z0 ell')) (FmEq TyTwo (TmVar 0) TmTrue))).
      eapply ND_EqE; [exact Hf | apply ipv_eq_sym, ipv_weaken1; [apply WF_Eq; [apply has_type_OrB; auto | apply has_type_True; auto] | exact Hmc] |].
      apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]. }
  pose proof (orB_true_iff_nd G Delta (eq_tm rho z z0) (TmMemList rho z ell') HDel Heqb Hmemb) as Horb.
  pose proof (lemma_5_1_a_eq_iff_nd rho G Delta z z0 Hrho HDel Hz Hz0) as Heq_iff.
  eapply ipv_iff_trans_nd; [exact Hmc_iff |].
  eapply ipv_iff_trans_nd; [exact Horb |].
  (* Congruence on left disjunct *)
  assert (HwE1 : wf_fm G (FmEq TyTwo (eq_tm rho z z0) TmTrue)) by (apply WF_Eq; [exact Heqb | apply has_type_True; auto]).
  assert (HwE2 : wf_fm G (FmEq rho z z0)) by (apply WF_Eq; auto).
  assert (HwM  : wf_fm G (FmEq TyTwo (TmMemList rho z ell') TmTrue)) by (apply WF_Eq; [exact Hmemb | apply has_type_True; auto]).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Or; auto |].
    set (D1 := FmOr (FmEq TyTwo (eq_tm rho z z0) TmTrue) (FmEq TyTwo (TmMemList rho z ell') TmTrue) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + apply ND_OrI1; [exact HwM |].
      eapply ND_ImpE;
        [ apply ipv_weaken1; [exact HwE1 | apply ipv_weaken1; [apply WF_Or; auto | exact (ND_AndE1 _ _ _ _ _ _ Heq_iff)]]
        | apply ND_Hyp; [exact Hctx | constructor; [exact HwE1 | exact HD1] | left; reflexivity] ].
    + apply ND_OrI2; [exact HwE2 | apply ND_Hyp; [exact Hctx | constructor; [exact HwM | exact HD1] | left; reflexivity]].
  - apply ND_ImpI; [apply WF_Or; auto |].
    set (D1 := FmOr (FmEq rho z z0) (FmEq TyTwo (TmMemList rho z ell') TmTrue) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + apply ND_OrI1; [exact HwM |].
      eapply ND_ImpE;
        [ apply ipv_weaken1; [exact HwE2 | apply ipv_weaken1; [apply WF_Or; auto | exact (ND_AndE2 _ _ _ _ _ _ Heq_iff)]]
        | apply ND_Hyp; [exact Hctx | constructor; [exact HwE2 | exact HD1] | left; reflexivity] ].
    + apply ND_OrI2; [exact HwE1 | apply ND_Hyp; [exact Hctx | constructor; [exact HwM | exact HD1] | left; reflexivity]].
Qed.

(** Renaming of [TmSupSub] and [z]-independent bound lifting under [z \sqsubseteq_{\rho,\eta} s]. *)
Lemma tm_ren_SupSub : forall rho eta xi s f_elem,
  is_closed rho = true ->
  is_closed eta = true ->
  tm_ren xi (TmSupSub rho eta s f_elem) =
  TmSupSub rho eta (tm_ren xi s) (tm_ren (up_ren xi) f_elem).
Proof.
  intros rho eta xi s f_elem Hrho Heta.
  Transparent TmSupSub.
  unfold TmSupSub; rewrite tm_ren_ListMap, (tm_ren_subs_list_ap rho eta xi s Hrho Heta); reflexivity.
  Opaque TmSupSub.
Qed.

Lemma muIPV_sup_sub_bforall_lift : forall G rho eta sigma tau s t body,
  is_closed rho = true ->
  is_closed eta = true ->
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G s eta ->
  has_type (rho :: G) t tau ->
  wf_fm (sigma :: rho :: G) body ->
  muIPV_prv G
    (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma t body))
           (FmBForallSub rho eta s
             (FmBExistsPrec sigma (tm_shift (TmSupSub rho eta s t))
               (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body)))).
Proof.
  intros G rho eta sigma tau s t body Hrho Heta Hsig Htau Hs Ht Hwbody.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx2 : wf_ctx (sigma :: rho :: G) = true) by (apply wf_ctx_cons; auto).
  set (T := TmSupSub rho eta s t).
  assert (HT : has_type G T (TyList tau)) by (apply has_type_SupSub; auto).
  assert (HT1 : has_type (rho :: G) (tm_shift T) (TyList tau)) by (eapply has_type_weaken; eauto).
  assert (Hv0_r : has_type (rho :: G) (TmVar 0) rho) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hv0_s : has_type (sigma :: rho :: G) (TmVar 0) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (HwSub : wf_fm (rho :: G) (FmSub rho eta (TmVar 0) (tm_shift s)))
    by (apply WF_Sub; [exact Hv0_r | eapply has_type_weaken; eauto]).
  assert (HwPr_t : wf_fm (sigma :: rho :: G) (FmPrec (TmVar 0) (tm_shift t)))
    by (eapply wf_fm_Prec; [exact Hv0_s | eapply has_type_weaken; eauto]).
  assert (HwPr_T : wf_fm (sigma :: rho :: G) (FmPrec (TmVar 0) (tm_shift (tm_shift T))))
    by (eapply wf_fm_Prec; [exact Hv0_s | eapply has_type_weaken; eauto]).
  assert (HwExL : wf_fm (rho :: G) (FmBExistsPrec sigma t body)) by (eapply wf_fm_BExistsPrec; eauto).
  set (M := FmAnd (FmPrec (TmVar 0) (tm_shift t)) body).
  assert (HwM : wf_fm (sigma :: rho :: G) M) by (apply WF_And; auto).
  assert (HwExR : wf_fm (rho :: G) (FmBExistsPrec sigma (tm_shift T) M)) by (eapply wf_fm_BExistsPrec; eauto).
  assert (HwL : wf_fm G (FmBForallSub rho eta s (FmBExistsPrec sigma t body)))
    by (apply WF_Forall; [exact Hrho | apply WF_Imp; auto]).
  assert (HwR : wf_fm G (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift T) M)))
    by (apply WF_Forall; [exact Hrho | apply WF_Imp; auto]).
  (* Key bound in rho :: G: TmVar 0 <= tm_shift s -> FmPrec t (tm_shift T) *)
  assert (Ht_le_T : muIPV_nd (rho :: G) [] (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) (FmPrec t (tm_shift T)))).
  { assert (Ht_up : has_type (rho :: rho :: G) (tm_ren (up_ren S) t) tau)
      by (apply (has_type_ren (rho :: G) (rho :: rho :: G) (up_ren S) t tau Ht);
            [apply wf_ctx_cons; auto | intros [|k] ty Hk; exact Hk]).
    pose proof (sup_sub_prec_nd rho eta tau (rho :: G) [] (tm_shift s) (tm_ren (up_ren S) t) (TmVar 0)
                  Hrho Heta Htau (Forall_nil _) (has_type_weaken G rho s eta Hrho Hs) Ht_up Hv0_r) as Hsup.
    assert (Heq_t : tm_subst0 (TmVar 0) (tm_ren (up_ren S) t) = t)
      by (unfold tm_subst0; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
    assert (Heq_T : TmSupSub rho eta (tm_shift s) (tm_ren (up_ren S) t) = tm_shift T)
      by (unfold T, tm_shift; symmetry; apply tm_ren_SupSub; auto).
    rewrite Heq_t, Heq_T in Hsup; exact Hsup. }
  assert (HwUpR : wf_fm (sigma :: sigma :: rho :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift T))) M))).
  { apply (wf_fm_ren (sigma :: rho :: G) (sigma :: sigma :: rho :: G) (up_ren S) _ (WF_And _ _ _ HwPr_T HwM));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  assert (HwUpL : wf_fm (sigma :: sigma :: rho :: G) (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))).
  { apply (wf_fm_ren (sigma :: rho :: G) (sigma :: sigma :: rho :: G) (up_ren S) _ (WF_And _ _ _ HwPr_t Hwbody));
      [repeat (apply wf_ctx_cons; auto) | intros [|k] ty Hk; exact Hk]. }
  apply ipv_to_prv; apply ND_AndI.
  - apply ND_ImpI; [exact HwL |].
    set (D0 := [FmBForallSub rho eta s (FmBExistsPrec sigma t body)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwL | constructor]).
    apply ND_ForallI; [exact Hrho | exact Hctx | exact HD0 |].
    apply ND_ImpI; [exact HwSub |].
    set (D1 := FmSub rho eta (TmVar 0) (tm_shift s) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (rho :: G)) D1) by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
    assert (Hsub : muIPV_nd (rho :: G) D1 (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hfa : muIPV_nd (rho :: G) D1 (FmForall rho (fm_ren (up_ren S) (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) (FmBExistsPrec sigma t body)))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hv0_r Hfa) as Hinst; rewrite fm_subst0_Var0_up_ren_S in Hinst.
    pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hsub) as Hex.
    assert (HtT1 : muIPV_nd (rho :: G) D1 (FmPrec t (tm_shift T)))
      by (eapply ND_ImpE; [apply ND_WeakHyp with (Delta1 := []); [exact HD1 | intros _ [] | exact Ht_le_T] | exact Hsub]).
    eapply ND_ExistsE; [exact HwExR | exact Hex |].
    set (D2 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) body :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (sigma :: rho :: G)) D2)
      by (constructor; [apply WF_And; auto | apply Forall_map_fm_shift; auto]).
    change (muIPV_nd (sigma :: rho :: G) D2
      (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift T))) M)))).
    apply ND_ExistsI with (t := TmVar 0); [exact HwUpR | exact Hv0_s |].
    rewrite fm_subst0_Var0_up_ren_S.
    assert (Hh : muIPV_nd (sigma :: rho :: G) D2 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
    pose proof (ND_Weak _ _ _ _ sigma _ Hsig HtT1) as HtT2.
    change (fm_shift (FmPrec t (tm_shift T))) with (FmPrec (tm_shift t) (tm_shift (tm_shift T))) in HtT2.
    apply ND_AndI.
    + eapply ipv_sub_trans;
        [ exact (ND_AndE1 _ _ _ _ _ _ Hh)
        | apply ipv_weaken1; [apply WF_And; auto | exact HtT2] ].
    + exact Hh.
  - apply ND_ImpI; [exact HwR |].
    set (D0 := [FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift T) M)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwR | constructor]).
    apply ND_ForallI; [exact Hrho | exact Hctx | exact HD0 |].
    apply ND_ImpI; [exact HwSub |].
    set (D1 := FmSub rho eta (TmVar 0) (tm_shift s) :: map fm_shift D0).
    assert (HD1 : Forall (wf_fm (rho :: G)) D1) by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
    assert (Hsub : muIPV_nd (rho :: G) D1 (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (Hfa : muIPV_nd (rho :: G) D1 (FmForall rho (fm_ren (up_ren S) (FmImp (FmSub rho eta (TmVar 0) (tm_shift s)) (FmBExistsPrec sigma (tm_shift T) M)))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hv0_r Hfa) as Hinst; rewrite fm_subst0_Var0_up_ren_S in Hinst.
    pose proof (ND_ImpE _ _ _ _ _ _ Hinst Hsub) as Hex.
    eapply ND_ExistsE; [exact HwExL | exact Hex |].
    set (D2 := FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift T))) M :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm (sigma :: rho :: G)) D2)
      by (constructor; [apply WF_And; auto | apply Forall_map_fm_shift; auto]).
    change (muIPV_nd (sigma :: rho :: G) D2
      (FmExists sigma (fm_ren (up_ren S) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) body)))).
    apply ND_ExistsI with (t := TmVar 0); [exact HwUpL | exact Hv0_s |].
    rewrite fm_subst0_Var0_up_ren_S.
    exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx2 HD2 (or_introl eq_refl))).
Qed.

(** Depth-preserving [\Delta^\sqsubset_0] conjunction and implication on [is_SigmaBlockN (is_HatPiPrec i)]. *)
Lemma SigmaBlockN_and_Delta0_muPV : forall i n g phi G,
  is_Delta0 g ->
  is_SigmaBlockN (is_HatPiPrec i) n phi ->
  wf_fm G g ->
  wf_fm G phi ->
  exists q, is_SigmaBlockN (is_HatPiPrec i) n q /\ wf_fm G q /\
            muPV_prv G (FmIff (FmAnd g phi) q).
Proof.
  intros i n g phi G Hg Hn; revert g Hg G.
  induction Hn as [p Hp | n' s t b _ IH]; intros g Hg G Hwg Hwp.
  - assert (Hg_pi : is_HatPiPrec i g) by exact (proj2 (is_Delta0_in_HatPH i g Hg)).
    destruct (proj1 (proj2 (HatPH_and_or_muPV i) g p G Hg_pi Hp Hwg Hwp)) as [q [Hq [Hwq Hiff]]].
    exists q; exact (conj (SBN_Base _ _ Hq) (conj Hwq Hiff)).
  - destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwp) as [tau [Hs [_ [Ht Hwb]]]].
    pose proof (wf_fm_wf_ctx _ _ Hwg) as Hctx.
    assert (Hctx1 : wf_ctx (s :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hwg_sh : wf_fm (s :: G) (fm_shift g)) by (apply wf_fm_weaken; auto).
    destruct (IH (fm_shift g) (is_Delta0_shift g Hg) (s :: G) Hwg_sh Hwb) as [q' [Hq' [Hwq' Hiff']]].
    exists (FmBExistsPrec s t q'); split; [apply SBN_Step; exact Hq' | split; [eapply wf_fm_BExistsPrec; eauto |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
    assert (Hcomm : muPV_nd G [] (FmIff (FmAnd g (FmBExistsPrec s t b)) (FmAnd (FmBExistsPrec s t b) g))).
    { apply ND_AndI;
        [ apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx | constructor; [apply WF_And; auto | constructor] | left; reflexivity])]
        | apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx | constructor; [apply WF_And; auto | constructor] | left; reflexivity])] ]. }
    assert (Hcomm_in : muPV_nd (s :: G) [] (FmIff (FmAnd b (fm_shift g)) (FmAnd (fm_shift g) b))).
    { apply ND_AndI;
        [ apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_And; auto | constructor] | left; reflexivity])]
        | apply ND_ImpI; [apply WF_And; auto | apply ND_AndI; [eapply ND_AndE2 | eapply ND_AndE1]; (apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_And; auto | constructor] | left; reflexivity])] ]. }
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact Hcomm |].
    eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
      [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                 (muIPV_to_muPV _ _ (muIPV_bexists_prec_and_l G s tau t b g Hs Ht Hwb Hwg)))
      | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] s tau t _ q' Hs Ht (Forall_nil _));
        eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ exact Hcomm_in
          | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s :: G) _ Hiff') ] ].
Qed.

Lemma SigmaBlockN_imp_Delta0_muPV : forall i n g phi G,
  is_Delta0 g ->
  is_SigmaBlockN (is_HatPiPrec i) n phi ->
  wf_fm G g ->
  wf_fm G phi ->
  exists k q, k <= n /\ is_SigmaBlockN (is_HatPiPrec i) k q /\ wf_fm G q /\
              muPV_prv G (FmIff (FmImp g phi) q).
Proof.
  intros i n; induction n as [|n' IH]; intros g phi G Hg Hn Hwg Hwp.
  - inversion Hn as [p Hp |]; subst p.
    assert (Hg_sig : is_HatSigmaPrec i g) by exact (proj1 (is_Delta0_in_HatPH i g Hg)).
    destruct (proj2 (HatPH_imp_muPV i) g phi G Hg_sig Hp Hwg Hwp) as [q [Hq [Hwq Hiff]]].
    exists 0, q; exact (conj (Nat.le_refl 0) (conj (SBN_Base _ _ Hq) (conj Hwq Hiff))).
  - inversion Hn as [| m0 s t b Hb]; subst m0 phi.
    destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwp) as [tau [Hs [_ [Ht Hwb]]]].
    pose proof (wf_fm_wf_ctx _ _ Hwg) as Hctx.
    destruct (is_inhabited s) eqn:His.
    + assert (Hctx1 : wf_ctx (s :: G) = true) by (apply wf_ctx_cons; auto).
      assert (HwPr : wf_fm (s :: G) (FmPrec (TmVar 0) (tm_shift t)))
        by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx1 | reflexivity] | eapply has_type_weaken; eauto]).
      destruct (SigmaBlockN_and_Delta0_muPV i n' (FmPrec (TmVar 0) (tm_shift t)) b (s :: G)
                  (is_Delta0_Prec _ _) Hb HwPr Hwb) as [b' [Hb' [Hwb' Hiff_b']]].
      assert (Hwg_sh : wf_fm (s :: G) (fm_shift g)) by (apply wf_fm_weaken; auto).
      destruct (IH (fm_shift g) b' (s :: G) (is_Delta0_shift g Hg) Hb' Hwg_sh Hwb')
        as [k' [q' [Hk' [Hq' [Hwq' Hiff_q']]]]].
      set (B := TmPair t (def_tm s)).
      assert (HB : has_type G B (TyProd tau s))
        by (apply T_Pair; [exact Ht | exact (has_type_def_tm_ctx G s Hctx Hs His)]).
      exists (S k'), (FmBExistsPrec s B q'); split; [lia | split; [apply SBN_Step; exact Hq' | split; [eapply wf_fm_BExistsPrec; eauto |]]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      (* (g -> exists y <= t, b) <-> ((exists y <= t, b) \/ ~g)
         <-> exists y <= B, ((y <= t /\ b) \/ fm_shift (~g))
         <-> exists y <= B, (fm_shift g -> (y <= t /\ b))
         <-> exists y <= B, (fm_shift g -> b')
         <-> exists y <= B, q' *)
      assert (H1 : muPV_nd G [] (FmIff (FmImp g (FmBExistsPrec s t b)) (FmOr (FmBExistsPrec s t b) (FmNot g)))).
      { eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ exact (muPV_imp_to_or_iff_nd G g (FmBExistsPrec s t b) Hwg Hwp) |].
        apply ND_AndI;
          [ apply ND_ImpI; [apply WF_Or; [apply wf_fm_Not; auto | exact Hwp] |
              eapply ND_OrE; [apply ND_Hyp; [exact Hctx | constructor; [apply WF_Or; [apply wf_fm_Not; auto | exact Hwp] | constructor] | left; reflexivity]
                | apply ND_OrI2; [exact Hwp | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; auto | constructor; [apply WF_Or; [apply wf_fm_Not; auto | exact Hwp] | constructor]] | left; reflexivity]]
                | apply ND_OrI1; [apply wf_fm_Not; auto | apply ND_Hyp; [exact Hctx | constructor; [exact Hwp | constructor; [apply WF_Or; [apply wf_fm_Not; auto | exact Hwp] | constructor]] | left; reflexivity]] ]]
          | apply ND_ImpI; [apply WF_Or; [exact Hwp | apply wf_fm_Not; auto] |
              eapply ND_OrE; [apply ND_Hyp; [exact Hctx | constructor; [apply WF_Or; [exact Hwp | apply wf_fm_Not; auto] | constructor] | left; reflexivity]
                | apply ND_OrI2; [apply wf_fm_Not; auto | apply ND_Hyp; [exact Hctx | constructor; [exact Hwp | constructor; [apply WF_Or; [exact Hwp | apply wf_fm_Not; auto] | constructor]] | left; reflexivity]]
                | apply ND_OrI1; [exact Hwp | apply ND_Hyp; [exact Hctx | constructor; [apply wf_fm_Not; auto | constructor; [apply WF_Or; [exact Hwp | apply wf_fm_Not; auto] | constructor]] | left; reflexivity]] ]] ]. }
      assert (H2_in : muPV_nd (s :: G) []
        (FmIff (FmOr (FmAnd (FmPrec (TmVar 0) (tm_shift t)) b) (fm_shift (FmNot g)))
               (FmImp (fm_shift g) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) b)))).
      { change (fm_shift (FmNot g)) with (FmNot (fm_shift g)).
        set (A := FmAnd (FmPrec (TmVar 0) (tm_shift t)) b).
        assert (HwA : wf_fm (s :: G) A) by (apply WF_And; auto).
        eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
          [ apply ND_AndI;
              [ apply ND_ImpI; [apply WF_Or; [exact HwA | apply wf_fm_Not; exact Hwg_sh] |
                  eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_Or; [exact HwA | apply wf_fm_Not; exact Hwg_sh] | constructor] | left; reflexivity]
                    | apply ND_OrI2; [apply wf_fm_Not; exact Hwg_sh | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwA | constructor; [apply WF_Or; [exact HwA | apply wf_fm_Not; exact Hwg_sh] | constructor]] | left; reflexivity]]
                    | apply ND_OrI1; [exact HwA | apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_Not; exact Hwg_sh | constructor; [apply WF_Or; [exact HwA | apply wf_fm_Not; exact Hwg_sh] | constructor]] | left; reflexivity]] ]]
              | apply ND_ImpI; [apply WF_Or; [apply wf_fm_Not; exact Hwg_sh | exact HwA] |
                  eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_Or; [apply wf_fm_Not; exact Hwg_sh | exact HwA] | constructor] | left; reflexivity]
                    | apply ND_OrI2; [exact HwA | apply ND_Hyp; [exact Hctx1 | constructor; [apply wf_fm_Not; exact Hwg_sh | constructor; [apply WF_Or; [apply wf_fm_Not; exact Hwg_sh | exact HwA] | constructor]] | left; reflexivity]]
                    | apply ND_OrI1; [apply wf_fm_Not; exact Hwg_sh | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwA | constructor; [apply WF_Or; [apply wf_fm_Not; exact Hwg_sh | exact HwA] | constructor]] | left; reflexivity]] ]] ]
          | exact (cl_iff_sym_nd _ _ _ _ _ (muPV_imp_to_or_iff_nd (s :: G) (fm_shift g) A Hwg_sh HwA)) ]. }
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact H1 |].
      eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
        [ exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                   (muIPV_to_muPV _ _ (muIPV_bexists_prec_or_l_inh G s tau t b (FmNot g) Hs His Ht Hwb (wf_fm_Not _ _ Hwg))))
        | apply (cl_bexists_prec_cong_nd _ (muPV_axiom_wf Classical) G [] s (TyProd tau s) B _ q' Hs HB (Forall_nil _));
          eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical)); [exact H2_in |];
          eapply (cl_iff_trans_nd _ (muPV_axiom_wf Classical));
            [ apply (cl_imp_cong_nd _ (muPV_axiom_wf Classical));
                [ exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwg_sh)
                | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s :: G) _ Hiff_b') ]
            | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) (s :: G) _ Hiff_q') ] ].
    + (* Uninhabited [s]: [exists y <= t, b <-> FmBot], so [g -> phi <-> FmNot g] of depth 0! *)
      exists 0, (FmNot g); split; [lia | split; [apply SBN_Base, (proj2 (is_Delta0_in_HatPH i _ (is_Delta0_Not _ Hg))) | split; [apply wf_fm_Not; exact Hwg |]]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _)).
      apply (cl_imp_cong_nd _ (muPV_axiom_wf Classical));
        [ exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwg)
        | exact (hilbert_to_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G _
                   (muIPV_to_muPV _ _ (muIPV_bexists_prec_uninhabited_bot G s tau t b Hs His Ht Hwb))) ].
Qed.

(** *** Modular Association-List Invariant [\Theta(\ell)] for Proposition 7.5 *)

Definition BB_assoc_sub (rho sigma : ty) (psi_x : fm) : fm :=
  fm_subst0 (TmAssoc rho sigma (TmVar 1) (TmVar 0))
            (fm_ren (up_ren (up_ren S)) psi_x).

Definition BB_good_Lz (rho sigma : ty) (t_x : tm) (psi_x : fm) : fm :=
  FmAnd (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t_x)))
        (BB_assoc_sub rho sigma psi_x).

Definition BB_Theta (rho eta sigma : ty) (s_x t_x ell_x : tm) (psi_x : fm) : fm :=
  let L_ty := TyList (TyProd rho sigma) in
  let B := B_assoc_list rho ell_x s_x t_x in
  FmBExistsPrec L_ty B
    (FmAnd
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift B))
      (FmBForallSub rho eta (tm_shift s_x)
        (FmImp
          (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell_x))) TmTrue)
          (BB_good_Lz rho sigma t_x psi_x)))).

Definition BB_Conclusion (rho eta sigma : ty) (s_x t_x : tm) (psi_x : fm) : fm :=
  FmBExistsPrec (TyList (TyProd rho sigma)) (B_assoc_bound s_x t_x)
    (FmBForallSub rho eta (tm_shift s_x)
      (BB_good_Lz rho sigma t_x psi_x)).

Lemma BB_assoc_sub_eq_scons : forall rho sigma psi_x,
  BB_assoc_sub rho sigma psi_x =
  fm_subst (scons (TmAssoc rho sigma (TmVar 1) (TmVar 0))
              (scons (TmVar 0) (fun k => TmVar (S (S k))))) psi_x.
Proof.
  intros rho sigma psi_x; unfold BB_assoc_sub, fm_subst0; rewrite fm_subst_ren.
  apply fm_subst_ext; intros [|[|k]]; reflexivity.
Qed.

Lemma wf_fm_BB_good_Lz : forall G_x rho sigma tau t_x psi_x,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G_x t_x tau ->
  wf_fm (sigma :: rho :: G_x) psi_x ->
  wf_fm (rho :: TyList (TyProd rho sigma) :: G_x) (BB_good_Lz rho sigma t_x psi_x).
Proof.
  intros G_x rho sigma tau t_x psi_x Hrho Hsig Hisig Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  set (L_ty := TyList (TyProd rho sigma)).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList, is_closed_Prod; auto).
  assert (Hctx1 : wf_ctx (L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx2 : wf_ctx (rho :: L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx3 : wf_ctx (sigma :: rho :: L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Ha : has_type (rho :: L_ty :: G_x) (TmAssoc rho sigma (TmVar 1) (TmVar 0)) sigma)
    by (apply has_type_Assoc; [exact Hrho | exact Hsig | exact Hisig | apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity]]).
  apply WF_And.
  - eapply wf_fm_Prec; [exact Ha | apply has_type_weaken; [exact Hrho | apply has_type_weaken; [exact HcL | exact Ht]]].
  - unfold BB_assoc_sub; eapply wf_fm_subst0; [| exact Ha].
    apply (wf_fm_ren (sigma :: rho :: G_x) (sigma :: rho :: L_ty :: G_x) (up_ren (up_ren S)) psi_x Hwpsi Hctx3).
    intros [|[|k]] ty Hk; exact Hk.
Qed.

Lemma wf_fm_BB_Theta : forall G_x rho eta sigma tau s_x t_x ell_x psi_x,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G_x s_x eta ->
  has_type G_x t_x tau ->
  has_type G_x ell_x (TyList rho) ->
  wf_fm (sigma :: rho :: G_x) psi_x ->
  wf_fm G_x (BB_Theta rho eta sigma s_x t_x ell_x psi_x).
Proof.
  intros G_x rho eta sigma tau s_x t_x ell_x psi_x Hrho Hsig Hisig Hs Ht Hell Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (L_ty := TyList (TyProd rho sigma)).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList, is_closed_Prod; auto).
  assert (Hctx1 : wf_ctx (L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx2 : wf_ctx (rho :: L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (HB : has_type G_x (B_assoc_list rho ell_x s_x t_x) TyN1)
    by (eapply has_type_B_assoc_list; eauto).
  unfold BB_Theta; eapply wf_fm_BExistsPrec; [exact HcL | exact HB |].
  apply WF_And.
  - apply WF_Sub; [eapply T_Norm; apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; [exact HcL | exact HB]].
  - apply WF_Forall; [exact Hrho | apply WF_Imp; [apply WF_Sub; [apply T_Var; [exact Hctx2 | reflexivity] | apply has_type_weaken; [exact Hrho | apply has_type_weaken; [exact HcL | exact Hs]]] |]].
    apply WF_Imp.
    + apply WF_Eq;
        [ apply has_type_MemList;
            [ exact Hrho
            | apply T_Var; [exact Hctx2 | reflexivity]
            | apply has_type_weaken; [exact Hrho | apply has_type_weaken; [exact HcL | exact Hell]] ]
        | apply has_type_True; exact Hctx2 ].
    + eapply wf_fm_BB_good_Lz; eauto.
Qed.

Lemma wf_fm_BB_Conclusion : forall G_x rho eta sigma tau s_x t_x psi_x,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G_x s_x eta ->
  has_type G_x t_x tau ->
  wf_fm (sigma :: rho :: G_x) psi_x ->
  wf_fm G_x (BB_Conclusion rho eta sigma s_x t_x psi_x).
Proof.
  intros G_x rho eta sigma tau s_x t_x psi_x Hrho Hsig Hisig Hs Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (L_ty := TyList (TyProd rho sigma)).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList, is_closed_Prod; auto).
  assert (Hctx1 : wf_ctx (L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx2 : wf_ctx (rho :: L_ty :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (HB : has_type G_x (B_assoc_bound s_x t_x) TyN1) by (eapply has_type_B_assoc_bound; eauto).
  unfold BB_Conclusion; eapply wf_fm_BExistsPrec; [exact HcL | exact HB |].
  apply WF_Forall; [exact Hrho | apply WF_Imp;
    [ apply WF_Sub; [apply T_Var; [exact Hctx2 | reflexivity] | apply has_type_weaken; [exact Hrho | apply has_type_weaken; [exact HcL | exact Hs]]]
    | eapply wf_fm_BB_good_Lz; eauto ]].
Qed.

Lemma fm_ren_BB_good_Lz : forall xi rho sigma t_x psi_x,
  is_closed rho = true ->
  fm_ren (up_ren (up_ren xi)) (BB_good_Lz rho sigma t_x psi_x) =
  BB_good_Lz rho sigma (tm_ren xi t_x) (fm_ren (up_ren (up_ren xi)) psi_x).
Proof.
  intros xi rho sigma t_x psi_x Hrho; unfold BB_good_Lz, BB_assoc_sub, FmPrec, fm_subst0;
    cbn [fm_ren tm_ren]; rewrite !(tm_ren_Assoc rho sigma _ _ _ Hrho); cbn [tm_ren up_ren].
  f_equal.
  - f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity.
  - rewrite fm_ren_subst, !fm_subst_ren.
    apply fm_subst_ext; intros [|[|k]]; simpl;
      [rewrite (tm_ren_Assoc rho sigma _ _ _ Hrho); reflexivity | reflexivity | reflexivity].
Qed.

Lemma fm_subst_BB_good_Lz : forall sub rho sigma t_x psi_x,
  is_closed rho = true ->
  fm_subst (up_tm (up_tm sub)) (BB_good_Lz rho sigma t_x psi_x) =
  BB_good_Lz rho sigma (tm_subst sub t_x) (fm_subst (up_tm (up_tm sub)) psi_x).
Proof.
  intros sub rho sigma t_x psi_x Hrho; unfold BB_good_Lz, BB_assoc_sub, FmPrec, fm_subst0;
    cbn [fm_subst tm_subst]; rewrite !(tm_subst_Assoc rho sigma _ _ _ Hrho); cbn [tm_subst up_tm scons].
  f_equal.
  - f_equal; rewrite !up_tm_tm_shift; reflexivity.
  - rewrite fm_subst_comp, fm_subst_ren, fm_ren_subst, fm_subst_comp.
    apply fm_subst_ext; intros [|[|k]]; simpl;
      [ rewrite (tm_subst_Assoc rho sigma _ _ _ Hrho); reflexivity
      | reflexivity
      | unfold tm_shift; rewrite ?tm_subst_ren, ?tm_ren_subst, ?tm_ren_comp, ?tm_ren_as_subst;
        try reflexivity; apply tm_subst_ext; intro j; reflexivity ].
Qed.

Lemma fm_ren_BB_Theta : forall xi rho eta sigma s_x t_x ell_x psi_x,
  is_closed rho = true ->
  fm_ren xi (BB_Theta rho eta sigma s_x t_x ell_x psi_x) =
  BB_Theta rho eta sigma (tm_ren xi s_x) (tm_ren xi t_x) (tm_ren xi ell_x)
           (fm_ren (up_ren (up_ren xi)) psi_x).
Proof.
  intros xi rho eta sigma s_x t_x ell_x psi_x Hrho; unfold BB_Theta.
  rewrite fm_ren_BExistsPrec, !tm_ren_B_assoc_list; f_equal.
  cbn [fm_ren tm_ren]; rewrite fm_ren_BForallSub, !up_ren_tm_shift, !tm_ren_B_assoc_list.
  f_equal; f_equal; cbn [fm_ren tm_ren];
    rewrite (tm_ren_MemList rho _ _ _ Hrho), !up_ren_tm_shift, tm_ren_True; cbn [tm_ren up_ren].
  f_equal; apply fm_ren_BB_good_Lz; exact Hrho.
Qed.

Lemma fm_subst_BB_Theta : forall sub rho eta sigma s_x t_x ell_x psi_x,
  is_closed rho = true ->
  fm_subst sub (BB_Theta rho eta sigma s_x t_x ell_x psi_x) =
  BB_Theta rho eta sigma (tm_subst sub s_x) (tm_subst sub t_x) (tm_subst sub ell_x)
           (fm_subst (up_tm (up_tm sub)) psi_x).
Proof.
  intros sub rho eta sigma s_x t_x ell_x psi_x Hrho; unfold BB_Theta.
  rewrite fm_subst_BExistsPrec, !tm_subst_B_assoc_list; f_equal.
  cbn [fm_subst tm_subst]; rewrite fm_subst_BForallSub, !up_tm_tm_shift, !tm_subst_B_assoc_list.
  f_equal; f_equal; cbn [fm_subst tm_subst];
    rewrite (tm_subst_MemList rho _ _ _ Hrho), !up_tm_tm_shift, tm_subst_True; cbn [tm_subst up_tm scons].
  f_equal; apply fm_subst_BB_good_Lz; exact Hrho.
Qed.

(** Substituting [L_tm] for [L] ([TmVar 0]) and then [z_tm] for [z] ([TmVar 0]) into [BB_good_Lz]. *)
Lemma subst_L_BB_good_Lz : forall (G_x : ctx) rho sigma L_tm t_x psi_x,
  is_closed rho = true ->
  fm_subst (up_tm (scons L_tm TmVar)) (BB_good_Lz rho sigma t_x psi_x) =
  FmAnd (FmPrec (TmAssoc rho sigma (tm_shift L_tm) (TmVar 0)) (tm_shift t_x))
        (fm_subst0 (TmAssoc rho sigma (tm_shift L_tm) (TmVar 0)) psi_x).
Proof.
  intros _ rho sigma L_tm t_x psi_x Hrho.
  unfold BB_good_Lz, BB_assoc_sub, FmPrec, fm_subst0;
    cbn [fm_subst tm_subst]; rewrite !(tm_subst_Assoc rho sigma _ _ _ Hrho); cbn [tm_subst up_tm scons].
  f_equal.
  - f_equal; rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity.
  - rewrite !fm_subst_comp, !fm_subst_ren.
    apply fm_subst_ext; intros [|[|k]]; simpl;
      [ rewrite (tm_subst_Assoc rho sigma _ _ _ Hrho); reflexivity
      | reflexivity
      | reflexivity ].
Qed.

(** Base case [\ell = \varepsilon_\rho] of [\Theta(\ell)] in [\mu\mathsf{IPV}] (hence in any classical extension). *)
Lemma BB_Theta_nil_nd : forall G_x Delta rho eta sigma tau s_x t_x psi_x,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G_x) Delta ->
  has_type G_x s_x eta ->
  has_type G_x t_x tau ->
  wf_fm (sigma :: rho :: G_x) psi_x ->
  muIPV_nd G_x Delta (BB_Theta rho eta sigma s_x t_x (TmNil rho) psi_x).
Proof.
  intros G_x Delta rho eta sigma tau s_x t_x psi_x Hrho Hsig Hisig HDel Hs Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (P := TyProd rho sigma); set (L_ty := TyList P).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList; exact HcP).
  set (B0 := B_assoc_list rho (TmNil rho) s_x t_x).
  assert (HB0 : has_type G_x B0 TyN1)
    by (eapply has_type_B_assoc_list; [exact Hrho | apply has_type_Nil; auto | exact Hs | exact Ht]).
  assert (HL0 : has_type G_x (TmNil P) L_ty) by (apply has_type_Nil; auto).
  assert (HwTh : wf_fm G_x (BB_Theta rho eta sigma s_x t_x (TmNil rho) psi_x))
    by (eapply wf_fm_BB_Theta; [exact Hrho | exact Hsig | exact Hisig | exact Hs | exact Ht | apply has_type_Nil; auto | exact Hwpsi]).
  inversion HwTh as [| | | | | | | | G0 sig0 body_ex Hc0 Hw_body_ex]; subst G0 sig0 body_ex.
  apply ND_ExistsI with (t := TmNil P); [exact Hw_body_ex | exact HL0 |].
  unfold fm_subst0, FmPrec; cbn [fm_subst];
    rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst];
    rewrite (tm_subst_MemList rho _ _ _ Hrho), !up_tm_tm_shift, !tm_subst_scons_shift,
            tm_subst_True, (subst_L_BB_good_Lz G_x rho sigma (TmNil P) t_x psi_x Hrho);
    cbn [tm_subst up_tm scons].
  pose proof (B_assoc_list_nil_norm_le_nd rho sigma eta tau G_x Delta s_x t_x Hrho Hsig HDel Hs Ht) as Hn_le.
  pose proof (tally_le_own_norm_nd G_x Delta B0 HDel HB0) as HB0_le.
  apply ND_AndI; [exact (ipv_sub_trans _ _ _ _ _ _ _ _ Hn_le HB0_le) |].
  apply ND_AndI; [exact Hn_le |].
  assert (Hctx1 : wf_ctx (rho :: G_x) = true) by (apply wf_ctx_cons; auto).
  assert (Hv0 : has_type (rho :: G_x) (TmVar 0) rho) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (HwSub : wf_fm (rho :: G_x) (FmSub rho eta (TmVar 0) (tm_shift s_x)))
    by (apply WF_Sub; [exact Hv0 | eapply has_type_weaken; eauto]).
  assert (HwMem : wf_fm (rho :: G_x) (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmNil rho))) TmTrue))
    by (apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hv0 | apply has_type_weaken; [exact Hrho | apply has_type_Nil; auto]] | apply has_type_True; exact Hctx1]).
  assert (Ha0 : has_type (rho :: G_x) (TmAssoc rho sigma (tm_shift (TmNil P)) (TmVar 0)) sigma)
    by (apply has_type_Assoc; [exact Hrho | exact Hsig | exact Hisig | apply has_type_weaken; [exact Hrho | exact HL0] | exact Hv0]).
  assert (HwGoal1 : wf_fm (rho :: G_x)
    (FmAnd (FmPrec (TmAssoc rho sigma (tm_shift (TmNil P)) (TmVar 0)) (tm_shift t_x))
           (fm_subst0 (TmAssoc rho sigma (tm_shift (TmNil P)) (TmVar 0)) psi_x)))
    by (apply WF_And; [eapply wf_fm_Prec; [exact Ha0 | eapply has_type_weaken; eauto] | eapply wf_fm_subst0; [exact Hwpsi | exact Ha0]]).
  apply ND_ForallI; [exact Hrho | exact Hctx | exact HDel |].
  apply ND_ImpI; [exact HwSub | apply ND_ImpI; [exact HwMem |]].
  set (D2 := FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmNil rho))) TmTrue
             :: FmSub rho eta (TmVar 0) (tm_shift s_x)
             :: map fm_shift Delta).
  assert (HD2 : Forall (wf_fm (rho :: G_x)) D2)
    by (constructor; [exact HwMem | constructor; [exact HwSub | apply Forall_map_fm_shift; auto]]).
  apply ND_BotE; [exact HwGoal1 |].
  assert (Hmem_t : muIPV_nd (rho :: G_x) D2 (FmEq TyTwo (TmMemList rho (TmVar 0) (TmNil rho)) TmTrue))
    by (rewrite <- (tm_ren_Nil S rho); change (tm_ren S (TmNil rho)) with (tm_shift (TmNil rho));
        apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity]).
  pose proof (memList_nil_nd rho (rho :: G_x) D2 (TmVar 0) Hrho HD2 Hv0) as Hmem_f.
  eapply nd_not_elim;
    [ apply false_neq_true_nd; [exact Hctx1 | exact HD2]
    | eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmem_f | exact Hmem_t] ].
Qed.

(** Inductive step [\ell = z_0 :: \ell'] of [\Theta(\ell)] in [\mu\mathsf{PV}] (hence in [\mu\hat{S}^{S i}_2]):
    from [\Theta(\ell')] and [\forall z^\rho \sqsubseteq s.\,\exists y^\sigma \preceq t.\,\psi(z, y)],
    deduce [\Theta(z_0 :: \ell')]! *)
Lemma BB_Theta_cons_muPV_nd : forall G_x Delta rho eta sigma tau s_x t_x z0 ell' psi_x,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G_x) Delta ->
  has_type G_x s_x eta ->
  has_type G_x t_x tau ->
  has_type G_x z0 rho ->
  has_type G_x ell' (TyList rho) ->
  wf_fm (sigma :: rho :: G_x) psi_x ->
  muPV_nd G_x Delta (FmBForallSub rho eta s_x (FmBExistsPrec sigma (tm_shift t_x) psi_x)) ->
  muPV_nd G_x Delta (BB_Theta rho eta sigma s_x t_x ell' psi_x) ->
  muPV_nd G_x Delta (BB_Theta rho eta sigma s_x t_x (TmCons rho z0 ell') psi_x).
Proof.
  intros G_x Delta rho eta sigma tau s_x t_x z0 ell' psi_x
         Hrho Hsig Hisig HDel Hs Ht Hz0 Hell' Hwpsi Hprem HIH.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (P := TyProd rho sigma); set (L_ty := TyList P).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList; exact HcP).
  assert (Hell_c : has_type G_x (TmCons rho z0 ell') (TyList rho)) by (apply has_type_Cons; auto).
  set (Th_next := BB_Theta rho eta sigma s_x t_x (TmCons rho z0 ell') psi_x).
  assert (HwNext : wf_fm G_x Th_next)
    by (eapply wf_fm_BB_Theta; [exact Hrho | exact Hsig | exact Hisig | exact Hs | exact Ht | exact Hell_c | exact Hwpsi]).
  (* Helper packaging an arbitrary witness [L_wit : L_ty] in ANY extension [G_w, D_w] *)
  inversion HwNext as [| | | | | | | | G0 sig0 body_next Hc0 Hw_body_next]; subst G0 sig0 body_next.
  (* Unpack [L' : L_ty] from [HIH : BB_Theta ... ell' ...] *)
  eapply ND_ExistsE; [exact HwNext | exact HIH |].
  set (G1 := L_ty :: G_x).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (HL' : has_type G1 (TmVar 0) L_ty) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hs1 : has_type G1 (tm_shift s_x) eta) by (eapply has_type_weaken; eauto).
  assert (Ht1 : has_type G1 (tm_shift t_x) tau) by (eapply has_type_weaken; eauto).
  assert (Hz0_1 : has_type G1 (tm_shift z0) rho) by (eapply has_type_weaken; eauto).
  assert (Hell'_1 : has_type G1 (tm_shift ell') (TyList rho)) by (eapply has_type_weaken; eauto).
  set (B'1 := tm_shift (B_assoc_list rho ell' s_x t_x)).
  set (Bc1 := tm_shift (B_assoc_list rho (TmCons rho z0 ell') s_x t_x)).
  assert (HB'1 : has_type G1 B'1 TyN1) by (apply has_type_weaken; [exact HcL | eapply has_type_B_assoc_list; eauto]).
  assert (HBc1 : has_type G1 Bc1 TyN1) by (apply has_type_weaken; [exact HcL | eapply has_type_B_assoc_list; eauto]).
  set (psi1 := fm_ren (up_ren (up_ren S)) psi_x).
  assert (Hwpsi1 : wf_fm (sigma :: rho :: G1) psi1)
    by (apply (wf_fm_ren (sigma :: rho :: G_x) (sigma :: rho :: G1) (up_ren (up_ren S)) psi_x Hwpsi);
          [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
  (* Rewrite goal [fm_shift Th_next] into [BB_Theta ... s1 t1 (TmCons rho z0_1 ell'_1) psi1] *)
  assert (Hgoal1_eq : fm_shift Th_next =
                      BB_Theta rho eta sigma (tm_shift s_x) (tm_shift t_x) (TmCons rho (tm_shift z0) (tm_shift ell')) psi1).
  { unfold Th_next, psi1, fm_shift; rewrite (fm_ren_BB_Theta S _ _ _ _ _ _ _ Hrho);
      cbn [tm_ren]; rewrite tm_ren_Cons; reflexivity. }
  rewrite Hgoal1_eq.
  assert (HwNext1 : wf_fm G1 (BB_Theta rho eta sigma (tm_shift s_x) (tm_shift t_x) (TmCons rho (tm_shift z0) (tm_shift ell')) psi1))
    by (rewrite <- Hgoal1_eq; apply wf_fm_weaken; auto).
  inversion HwNext1 as [| | | | | | | | G0' sig0' body_next1 Hc0' Hw_body_next1]; subst G0' sig0' body_next1.
  set (H_L' :=
    FmAnd (FmPrec (TmVar 0) (tm_shift (B_assoc_list rho ell' s_x t_x)))
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (B_assoc_list rho ell' s_x t_x)))
        (FmBForallSub rho eta (tm_shift s_x)
          (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue)
                 (BB_good_Lz rho sigma t_x psi_x))))).
  assert (HwHL' : wf_fm G1 H_L').
  { pose proof (wf_fm_BB_Theta G_x rho eta sigma tau s_x t_x ell' psi_x Hrho Hsig Hisig Hs Ht Hell' Hwpsi) as HwTh';
      inversion HwTh'; subst; assumption. }
  set (D1 := H_L' :: map fm_shift Delta).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact HwHL' | apply Forall_map_fm_shift; auto]).
  assert (Hh1 : muPV_nd G1 D1 H_L') by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
  assert (HL'_norm : muPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (B_assoc_list rho (tm_shift ell') (tm_shift s_x) (tm_shift t_x)))).
  { pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh1)) as Hn;
      unfold tm_shift in Hn at 1; rewrite tm_ren_B_assoc_list in Hn; exact Hn. }
  assert (HL'_fa : muPV_nd G1 D1
    (FmBForallSub rho eta (tm_shift s_x)
      (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue)
             (BB_good_Lz rho sigma t_x psi_x))))
    by exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh1)).
  (* Monotonicity bound: ||L'|| <= B_{z0 :: ell'} *)
  assert (HL'_norm_next : muPV_nd G1 D1
    (FmSub TyN1 TyN1 (TmNorm (TmVar 0))
                     (B_assoc_list rho (TmCons rho (tm_shift z0) (tm_shift ell')) (tm_shift s_x) (tm_shift t_x)))).
  { pose proof (B_assoc_list_cons_mono_nd rho eta tau G1 D1 (tm_shift z0) (tm_shift ell') (tm_shift s_x) (tm_shift t_x)
                  Hrho HD1 Hz0_1 Hell'_1 Hs1 Ht1) as Hmono.
    eapply (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G1 D1 _ HD1) in Hmono.
    (* Chain HL'_norm and Hmono via Ax_S5_Trans *)
    eapply ND_ImpE;
      [ apply ND_Ax; [exact HD1 | apply (Ax_S5_Trans Classical G1 TyN1 TyN1 TyN1 _ _ _
                        (T_Norm _ _ _ HL')
                        (has_type_B_assoc_list rho eta tau G1 _ _ _ Hrho Hell'_1 Hs1 Ht1)
                        (has_type_B_assoc_list rho eta tau G1 _ _ _ Hrho (has_type_Cons _ _ _ _ Hz0_1 Hell'_1) Hs1 Ht1))]
      | apply ND_AndI; [exact HL'_norm | exact Hmono] ]. }
  (* Split via Classical LEM on [z0_1 \sqsubseteq_{\rho,\eta} s_1] *)
  set (Sub_z0 := FmSub rho eta (tm_shift z0) (tm_shift s_x)).
  assert (HwSub_z0 : wf_fm G1 Sub_z0) by (apply WF_Sub; auto).
  eapply ND_OrE; [apply (ND_LEM Classical _ G1 D1 Sub_z0 eq_refl HD1 HwSub_z0) | |].
  - (* Case 1: [z0_1 \sqsubseteq s_1]! Now split on [TmMemList rho z0_1 ell'_1 = TmFalse \/ = TmTrue] *)
    set (D1a := Sub_z0 :: D1).
    assert (HD1a : Forall (wf_fm G1) D1a) by (constructor; [exact HwSub_z0 | exact HD1]).
    pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G1 D1a _ HD1a
                  (two_exhaust_nd G1 D1a (TmMemList rho (tm_shift z0) (tm_shift ell')) HD1a
                     (has_type_MemList rho G1 _ _ Hrho Hz0_1 Hell'_1))) as Hexh_mem.
    eapply ND_OrE; [exact Hexh_mem | |].
    + (* Case 1a: [z0_1 \sqsubseteq s_1] AND [TmMemList z0_1 ell'_1 = TmFalse] -> obtain [y0 <= t1] from [Hprem] and witness [<z0_1, y0> :: L']! *)
      set (Mem_ff := FmEq TyTwo (TmMemList rho (tm_shift z0) (tm_shift ell')) TmFalse).
      assert (HwMem_ff : wf_fm G1 Mem_ff)
        by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_False; exact Hctx1]).
      set (D1b := Mem_ff :: D1a).
      assert (HD1b : Forall (wf_fm G1) D1b) by (constructor; [exact HwMem_ff | exact HD1a]).
      pose proof (ND_Weak _ _ _ _ L_ty _ HcL Hprem) as Hprem1_raw.
      assert (Hprem1 : muPV_nd G1 D1b (FmBForallSub rho eta (tm_shift s_x) (FmBExistsPrec sigma (tm_shift (tm_shift t_x)) psi1))).
      { assert (Heq_p : fm_shift (FmBForallSub rho eta s_x (FmBExistsPrec sigma (tm_shift t_x) psi_x)) =
                        FmBForallSub rho eta (tm_shift s_x) (FmBExistsPrec sigma (tm_shift (tm_shift t_x)) psi1))
          by (unfold psi1, fm_shift; rewrite fm_ren_BForallSub, fm_ren_BExistsPrec, up_ren_tm_shift; reflexivity).
        rewrite Heq_p in Hprem1_raw.
        apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) Hprem1_raw _ HD1b).
        intros f Hf; right; right; right; exact Hf. }
      assert (Hsub_z0_b : muPV_nd G1 D1b Sub_z0)
        by (apply ND_Hyp; [exact Hctx1 | exact HD1b | right; left; reflexivity]).
      pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical) G1 D1b rho eta
                    (tm_shift z0) (tm_shift s_x) (FmBExistsPrec sigma (tm_shift (tm_shift t_x)) psi1)
                    Hz0_1 Hs1 Hprem1 Hsub_z0_b) as Hex_y0.
      unfold fm_subst0 in Hex_y0; rewrite fm_subst_BExistsPrec in Hex_y0.
      assert (Ht1_sub : tm_subst (scons (tm_shift z0) TmVar) (tm_shift (tm_shift t_x)) = tm_shift t_x)
        by (apply tm_subst_scons_shift).
      rewrite Ht1_sub in Hex_y0.
      eapply ND_ExistsE; [exact HwNext1 | exact Hex_y0 |].
      (* Inside [G2 := sigma :: G1], [TmVar 0 = y0 : sigma], [TmVar 1 = L' : L_ty]! *)
      set (G2 := sigma :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      assert (Hy0 : has_type G2 (TmVar 0) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (HL'2 : has_type G2 (TmVar 1) L_ty) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hz0_2 : has_type G2 (tm_shift (tm_shift z0)) rho) by (eapply has_type_weaken; eauto).
      assert (Hell'_2 : has_type G2 (tm_shift (tm_shift ell')) (TyList rho)) by (eapply has_type_weaken; eauto).
      assert (Hs2 : has_type G2 (tm_shift (tm_shift s_x)) eta) by (eapply has_type_weaken; eauto).
      assert (Ht2 : has_type G2 (tm_shift (tm_shift t_x)) tau) by (eapply has_type_weaken; eauto).
      set (psi2 := fm_ren (up_ren (up_ren S)) psi1).
      assert (Hwpsi2 : wf_fm (sigma :: rho :: G2) psi2)
        by (apply (wf_fm_ren (sigma :: rho :: G1) (sigma :: rho :: G2) (up_ren (up_ren S)) psi1 Hwpsi1);
              [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
      assert (Hgoal2_eq :
        fm_shift (BB_Theta rho eta sigma (tm_shift s_x) (tm_shift t_x) (TmCons rho (tm_shift z0) (tm_shift ell')) psi1) =
        BB_Theta rho eta sigma (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))
                 (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell'))) psi2).
      { unfold psi2, fm_shift; rewrite (fm_ren_BB_Theta S _ _ _ _ _ _ _ Hrho);
          cbn [tm_ren]; rewrite tm_ren_Cons; reflexivity. }
      change (muPV_nd G2
        (FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift t_x))) (fm_subst (up_tm (scons (tm_shift z0) TmVar)) psi1) :: map fm_shift D1b)
        (fm_shift (BB_Theta rho eta sigma (tm_shift s_x) (tm_shift t_x) (TmCons rho (tm_shift z0) (tm_shift ell')) psi1))).
      rewrite Hgoal2_eq.
      set (Y0_hyp := FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift t_x))) (fm_subst (up_tm (scons (tm_shift z0) TmVar)) psi1)).
      assert (HwY0 : wf_fm G2 Y0_hyp).
      { apply WF_And; [eapply wf_fm_Prec; [exact Hy0 | exact Ht2] |].
        apply (wf_fm_subst (sigma :: rho :: G1) G2 (up_tm (scons (tm_shift z0) TmVar)) psi1 Hwpsi1 Hctx2).
        intros [|[|k]] ty Hk; simpl in *.
        - inversion Hk; subst; exact Hy0.
        - inversion Hk; subst; exact Hz0_2.
        - apply T_Var; [exact Hctx2 | exact Hk]. }
      set (D2 := Y0_hyp :: map fm_shift D1b).
      assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [exact HwY0 | apply Forall_map_fm_shift; auto]).
      assert (HwNext2 : wf_fm G2 (BB_Theta rho eta sigma (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))
                                           (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell'))) psi2))
        by (eapply wf_fm_BB_Theta; [exact Hrho | exact Hsig | exact Hisig | exact Hs2 | exact Ht2 | apply has_type_Cons; auto | exact Hwpsi2]).
      inversion HwNext2 as [| | | | | | | | G0'' sig0'' body_next2 Hc0'' Hw_body_next2]; subst G0'' sig0'' body_next2.
      set (L_new := TmCons P (TmPair (tm_shift (tm_shift z0)) (TmVar 0)) (TmVar 1)).
      assert (HL_new : has_type G2 L_new L_ty) by (apply has_type_Cons; [apply T_Pair; auto | exact HL'2]).
      apply ND_ExistsI with (t := L_new); [exact Hw_body_next2 | exact HL_new |].
      unfold fm_subst0, FmPrec; cbn [fm_subst];
        rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst];
        rewrite (tm_subst_MemList rho _ _ _ Hrho), !up_tm_tm_shift, !tm_subst_scons_shift,
                tm_subst_True, (subst_L_BB_good_Lz G2 rho sigma L_new (tm_shift (tm_shift t_x)) psi2 Hrho);
        cbn [tm_subst up_tm scons].
      (* Prove norm bound: ||L_new|| <= B_{z0 :: ell'} *)
      assert (Hy0_prec : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift (tm_shift t_x)))))
        by exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx2 HD2 (or_introl eq_refl))).
      assert (Hpsi_y0 : muPV_nd G2 D2 (fm_subst (up_tm (scons (tm_shift z0) TmVar)) psi1))
        by exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx2 HD2 (or_introl eq_refl))).
      assert (Hz0_sub2 : muPV_nd G2 D2 (FmSub rho eta (tm_shift (tm_shift z0)) (tm_shift (tm_shift s_x))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; left; reflexivity]).
      assert (Hz0_norm : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmNorm (tm_shift (tm_shift z0))) (TmNorm (tm_shift (tm_shift s_x))))).
      { pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G2 D2 _ HD2
                      (ND_Ax Intuitionistic _ G2 D2 _ HD2 (Ax_S5_NormMono Intuitionistic G2 rho eta _ _ Hz0_2 Hs2))) as Hnm.
        exact (ND_ImpE _ _ _ _ _ _ Hnm Hz0_sub2). }
      pose proof (ND_Weak _ _ _ _ sigma _ Hsig HL'_norm) as HL'_norm2_raw.
      assert (HL'_norm2 : muPV_nd G2 D2
        (FmSub TyN1 TyN1 (TmNorm (TmVar 1))
                         (B_assoc_list rho (tm_shift (tm_shift ell')) (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))))).
      { unfold fm_shift in HL'_norm2_raw; cbn [fm_ren tm_ren] in HL'_norm2_raw;
          rewrite tm_ren_B_assoc_list in HL'_norm2_raw.
        apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) HL'_norm2_raw _ HD2).
        intros f Hf; right; right; right; exact Hf. }
      (* Direct 3-hypothesis muIPV step bound lifted via hilbert + ND_ImpE! *)
      assert (HLnew_norm : muPV_nd G2 D2
        (FmSub TyN1 TyN1 (TmNorm L_new)
          (B_assoc_list rho (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))
                        (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))))).
      { set (Hn1 := FmSub TyN1 TyN1 (TmNorm (tm_shift (tm_shift z0))) (TmNorm (tm_shift (tm_shift s_x)))).
        set (Hn2 := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift (tm_shift t_x)))).
        set (Hn3 := FmSub TyN1 TyN1 (TmNorm (TmVar 1)) (B_assoc_list rho (tm_shift (tm_shift ell')) (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x)))).
        assert (HD_3 : Forall (wf_fm G2) [Hn1; Hn2; Hn3])
          by (constructor;
                [ apply WF_Sub; [eapply T_Norm; exact Hz0_2 | eapply T_Norm; exact Hs2]
                | constructor;
                    [ apply WF_Sub; [eapply T_Norm; exact Hy0 | eapply T_Norm; exact Ht2]
                    | constructor;
                        [ apply WF_Sub; [eapply T_Norm; exact HL'2 | eapply has_type_B_assoc_list; eauto]
                        | constructor ] ] ]).
        pose proof (B_assoc_list_cons_pair_norm_le_nd rho sigma eta tau G2 [Hn1; Hn2; Hn3]
                      (tm_shift (tm_shift z0)) (TmVar 0) (TmVar 1) (tm_shift (tm_shift ell'))
                      (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))
                      Hrho Hsig HD_3 Hz0_2 Hy0 HL'2 Hell'_2 Hs2 Ht2
                      (ND_Hyp _ _ _ _ _ Hctx2 HD_3 (or_introl eq_refl))
                      (ND_Hyp _ _ _ _ _ Hctx2 HD_3 (or_intror (or_introl eq_refl)))
                      (ND_Hyp _ _ _ _ _ Hctx2 HD_3 (or_intror (or_intror (or_introl eq_refl))))) as Hipv3.
        pose proof (cl_from_muIPV_prv (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G2 D2 _ HD2
                      (nd_to_hilbert Intuitionistic _ (muPV_axiom_wf Intuitionistic) G2 [Hn1; Hn2; Hn3] _ Hipv3)) as Himp3.
        cbn [conj_list] in Himp3.
        exact (ND_ImpE _ _ _ _ _ _ Himp3 (ND_AndI _ _ _ _ _ _ Hz0_norm (ND_AndI _ _ _ _ _ _ Hy0_prec (ND_AndI _ _ _ _ _ _ HL'_norm2 (ND_TopI _ _ _ _ Hctx2 HD2))))). }
      set (Bc2 := B_assoc_list rho (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))
                               (tm_shift (tm_shift s_x)) (tm_shift (tm_shift t_x))).
      assert (HBc2 : has_type G2 Bc2 TyN1)
        by (eapply has_type_B_assoc_list; [exact Hrho | apply has_type_Cons; auto | exact Hs2 | exact Ht2]).
      pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G2 D2 _ HD2
                    (tally_le_own_norm_nd G2 D2 Bc2 HD2 HBc2)) as HBc2_le.
      assert (HLnew_prec : muPV_nd G2 D2 (FmPrec L_new Bc2)).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Classical G2 TyN1 TyN1 TyN1 _ _ _ (T_Norm _ _ _ HL_new) HBc2 (T_Norm _ _ _ HBc2))]
          | apply ND_AndI; [exact HLnew_norm | exact HBc2_le] ]. }
      apply ND_AndI; [exact HLnew_prec | apply ND_AndI; [exact HLnew_norm |]].
      (* Now verify lookup on [G3 := rho :: G2] for every [z : rho] with [z \sqsubseteq s] and [TmMemList rho z (z0 :: ell') = TmTrue]! *)
      set (G3 := rho :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      assert (Hz : has_type G3 (TmVar 0) rho) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hy0_3 : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (HL'3 : has_type G3 (TmVar 2) L_ty) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hz0_3 : has_type G3 (tm_shift (tm_shift (tm_shift z0))) rho) by (eapply has_type_weaken; eauto).
      assert (Hell'_3 : has_type G3 (tm_shift (tm_shift (tm_shift ell'))) (TyList rho)) by (eapply has_type_weaken; eauto).
      assert (Hs3 : has_type G3 (tm_shift (tm_shift (tm_shift s_x))) eta) by (eapply has_type_weaken; eauto).
      assert (Ht3 : has_type G3 (tm_shift (tm_shift (tm_shift t_x))) tau) by (eapply has_type_weaken; eauto).
      assert (HwSub3 : wf_fm G3 (FmSub rho eta (TmVar 0) (tm_shift (tm_shift (tm_shift s_x)))))
        by (apply WF_Sub; auto).
      set (Cons3 := tm_shift (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))).
      assert (HCons3_eq : Cons3 = TmCons rho (tm_shift (tm_shift (tm_shift z0))) (tm_shift (tm_shift (tm_shift ell'))))
        by (unfold Cons3, tm_shift; rewrite tm_ren_Cons; reflexivity).
      assert (HwMem3 : wf_fm G3 (FmEq TyTwo (TmMemList rho (TmVar 0) Cons3) TmTrue))
        by (rewrite HCons3_eq; apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; exact Hctx3]).
      apply ND_ForallI; [exact Hrho | exact Hctx2 | exact HD2 |].
      apply ND_ImpI; [exact HwSub3 | apply ND_ImpI; [exact HwMem3 |]].
      set (D3 := FmEq TyTwo (TmMemList rho (TmVar 0) Cons3) TmTrue
                 :: FmSub rho eta (TmVar 0) (tm_shift (tm_shift (tm_shift s_x)))
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G3) D3)
        by (constructor; [exact HwMem3 | constructor; [exact HwSub3 | apply Forall_map_fm_shift; auto]]).
      (* Split on [eq_tm rho z0_3 z = TmFalse \/ = TmTrue] via [two_exhaust_nd]! *)
      pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3 _ HD3
                    (two_exhaust_nd G3 D3 (eq_tm rho (tm_shift (tm_shift (tm_shift z0))) (TmVar 0)) HD3
                      (has_type_eq_tm rho G3 _ _ Hrho Hz0_3 Hz))) as Hexh_eq.
      eapply ND_OrE; [exact Hexh_eq | |].
      * (* Miss: [eq_tm rho z0_3 z = TmFalse] -> [assoc(L_new, z) = assoc(L', z)] and [TmMemList z ell'_3 = TmTrue]! *)
        set (Eq_ff := FmEq TyTwo (eq_tm rho (tm_shift (tm_shift (tm_shift z0))) (TmVar 0)) TmFalse).
        assert (HwEq_ff : wf_fm G3 Eq_ff)
          by (apply WF_Eq; [apply (has_type_eq_tm rho); auto | apply has_type_False; exact Hctx3]).
        set (D3m := Eq_ff :: D3).
        assert (HD3m : Forall (wf_fm G3) D3m) by (constructor; [exact HwEq_ff | exact HD3]).
        assert (HLnew_sh : tm_shift L_new = TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2))
          by (unfold L_new, tm_shift; rewrite tm_ren_Cons; reflexivity).
        rewrite HLnew_sh.
        (* Prove [assoc(L_new3, z) = assoc(L'3, z)] in D3m *)
        assert (Hassoc_miss : muPV_nd G3 D3m
          (FmEq sigma
            (TmAssoc rho sigma (TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2)) (TmVar 0))
            (TmAssoc rho sigma (TmVar 2) (TmVar 0)))).
        { pose proof (assoc_cons_pair_miss_nd rho sigma G3 [Eq_ff]
                        (tm_shift (tm_shift (tm_shift z0))) (TmVar 1) (TmVar 2) (TmVar 0)
                        Hrho Hsig Hisig (Forall_cons _ HwEq_ff (Forall_nil _)) Hz0_3 Hy0_3 HL'3 Hz
                        (ND_Hyp _ _ _ _ _ Hctx3 (Forall_cons _ HwEq_ff (Forall_nil _)) (or_introl eq_refl))) as Hmiss_ipv.
          pose proof (cl_from_muIPV_prv (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3m _ HD3m
                        (nd_to_hilbert Intuitionistic _ (muPV_axiom_wf Intuitionistic) G3 [Eq_ff] _ Hmiss_ipv)) as Hmiss_imp.
          cbn [conj_list] in Hmiss_imp.
          exact (ND_ImpE _ _ _ _ _ _ Hmiss_imp (ND_AndI _ _ _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx3 HD3m (or_introl eq_refl)) (ND_TopI _ _ _ _ Hctx3 HD3m))). }
        (* Prove [TmMemList rho z ell'_3 = TmTrue] from [TmMemList rho z Cons3 = TmTrue] and [Eq_ff] *)
        assert (Hmem_ell' : muPV_nd G3 D3m (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell')))) TmTrue)).
        { pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3m _ HD3m
                        (memList_cons_true_iff_nd rho G3 D3m (TmVar 0) (tm_shift (tm_shift (tm_shift z0)))
                           (tm_shift (tm_shift (tm_shift ell'))) Hrho HD3m Hz Hz0_3 Hell'_3)) as Hmc_iff.
          assert (Hmem_c : muPV_nd G3 D3m (FmEq TyTwo (TmMemList rho (TmVar 0) (TmCons rho (tm_shift (tm_shift (tm_shift z0))) (tm_shift (tm_shift (tm_shift ell'))))) TmTrue))
            by (rewrite <- HCons3_eq; apply ND_Hyp; [exact Hctx3 | exact HD3m | right; left; reflexivity]).
          pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hmc_iff) Hmem_c) as Hor_z.
          assert (HwMem_r : wf_fm G3 (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell')))) TmTrue))
            by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx3]).
          eapply ND_OrE; [exact Hor_z | | apply ND_Hyp; [exact Hctx3 | constructor; [exact HwMem_r | exact HD3m] | left; reflexivity]].
          (* Contradict [z = z0_3] with [Eq_ff] *)
          set (D3e := FmEq rho (TmVar 0) (tm_shift (tm_shift (tm_shift z0))) :: D3m).
          assert (HD3e : Forall (wf_fm G3) D3e) by (constructor; [apply WF_Eq; auto | exact HD3m]).
          apply ND_BotE; [exact HwMem_r |].
          pose proof (nd_eq_sym Classical _ (muPV_axiom_wf Classical) G3 D3e rho _ _ Hz Hz0_3
                        (ND_Hyp _ _ _ _ _ Hctx3 HD3e (or_introl eq_refl))) as Hz0_eq_z.
          pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3e _ HD3e
                        (lemma_5_1_a_eq_iff_nd rho G3 D3e (tm_shift (tm_shift (tm_shift z0))) (TmVar 0) Hrho HD3e Hz0_3 Hz)) as Heq_iff.
          pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Heq_iff) Hz0_eq_z) as Heq_tt.
          assert (Heq_ff : muPV_nd G3 D3e Eq_ff) by (apply ND_Hyp; [exact Hctx3 | exact HD3e | right; left; reflexivity]).
          pose proof (nd_eq_trans Classical _ (muPV_axiom_wf Classical) G3 D3e TyTwo TmFalse _ TmTrue
                        (has_type_False G3 Hctx3) (has_type_eq_tm rho G3 _ _ Hrho Hz0_3 Hz) (has_type_True G3 Hctx3)
                        (nd_eq_sym Classical _ (muPV_axiom_wf Classical) G3 D3e TyTwo _ _ (has_type_eq_tm rho G3 _ _ Hrho Hz0_3 Hz) (has_type_False G3 Hctx3) Heq_ff)
                        Heq_tt) as Hft.
          pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3e _ HD3e
                        (false_neq_true_nd G3 D3e Hctx3 HD3e)) as Hnft.
          exact (ND_ImpE _ _ _ _ _ _ Hnft Hft). }
        (* Instantiate [HL'_fa] weakened to [G3, D3m] at [TmVar 0] *)
        pose proof (ND_Weak _ _ _ _ rho _ Hrho (ND_Weak _ _ _ _ sigma _ Hsig HL'_fa)) as HL'_fa3_raw.
        assert (HL'_fa3 : muPV_nd G3 D3m
          (FmBForallSub rho eta (tm_shift (tm_shift (tm_shift s_x)))
            (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift (tm_shift ell'))))) TmTrue)
                   (fm_ren (up_ren (fun i => S (S i))) (BB_good_Lz rho sigma t_x psi_x))))).
        { assert (Hren_fa :
            fm_shift (fm_shift
              (FmBForallSub rho eta (tm_shift s_x)
                (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue)
                       (BB_good_Lz rho sigma t_x psi_x)))) =
            FmBForallSub rho eta (tm_shift (tm_shift (tm_shift s_x)))
              (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift (tm_shift ell'))))) TmTrue)
                     (fm_ren (up_ren (fun i => S (S i))) (BB_good_Lz rho sigma t_x psi_x)))).
          { unfold fm_shift; rewrite !fm_ren_BForallSub; f_equal.
            cbn [fm_ren tm_ren]; rewrite !(tm_ren_MemList rho _ _ _ Hrho), !tm_ren_True; cbn [tm_ren up_ren].
            f_equal; [f_equal; f_equal; unfold tm_shift; rewrite !tm_ren_comp; reflexivity |].
            rewrite !fm_ren_comp; apply fm_ren_ext; intros [|k]; reflexivity. }
          rewrite Hren_fa in HL'_fa3_raw.
          apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) HL'_fa3_raw _ HD3m).
          intros f Hf; rewrite in_map_iff in Hf; destruct Hf as [f1 [<- Hf1]];
          rewrite in_map_iff in Hf1; destruct Hf1 as [f0 [<- Hf0]].
          right; right; right; apply in_map; right; right; right; apply in_map; exact Hf0. }
        assert (Hz_sub3 : muPV_nd G3 D3m (FmSub rho eta (TmVar 0) (tm_shift (tm_shift (tm_shift s_x)))))
          by (apply ND_Hyp; [exact Hctx3 | exact HD3m | right; right; left; reflexivity]).
        pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical) G3 D3m rho eta
                      (TmVar 0) (tm_shift (tm_shift (tm_shift s_x))) _ Hz Hs3 HL'_fa3 Hz_sub3) as Hgood_imp.
        unfold fm_subst0 in Hgood_imp; cbn [fm_subst tm_subst] in Hgood_imp;
          rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_scons_shift, tm_subst_True in Hgood_imp;
          cbn [tm_subst scons] in Hgood_imp.
        pose proof (ND_ImpE _ _ _ _ _ _ Hgood_imp Hmem_ell') as Hgood_L'.
        assert (Hgood_eq :
          fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren (fun i => S (S i))) (BB_good_Lz rho sigma t_x psi_x)) =
          FmAnd (FmPrec (TmAssoc rho sigma (TmVar 2) (TmVar 0)) (tm_shift (tm_shift (tm_shift t_x))))
                (fm_subst0 (TmAssoc rho sigma (TmVar 2) (TmVar 0)) psi2)).
        { unfold BB_good_Lz, BB_assoc_sub, psi2, psi1, FmPrec, fm_subst0;
            rewrite !fm_ren_comp, !fm_subst_ren; cbn [fm_subst tm_subst];
            rewrite !(tm_subst_Assoc rho sigma _ _ _ Hrho); cbn [tm_subst up_ren scons].
          f_equal.
          - f_equal; f_equal; unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; apply tm_subst_ext; intro k; reflexivity.
          - rewrite ?fm_ren_subst, ?fm_subst_comp, ?fm_subst_ren, ?fm_subst_comp;
              apply fm_subst_ext; intros [|[|k]]; simpl;
              [rewrite ?(tm_subst_Assoc rho sigma _ _ _ Hrho), ?(tm_ren_Assoc rho sigma _ _ _ Hrho); reflexivity | reflexivity | reflexivity]. }
        rewrite Hgood_eq in Hgood_L'.
        (* Transport from [TmAssoc rho sigma (TmVar 2) (TmVar 0)] to [TmAssoc rho sigma (Cons ...) (TmVar 0)] via [Hassoc_miss] *)
        set (F_tpl := FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift (tm_shift (tm_shift t_x))))) psi2).
        assert (HwF_tpl : wf_fm (sigma :: G3) F_tpl)
          by (apply WF_And;
                [ eapply wf_fm_Prec; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto]
                | exact Hwpsi2 ]).
        assert (HF_sub : forall a_tm,
          fm_subst0 a_tm F_tpl =
          FmAnd (FmPrec a_tm (tm_shift (tm_shift (tm_shift t_x)))) (fm_subst0 a_tm psi2))
          by (intro a_tm; unfold F_tpl, FmPrec, fm_subst0; cbn [fm_subst tm_subst scons];
              rewrite tm_subst_scons_shift; reflexivity).
        rewrite <- (HF_sub (TmAssoc rho sigma (TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2)) (TmVar 0))).
        rewrite <- (HF_sub (TmAssoc rho sigma (TmVar 2) (TmVar 0))) in Hgood_L'.
        eapply ND_EqE;
          [ exact HwF_tpl
          | apply (nd_eq_sym Classical _ (muPV_axiom_wf Classical) G3 D3m sigma _ _
                     (has_type_Assoc rho sigma G3 _ _ Hrho Hsig Hisig (has_type_Cons G3 P _ _ (T_Pair _ _ _ _ _ Hz0_3 Hy0_3) HL'3) Hz)
                     (has_type_Assoc rho sigma G3 _ _ Hrho Hsig Hisig HL'3 Hz) Hassoc_miss)
          | exact Hgood_L' ].
      * (* Hit: [eq_tm rho z0_3 z = TmTrue] -> [z0_3 = z] and [assoc(L_new3, z) = y0_3]! *)
        set (Eq_tt := FmEq TyTwo (eq_tm rho (tm_shift (tm_shift (tm_shift z0))) (TmVar 0)) TmTrue).
        assert (HwEq_tt : wf_fm G3 Eq_tt)
          by (apply WF_Eq; [apply (has_type_eq_tm rho); auto | apply has_type_True; exact Hctx3]).
        set (D3h := Eq_tt :: D3).
        assert (HD3h : Forall (wf_fm G3) D3h) by (constructor; [exact HwEq_tt | exact HD3]).
        assert (HLnew_sh : tm_shift L_new = TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2))
          by (unfold L_new, tm_shift; rewrite tm_ren_Cons; reflexivity).
        rewrite HLnew_sh.
        pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3h _ HD3h
                      (lemma_5_1_a_eq_iff_nd rho G3 D3h (tm_shift (tm_shift (tm_shift z0))) (TmVar 0) Hrho HD3h Hz0_3 Hz)) as Heq_iff.
        pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Heq_iff)
                      (ND_Hyp _ _ _ _ _ Hctx3 HD3h (or_introl eq_refl))) as Hz0_eq_z.
        assert (Hassoc_hit : muPV_nd G3 D3h
          (FmEq sigma
            (TmAssoc rho sigma (TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2)) (TmVar 0))
            (TmVar 1))).
        { set (Ez := FmEq rho (tm_shift (tm_shift (tm_shift z0))) (TmVar 0)).
          assert (HwEz : wf_fm G3 Ez) by (apply WF_Eq; auto).
          pose proof (assoc_cons_pair_hit_nd rho sigma G3 [Ez]
                        (tm_shift (tm_shift (tm_shift z0))) (TmVar 1) (TmVar 2) (TmVar 0)
                        Hrho Hsig Hisig (Forall_cons _ HwEz (Forall_nil _)) Hz0_3 Hy0_3 HL'3 Hz
                        (ND_Hyp _ _ _ _ _ Hctx3 (Forall_cons _ HwEz (Forall_nil _)) (or_introl eq_refl))) as Hhit_ipv.
          pose proof (cl_from_muIPV_prv (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G3 D3h _ HD3h
                        (nd_to_hilbert Intuitionistic _ (muPV_axiom_wf Intuitionistic) G3 [Ez] _ Hhit_ipv)) as Hhit_imp.
          cbn [conj_list] in Hhit_imp.
          exact (ND_ImpE _ _ _ _ _ _ Hhit_imp (ND_AndI _ _ _ _ _ _ Hz0_eq_z (ND_TopI _ _ _ _ Hctx3 HD3h))). }
        (* From [Hy0_prec] and [Hpsi_y0] weakened to [G3, D3h], transport [z0_3 -> z] and [y0_3 -> assoc]! *)
        pose proof (ND_Weak _ _ _ _ rho _ Hrho Hy0_prec) as Hy0_prec3_raw.
        assert (Hy0_prec3 : muPV_nd G3 D3h (FmPrec (TmVar 1) (tm_shift (tm_shift (tm_shift t_x))))).
        { apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) Hy0_prec3_raw _ HD3h).
          intros f Hf; right; right; right; exact Hf. }
        pose proof (ND_Weak _ _ _ _ rho _ Hrho Hpsi_y0) as Hpsi_y0_3_raw.
        assert (Hpsi_z0_y0 : muPV_nd G3 D3h (fm_subst (scons (TmVar 1) (scons (tm_shift (tm_shift (tm_shift z0))) (fun k => TmVar (S k)))) psi2)).
        { assert (Heq_p :
            fm_shift (fm_subst (up_tm (scons (tm_shift z0) TmVar)) psi1) =
            fm_subst (scons (TmVar 1) (scons (tm_shift (tm_shift (tm_shift z0))) (fun k => TmVar (S k)))) psi2).
          { unfold psi2, psi1, fm_shift; rewrite fm_ren_subst, !fm_subst_ren;
              apply fm_subst_ext; intros [|[|k]]; reflexivity. }
          rewrite Heq_p in Hpsi_y0_3_raw.
          apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) Hpsi_y0_3_raw _ HD3h).
          intros f Hf; right; right; right; exact Hf. }
        (* Transport [z0_3 = TmVar 0] inside [psi2] *)
        set (P_z := fm_subst (scons (TmVar 2) (scons (TmVar 0) (fun k => TmVar (S (S k)))))
                             (fm_ren (up_ren (up_ren S)) psi2)).
        (* Simpler: [fm_ren (scons 2 (scons 0 (fun k => S (S k)))) psi2] in [rho :: G3]! *)
        set (P_z' := fm_ren (fun i => match i with 0 => 2 | 1 => 0 | S (S k) => S (S k) end) psi2).
        assert (HwP_z' : wf_fm (rho :: G3) P_z').
        { apply (wf_fm_ren (sigma :: rho :: G2) (rho :: G3) _ psi2 Hwpsi2);
            [apply wf_ctx_cons; auto | intros [|[|k]] ty Hk; exact Hk]. }
        assert (HP_z'_sub : forall z_tm,
          fm_subst0 z_tm P_z' =
          fm_subst (scons (TmVar 1) (scons z_tm (fun k => TmVar (S k)))) psi2).
        { intro z_tm; unfold P_z', fm_subst0; rewrite fm_subst_ren;
            apply fm_subst_ext; intros [|[|k]]; reflexivity. }
        assert (Hpsi_z_y0 : muPV_nd G3 D3h (fm_subst0 (TmVar 1) psi2)).
        { assert (Heq1 : fm_subst0 (TmVar 1) psi2 = fm_subst0 (TmVar 0) P_z')
            by (rewrite HP_z'_sub; unfold fm_subst0; apply fm_subst_ext; intros [|[|k]]; reflexivity).
          rewrite Heq1; eapply ND_EqE; [exact HwP_z' | exact Hz0_eq_z | rewrite HP_z'_sub; exact Hpsi_z0_y0]. }
        assert (Hgood_y0 : muPV_nd G3 D3h
          (FmAnd (FmPrec (TmVar 1) (tm_shift (tm_shift (tm_shift t_x)))) (fm_subst0 (TmVar 1) psi2)))
          by (apply ND_AndI; [exact Hy0_prec3 | exact Hpsi_z_y0]).
        (* Now transport [TmVar 1 = assoc(L_new3, z)]! *)
        set (F_tpl := FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift (tm_shift (tm_shift t_x))))) psi2).
        assert (HwF_tpl : wf_fm (sigma :: G3) F_tpl)
          by (apply WF_And;
                [ eapply wf_fm_Prec; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto]
                | exact Hwpsi2 ]).
        assert (HF_sub : forall a_tm,
          fm_subst0 a_tm F_tpl =
          FmAnd (FmPrec a_tm (tm_shift (tm_shift (tm_shift t_x)))) (fm_subst0 a_tm psi2))
          by (intro a_tm; unfold F_tpl, FmPrec, fm_subst0; cbn [fm_subst tm_subst scons];
              rewrite tm_subst_scons_shift; reflexivity).
        rewrite <- (HF_sub (TmAssoc rho sigma (TmCons P (TmPair (tm_shift (tm_shift (tm_shift z0))) (TmVar 1)) (TmVar 2)) (TmVar 0))).
        rewrite <- (HF_sub (TmVar 1)) in Hgood_y0.
        eapply ND_EqE;
          [ exact HwF_tpl
          | apply (nd_eq_sym Classical _ (muPV_axiom_wf Classical) G3 D3h sigma _ _
                     (has_type_Assoc rho sigma G3 _ _ Hrho Hsig Hisig (has_type_Cons G3 P _ _ (T_Pair _ _ _ _ _ Hz0_3 Hy0_3) HL'3) Hz)
                     Hy0_3 Hassoc_hit)
          | exact Hgood_y0 ].
    + (* Case 1b: [TmMemList rho z0_1 ell'_1 = TmTrue] -> keep [L := L' = TmVar 0]! *)
      set (Mem_tt := FmEq TyTwo (TmMemList rho (tm_shift z0) (tm_shift ell')) TmTrue).
      assert (HwMem_tt : wf_fm G1 Mem_tt)
        by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx1]).
      set (D1c := Mem_tt :: D1a).
      assert (HD1c : Forall (wf_fm G1) D1c) by (constructor; [exact HwMem_tt | exact HD1a]).
      apply ND_ExistsI with (t := TmVar 0); [exact Hw_body_next1 | exact HL' |].
      unfold fm_subst0, FmPrec; cbn [fm_subst];
        rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst];
        rewrite (tm_subst_MemList rho _ _ _ Hrho), !up_tm_tm_shift, !tm_subst_scons_shift,
                tm_subst_True, (subst_L_BB_good_Lz G1 rho sigma (TmVar 0) (tm_shift t_x) psi1 Hrho);
        cbn [tm_subst up_tm scons].
      set (Bc_1 := B_assoc_list rho (TmCons rho (tm_shift z0) (tm_shift ell')) (tm_shift s_x) (tm_shift t_x)).
      assert (HBc_1 : has_type G1 Bc_1 TyN1)
        by (eapply has_type_B_assoc_list; [exact Hrho | apply has_type_Cons; auto | exact Hs1 | exact Ht1]).
      assert (HL'_nn : muPV_nd G1 D1c (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) Bc_1))
        by (apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) HL'_norm_next _ HD1c); intros f Hf; right; right; exact Hf).
      pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G1 D1c _ HD1c
                    (tally_le_own_norm_nd G1 D1c Bc_1 HD1c HBc_1)) as HBc_le.
      assert (HL'_pr : muPV_nd G1 D1c (FmPrec (TmVar 0) Bc_1)).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD1c | apply (Ax_S5_Trans Classical G1 TyN1 TyN1 TyN1 _ _ _ (T_Norm _ _ _ HL') HBc_1 (T_Norm _ _ _ HBc_1))]
          | apply ND_AndI; [exact HL'_nn | exact HBc_le] ]. }
      apply ND_AndI; [exact HL'_pr | apply ND_AndI; [exact HL'_nn |]].
      (* For every [z : rho] in [G2' := rho :: G1], [TmMemList z (z0 :: ell') = TmTrue] implies [TmMemList z ell' = TmTrue]! *)
      set (G2' := rho :: G1).
      assert (Hctx2' : wf_ctx G2' = true) by (apply wf_ctx_cons; auto).
      assert (Hz : has_type G2' (TmVar 0) rho) by (apply T_Var; [exact Hctx2' | reflexivity]).
      assert (Hz0_2' : has_type G2' (tm_shift (tm_shift z0)) rho) by (eapply has_type_weaken; eauto).
      assert (Hell'_2' : has_type G2' (tm_shift (tm_shift ell')) (TyList rho)) by (eapply has_type_weaken; eauto).
      assert (Hs2' : has_type G2' (tm_shift (tm_shift s_x)) eta) by (eapply has_type_weaken; eauto).
      assert (HwSub2' : wf_fm G2' (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s_x)))) by (apply WF_Sub; auto).
      assert (HCons2'_eq : tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')) =
                           TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))
        by (unfold tm_shift; rewrite tm_ren_Cons; reflexivity).
      assert (HwMem2' : wf_fm G2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')))) TmTrue))
        by (rewrite HCons2'_eq; apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; exact Hctx2']).
      apply ND_ForallI; [exact Hrho | exact Hctx1 | exact HD1c |].
      apply ND_ImpI; [exact HwSub2' | apply ND_ImpI; [exact HwMem2' |]].
      set (D2' := FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')))) TmTrue
                  :: FmSub rho eta (TmVar 0) (tm_shift (tm_shift s_x))
                  :: map fm_shift D1c).
      assert (HD2' : Forall (wf_fm G2') D2')
        by (constructor; [exact HwMem2' | constructor; [exact HwSub2' | apply Forall_map_fm_shift; auto]]).
      assert (Hmem_ell' : muPV_nd G2' D2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue)).
      { pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G2' D2' _ HD2'
                      (memList_cons_true_iff_nd rho G2' D2' (TmVar 0) (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell'))
                         Hrho HD2' Hz Hz0_2' Hell'_2')) as Hmc_iff.
        assert (Hmem_c : muPV_nd G2' D2' (FmEq TyTwo (TmMemList rho (TmVar 0) (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))) TmTrue))
          by (rewrite <- HCons2'_eq; apply ND_Hyp; [exact Hctx2' | exact HD2' | left; reflexivity]).
        pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hmc_iff) Hmem_c) as Hor_z.
        assert (HwMem_r : wf_fm G2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue))
          by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx2']).
        eapply ND_OrE; [exact Hor_z | | apply ND_Hyp; [exact Hctx2' | constructor; [exact HwMem_r | exact HD2'] | left; reflexivity]].
        (* When [z = z0], rewrite [z0 -> z] in [Mem_tt] *)
        set (D2e := FmEq rho (TmVar 0) (tm_shift (tm_shift z0)) :: D2').
        assert (HD2e : Forall (wf_fm G2') D2e) by (constructor; [apply WF_Eq; auto | exact HD2']).
        assert (Hmem_z0 : muPV_nd G2' D2e (FmEq TyTwo (TmMemList rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell'))) TmTrue)).
        { assert (Hh_z0 : muPV_nd G2' D2e (fm_shift Mem_tt))
            by (apply ND_Hyp; [exact Hctx2' | exact HD2e | right; right; right; left; reflexivity]).
          unfold Mem_tt, fm_shift in Hh_z0; cbn [fm_ren] in Hh_z0;
            rewrite (tm_ren_MemList rho _ _ _ Hrho), tm_ren_True in Hh_z0; exact Hh_z0. }
        set (F_m := FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell')))) TmTrue).
        assert (HwF_m : wf_fm (rho :: G2') F_m)
          by (apply WF_Eq; [apply has_type_MemList; [exact Hrho | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto] | apply has_type_True; apply wf_ctx_cons; auto]).
        assert (HF_m_sub : forall u_tm, fm_subst0 u_tm F_m = FmEq TyTwo (TmMemList rho u_tm (tm_shift (tm_shift ell'))) TmTrue).
        { intro u_tm; unfold F_m, fm_subst0; cbn [fm_subst];
            rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_scons_shift, tm_subst_True; reflexivity. }
        rewrite <- (HF_m_sub (TmVar 0)); rewrite <- (HF_m_sub (tm_shift (tm_shift z0))) in Hmem_z0.
        eapply ND_EqE;
          [ exact HwF_m
          | apply (nd_eq_sym Classical _ (muPV_axiom_wf Classical) G2' D2e rho _ _ Hz Hz0_2'
                     (ND_Hyp _ _ _ _ _ Hctx2' HD2e (or_introl eq_refl)))
          | exact Hmem_z0 ]. }
      (* Now apply [HL'_fa] weakened to [G2', D2'] at [TmVar 0] *)
      pose proof (ND_Weak _ _ _ _ rho _ Hrho HL'_fa) as HL'_fa2_raw.
      assert (HL'_fa2 : muPV_nd G2' D2'
        (FmBForallSub rho eta (tm_shift (tm_shift s_x))
          (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell')))) TmTrue)
                 (fm_ren (up_ren S) (BB_good_Lz rho sigma t_x psi_x))))).
      { unfold fm_shift in HL'_fa2_raw; rewrite fm_ren_BForallSub in HL'_fa2_raw;
          cbn [fm_ren] in HL'_fa2_raw; rewrite (tm_ren_MemList rho _ _ _ Hrho), up_ren_tm_shift, tm_ren_True in HL'_fa2_raw;
          cbn [tm_ren up_ren] in HL'_fa2_raw.
        apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) HL'_fa2_raw _ HD2').
        intros f Hf; rewrite in_map_iff in Hf; destruct Hf as [f0 [<- Hf0]].
        right; right; apply in_map; right; right; exact Hf0. }
      pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical) G2' D2' rho eta
                    (TmVar 0) (tm_shift (tm_shift s_x)) _ Hz Hs2' HL'_fa2
                    (ND_Hyp _ _ _ _ _ Hctx2' HD2' (or_intror (or_introl eq_refl)))) as Hgood_imp.
      unfold fm_subst0 in Hgood_imp; cbn [fm_subst tm_subst] in Hgood_imp;
        rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_scons_shift, tm_subst_True in Hgood_imp;
        cbn [tm_subst scons] in Hgood_imp;
        fold (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (BB_good_Lz rho sigma t_x psi_x))) in Hgood_imp;
        rewrite fm_subst0_Var0_up_ren_S in Hgood_imp.
      pose proof (ND_ImpE _ _ _ _ _ _ Hgood_imp Hmem_ell') as Hgood_res.
      assert (Heq_res : BB_good_Lz rho sigma t_x psi_x =
        FmAnd (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t_x)))
              (fm_subst0 (TmAssoc rho sigma (TmVar 1) (TmVar 0)) psi1))
        by reflexivity.
      rewrite Heq_res in Hgood_res; exact Hgood_res.
  - (* Case 2: [\neg(z0_1 \sqsubseteq s_1)] -> keep [L := L' = TmVar 0]! Any [z \sqsubseteq s_1] cannot equal [z0_1]! *)
    set (D1n := FmNot Sub_z0 :: D1).
    assert (HD1n : Forall (wf_fm G1) D1n) by (constructor; [apply wf_fm_Not; exact HwSub_z0 | exact HD1]).
    apply ND_ExistsI with (t := TmVar 0); [exact Hw_body_next1 | exact HL' |].
    unfold fm_subst0, FmPrec; cbn [fm_subst];
      rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst];
      rewrite (tm_subst_MemList rho _ _ _ Hrho), !up_tm_tm_shift, !tm_subst_scons_shift,
              tm_subst_True, (subst_L_BB_good_Lz G1 rho sigma (TmVar 0) (tm_shift t_x) psi1 Hrho);
      cbn [tm_subst up_tm scons].
    set (Bc_1 := B_assoc_list rho (TmCons rho (tm_shift z0) (tm_shift ell')) (tm_shift s_x) (tm_shift t_x)).
    assert (HBc_1 : has_type G1 Bc_1 TyN1)
      by (eapply has_type_B_assoc_list; [exact Hrho | apply has_type_Cons; auto | exact Hs1 | exact Ht1]).
    assert (HL'_nn : muPV_nd G1 D1n (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) Bc_1))
      by (apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical) G1 D1 _ _ (wf_fm_Not _ _ HwSub_z0) HL'_norm_next)).
    pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G1 D1n _ HD1n
                  (tally_le_own_norm_nd G1 D1n Bc_1 HD1n HBc_1)) as HBc_le.
    assert (HL'_pr : muPV_nd G1 D1n (FmPrec (TmVar 0) Bc_1)).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1n | apply (Ax_S5_Trans Classical G1 TyN1 TyN1 TyN1 _ _ _ (T_Norm _ _ _ HL') HBc_1 (T_Norm _ _ _ HBc_1))]
        | apply ND_AndI; [exact HL'_nn | exact HBc_le] ]. }
    apply ND_AndI; [exact HL'_pr | apply ND_AndI; [exact HL'_nn |]].
    set (G2' := rho :: G1).
    assert (Hctx2' : wf_ctx G2' = true) by (apply wf_ctx_cons; auto).
    assert (Hz : has_type G2' (TmVar 0) rho) by (apply T_Var; [exact Hctx2' | reflexivity]).
    assert (Hz0_2' : has_type G2' (tm_shift (tm_shift z0)) rho) by (eapply has_type_weaken; eauto).
    assert (Hell'_2' : has_type G2' (tm_shift (tm_shift ell')) (TyList rho)) by (eapply has_type_weaken; eauto).
    assert (Hs2' : has_type G2' (tm_shift (tm_shift s_x)) eta) by (eapply has_type_weaken; eauto).
    assert (HwSub2' : wf_fm G2' (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s_x)))) by (apply WF_Sub; auto).
    assert (HCons2'_eq : tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')) =
                         TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))
      by (unfold tm_shift; rewrite tm_ren_Cons; reflexivity).
    assert (HwMem2' : wf_fm G2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')))) TmTrue))
      by (rewrite HCons2'_eq; apply WF_Eq; [apply has_type_MemList; [exact Hrho | exact Hz | apply has_type_Cons; auto] | apply has_type_True; exact Hctx2']).
    apply ND_ForallI; [exact Hrho | exact Hctx1 | exact HD1n |].
    apply ND_ImpI; [exact HwSub2' | apply ND_ImpI; [exact HwMem2' |]].
    set (D2' := FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (TmCons rho (tm_shift z0) (tm_shift ell')))) TmTrue
                :: FmSub rho eta (TmVar 0) (tm_shift (tm_shift s_x))
                :: map fm_shift D1n).
    assert (HD2' : Forall (wf_fm G2') D2')
      by (constructor; [exact HwMem2' | constructor; [exact HwSub2' | apply Forall_map_fm_shift; auto]]).
    assert (Hmem_ell' : muPV_nd G2' D2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue)).
    { pose proof (cl_from_muIPV_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ H => H) G2' D2' _ HD2'
                    (memList_cons_true_iff_nd rho G2' D2' (TmVar 0) (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell'))
                       Hrho HD2' Hz Hz0_2' Hell'_2')) as Hmc_iff.
      assert (Hmem_c : muPV_nd G2' D2' (FmEq TyTwo (TmMemList rho (TmVar 0) (TmCons rho (tm_shift (tm_shift z0)) (tm_shift (tm_shift ell')))) TmTrue))
        by (rewrite <- HCons2'_eq; apply ND_Hyp; [exact Hctx2' | exact HD2' | left; reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hmc_iff) Hmem_c) as Hor_z.
      assert (HwMem_r : wf_fm G2' (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell'))) TmTrue))
        by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx2']).
      eapply ND_OrE; [exact Hor_z | | apply ND_Hyp; [exact Hctx2' | constructor; [exact HwMem_r | exact HD2'] | left; reflexivity]].
      (* Contradict [z = z0_2'] + [z <= s_2'] with [~Sub_z0]! *)
      set (D2e := FmEq rho (TmVar 0) (tm_shift (tm_shift z0)) :: D2').
      assert (HD2e : Forall (wf_fm G2') D2e) by (constructor; [apply WF_Eq; auto | exact HD2']).
      apply ND_BotE; [exact HwMem_r |].
      pose proof (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical) G2' D2e rho eta
                    (TmVar 0) (tm_shift (tm_shift z0)) (tm_shift (tm_shift s_x)) Hz Hz0_2' Hs2'
                    (ND_Hyp _ _ _ _ _ Hctx2' HD2e (or_introl eq_refl))
                    (ND_Hyp _ _ _ _ _ Hctx2' HD2e (or_intror (or_intror (or_introl eq_refl))))) as Hz0_sub.
      assert (HnSub_z0 : muPV_nd G2' D2e (FmNot (FmSub rho eta (tm_shift (tm_shift z0)) (tm_shift (tm_shift s_x)))))
        by (apply ND_Hyp; [exact Hctx2' | exact HD2e | right; right; right; left; reflexivity]).
      exact (ND_ImpE _ _ _ _ _ _ HnSub_z0 Hz0_sub). }
    pose proof (ND_Weak _ _ _ _ rho _ Hrho HL'_fa) as HL'_fa2_raw.
    assert (HL'_fa2 : muPV_nd G2' D2'
      (FmBForallSub rho eta (tm_shift (tm_shift s_x))
        (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell')))) TmTrue)
               (fm_ren (up_ren S) (BB_good_Lz rho sigma t_x psi_x))))).
    { unfold fm_shift in HL'_fa2_raw; rewrite fm_ren_BForallSub in HL'_fa2_raw;
        cbn [fm_ren] in HL'_fa2_raw; rewrite (tm_ren_MemList rho _ _ _ Hrho), up_ren_tm_shift, tm_ren_True in HL'_fa2_raw;
        cbn [tm_ren up_ren] in HL'_fa2_raw.
      apply (nd_weaken_hyps Classical _ _ _ _ (muPV_axiom_wf Classical) HL'_fa2_raw _ HD2').
      intros f Hf; rewrite in_map_iff in Hf; destruct Hf as [f0 [<- Hf0]].
      right; right; apply in_map; right; exact Hf0. }
    pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical) G2' D2' rho eta
                  (TmVar 0) (tm_shift (tm_shift s_x)) _ Hz Hs2' HL'_fa2
                  (ND_Hyp _ _ _ _ _ Hctx2' HD2' (or_intror (or_introl eq_refl)))) as Hgood_imp.
    unfold fm_subst0 in Hgood_imp; cbn [fm_subst tm_subst] in Hgood_imp;
      rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_scons_shift, tm_subst_True in Hgood_imp;
      cbn [tm_subst scons] in Hgood_imp;
      fold (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (BB_good_Lz rho sigma t_x psi_x))) in Hgood_imp;
      rewrite fm_subst0_Var0_up_ren_S in Hgood_imp.
    pose proof (ND_ImpE _ _ _ _ _ _ Hgood_imp Hmem_ell') as Hgood_res.
    exact Hgood_res.
Qed.

(** Instantiating [\Theta(\mathsf{subs}_{\rho,\eta}(s))] yields [BB_Conclusion] in [\mu\mathsf{IPV}]. *)
Lemma BB_Theta_subs_to_Conclusion_nd : forall G Delta rho eta sigma tau s t psi,
  is_closed rho = true ->
  is_closed eta = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G s eta ->
  has_type G t tau ->
  wf_fm (sigma :: rho :: G) psi ->
  muIPV_nd G Delta
    (FmImp (BB_Theta rho eta sigma s t (subs_list_ap rho eta s) psi)
           (BB_Conclusion rho eta sigma s t psi)).
Proof.
  intros G Delta rho eta sigma tau s t psi Hrho Heta Hsig Hisig HDel Hs Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (P := TyProd rho sigma); set (L_ty := TyList P).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList; exact HcP).
  set (ell_s := subs_list_ap rho eta s).
  assert (Hell_s : has_type G ell_s (TyList rho)) by (apply has_type_subs_list_ap; auto).
  assert (HwTh : wf_fm G (BB_Theta rho eta sigma s t ell_s psi))
    by (eapply wf_fm_BB_Theta; eauto).
  assert (HwConc : wf_fm G (BB_Conclusion rho eta sigma s t psi))
    by (eapply wf_fm_BB_Conclusion; eauto).
  apply ND_ImpI; [exact HwTh |].
  set (D0 := BB_Theta rho eta sigma s t ell_s psi :: Delta).
  assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwTh | exact HDel]).
  eapply ND_ExistsE; [exact HwConc | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
  set (G1 := L_ty :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (HL : has_type G1 (TmVar 0) L_ty) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hs1 : has_type G1 (tm_shift s) eta) by (eapply has_type_weaken; eauto).
  assert (Ht1 : has_type G1 (tm_shift t) tau) by (eapply has_type_weaken; eauto).
  set (psi1 := fm_ren (up_ren (up_ren S)) psi).
  assert (Hwpsi1 : wf_fm (sigma :: rho :: G1) psi1)
    by (apply (wf_fm_ren (sigma :: rho :: G) (sigma :: rho :: G1) (up_ren (up_ren S)) psi Hwpsi);
          [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
  assert (Hgoal_sh : fm_shift (BB_Conclusion rho eta sigma s t psi) =
                     BB_Conclusion rho eta sigma (tm_shift s) (tm_shift t) psi1).
  { unfold BB_Conclusion, psi1, fm_shift; rewrite fm_ren_BExistsPrec, tm_ren_B_assoc_bound; f_equal.
    rewrite fm_ren_BForallSub, up_ren_tm_shift; f_equal; apply fm_ren_BB_good_Lz; exact Hrho. }
  change (muIPV_nd G1
    (FmAnd (FmPrec (TmVar 0) (tm_shift (B_assoc_list rho ell_s s t)))
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (B_assoc_list rho ell_s s t)))
        (FmBForallSub rho eta (tm_shift s)
          (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell_s))) TmTrue)
                 (BB_good_Lz rho sigma t psi)))) :: map fm_shift D0)
    (fm_shift (BB_Conclusion rho eta sigma s t psi))).
  rewrite Hgoal_sh.
  assert (HwConc1 : wf_fm G1 (BB_Conclusion rho eta sigma (tm_shift s) (tm_shift t) psi1))
    by (eapply wf_fm_BB_Conclusion; eauto).
  inversion HwConc1 as [| | | | | | | | G0 sig0 body_c1 Hc0 Hw_body_c1]; subst G0 sig0 body_c1.
  set (H_L :=
    FmAnd (FmPrec (TmVar 0) (tm_shift (B_assoc_list rho ell_s s t)))
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (B_assoc_list rho ell_s s t)))
        (FmBForallSub rho eta (tm_shift s)
          (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell_s))) TmTrue)
                 (BB_good_Lz rho sigma t psi))))).
  assert (HwHL : wf_fm G1 H_L) by (inversion HwTh; subst; assumption).
  set (D1 := H_L :: map fm_shift D0).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact HwHL | apply Forall_map_fm_shift; auto]).
  apply ND_ExistsI with (t := TmVar 0); [exact Hw_body_c1 | exact HL |].
  unfold fm_subst0, FmPrec; cbn [fm_subst tm_subst];
    rewrite fm_subst_BForallSub, ?up_tm_tm_shift, !tm_subst_scons_shift,
            (subst_L_BB_good_Lz G1 rho sigma (TmVar 0) (tm_shift t) psi1 Hrho);
    cbn [tm_subst up_tm scons].
  assert (Hh1 : muIPV_nd G1 D1 H_L) by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
  (* 1. ||L|| <= B_{subs(s)}(s,t) <= B(s,t) <= ||B(s,t)|| *)
  assert (HL_n : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (B_assoc_list rho (subs_list_ap rho eta (tm_shift s)) (tm_shift s) (tm_shift t)))).
  { pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh1)) as Hn;
      unfold ell_s in Hn; unfold tm_shift in Hn at 1; rewrite tm_ren_B_assoc_list, (tm_ren_subs_list_ap rho eta S s Hrho Heta) in Hn;
      exact Hn. }
  pose proof (B_assoc_list_subs_le_bound_nd rho eta tau G1 D1 (tm_shift s) (tm_shift t) Hrho Heta HD1 Hs1 Ht1) as HB_le.
  pose proof (tally_le_own_norm_nd G1 D1 (B_assoc_bound (tm_shift s) (tm_shift t)) HD1
                (has_type_B_assoc_bound eta tau G1 _ _ Hs1 Ht1)) as HB_own.
  apply ND_AndI; [exact (ipv_sub_trans _ _ _ _ _ _ _ _ (ipv_sub_trans _ _ _ _ _ _ _ _ HL_n HB_le) HB_own) |].
  (* 2. For every z : rho in G2 := rho :: G1 with z <= s, subs_list_mem_iff_nd gives memList z (subs s) = TmTrue! *)
  set (G2 := rho :: G1).
  assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
  assert (Hz : has_type G2 (TmVar 0) rho) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hs2 : has_type G2 (tm_shift (tm_shift s)) eta) by (eapply has_type_weaken; eauto).
  assert (HwSub2 : wf_fm G2 (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s)))) by (apply WF_Sub; auto).
  apply ND_ForallI; [exact Hrho | exact Hctx1 | exact HD1 |].
  apply ND_ImpI; [exact HwSub2 |].
  set (D2 := FmSub rho eta (TmVar 0) (tm_shift (tm_shift s)) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [exact HwSub2 | apply Forall_map_fm_shift; auto]).
  assert (Hz_sub : muIPV_nd G2 D2 (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s))))
    by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
  pose proof (ND_ImpE _ _ _ _ _ _
                (ND_AndE2 _ _ _ _ _ _ (subs_list_mem_iff_nd rho eta G2 D2 (TmVar 0) (tm_shift (tm_shift s)) Hrho Heta HD2 Hz Hs2))
                Hz_sub) as Hmem_tt.
  assert (Hell_sh : tm_shift (tm_shift ell_s) = subs_list_ap rho eta (tm_shift (tm_shift s)))
    by (unfold ell_s, tm_shift; rewrite !(tm_ren_subs_list_ap rho eta S _ Hrho Heta); reflexivity).
  pose proof (ND_Weak _ _ _ _ rho _ Hrho (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hh1))) as Hfa2_raw.
  assert (Hfa2 : muIPV_nd G2 D2
    (FmBForallSub rho eta (tm_shift (tm_shift s))
      (FmImp (FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift (tm_shift ell_s)))) TmTrue)
             (fm_ren (up_ren S) (BB_good_Lz rho sigma t psi))))).
  { unfold fm_shift in Hfa2_raw; rewrite fm_ren_BForallSub in Hfa2_raw;
      cbn [fm_ren] in Hfa2_raw; rewrite (tm_ren_MemList rho _ _ _ Hrho), up_ren_tm_shift, tm_ren_True in Hfa2_raw;
      cbn [tm_ren up_ren] in Hfa2_raw.
    apply (nd_weaken_hyps Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Hfa2_raw _ HD2).
    intros f Hf; right; exact Hf. }
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G2 D2 rho eta
                (TmVar 0) (tm_shift (tm_shift s)) _ Hz Hs2 Hfa2 Hz_sub) as Himp_g.
  unfold fm_subst0 in Himp_g; cbn [fm_subst tm_subst] in Himp_g;
    rewrite (tm_subst_MemList rho _ _ _ Hrho), tm_subst_scons_shift, tm_subst_True in Himp_g;
    cbn [tm_subst scons] in Himp_g;
    fold (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (BB_good_Lz rho sigma t psi))) in Himp_g;
    rewrite fm_subst0_Var0_up_ren_S, Hell_sh in Himp_g.
  exact (ND_ImpE _ _ _ _ _ _ Himp_g Hmem_tt).
Qed.

(** Converse direction in [\mu\mathsf{IPV}]: [BB_Conclusion -> \forall z \sqsubseteq s\,\exists y \preceq t.\,\psi(z, y)]. *)
Lemma BB_Conclusion_to_Premise_nd : forall G Delta rho eta sigma tau s t psi,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G s eta ->
  has_type G t tau ->
  wf_fm (sigma :: rho :: G) psi ->
  muIPV_nd G Delta
    (FmImp (BB_Conclusion rho eta sigma s t psi)
           (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi))).
Proof.
  intros G Delta rho eta sigma tau s t psi Hrho Hsig Hisig HDel Hs Ht Hwpsi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (P := TyProd rho sigma); set (L_ty := TyList P).
  assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
  assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList; exact HcP).
  assert (HwConc : wf_fm G (BB_Conclusion rho eta sigma s t psi))
    by (eapply wf_fm_BB_Conclusion; eauto).
  assert (Hctx_r : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
  assert (HwGoal : wf_fm G (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi)))
    by (apply WF_Forall; [exact Hrho | apply WF_Imp; [apply WF_Sub; [apply T_Var; [exact Hctx_r | reflexivity] | eapply has_type_weaken; eauto] | eapply wf_fm_BExistsPrec; [exact Hsig | eapply has_type_weaken; eauto | exact Hwpsi]]]).
  apply ND_ImpI; [exact HwConc |].
  set (D0 := BB_Conclusion rho eta sigma s t psi :: Delta).
  assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwConc | exact HDel]).
  eapply ND_ExistsE; [exact HwGoal | apply ND_Hyp; [exact Hctx | exact HD0 | left; reflexivity] |].
  set (G1 := L_ty :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hs1 : has_type G1 (tm_shift s) eta) by (eapply has_type_weaken; eauto).
  assert (Ht1 : has_type G1 (tm_shift t) tau) by (eapply has_type_weaken; eauto).
  set (psi1 := fm_ren (up_ren (up_ren S)) psi).
  assert (Hwpsi1 : wf_fm (sigma :: rho :: G1) psi1)
    by (apply (wf_fm_ren (sigma :: rho :: G) (sigma :: rho :: G1) (up_ren (up_ren S)) psi Hwpsi);
          [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
  assert (Hgoal_sh : fm_shift (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi)) =
                     FmBForallSub rho eta (tm_shift s) (FmBExistsPrec sigma (tm_shift (tm_shift t)) psi1))
    by (unfold psi1, fm_shift; rewrite fm_ren_BForallSub, fm_ren_BExistsPrec, up_ren_tm_shift; reflexivity).
  change (muIPV_nd G1
    (FmAnd (FmPrec (TmVar 0) (tm_shift (B_assoc_bound s t)))
      (FmBForallSub rho eta (tm_shift s) (BB_good_Lz rho sigma t psi)) :: map fm_shift D0)
    (fm_shift (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi)))).
  rewrite Hgoal_sh.
  set (H_c := FmAnd (FmPrec (TmVar 0) (tm_shift (B_assoc_bound s t)))
                    (FmBForallSub rho eta (tm_shift s) (BB_good_Lz rho sigma t psi))).
  assert (HwHc : wf_fm G1 H_c) by (inversion HwConc; subst; assumption).
  set (D1 := H_c :: map fm_shift D0).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [exact HwHc | apply Forall_map_fm_shift; auto]).
  set (G2 := rho :: G1).
  assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
  assert (Hz : has_type G2 (TmVar 0) rho) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (HL2 : has_type G2 (TmVar 1) L_ty) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hs2 : has_type G2 (tm_shift (tm_shift s)) eta) by (eapply has_type_weaken; eauto).
  assert (Ht2 : has_type G2 (tm_shift (tm_shift t)) tau) by (eapply has_type_weaken; eauto).
  assert (HwSub2 : wf_fm G2 (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s)))) by (apply WF_Sub; auto).
  apply ND_ForallI; [exact Hrho | exact Hctx1 | exact HD1 |].
  apply ND_ImpI; [exact HwSub2 |].
  set (D2 := FmSub rho eta (TmVar 0) (tm_shift (tm_shift s)) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G2) D2) by (constructor; [exact HwSub2 | apply Forall_map_fm_shift; auto]).
  assert (Hz_sub : muIPV_nd G2 D2 (FmSub rho eta (TmVar 0) (tm_shift (tm_shift s))))
    by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
  assert (Hh1 : muIPV_nd G1 D1 H_c) by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
  pose proof (ND_Weak _ _ _ _ rho _ Hrho (ND_AndE2 _ _ _ _ _ _ Hh1)) as Hfa2_raw.
  assert (Hfa2 : muIPV_nd G2 D2
    (FmBForallSub rho eta (tm_shift (tm_shift s)) (fm_ren (up_ren S) (BB_good_Lz rho sigma t psi)))).
  { unfold fm_shift in Hfa2_raw; rewrite fm_ren_BForallSub in Hfa2_raw.
    apply (nd_weaken_hyps Intuitionistic _ _ _ _ (muPV_axiom_wf Intuitionistic) Hfa2_raw _ HD2).
    intros f Hf; right; exact Hf. }
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G2 D2 rho eta
                (TmVar 0) (tm_shift (tm_shift s)) _ Hz Hs2 Hfa2 Hz_sub) as Hgood.
  rewrite fm_subst0_Var0_up_ren_S in Hgood.
  assert (Ha2 : has_type G2 (TmAssoc rho sigma (TmVar 1) (TmVar 0)) sigma)
    by (apply has_type_Assoc; auto).
  assert (HwExBody : wf_fm (sigma :: G2) (FmAnd (FmPrec (TmVar 0) (tm_shift (tm_shift (tm_shift t)))) psi1))
    by (apply WF_And; [eapply wf_fm_Prec; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply has_type_weaken; eauto] | exact Hwpsi1]).
  apply ND_ExistsI with (t := TmAssoc rho sigma (TmVar 1) (TmVar 0)); [exact HwExBody | exact Ha2 |].
  unfold fm_subst0, FmPrec; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift; exact Hgood.
Qed.

Section StrictPrenexGen.
  Variable Ax : nat -> ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall i G phi, Ax i G phi -> wf_fm G phi.
  Hypothesis HAx_base : forall i G phi, muPV_axiom Classical G phi -> Ax i G phi.
  Hypothesis HAx_mono : forall i j G phi, i <= j -> Ax i G phi -> Ax j G phi.
  Hypothesis HAx_list_ind : forall i G Delta rho ell phi,
    is_closed rho = true ->
    Forall (wf_fm G) Delta ->
    has_type G ell (TyList rho) ->
    wf_fm (TyList rho :: G) phi ->
    is_HatSigmaPrec (S i) phi ->
    nd_prv Classical (Ax (S i)) G
      (FmSub (TyList rho) (TyList rho) (TmNil rho) ell :: Delta)
      (fm_subst0 (TmNil rho) phi) ->
    nd_prv Classical (Ax (S i)) (TyList rho :: rho :: G)
      (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell))
       :: fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
      (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi) ->
    nd_prv Classical (Ax (S i)) G Delta (fm_subst0 ell phi).

  Local Lemma HAx_prv_mono : forall i j G phi,
    i <= j ->
    hilbert_prv Classical (Ax i) G phi ->
    hilbert_prv Classical (Ax j) G phi.
  Proof.
    intros i j G phi Hle Hprv.
    apply (hilbert_ax_mono Classical (Ax i) (Ax j) G phi (fun G0 psi0 Hax => HAx_mono i j G0 psi0 Hle Hax) Hprv).
  Qed.

  Local Lemma HAx_from_muPV : forall i G phi,
    muPV_prv G phi ->
    hilbert_prv Classical (Ax i) G phi.
  Proof.
    intros i G phi Hprv.
    apply (hilbert_ax_mono Classical (muPV_axiom Classical) (Ax i) G phi (HAx_base i) Hprv).
  Qed.

  Lemma HatSigma_BB_step_gen : forall i n,
    (forall k rho' eta' s' phi' G',
       k <= n ->
       is_closed rho' = true ->
       has_type G' s' eta' ->
       is_SigmaBlockN (is_HatPiPrec i) k phi' ->
       wf_fm (rho' :: G') phi' ->
       exists q', is_HatSigmaPrec (S i) q' /\ wf_fm G' q' /\
                  hilbert_prv Classical (Ax (S i)) G' (FmIff (FmBForallSub rho' eta' s' phi') q')) ->
    forall G rho eta sigma tau s t psi,
      is_closed rho = true ->
      is_closed sigma = true ->
      is_inhabited sigma = true ->
      has_type G s eta ->
      has_type G t tau ->
      is_SigmaBlockN (is_HatPiPrec i) n psi ->
      wf_fm (sigma :: rho :: G) psi ->
      hilbert_prv Classical (Ax (S i)) G
        (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi))
               (BB_Conclusion rho eta sigma s t psi)) /\
      (exists q, is_HatSigmaPrec (S i) q /\ wf_fm G q /\
                 hilbert_prv Classical (Ax (S i)) G
                   (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi)) q)).
  Proof.
    intros i n IHn G rho eta sigma tau s t psi Hrho Hsig Hisig Hs Ht Hn_psi Hwpsi.
    pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    pose proof (has_type_closed _ _ _ Hs) as Heta.
    pose proof (has_type_closed _ _ _ Ht) as Htau.
    set (P := TyProd rho sigma); set (L_ty := TyList P).
    assert (HcP : is_closed P = true) by (apply is_closed_Prod; auto).
    assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList; exact HcP).
    assert (HcR_list : is_closed (TyList rho) = true) by (apply is_closed_TyList; exact Hrho).
    set (G_ell := TyList rho :: G).
    assert (Hctx_ell : wf_ctx G_ell = true) by (apply wf_ctx_cons; auto).
    set (s_1 := tm_shift s); set (t_1 := tm_shift t); set (ell_1 := TmVar 0).
    set (psi_1 := fm_ren (up_ren (up_ren S)) psi).
    assert (Hs_1 : has_type G_ell s_1 eta) by (eapply has_type_weaken; eauto).
    assert (Ht_1 : has_type G_ell t_1 tau) by (eapply has_type_weaken; eauto).
    assert (Hell_1 : has_type G_ell ell_1 (TyList rho)) by (apply T_Var; [exact Hctx_ell | reflexivity]).
    assert (Hwpsi_1 : wf_fm (sigma :: rho :: G_ell) psi_1)
      by (apply (wf_fm_ren (sigma :: rho :: G) (sigma :: rho :: G_ell) (up_ren (up_ren S)) psi Hwpsi);
            [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
    set (Theta_1 := BB_Theta rho eta sigma s_1 t_1 ell_1 psi_1).
    assert (HwTheta_1 : wf_fm G_ell Theta_1) by (eapply wf_fm_BB_Theta; eauto).
    assert (HTheta_hat_ex : exists Theta_hat,
      is_HatSigmaPrec (S i) Theta_hat /\ wf_fm G_ell Theta_hat /\
      hilbert_prv Classical (Ax (S i)) G_ell (FmIff Theta_1 Theta_hat)).
    { set (G_L := L_ty :: G_ell); set (G_zL := rho :: G_L).
      assert (Hctx_L : wf_ctx G_L = true) by (apply wf_ctx_cons; auto).
      assert (Hctx_zL : wf_ctx G_zL = true) by (apply wf_ctx_cons; auto).
      assert (Hpsi_sub_n : is_SigmaBlockN (is_HatPiPrec i) n (BB_assoc_sub rho sigma psi_1)).
      { unfold BB_assoc_sub, psi_1, fm_subst0.
        apply is_SigmaBlockN_subst; [intros p sub Hp; exact (proj2 is_HatPH_subst i p Hp sub) |].
        repeat (apply is_SigmaBlockN_ren; [intros p xi Hp; exact (proj2 is_HatPH_ren i p Hp xi) |]);
          exact Hn_psi. }
      assert (HwGood1 : wf_fm G_zL (BB_good_Lz rho sigma t_1 psi_1))
        by (eapply wf_fm_BB_good_Lz; eauto).
      destruct (wf_fm_and_inv _ _ _ HwGood1) as [HwPr_g HwSub_g].
      destruct (SigmaBlockN_and_Delta0_muPV i n _ _ G_zL (is_Delta0_Prec _ _) Hpsi_sub_n HwPr_g HwSub_g)
        as [g1 [Hg1 [Hwg1 Hiff_g1]]].
      set (Mem_g := FmEq TyTwo (TmMemList rho (TmVar 0) (tm_shift (tm_shift ell_1))) TmTrue).
      assert (HwMem_g : wf_fm G_zL Mem_g)
        by (apply WF_Eq; [apply has_type_MemList; [exact Hrho | apply T_Var; [exact Hctx_zL | reflexivity] | apply has_type_weaken; [exact Hrho | apply has_type_weaken; [exact HcL | exact Hell_1]]] | apply has_type_True; exact Hctx_zL]).
      destruct (SigmaBlockN_imp_Delta0_muPV i n Mem_g g1 G_zL (D0_Eq _ _ _) Hg1 HwMem_g Hwg1)
        as [k1 [g2 [Hk1 [Hg2 [Hwg2 Hiff_g2]]]]].
      assert (Hs_L : has_type G_L (tm_shift s_1) eta) by (eapply has_type_weaken; eauto).
      destruct (IHn k1 rho eta (tm_shift s_1) g2 G_L Hk1 Hrho Hs_L Hg2 Hwg2)
        as [q_fa [Hq_fa [Hwq_fa Hiff_fa]]].
      set (B_1 := B_assoc_list rho ell_1 s_1 t_1).
      assert (HB_1 : has_type G_ell B_1 TyN1) by (eapply has_type_B_assoc_list; eauto).
      set (Norm_g := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift B_1)).
      assert (HwNorm_g : wf_fm G_L Norm_g)
        by (apply WF_Sub; [eapply T_Norm; apply T_Var; [exact Hctx_L | reflexivity] | eapply has_type_weaken; eauto]).
      assert (HNorm_sig : is_HatSigmaPrec (S i) Norm_g)
        by exact (proj1 (is_Delta0_in_HatPH (S i) Norm_g (D0_Sub _ _ _ _))).
      destruct (proj1 (proj1 (HatPH_and_or_muPV (S i)) Norm_g q_fa G_L HNorm_sig Hq_fa HwNorm_g Hwq_fa))
        as [q_body [Hq_body [Hwq_body Hiff_body]]].
      exists (FmBExistsPrec L_ty B_1 q_body); split; [apply HSP_Step; exact Hq_body | split; [eapply wf_fm_BExistsPrec; eauto |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G_ell _)).
      apply (cl_bexists_prec_cong_nd _ (HAx_wf (S i)) G_ell [] L_ty TyN1 B_1 _ q_body HcL HB_1 (Forall_nil _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i))).
      - apply (cl_and_cong_nd _ (HAx_wf (S i)));
          [ exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) HwNorm_g) |].
        eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
          [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G_L [] rho eta (tm_shift s_1) _ g2 Hrho Hs_L (Forall_nil _));
            eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
              [ apply (cl_imp_cong_nd _ (HAx_wf (S i)));
                  [ exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) HwMem_g)
                  | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G_zL [] _ (Forall_nil _) Hiff_g1) ]
              | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G_zL [] _ (Forall_nil _) Hiff_g2) ]
          | exact (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G_L _ Hiff_fa) ].
      - exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G_L [] _ (Forall_nil _) Hiff_body). }
    destruct HTheta_hat_ex as [Theta_hat [Hhat_Th [Hw_Th_hat Hiff_Th_hat]]].
    assert (Hiff_Th_nd : nd_prv Classical (Ax (S i)) G_ell [] (FmIff Theta_1 Theta_hat))
      by exact (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G_ell _ Hiff_Th_hat).
    assert (HBB_iff : hilbert_prv Classical (Ax (S i)) G
      (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi))
             (BB_Conclusion rho eta sigma s t psi))).
    { assert (Hctx_r : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
      set (Prem := FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) psi)).
      assert (HwPrem : wf_fm G Prem)
        by (apply WF_Forall; [exact Hrho | apply WF_Imp; [apply WF_Sub; [apply T_Var; [exact Hctx_r | reflexivity] | eapply has_type_weaken; eauto] | eapply wf_fm_BExistsPrec; [exact Hsig | eapply has_type_weaken; eauto | exact Hwpsi]]]).
      set (ell_s := subs_list_ap rho eta s).
      assert (Hell_s : has_type G ell_s (TyList rho)) by (apply has_type_subs_list_ap; auto).
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      apply ND_AndI.
      - apply ND_ImpI; [exact HwPrem |].
        set (D0 := [Prem]).
        assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwPrem | constructor]).
        assert (HTh1_nil_eq : fm_subst0 (TmNil rho) Theta_1 = BB_Theta rho eta sigma s t (TmNil rho) psi).
        { unfold Theta_1, s_1, t_1, ell_1, psi_1, fm_subst0;
            rewrite (fm_subst_BB_Theta _ _ _ _ _ _ _ _ Hrho), !tm_subst_scons_shift; cbn [tm_subst scons].
          f_equal; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id];
            apply fm_subst_ext; intros [|[|k]]; reflexivity. }
        assert (HD_b : Forall (wf_fm G) (FmSub (TyList rho) (TyList rho) (TmNil rho) ell_s :: D0))
          by (constructor; [apply WF_Sub; [apply has_type_Nil; auto | exact Hell_s] | exact HD0]).
        assert (Hbase1 : nd_prv Classical (Ax (S i)) G
                          (FmSub (TyList rho) (TyList rho) (TmNil rho) ell_s :: D0)
                          (fm_subst0 (TmNil rho) Theta_1)).
        { rewrite HTh1_nil_eq.
          exact (cl_from_muIPV_nd _ (HAx_wf (S i)) (HAx_base (S i)) G _ _ HD_b
                   (BB_Theta_nil_nd G _ rho eta sigma tau s t psi Hrho Hsig Hisig HD_b Hs Ht Hwpsi)). }
        assert (Hiff_nil : nd_prv Classical (Ax (S i)) G
                             (FmSub (TyList rho) (TyList rho) (TmNil rho) ell_s :: D0)
                             (FmIff (fm_subst0 (TmNil rho) Theta_1) (fm_subst0 (TmNil rho) Theta_hat))).
        { pose proof (hilbert_subst0 Classical (Ax (S i)) (HAx_wf (S i)) G (TyList rho)
                        (FmIff Theta_1 Theta_hat) (TmNil rho) Hiff_Th_hat (has_type_Nil G rho Hrho Hctx)) as Hs0.
          exact (ND_WeakHyp Classical (Ax (S i)) G [] _ _ HD_b (fun _ H => False_ind _ H)
                   (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _ Hs0)). }
        assert (Hbase_hat : nd_prv Classical (Ax (S i)) G
                              (FmSub (TyList rho) (TyList rho) (TmNil rho) ell_s :: D0)
                              (fm_subst0 (TmNil rho) Theta_hat))
          by exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hiff_nil) Hbase1).
        set (G_st := TyList rho :: rho :: G).
        assert (Hctx_st : wf_ctx G_st = true) by (repeat (apply wf_ctx_cons; auto)).
        set (s_st := tm_shift (tm_shift s)); set (t_st := tm_shift (tm_shift t)).
        set (psi_st := fm_ren (up_ren (up_ren (fun i0 => S (S i0)))) psi).
        assert (Hs_st : has_type G_st s_st eta) by (repeat (eapply has_type_weaken; eauto)).
        assert (Ht_st : has_type G_st t_st tau) by (repeat (eapply has_type_weaken; eauto)).
        assert (Hwpsi_st : wf_fm (sigma :: rho :: G_st) psi_st)
          by (apply (wf_fm_ren (sigma :: rho :: G) (sigma :: rho :: G_st) _ psi Hwpsi);
                [repeat (apply wf_ctx_cons; auto) | intros [|[|k]] ty Hk; exact Hk]).
        assert (HTh1_ih_eq : fm_ren (up_ren S) Theta_1 = BB_Theta rho eta sigma s_st t_st (TmVar 0) psi_st).
        { unfold Theta_1, s_1, t_1, ell_1, psi_1, s_st, t_st, psi_st;
            rewrite (fm_ren_BB_Theta (up_ren S) _ _ _ _ _ _ _ Hrho), !up_ren_tm_shift; cbn [tm_ren up_ren].
          f_equal; rewrite !fm_ren_comp; apply fm_ren_ext; intros [|[|k]]; reflexivity. }
        assert (HTh1_step_eq :
          fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_1 =
          BB_Theta rho eta sigma s_st t_st (TmCons rho (TmVar 1) (TmVar 0)) psi_st).
        { unfold Theta_1, s_1, t_1, ell_1, psi_1, s_st, t_st, psi_st;
            rewrite (fm_subst_BB_Theta _ _ _ _ _ _ _ _ Hrho); cbn [tm_subst scons].
          f_equal.
          - unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; apply tm_subst_ext; intro k; reflexivity.
          - unfold tm_shift; rewrite !tm_subst_ren, !tm_ren_comp, !tm_ren_as_subst; apply tm_subst_ext; intro k; reflexivity.
          - rewrite fm_subst_ren, fm_ren_as_subst; apply fm_subst_ext; intros [|[|k]]; reflexivity. }
        set (D_st_hat := FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell_s))
                         :: fm_ren (up_ren S) Theta_hat :: map fm_shift (map fm_shift D0)).
        assert (HD_st_hat : Forall (wf_fm G_st) D_st_hat).
        { constructor; [apply WF_Sub; [apply has_type_Cons; apply T_Var; [exact Hctx_st | reflexivity | exact Hctx_st | reflexivity] | repeat (eapply has_type_weaken; eauto)] |].
          constructor;
            [ apply (wf_fm_ren G_ell G_st (up_ren S) Theta_hat Hw_Th_hat Hctx_st); intros [|k] ty Hk; exact Hk
            | repeat (apply Forall_map_fm_shift; auto) ]. }
        assert (Hiff_ih : nd_prv Classical (Ax (S i)) G_st D_st_hat
                            (FmIff (fm_ren (up_ren S) Theta_1) (fm_ren (up_ren S) Theta_hat))).
        { pose proof (hilbert_ren Classical (Ax (S i)) (HAx_wf (S i)) G_ell G_st (up_ren S)
                        (FmIff Theta_1 Theta_hat) Hiff_Th_hat Hctx_st
                        (fun k ty Hk => match k return nth_error G_ell k = Some ty -> nth_error G_st (up_ren S k) = Some ty with 0 => fun H0 => H0 | S k' => fun H0 => H0 end Hk)) as Hr.
          exact (ND_WeakHyp Classical (Ax (S i)) G_st [] _ _ HD_st_hat (fun _ H => False_ind _ H)
                   (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G_st _ Hr)). }
        assert (Hiff_cons : nd_prv Classical (Ax (S i)) G_st D_st_hat
                              (FmIff (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_1)
                                     (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_hat))).
        { set (sub_c := scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))).
          assert (Hsub_c : forall k ty, nth_error G_ell k = Some ty -> has_type G_st (sub_c k) ty).
          { intros [|k] ty Hk; simpl in Hk;
              [ inversion Hk; subst; apply has_type_Cons; apply T_Var; [exact Hctx_st | reflexivity | exact Hctx_st | reflexivity]
              | apply T_Var; [exact Hctx_st | exact Hk] ]. }
          pose proof (hilbert_subst Classical (Ax (S i)) (HAx_wf (S i)) G_ell G_st sub_c
                        (FmIff Theta_1 Theta_hat) Hiff_Th_hat Hctx_st Hsub_c) as Hsc.
          exact (ND_WeakHyp Classical (Ax (S i)) G_st [] _ _ HD_st_hat (fun _ H => False_ind _ H)
                   (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G_st _ Hsc)). }
        assert (HPrem_st : muPV_nd G_st
                             [FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell_s));
                              fm_ren (up_ren S) Theta_1; fm_shift (fm_shift Prem)]
                             (BB_Theta rho eta sigma s_st t_st (TmCons rho (TmVar 1) (TmVar 0)) psi_st)).
        { set (D_pv := [FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell_s));
                        fm_ren (up_ren S) Theta_1; fm_shift (fm_shift Prem)]).
          assert (HD_pv : Forall (wf_fm G_st) D_pv).
          { constructor; [apply WF_Sub; [apply has_type_Cons; apply T_Var; [exact Hctx_st | reflexivity | exact Hctx_st | reflexivity] | repeat (eapply has_type_weaken; eauto)] |].
            constructor; [apply (wf_fm_ren G_ell G_st (up_ren S) Theta_1 HwTheta_1 Hctx_st); intros [|k] ty Hk; exact Hk |].
            exact (Forall_map_fm_shift _ _ _ HcR_list (Forall_map_fm_shift _ _ _ Hrho HD0)). }
          assert (HP_pv : muPV_nd G_st D_pv (FmBForallSub rho eta s_st (FmBExistsPrec sigma (tm_shift t_st) psi_st))).
          { assert (Hp0 : muPV_nd G_st D_pv (fm_shift (fm_shift Prem)))
              by (apply ND_Hyp; [exact Hctx_st | exact HD_pv | right; right; left; reflexivity]).
            assert (Heq_pr : fm_shift (fm_shift Prem) = FmBForallSub rho eta s_st (FmBExistsPrec sigma (tm_shift t_st) psi_st)).
            { unfold Prem, s_st, t_st, psi_st, fm_shift;
                rewrite !fm_ren_BForallSub, !fm_ren_BExistsPrec, !up_ren_tm_shift; f_equal; f_equal.
              rewrite !fm_ren_comp; apply fm_ren_ext; intros [|[|k]]; reflexivity. }
            rewrite <- Heq_pr; exact Hp0. }
          assert (HIH_pv : muPV_nd G_st D_pv (BB_Theta rho eta sigma s_st t_st (TmVar 0) psi_st))
            by (rewrite <- HTh1_ih_eq; apply ND_Hyp; [exact Hctx_st | exact HD_pv | right; left; reflexivity]).
          exact (BB_Theta_cons_muPV_nd G_st D_pv rho eta sigma tau s_st t_st (TmVar 1) (TmVar 0) psi_st
                   Hrho Hsig Hisig HD_pv Hs_st Ht_st
                   (T_Var G_st 1 rho Hctx_st eq_refl)
                   (T_Var G_st 0 (TyList rho) Hctx_st eq_refl)
                   Hwpsi_st HP_pv HIH_pv). }
        assert (Hstep_hat : nd_prv Classical (Ax (S i)) G_st D_st_hat
                              (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_hat)).
        { assert (Hw_ih1 : wf_fm G_st (fm_ren (up_ren S) Theta_1))
            by (apply (wf_fm_ren G_ell G_st (up_ren S) Theta_1 HwTheta_1 Hctx_st); intros [|k] ty Hk; exact Hk).
          assert (HIH1 : nd_prv Classical (Ax (S i)) G_st D_st_hat (fm_ren (up_ren S) Theta_1))
            by (eapply ND_ImpE;
                  [ exact (ND_AndE2 _ _ _ _ _ _ Hiff_ih)
                  | apply ND_Hyp; [exact Hctx_st | exact HD_st_hat | right; left; reflexivity] ]).
          set (D_ext := fm_ren (up_ren S) Theta_1 :: D_st_hat).
          assert (HD_ext : Forall (wf_fm G_st) D_ext) by (constructor; [exact Hw_ih1 | exact HD_st_hat]).
          set (D_pv := [FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell_s));
                        fm_ren (up_ren S) Theta_1; fm_shift (fm_shift Prem)]).
          assert (HD_pv : Forall (wf_fm G_st) D_pv).
          { constructor; [apply WF_Sub; [apply has_type_Cons; apply T_Var; [exact Hctx_st | reflexivity | exact Hctx_st | reflexivity] | repeat (eapply has_type_weaken; eauto)] |].
            constructor; [exact Hw_ih1 | exact (Forall_map_fm_shift _ _ _ HcR_list (Forall_map_fm_shift _ _ _ Hrho HD0))]. }
          pose proof (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G_st D_pv _ HD_pv
                        (nd_to_hilbert Classical _ (muPV_axiom_wf Classical) G_st _ _ HPrem_st)) as Hcons_imp.
          pose proof (ND_ImpE _ _ _ _ _ _ Hcons_imp (nd_conj_list_intro _ _ _ _ Hctx_st HD_pv)) as Hstep_pv.
          assert (Hstep_ext : nd_prv Classical (Ax (S i)) G_st D_ext
                                (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_1)).
          { rewrite HTh1_step_eq.
            apply (ND_WeakHyp Classical (Ax (S i)) G_st D_pv D_ext _ HD_ext); [| exact Hstep_pv].
            intros f [<- | [<- | [<- | []]]]; [right; left | left | right; right; right; left]; reflexivity. }
          assert (Hstep1 : nd_prv Classical (Ax (S i)) G_st D_st_hat
                             (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) Theta_1))
            by exact (ND_ImpE _ _ _ _ _ _ (ND_ImpI _ _ _ _ _ _ Hw_ih1 Hstep_ext) HIH1).
          exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hiff_cons) Hstep1). }
        pose proof (HAx_list_ind i G D0 rho ell_s Theta_hat Hrho HD0 Hell_s Hw_Th_hat Hhat_Th Hbase_hat Hstep_hat) as HTh_hat_subs.
        assert (Hiff_subs : nd_prv Classical (Ax (S i)) G D0
                              (FmIff (fm_subst0 ell_s Theta_1) (fm_subst0 ell_s Theta_hat))).
        { pose proof (hilbert_subst0 Classical (Ax (S i)) (HAx_wf (S i)) G (TyList rho)
                        (FmIff Theta_1 Theta_hat) ell_s Hiff_Th_hat Hell_s) as Hse.
          exact (ND_WeakHyp Classical (Ax (S i)) G [] _ _ HD0 (fun _ H => False_ind _ H)
                   (hilbert_to_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _ Hse)). }
        assert (HTh_subs : nd_prv Classical (Ax (S i)) G D0 (fm_subst0 ell_s Theta_1))
          by exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hiff_subs) HTh_hat_subs).
        assert (HTh1_subs_eq : fm_subst0 ell_s Theta_1 = BB_Theta rho eta sigma s t ell_s psi).
        { unfold Theta_1, s_1, t_1, ell_1, psi_1, fm_subst0;
            rewrite (fm_subst_BB_Theta _ _ _ _ _ _ _ _ Hrho), !tm_subst_scons_shift; cbn [tm_subst scons].
          f_equal; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id];
            apply fm_subst_ext; intros [|[|k]]; reflexivity. }
        rewrite HTh1_subs_eq in HTh_subs.
        pose proof (cl_from_muIPV_nd _ (HAx_wf (S i)) (HAx_base (S i)) G D0 _ HD0
                      (BB_Theta_subs_to_Conclusion_nd G D0 rho eta sigma tau s t psi Hrho Heta Hsig Hisig HD0 Hs Ht Hwpsi)) as HtoConc.
        exact (ND_ImpE _ _ _ _ _ _ HtoConc HTh_subs).
      - exact (cl_from_muIPV_nd _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _)
                 (BB_Conclusion_to_Premise_nd G [] rho eta sigma tau s t psi Hrho Hsig Hisig (Forall_nil _) Hs Ht Hwpsi)). }
    split; [exact HBB_iff |].
    set (G_L0 := L_ty :: G); set (G_zL0 := rho :: G_L0).
    assert (Hs_L0 : has_type G_L0 (tm_shift s) eta) by (eapply has_type_weaken; eauto).
    assert (HwGood0 : wf_fm G_zL0 (BB_good_Lz rho sigma t psi)) by (eapply wf_fm_BB_good_Lz; eauto).
    destruct (wf_fm_and_inv _ _ _ HwGood0) as [HwPr0 HwSub0].
    assert (Hsub0_n : is_SigmaBlockN (is_HatPiPrec i) n (BB_assoc_sub rho sigma psi)).
    { unfold BB_assoc_sub, fm_subst0.
      apply is_SigmaBlockN_subst; [intros p sub Hp; exact (proj2 is_HatPH_subst i p Hp sub) |].
      apply is_SigmaBlockN_ren; [intros p xi Hp; exact (proj2 is_HatPH_ren i p Hp xi) | exact Hn_psi]. }
    destruct (SigmaBlockN_and_Delta0_muPV i n _ _ G_zL0 (is_Delta0_Prec _ _) Hsub0_n HwPr0 HwSub0)
      as [g0 [Hg0 [Hwg0 Hiff_g0]]].
    destruct (IHn n rho eta (tm_shift s) g0 G_L0 (Nat.le_refl n) Hrho Hs_L0 Hg0 Hwg0)
      as [q_in [Hq_in [Hwq_in Hiff_in]]].
    assert (HB_bnd : has_type G (B_assoc_bound s t) TyN1) by (eapply has_type_B_assoc_bound; eauto).
    exists (FmBExistsPrec L_ty (B_assoc_bound s t) q_in); split;
      [apply HSP_Step; exact Hq_in | split; [eapply wf_fm_BExistsPrec; eauto |]].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
    eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
      [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ HBB_iff) |].
    apply (cl_bexists_prec_cong_nd _ (HAx_wf (S i)) G [] L_ty TyN1 (B_assoc_bound s t) _ q_in HcL HB_bnd (Forall_nil _)).
    eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
      [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G_L0 [] rho eta (tm_shift s) _ g0 Hrho Hs_L0 (Forall_nil _));
        exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G_zL0 [] _ (Forall_nil _) Hiff_g0)
      | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G_L0 _ Hiff_in) ].
  Qed.

  Lemma SigmaBlockN_bforall_sub_gen : forall i m n rho eta s phi G,
    n <= m ->
    is_closed rho = true ->
    has_type G s eta ->
    is_SigmaBlockN (is_HatPiPrec i) n phi ->
    wf_fm (rho :: G) phi ->
    exists q, is_HatSigmaPrec (S i) q /\ wf_fm G q /\
              hilbert_prv Classical (Ax (S i)) G (FmIff (FmBForallSub rho eta s phi) q).
  Proof.
    intros i m; induction m as [|m IHm]; intros n rho eta s phi G Hnm Hrho Hs Hn Hwphi.
    - assert (En : n = 0) by lia; subst n.
      inversion Hn as [p Hp |]; subst p.
      destruct (HatPi_bforall_sub_muPV i rho eta s phi G Hrho Hs Hp Hwphi) as [q [Hq [Hwq Hiff]]].
      exists q; split; [apply HSP_FromPrevPi; exact Hq | split; [exact Hwq | exact (HAx_from_muPV (S i) G _ Hiff)]].
    - destruct n as [|n'].
      + inversion Hn as [p Hp |]; subst p.
        destruct (HatPi_bforall_sub_muPV i rho eta s phi G Hrho Hs Hp Hwphi) as [q [Hq [Hwq Hiff]]].
        exists q; split; [apply HSP_FromPrevPi; exact Hq | split; [exact Hwq | exact (HAx_from_muPV (S i) G _ Hiff)]].
      + inversion Hn as [| n0 sigma t body Hbody]; subst n0 phi.
        destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwphi) as [tau [Hsig [_ [Ht Hwbody]]]].
        pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
        pose proof (has_type_closed _ _ _ Hs) as Heta.
        pose proof (has_type_closed _ _ _ Ht) as Htau.
        assert (Hctx1 : wf_ctx (rho :: G) = true) by (apply wf_ctx_cons; auto).
        destruct (is_inhabited sigma) eqn:Hisig.
        * set (T := TmSupSub rho eta s t).
          assert (HT : has_type G T (TyList tau)) by (apply has_type_SupSub; auto).
          assert (Hctx2 : wf_ctx (sigma :: rho :: G) = true) by (apply wf_ctx_cons; auto).
          assert (HwPr_t : wf_fm (sigma :: rho :: G) (FmPrec (TmVar 0) (tm_shift t)))
            by (eapply wf_fm_Prec; [apply T_Var; [exact Hctx2 | reflexivity] | eapply has_type_weaken; eauto]).
          destruct (SigmaBlockN_and_Delta0_muPV i n' (FmPrec (TmVar 0) (tm_shift t)) body (sigma :: rho :: G)
                      (is_Delta0_Prec _ _) Hbody HwPr_t Hwbody) as [body' [Hbody' [Hwbody' Hiff_b']]].
          assert (Hn'_m : n' <= m) by lia.
          destruct (proj2 (HatSigma_BB_step_gen i n'
                            (fun k rho' eta' s' phi' G' Hk => IHm k rho' eta' s' phi' G' (Nat.le_trans _ _ _ Hk Hn'_m))
                            G rho eta sigma (TyList tau) s T body' Hrho Hsig Hisig Hs HT Hbody' Hwbody'))
            as [q [Hq [Hwq Hiff_q]]].
          exists q; split; [exact Hq | split; [exact Hwq |]].
          apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
          eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
            [ exact (cl_from_muIPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _)
                       (muIPV_sup_sub_bforall_lift G rho eta sigma tau s t body Hrho Heta Hsig Htau Hs Ht Hwbody)) |].
          eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
            [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s _
                       (FmBExistsPrec sigma (tm_shift T) body') Hrho Hs (Forall_nil _));
              apply (cl_bexists_prec_cong_nd _ (HAx_wf (S i)) (rho :: G) [] sigma (TyList tau) (tm_shift T) _ body'
                       Hsig (has_type_weaken G rho T (TyList tau) Hrho HT) (Forall_nil _));
              exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) (sigma :: rho :: G) [] _ (Forall_nil _) Hiff_b')
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff_q) ].
        * destruct (HatPi_bforall_sub_muPV i rho eta s FmBot G Hrho Hs
                      (proj2 (is_Delta0_in_HatPH i FmBot D0_Bot)) (WF_Bot (rho :: G) Hctx1))
            as [q [Hq [Hwq Hiff_q]]].
          exists q; split; [apply HSP_FromPrevPi; exact Hq | split; [exact Hwq |]].
          apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
          eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
            [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s _ FmBot Hrho Hs (Forall_nil _));
              exact (cl_from_muIPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) (rho :: G) [] _ (Forall_nil _)
                       (muIPV_bexists_prec_uninhabited_bot (rho :: G) sigma tau t body Hsig Hisig Ht Hwbody))
            | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff_q) ].
  Qed.

  Theorem strict_prenex_nf_gen :
    (forall i phi,
       is_SigmaPrec i phi ->
       forall G, wf_fm G phi ->
       exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ hilbert_prv Classical (Ax i) G (FmIff phi q)) /\
    (forall i psi,
       is_PiPrec i psi ->
       forall G, wf_fm G psi ->
       exists q, is_HatPiPrec i q /\ wf_fm G q /\ hilbert_prv Classical (Ax i) G (FmIff psi q)).
  Proof.
    apply is_PH_comb.
    - intros phi H0 G Hwf.
      exists phi; split; [apply HSP_Zero; exact H0 | split; [exact Hwf |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax 0) (HAx_wf 0) G _)),
            (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwf).
    - intros i phi _ IH G Hwf.
      destruct (IH G Hwf) as [q [Hq [Hwq Hiff]]].
      exists q; split; [apply HSP_FromPrevSigma; exact Hq | split; [exact Hwq |]].
      exact (HAx_prv_mono i (S i) G _ (Nat.le_succ_diag_r i) Hiff).
    - intros i phi _ IH G Hwf.
      destruct (IH G Hwf) as [q [Hq [Hwq Hiff]]].
      exists q; split; [apply HSP_FromPrevPi; exact Hq | split; [exact Hwq |]].
      exact (HAx_prv_mono i (S i) G _ (Nat.le_succ_diag_r i) Hiff).
    - intros i phi1 phi2 _ IH1 _ IH2 G Hwf.
      destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IH1 G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IH2 G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj1 (proj1 (HatPH_and_or_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2)) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_and_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i phi1 phi2 _ IH1 _ IH2 G Hwf.
      destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IH1 G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IH2 G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj2 (proj1 (HatPH_and_or_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2)) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_or_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i psi phi _ IHpsi _ IHphi G Hwf.
      destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IHpsi G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IHphi G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj1 (HatPH_imp_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_imp_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i rho eta s phi _ IH G Hwf.
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hrho [_ [Hs Hwphi]]].
      destruct (IH (rho :: G) Hwphi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      pose proof (proj1 (proj1 (is_HatPH_succ_iff_Block i q1)) Hq1) as Hblk.
      destruct (is_SigmaBlock_to_BlockN _ _ Hblk) as [n Hn].
      destruct (SigmaBlockN_bforall_sub_gen i n n rho eta s q1 G (Nat.le_refl n) Hrho Hs Hn Hwq1)
        as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s phi q1 Hrho Hs (Forall_nil _));
          exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (rho :: G) _ Hiff1)
        | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff) ].
    - intros i rho eta s phi _ IH G Hwf.
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hrho [_ [Hs Hwphi]]].
      destruct (IH (rho :: G) Hwphi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (HatSigma_bexists_sub_muPV (S i) rho eta s q1 G Hrho Hs Hq1 Hwq1) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_bexists_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s phi q1 Hrho Hs (Forall_nil _));
          exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (rho :: G) _ Hiff1)
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i sigma t phi _ IH G Hwf.
      destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwf) as [tau [Hsig [_ [Ht Hwphi]]]].
      destruct (IH (sigma :: G) Hwphi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      exists (FmBExistsPrec sigma t q1); split; [apply HSP_Step; exact Hq1 | split; [eapply wf_fm_BExistsPrec; eauto |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      apply (cl_bexists_prec_cong_nd _ (HAx_wf (S i)) G [] sigma tau t phi q1 Hsig Ht (Forall_nil _)).
      exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (sigma :: G) _ Hiff1).
    - intros psi H0 G Hwf.
      exists psi; split; [apply HPP_Zero; exact H0 | split; [exact Hwf |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax 0) (HAx_wf 0) G _)),
            (cl_iff_refl_nd _ _ _ _ (Forall_nil _) Hwf).
    - intros i psi _ IH G Hwf.
      destruct (IH G Hwf) as [q [Hq [Hwq Hiff]]].
      exists q; split; [apply HPP_FromPrevSigma; exact Hq | split; [exact Hwq |]].
      exact (HAx_prv_mono i (S i) G _ (Nat.le_succ_diag_r i) Hiff).
    - intros i psi _ IH G Hwf.
      destruct (IH G Hwf) as [q [Hq [Hwq Hiff]]].
      exists q; split; [apply HPP_FromPrevPi; exact Hq | split; [exact Hwq |]].
      exact (HAx_prv_mono i (S i) G _ (Nat.le_succ_diag_r i) Hiff).
    - intros i psi1 psi2 _ IH1 _ IH2 G Hwf.
      destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IH1 G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IH2 G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj1 (proj2 (HatPH_and_or_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2)) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_and_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i psi1 psi2 _ IH1 _ IH2 G Hwf.
      destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IH1 G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IH2 G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj2 (proj2 (HatPH_and_or_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2)) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_or_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i phi psi _ IHphi _ IHpsi G Hwf.
      destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2].
      destruct (IHphi G Hw1) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (IHpsi G Hw2) as [q2 [Hq2 [Hwq2 Hiff2]]].
      destruct (proj2 (HatPH_imp_muPV (S i)) q1 q2 G Hq1 Hq2 Hwq1 Hwq2) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_imp_cong_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff2) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i rho eta s psi _ IH G Hwf.
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hrho [_ [Hs Hwpsi]]].
      destruct (IH (rho :: G) Hwpsi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (HatPi_bforall_sub_muPV (S i) rho eta s q1 G Hrho Hs Hq1 Hwq1) as [q [Hq [Hwq Hiff]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s psi q1 Hrho Hs (Forall_nil _));
          exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (rho :: G) _ Hiff1)
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff) ].
    - intros i rho eta s psi _ IH G Hwf.
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hrho [_ [Hs Hwpsi]]].
      destruct (IH (rho :: G) Hwpsi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      destruct (proj2 (HatPH_neg_muPV (S i)) q1 (rho :: G) Hq1 Hwq1) as [n_q1 [Hn_q1 [Hwn_q1 Hiff_nq1]]].
      pose proof (proj1 (proj1 (is_HatPH_succ_iff_Block i n_q1)) Hn_q1) as Hblk.
      destruct (is_SigmaBlock_to_BlockN _ _ Hblk) as [n Hn].
      destruct (SigmaBlockN_bforall_sub_gen i n n rho eta s n_q1 G (Nat.le_refl n) Hrho Hs Hn Hwn_q1)
        as [q_sig [Hq_sig [Hwq_sig Hiff_sig]]].
      destruct (proj1 (HatPH_neg_muPV (S i)) q_sig G Hq_sig Hwq_sig) as [q [Hq [Hwq Hiff_q]]].
      exists q; split; [exact Hq | split; [exact Hwq |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_bexists_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s psi (FmNot (FmNot q1)) Hrho Hs (Forall_nil _));
          eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
            [ exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (rho :: G) _ Hiff1)
            | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) (rho :: G) [] _ (Forall_nil _)
                       (proj1 (prop_A_2_hilbert_nd_nil Classical _ (muPV_axiom_wf Classical) (rho :: G) _)
                          (cl_iff_sym_nd _ _ _ _ _ (muPV_dne_iff_nd (rho :: G) q1 Hwq1)))) ] |].
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _)
                   (proj1 (prop_A_2_hilbert_nd_nil Classical _ (muPV_axiom_wf Classical) G _)
                      (cl_iff_sym_nd _ _ _ _ _ (muPV_not_bforall_sub_iff_nd G rho eta s (FmNot q1) Hrho Hs (wf_fm_Not _ _ Hwq1))))) |].
      eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
        [ apply (cl_not_cong_nd _ (HAx_wf (S i)));
          eapply (cl_iff_trans_nd _ (HAx_wf (S i)));
            [ apply (cl_bforall_sub_cong_nd _ (HAx_wf (S i)) G [] rho eta s (FmNot q1) n_q1 Hrho Hs (Forall_nil _));
              exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) (rho :: G) [] _ (Forall_nil _) Hiff_nq1)
            | exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) G _ Hiff_sig) ]
        | exact (cl_from_muPV_prv _ (HAx_wf (S i)) (HAx_base (S i)) G [] _ (Forall_nil _) Hiff_q) ].
    - intros i sigma t psi _ IH G Hwf.
      destruct (wf_fm_BForallPrec_inv _ _ _ _ Hwf) as [tau [Hsig [_ [Ht Hwpsi]]]].
      destruct (IH (sigma :: G) Hwpsi) as [q1 [Hq1 [Hwq1 Hiff1]]].
      exists (FmBForallPrec sigma t q1); split; [apply HPP_Step; exact Hq1 | split; [eapply wf_fm_BForallPrec; eauto |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (Ax (S i)) (HAx_wf (S i)) G _)).
      apply (cl_bforall_prec_cong_nd _ (HAx_wf (S i)) G [] sigma tau t psi q1 Hsig Ht (Forall_nil _)).
      exact (hilbert_to_nd_nil Classical _ (HAx_wf (S i)) (sigma :: G) _ Hiff1).
  Qed.
End StrictPrenexGen.

Lemma muHatSi2_strict_list_ind : forall i G Delta rho ell phi,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList rho) ->
  wf_fm (TyList rho :: G) phi ->
  is_HatSigmaPrec (S i) phi ->
  muHatSi2_nd (S i) G
    (FmSub (TyList rho) (TyList rho) (TmNil rho) ell :: Delta)
    (fm_subst0 (TmNil rho) phi) ->
  muHatSi2_nd (S i) (TyList rho :: rho :: G)
    (FmSub (TyList rho) (TyList rho) (TmCons rho (TmVar 1) (TmVar 0)) (tm_shift (tm_shift ell))
     :: fm_ren (up_ren S) phi :: map fm_shift (map fm_shift Delta))
    (fm_subst (scons (TmCons rho (TmVar 1) (TmVar 0)) (fun i0 => TmVar (S (S i0)))) phi) ->
  muHatSi2_nd (S i) G Delta (fm_subst0 ell phi).
Proof.
  intros i G Delta rho ell phi Hrho HDel Hell Hwphi Hhat Hbase Hstep.
  apply (cl_bounded_list_ind_nd (muHatSi2_axiom (S i)) G Delta rho ell phi
           (muHatSi2_axiom_wf (S i)) (@Ax_HatSi2_Base (S i)) Hrho HDel Hell Hwphi);
    [ apply ND_Ax; [exact HDel | apply (Ax_HatSi2_Ind (S i) G (TyList rho) (TyList rho) ell phi
                                          (is_closed_TyList rho Hrho) Hell Hwphi Hhat)]
    | exact Hbase | exact Hstep ].
Qed.

Lemma muHatSi2_axiom_mono : forall i j G phi,
  i <= j ->
  muHatSi2_axiom i G phi ->
  muHatSi2_axiom j G phi.
Proof.
  intros i j G phi Hle [G1 p0 Hb | G1 tau rho u p0 Ht Hu Hw Hhat].
  - apply Ax_HatSi2_Base; exact Hb.
  - apply Ax_HatSi2_Ind; [exact Ht | exact Hu | exact Hw | apply (proj1 (is_HatPH_mono i j p0 Hle)); exact Hhat].
Qed.

Definition HatSigma_BB_step_muHatSi2 :=
  HatSigma_BB_step_gen muHatSi2_axiom muHatSi2_axiom_wf (@Ax_HatSi2_Base) muHatSi2_strict_list_ind.

Definition SigmaBlockN_bforall_sub_muHatSi2 :=
  SigmaBlockN_bforall_sub_gen muHatSi2_axiom muHatSi2_axiom_wf (@Ax_HatSi2_Base) muHatSi2_strict_list_ind.

(** ** Proposition 7.5(b): Strict Prenex Normal Form in [\mu\hat{S}^i_2] (and [\mu S^i_2]) *)
Theorem prop_7_5_b_strict_prenex_nf :
  (forall i phi,
     is_SigmaPrec i phi ->
     forall G, wf_fm G phi ->
     exists q, is_HatSigmaPrec i q /\ wf_fm G q /\ muHatSi2_prv i G (FmIff phi q)) /\
  (forall i psi,
     is_PiPrec i psi ->
     forall G, wf_fm G psi ->
     exists q, is_HatPiPrec i q /\ wf_fm G q /\ muHatSi2_prv i G (FmIff psi q)).
Proof.
  exact (strict_prenex_nf_gen muHatSi2_axiom muHatSi2_axiom_wf (@Ax_HatSi2_Base) muHatSi2_axiom_mono muHatSi2_strict_list_ind).
Qed.

(** Equivalence of [\mu\hat{S}^i_2] ([\mu\mathsf{PV} + \hat{\Sigma}^\prec_i\text{-}\mathsf{IND}])
    and [\mu S^i_2] ([\mu\mathsf{PV} + \Sigma^\prec_i\text{-}\mathsf{IND}]) for all [i >= 0]! *)
Theorem muHatSi2_iff_muSi2 : forall i G phi,
  muHatSi2_prv i G phi <-> muSi2_prv i G phi.
Proof.
  intros i G phi; split; [apply muHatSi2_to_muSi2 |].
  intro Hprv; induction Hprv.
  - destruct H as [G0 psi Hbase | G0 tau rho u psi Htau Hu Hwf Hsig].
    + apply H_Ax, Ax_HatSi2_Base; exact Hbase.
    + destruct (proj1 prop_7_5_b_strict_prenex_nf i psi Hsig (tau :: G0) Hwf)
        as [q [Hq [Hwq Hiff]]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muHatSi2_axiom i) (muHatSi2_axiom_wf i) G0 _)).
      eapply (cl_subind_iff_transfer_nd _ (muHatSi2_axiom_wf i) G0 [] tau rho u psi q Htau Hu (Forall_nil _));
        [ exact (hilbert_to_nd_nil Classical _ (muHatSi2_axiom_wf i) (tau :: G0) _ Hiff)
        | apply ND_Ax; [constructor | apply Ax_HatSi2_Ind; auto] ].
  - apply H_Top; exact H.
  - apply H_BotE; exact H.
  - apply H_K; auto.
  - apply H_S; auto.
  - apply H_AndI; auto.
  - apply H_AndE1; auto.
  - apply H_AndE2; auto.
  - apply H_OrI1; auto.
  - apply H_OrI2; auto.
  - apply H_OrE; auto.
  - apply H_LEM; auto.
  - eapply H_ForallElim; eauto.
  - eapply H_ExistsIntro; eauto.
  - apply H_EqRefl; exact H.
  - apply H_EqRepl; auto.
  - apply H_Weak; auto.
  - eapply H_MP; [exact IHHprv1 | exact IHHprv2].
  - apply H_ForallGen; auto.
  - apply H_ExistsElim; auto.
Qed.

(** ** Proposition 7.5(a): Coding-Free Bounded Collection ([\Sigma^\prec_i\text{-}\mathsf{BB}])
       in [\mu\hat{S}^i_2] and [\mu S^i_2] for every [i >= 1]! *)
Theorem prop_7_5_a_bounded_collection : forall i G rho eta sigma tau s t phi,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s eta ->
  has_type G t tau ->
  is_SigmaPrec (S i) phi ->
  wf_fm (sigma :: rho :: G) phi ->
  muHatSi2_prv (S i) G
    (FmImp
      (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) phi))
      (FmBExistsPrec (TyList (TyProd rho sigma)) (B_assoc_bound s t)
        (FmBForallSub rho eta (tm_shift s)
          (FmAnd
            (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t)))
            (fm_subst (scons (TmAssoc rho sigma (TmVar 1) (TmVar 0))
                        (scons (TmVar 0) (fun k => TmVar (S (S k))))) phi))))) /\
  muSi2_prv (S i) G
    (FmImp
      (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) phi))
      (FmBExistsPrec (TyList (TyProd rho sigma)) (B_assoc_bound s t)
        (FmBForallSub rho eta (tm_shift s)
          (FmAnd
            (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t)))
            (fm_subst (scons (TmAssoc rho sigma (TmVar 1) (TmVar 0))
                        (scons (TmVar 0) (fun k => TmVar (S (S k))))) phi))))).
Proof.
  intros i G rho eta sigma tau s t phi Hrho Hsig Hisig Hs Ht Hphi Hwphi.
  assert (Hmain : muHatSi2_prv (S i) G
    (FmImp
      (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) phi))
      (FmBExistsPrec (TyList (TyProd rho sigma)) (B_assoc_bound s t)
        (FmBForallSub rho eta (tm_shift s)
          (FmAnd
            (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t)))
            (fm_subst (scons (TmAssoc rho sigma (TmVar 1) (TmVar 0))
                        (scons (TmVar 0) (fun k => TmVar (S (S k))))) phi)))))).
  { rewrite <- BB_assoc_sub_eq_scons.
    fold (BB_good_Lz rho sigma t phi) (BB_Conclusion rho eta sigma s t phi).
    destruct (proj1 prop_7_5_b_strict_prenex_nf (S i) phi Hphi (sigma :: rho :: G) Hwphi)
      as [q [Hq [Hwq Hiff_q]]].
    pose proof (proj1 (proj1 (is_HatPH_succ_iff_Block i q)) Hq) as Hblk.
    destruct (is_SigmaBlock_to_BlockN _ _ Hblk) as [n Hn].
    destruct (HatSigma_BB_step_muHatSi2 i n
                (fun k rho' eta' s' phi' G' Hk =>
                   SigmaBlockN_bforall_sub_muHatSi2 i n k rho' eta' s' phi' G' Hk)
                G rho eta sigma tau s t q Hrho Hsig Hisig Hs Ht Hn Hwq)
      as [HBB_q _].
    apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muHatSi2_axiom (S i)) (muHatSi2_axiom_wf (S i)) G _)).
    set (P := TyProd rho sigma); set (L_ty := TyList P).
    assert (HcL : is_closed L_ty = true) by (apply is_closed_TyList, is_closed_Prod; auto).
    assert (HB : has_type G (B_assoc_bound s t) TyN1) by (eapply has_type_B_assoc_bound; eauto).
    assert (Hiff_prem : muHatSi2_nd (S i) G []
      (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) phi))
             (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) q)))).
    { apply (cl_bforall_sub_cong_nd _ (muHatSi2_axiom_wf (S i)) G [] rho eta s _ _ Hrho Hs (Forall_nil _)).
      apply (cl_bexists_prec_cong_nd _ (muHatSi2_axiom_wf (S i)) (rho :: G) [] sigma tau (tm_shift t) phi q
               Hsig (has_type_weaken G rho t tau Hrho Ht) (Forall_nil _)).
      exact (hilbert_to_nd_nil Classical _ (muHatSi2_axiom_wf (S i)) (sigma :: rho :: G) _ Hiff_q). }
    assert (Hiff_conc : muHatSi2_nd (S i) G []
      (FmIff (BB_Conclusion rho eta sigma s t q)
             (BB_Conclusion rho eta sigma s t phi))).
    { apply (cl_bexists_prec_cong_nd _ (muHatSi2_axiom_wf (S i)) G [] L_ty TyN1 (B_assoc_bound s t) _ _ HcL HB (Forall_nil _)).
      apply (cl_bforall_sub_cong_nd _ (muHatSi2_axiom_wf (S i)) (L_ty :: G) [] rho eta (tm_shift s) _ _
               Hrho (has_type_weaken G L_ty s eta HcL Hs) (Forall_nil _)).
      set (G_zL := rho :: L_ty :: G).
      assert (Hctx_zL : wf_ctx G_zL = true) by (repeat (apply wf_ctx_cons; [auto |]); eapply has_type_wf_ctx; exact Hs).
      assert (Ha : has_type G_zL (TmAssoc rho sigma (TmVar 1) (TmVar 0)) sigma)
        by (apply has_type_Assoc; [exact Hrho | exact Hsig | exact Hisig | apply T_Var; [exact Hctx_zL | reflexivity] | apply T_Var; [exact Hctx_zL | reflexivity]]).
      assert (HwPr : wf_fm G_zL (FmPrec (TmAssoc rho sigma (TmVar 1) (TmVar 0)) (tm_shift (tm_shift t))))
        by (eapply wf_fm_Prec; [exact Ha | repeat (eapply has_type_weaken; eauto); exact Ht]).
      apply (cl_and_cong_nd _ (muHatSi2_axiom_wf (S i)));
        [ exact (cl_iff_refl_nd _ _ _ _ (Forall_nil _) HwPr) |].
      pose proof (hilbert_ren Classical _ (muHatSi2_axiom_wf (S i)) (sigma :: rho :: G) (sigma :: G_zL)
                    (up_ren (up_ren S)) (FmIff phi q) Hiff_q
                    (wf_ctx_cons sigma G_zL Hsig Hctx_zL)
                    ltac:(intros [|[|k]] ty Hk; exact Hk)) as Hiff_ren.
      pose proof (hilbert_subst Classical _ (muHatSi2_axiom_wf (S i)) (sigma :: G_zL) G_zL
                    (scons (TmAssoc rho sigma (TmVar 1) (TmVar 0)) TmVar) _ Hiff_ren Hctx_zL
                    ltac:(intros [|k] ty Hk; simpl in *; [inversion Hk; subst; exact Ha | apply T_Var; [exact Hctx_zL | exact Hk]])) as Hiff_sub.
      exact (cl_iff_sym_nd _ _ _ _ _ (hilbert_to_nd_nil Classical _ (muHatSi2_axiom_wf (S i)) G_zL _ Hiff_sub)). }
    assert (Hiff_tot : muHatSi2_nd (S i) G []
      (FmIff (FmBForallSub rho eta s (FmBExistsPrec sigma (tm_shift t) phi))
             (BB_Conclusion rho eta sigma s t phi))).
    { eapply (cl_iff_trans_nd _ (muHatSi2_axiom_wf (S i))); [exact Hiff_prem |].
      eapply (cl_iff_trans_nd _ (muHatSi2_axiom_wf (S i)));
        [ exact (hilbert_to_nd_nil Classical _ (muHatSi2_axiom_wf (S i)) G _ HBB_q)
        | exact Hiff_conc ]. }
    exact (ND_AndE1 _ _ _ _ _ _ Hiff_tot). }
  split; [exact Hmain | apply muHatSi2_to_muSi2; exact Hmain].
Qed.

(** ** Closure of [\Delta^\prec_{S i}(\mu S^{S i}_2)] under [\land, \lor, \neg, \to, \forall\sqsubseteq, \exists\sqsubseteq] (Proposition 7.5(b)) *)
Corollary prop_7_5_b_delta_closure : forall i,
  (forall G a b,
     in_DeltaPrec (muSi2_prv (S i)) (S i) G a ->
     in_DeltaPrec (muSi2_prv (S i)) (S i) G b ->
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmAnd a b) /\
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmOr a b) /\
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmImp a b)) /\
  (forall G a,
     in_DeltaPrec (muSi2_prv (S i)) (S i) G a ->
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmNot a)) /\
  (forall G rho eta s a,
     is_closed rho = true ->
     has_type G s eta ->
     in_DeltaPrec (muSi2_prv (S i)) (S i) (rho :: G) a ->
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmBForallSub rho eta s a) /\
     in_DeltaPrec (muSi2_prv (S i)) (S i) G (FmBExistsSub rho eta s a)).
Proof.
  intro i.
  (* Helper converting any [in_DeltaPrec] representation to strict [is_HatSigmaPrec / is_HatPiPrec] in [muSi2_prv (S i)] *)
  assert (Hto_strict : forall G f,
    in_DeltaPrec (muSi2_prv (S i)) (S i) G f ->
    wf_fm G f /\
    (exists fs, is_HatSigmaPrec (S i) fs /\ wf_fm G fs /\ muSi2_prv (S i) G (FmIff f fs)) /\
    (exists fp, is_HatPiPrec (S i) fp /\ wf_fm G fp /\ muSi2_prv (S i) G (FmIff f fp))).
  { intros G f [s0 [p0 [Hs0 [Hp0 [Hws0 [Hwp0 [Hiffs0 Hiffp0]]]]]]].
    pose proof (hilbert_wf Classical _ G _ (muSi2_axiom_wf (S i)) Hiffs0) as Hwiff.
    destruct (wf_fm_and_inv _ _ _ Hwiff) as [Hwimp _].
    destruct (wf_fm_imp_inv _ _ _ Hwimp) as [Hwf _].
    destruct (proj1 prop_7_5_b_strict_prenex_nf (S i) s0 Hs0 G Hws0) as [fs [Hfs [Hwfs Hiff_fs]]].
    destruct (proj2 prop_7_5_b_strict_prenex_nf (S i) p0 Hp0 G Hwp0) as [fp [Hfp [Hwfp Hiff_fp]]].
    split; [exact Hwf | split].
    - exists fs; split; [exact Hfs | split; [exact Hwfs |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (muSi2_axiom_wf (S i)));
        [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiffs0)
        | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ (muHatSi2_to_muSi2 _ _ _ Hiff_fs)) ].
    - exists fp; split; [exact Hfp | split; [exact Hwfp |]].
      apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (muSi2_axiom_wf (S i)));
        [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiffp0)
        | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ (muHatSi2_to_muSi2 _ _ _ Hiff_fp)) ]. }
  split; [| split].
  - intros G a b Ha Hb.
    destruct (Hto_strict G a Ha) as [Hwa [[as0 [Has0 [Hwas0 Hiff_as]]] [ap0 [Hap0 [Hwap0 Hiff_ap]]]]].
    destruct (Hto_strict G b Hb) as [Hwb [[bs0 [Hbs0 [Hwbs0 Hiff_bs]]] [bp0 [Hbp0 [Hwbp0 Hiff_bp]]]]].
    split; [| split].
    + exists (FmAnd as0 bs0), (FmAnd ap0 bp0).
      split; [apply SP_And; apply (proj1 is_HatPH_in_PH); auto |].
      split; [apply PP_And; apply (proj2 is_HatPH_in_PH); auto |].
      split; [apply WF_And; auto | split; [apply WF_And; auto | split]].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_and_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_as)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bs) ].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_and_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_ap)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bp) ].
    + exists (FmOr as0 bs0), (FmOr ap0 bp0).
      split; [apply SP_Or; apply (proj1 is_HatPH_in_PH); auto |].
      split; [apply PP_Or; apply (proj2 is_HatPH_in_PH); auto |].
      split; [apply WF_Or; auto | split; [apply WF_Or; auto | split]].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_or_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_as)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bs) ].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_or_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_ap)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bp) ].
    + exists (FmImp ap0 bs0), (FmImp as0 bp0).
      split; [apply SP_Imp; [apply (proj2 is_HatPH_in_PH); auto | apply (proj1 is_HatPH_in_PH); auto] |].
      split; [apply PP_Imp; [apply (proj1 is_HatPH_in_PH); auto | apply (proj2 is_HatPH_in_PH); auto] |].
      split; [apply WF_Imp; auto | split; [apply WF_Imp; auto | split]].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_imp_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_ap)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bs) ].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_imp_cong_nd _ (muSi2_axiom_wf (S i)));
          [ exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_as)
          | exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_bp) ].
  - intros G a Ha.
    destruct (Hto_strict G a Ha) as [Hwa [[as0 [Has0 [Hwas0 Hiff_as]]] [ap0 [Hap0 [Hwap0 Hiff_ap]]]]].
    destruct (proj1 (HatPH_neg_muPV (S i)) as0 G Has0 Hwas0) as [np [Hnp [Hwnp Hiff_np]]].
    destruct (proj2 (HatPH_neg_muPV (S i)) ap0 G Hap0 Hwap0) as [ns [Hns [Hwns Hiff_ns]]].
    exists ns, np.
    split; [apply (proj1 is_HatPH_in_PH); exact Hns |].
    split; [apply (proj2 is_HatPH_in_PH); exact Hnp |].
    split; [exact Hwns | split; [exact Hwnp | split]].
    + apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (muSi2_axiom_wf (S i)));
        [ apply (cl_not_cong_nd _ (muSi2_axiom_wf (S i)));
          exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_ap)
        | exact (cl_from_muPV_prv _ (muSi2_axiom_wf (S i)) (@Ax_Si2_Base (S i)) G [] _ (Forall_nil _) Hiff_ns) ].
    + apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
      eapply (cl_iff_trans_nd _ (muSi2_axiom_wf (S i)));
        [ apply (cl_not_cong_nd _ (muSi2_axiom_wf (S i)));
          exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) G _ Hiff_as)
        | exact (cl_from_muPV_prv _ (muSi2_axiom_wf (S i)) (@Ax_Si2_Base (S i)) G [] _ (Forall_nil _) Hiff_np) ].
  - intros G rho eta s a Hrho Hs Ha.
    destruct (Hto_strict (rho :: G) a Ha) as [Hwa [[as0 [Has0 [Hwas0 Hiff_as]]] [ap0 [Hap0 [Hwap0 Hiff_ap]]]]].
    assert (HwSub : wf_fm (rho :: G) (FmSub rho eta (TmVar 0) (tm_shift s)))
      by (apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; [exact Hrho | eapply has_type_wf_ctx; exact Hs] | reflexivity] | eapply has_type_weaken; eauto]).
    split.
    + exists (FmBForallSub rho eta s as0), (FmBForallSub rho eta s ap0).
      split; [apply SP_BForallSub, (proj1 is_HatPH_in_PH); exact Has0 |].
      split; [apply PP_BForallSub, (proj2 is_HatPH_in_PH); exact Hap0 |].
      split; [apply WF_Forall; [exact Hrho | apply WF_Imp; auto] | split; [apply WF_Forall; [exact Hrho | apply WF_Imp; auto] | split]].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_bforall_sub_cong_nd _ (muSi2_axiom_wf (S i)) G [] rho eta s a as0 Hrho Hs (Forall_nil _)).
        exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) (rho :: G) _ Hiff_as).
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_bforall_sub_cong_nd _ (muSi2_axiom_wf (S i)) G [] rho eta s a ap0 Hrho Hs (Forall_nil _)).
        exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) (rho :: G) _ Hiff_ap).
    + exists (FmBExistsSub rho eta s as0), (FmBExistsSub rho eta s ap0).
      split; [apply SP_BExistsSub, (proj1 is_HatPH_in_PH); exact Has0 |].
      split; [apply PP_BExistsSub, (proj2 is_HatPH_in_PH); exact Hap0 |].
      split; [apply WF_Exists; [exact Hrho | apply WF_And; auto] | split; [apply WF_Exists; [exact Hrho | apply WF_And; auto] | split]].
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_bexists_sub_cong_nd _ (muSi2_axiom_wf (S i)) G [] rho eta s a as0 Hrho Hs (Forall_nil _)).
        exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) (rho :: G) _ Hiff_as).
      * apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G _)).
        apply (cl_bexists_sub_cong_nd _ (muSi2_axiom_wf (S i)) G [] rho eta s a ap0 Hrho Hs (Forall_nil _)).
        exact (hilbert_to_nd_nil Classical _ (muSi2_axiom_wf (S i)) (rho :: G) _ Hiff_ap).
Qed.

(* ========================================================================= *)
(** ** Theorem 7.6 ([\mathsf{thm:mu-si2-equiv}]): Equivalent Characterizations of [\mu S^i_2] *)
(* ========================================================================= *)

Local Opaque sub_N1_tm TmListLen.

(** *** Tally Order-Reversal and Unary-Word Simulation Helpers in [\mu\mathsf{IPV}] *)

Theorem sub_N1_diag_prv :
  muIPV_prv [TyN1] (FmEq TyN1 (sub_N1_tm (TmVar 0) (TmVar 0)) TmZeroN1).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (sub_N1_tm (TmVar 0) (TmVar 0)) TmZeroN1)).
  - apply WF_Eq;
      [ apply has_type_sub_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
      | apply has_type_ZeroN1; solve_ctx ].
  - solve_d0.
  - unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons].
    apply sub_N1_zero_nd; [constructor | apply has_type_ZeroN1; reflexivity].
  - cbn [fm_subst]; rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons].
    set (G1 := [TyN1]); set (D1 := [FmEq TyN1 (sub_N1_tm (TmVar 0) (TmVar 0)) TmZeroN1]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply has_type_sub_N1_tm; auto | apply has_type_ZeroN1; reflexivity] | constructor]).
    eapply ipv_eq_trans;
      [ apply sub_N1_succ_succ_nd; [exact HD1 | exact Hn | exact Hn]
      | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] ].
Qed.

Lemma sub_N1_diag_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (sub_N1_tm n n) TmZeroN1).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn sub_N1_diag_prv) as H.
  cbn [fm_subst] in H; rewrite tm_subst_sub_N1_tm in H; cbn [tm_subst scons] in H; exact H.
Qed.

Theorem n1_le_eq_or_succ_le_prv :
  muIPV_prv [TyN1]
    (FmBForallSub TyN1 TyN1 (TmVar 0)
      (FmOr (FmEq TyN1 (TmVar 0) (TmVar 1))
            (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))).
Proof.
  set (phi :=
    FmBForallSub TyN1 TyN1 (TmVar 0)
      (FmOr (FmEq TyN1 (TmVar 0) (TmVar 1))
            (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1)))).
  apply (n1_ind_apply [] phi).
  - eapply wf_fm_BForallSub; [reflexivity | apply T_Var; reflexivity |].
    apply WF_Or;
      [ apply WF_Eq; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
      | apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] ].
  - unfold phi; solve_d0.
  - unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst up_tm scons].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_ZeroN1; reflexivity | constructor |].
    set (G1 := [TyN1]); set (D1 := [FmSub TyN1 TyN1 (TmVar 0) TmZeroN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hm | apply has_type_ZeroN1; reflexivity] | constructor]).
    apply ND_OrI1;
      [ apply WF_Sub; [apply has_type_Succ; exact Hm | apply has_type_ZeroN1; reflexivity]
      | exact (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G1 D1 (TmVar 0) HD1 Hm)
                 (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ eq_refl HD1 (or_introl eq_refl))) ].
  - unfold phi at 2; rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst up_tm scons].
    set (G1 := [TyN1]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hwphi : wf_fm G1 phi).
    { eapply wf_fm_BForallSub; [reflexivity | exact Hn |].
      apply WF_Or;
        [ apply WF_Eq; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
        | apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]] ]. }
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_Succ; exact Hn | constructor; [exact Hwphi | constructor] |].
    cbn [map].
    set (G2 := [TyN1; TyN1]).
    assert (Hm : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    set (D2 := [FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 1)); fm_shift phi]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; [exact Hm | apply has_type_Succ; exact Hn2] |
          constructor; [apply wf_fm_weaken; [reflexivity | exact Hwphi] | constructor]]).
    assert (HwGoal : wf_fm G2 (FmOr (FmEq TyN1 (TmVar 0) (TmSucc (TmVar 1)))
                                    (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))))
      by (apply WF_Or; [apply WF_Eq; [exact Hm | apply has_type_Succ; exact Hn2] |
                        apply WF_Sub; apply has_type_Succ; auto]).
    pose proof (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G2 D2 (TmVar 0) (TmVar 1) HD2 Hm Hn2)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hcases.
    eapply ND_OrE; [exact Hcases | |].
    + apply ND_OrI1;
        [ apply WF_Sub; apply has_type_Succ; auto
        | apply ND_Hyp; [solve_ctx | constructor; [apply WF_Eq; [exact Hm | apply has_type_Succ; exact Hn2] | exact HD2] | left; reflexivity] ].
    + set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1) :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; auto | exact HD2]).
      apply ND_OrI2; [apply WF_Eq; [exact Hm | apply has_type_Succ; exact Hn2] |].
      apply ipv_succ_mono.
      apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity].
Qed.

Lemma n1_strict_le_succ_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m n) ->
  muIPV_nd G Delta (FmNot (FmEq TyN1 m n)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc m) n).
Proof.
  intros G Delta m n HDel Hm Hn Hsub Hneq.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn n1_le_eq_or_succ_le_prv) as Hall.
  rewrite fm_subst_BForallSub in Hall; cbn [fm_subst tm_subst up_tm scons] in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 m n _ Hm Hn Hall Hsub) as Hor.
  unfold fm_subst0 in Hor; cbn [fm_subst tm_subst scons] in Hor;
    rewrite !tm_subst_scons_shift in Hor.
  eapply ND_OrE; [exact Hor | |].
  - set (D1 := FmEq TyN1 m n :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    apply ND_BotE; [apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn] |].
    eapply ND_ImpE;
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [apply WF_Eq; auto | exact Hneq]
      | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
  - apply ND_Hyp;
      [ exact Hctx
      | constructor; [apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn] | exact HDel]
      | left; reflexivity ].
Qed.

Lemma tm_ren_Succ_local : forall xi x,
  tm_ren xi (TmSucc x) = TmSucc (tm_ren xi x).
Proof. intros; reflexivity. Qed.

Lemma tm_subst_Succ_local : forall sig x,
  tm_subst sig (TmSucc x) = TmSucc (tm_subst sig x).
Proof. intros; reflexivity. Qed.

Theorem sub_N1_succ_step_prv :
  muIPV_prv [TyN1]
    (FmBForallSub TyN1 TyN1 (TmVar 0)
      (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))
             (FmEq TyN1 (sub_N1_tm (TmVar 1) (TmVar 0))
                        (TmSucc (sub_N1_tm (TmVar 1) (TmSucc (TmVar 0))))))).
Proof.
  set (phi :=
    FmBForallSub TyN1 TyN1 (TmVar 0)
      (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1))
             (FmEq TyN1 (sub_N1_tm (TmVar 1) (TmVar 0))
                        (TmSucc (sub_N1_tm (TmVar 1) (TmSucc (TmVar 0))))))).
  apply (n1_ind_apply [] phi).
  - eapply wf_fm_BForallSub; [reflexivity | apply T_Var; reflexivity |].
    apply WF_Imp;
      [ apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]
      | apply WF_Eq;
          [ apply has_type_sub_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
          | apply has_type_Succ, has_type_sub_N1_tm; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_Succ, T_Var; [solve_ctx | reflexivity]] ] ].
  - unfold phi; solve_d0.
  - (* Base n = 0 *)
    unfold phi, fm_subst0; rewrite fm_subst_BForallSub; cbn [fm_subst];
      repeat (rewrite tm_subst_Succ_local || rewrite tm_subst_sub_N1_tm); cbn [tm_subst up_tm scons].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_ZeroN1; reflexivity | constructor |].
    set (G1 := [TyN1]).
    assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hk | apply has_type_ZeroN1; reflexivity] |].
    set (D1 := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) TmZeroN1; FmSub TyN1 TyN1 (TmVar 0) TmZeroN1]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hk | apply has_type_ZeroN1; reflexivity] |
          constructor; [apply WF_Sub; [exact Hk | apply has_type_ZeroN1; reflexivity] | constructor]]).
    apply ND_BotE;
      [ apply WF_Eq;
          [ apply has_type_sub_N1_tm; [apply has_type_ZeroN1; reflexivity | exact Hk]
          | apply has_type_Succ, has_type_sub_N1_tm; [apply has_type_ZeroN1; reflexivity | apply has_type_Succ; exact Hk] ] |].
    pose proof (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G1 D1 (TmSucc (TmVar 0)) HD1 (has_type_Succ _ _ Hk))
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G1 D1 _ eq_refl HD1 (or_introl eq_refl))) as Heq0.
    eapply ND_ImpE; [apply zero_neq_succ_nd; [exact HD1 | exact Hk] | apply ipv_eq_sym; exact Heq0].
  - (* Step n = S n' *)
    unfold phi at 2; rewrite fm_subst_BForallSub; cbn [fm_subst];
      repeat (rewrite tm_subst_Succ_local || rewrite tm_subst_sub_N1_tm); cbn [tm_subst up_tm scons].
    set (G1 := [TyN1]).
    assert (Hn' : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hwphi : wf_fm G1 phi).
    { eapply wf_fm_BForallSub; [reflexivity | exact Hn' |].
      apply WF_Imp;
        [ apply WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]
        | apply WF_Eq;
            [ apply has_type_sub_N1_tm; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity]
            | apply has_type_Succ, has_type_sub_N1_tm; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_Succ, T_Var; [solve_ctx | reflexivity]] ] ]. }
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_Succ; exact Hn' | constructor; [exact Hwphi | constructor] |].
    cbn [map].
    set (G2 := [TyN1; TyN1]).
    assert (Hk : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn'2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    apply ND_ImpI; [apply WF_Sub; apply has_type_Succ; auto |].
    set (D2 := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1));
                FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 1));
                fm_shift phi]).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; apply has_type_Succ; auto |
          constructor; [apply WF_Sub; [exact Hk | apply has_type_Succ; exact Hn'2] |
          constructor; [apply wf_fm_weaken; [reflexivity | exact Hwphi] | constructor]]]).
    set (Goal2 := FmEq TyN1 (sub_N1_tm (TmSucc (TmVar 1)) (TmVar 0))
                            (TmSucc (sub_N1_tm (TmSucc (TmVar 1)) (TmSucc (TmVar 0))))).
    assert (HwGoal2 : wf_fm G2 Goal2)
      by (apply WF_Eq;
            [ apply has_type_sub_N1_tm; [apply has_type_Succ; exact Hn'2 | exact Hk]
            | apply has_type_Succ, has_type_sub_N1_tm; [apply has_type_Succ; exact Hn'2 | apply has_type_Succ; exact Hk] ]).
    apply (n1_cases_nd G2 D2 (TmVar 0) Goal2 HD2 Hk HwGoal2).
    + (* Case k = 0 *)
      set (D3 := FmEq TyN1 (TmVar 0) TmZeroN1 :: D2).
      assert (HD3 : Forall (wf_fm G2) D3)
        by (constructor; [apply WF_Eq; [exact Hk | apply has_type_ZeroN1; solve_ctx] | exact HD2]).
      assert (Hk0 : muIPV_nd G2 D3 (FmEq TyN1 (TmVar 0) TmZeroN1))
        by (apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity]).
      assert (HfL : has_type (TyN1 :: G2) (sub_N1_tm (TmSucc (TmVar 2)) (TmVar 0)) TyN1)
        by (apply has_type_sub_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G2 D3 TyN1 TyN1 _ _ _ HfL Hk0) as HL1;
        unfold tm_subst0 in HL1; rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in HL1; cbn [tm_subst scons] in HL1.
      assert (HL2 : muIPV_nd G2 D3 (FmEq TyN1 (sub_N1_tm (TmSucc (TmVar 1)) TmZeroN1) (TmSucc (TmVar 1))))
        by (apply sub_N1_zero_nd; [exact HD3 | apply has_type_Succ; exact Hn'2]).
      assert (HfR : has_type (TyN1 :: G2) (TmSucc (sub_N1_tm (TmSucc (TmVar 2)) (TmSucc (TmVar 0)))) TyN1)
        by (apply has_type_Succ, has_type_sub_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply has_type_Succ, T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G2 D3 TyN1 TyN1 _ _ _ HfR Hk0) as HR1;
        unfold tm_subst0 in HR1; rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in HR1; cbn [tm_subst scons] in HR1.
      assert (HR2 : muIPV_nd G2 D3 (FmEq TyN1 (sub_N1_tm (TmSucc (TmVar 1)) (TmSucc TmZeroN1)) (TmVar 1))).
      { eapply ipv_eq_trans;
          [ apply sub_N1_succ_succ_nd; [exact HD3 | exact Hn'2 | apply has_type_ZeroN1; solve_ctx]
          | apply sub_N1_zero_nd; [exact HD3 | exact Hn'2] ]. }
      eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 |]].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | apply ipv_succ_cong_nd; exact HR2].
    + (* Case k = S k' *)
      unfold Goal2, fm_shift; cbn [fm_ren]; rewrite ?tm_ren_Succ_local, ?tm_ren_sub_N1_tm, ?tm_ren_Succ_local; cbn [tm_ren tm_shift map].
      set (G3 := [TyN1; TyN1; TyN1]).
      assert (Hk' : has_type G3 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hk3 : has_type G3 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hn'3 : has_type G3 (TmVar 2) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
      set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)
                 :: FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G3) D3).
      { constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hk3 | apply has_type_Succ; exact Hk'] |].
        apply Forall_map_fm_shift; [reflexivity | exact HD2]. }
      assert (Hkeq : muIPV_nd G3 D3 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD3 | right; left; reflexivity]).
      assert (Hsk_le_sn' : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmSucc (TmVar 2))))
        by (apply ND_Hyp; [solve_ctx | exact HD3 | right; right; left; reflexivity]).
      pose proof (nd_iff_l _ _ _ _ _ _ (succ_cancel_nd G3 D3 (TmVar 1) (TmVar 2) HD3 Hk3 Hn'3) Hsk_le_sn') as Hk_le_n'.
      assert (Hsk'_le_n' : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 2)))
        by (eapply ipv_sub_eq_l; [exact Hkeq | exact Hk_le_n']).
      assert (Hk'_le_n' : muIPV_nd G3 D3 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 2)))
        by (eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity] | exact Hk_le_n']).
      assert (HIH : muIPV_nd G3 D3
        (FmBForallSub TyN1 TyN1 (TmVar 2)
          (FmImp (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 3))
                 (FmEq TyN1 (sub_N1_tm (TmVar 3) (TmVar 0))
                            (TmSucc (sub_N1_tm (TmVar 3) (TmSucc (TmVar 0)))))))).
      { pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 D3
                      (fm_shift (fm_shift phi)) ltac:(solve_ctx) HD3
                      (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as Hh.
        unfold phi, fm_shift in Hh; rewrite !fm_ren_BForallSub in Hh; cbn [fm_ren] in Hh;
          rewrite ?tm_ren_Succ_local, ?tm_ren_sub_N1_tm, ?tm_ren_Succ_local in Hh; cbn [tm_ren up_ren] in Hh; exact Hh. }
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyN1 TyN1 (TmVar 0) (TmVar 2) _ Hk' Hn'3 HIH Hk'_le_n') as Hinst1.
      unfold fm_subst0 in Hinst1; cbn [fm_subst] in Hinst1;
        rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in Hinst1;
        cbn [tm_subst scons] in Hinst1.
      pose proof (ND_ImpE _ _ _ _ _ _ Hinst1 Hsk'_le_n') as Hstep_k'.
      assert (HfL : has_type (TyN1 :: G3) (sub_N1_tm (TmSucc (TmVar 3)) (TmVar 0)) TyN1)
        by (apply has_type_sub_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G3 D3 TyN1 TyN1 _ _ _ HfL Hkeq) as HL1;
        unfold tm_subst0 in HL1; rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in HL1; cbn [tm_subst scons] in HL1.
      assert (HL2 : muIPV_nd G3 D3 (FmEq TyN1 (sub_N1_tm (TmSucc (TmVar 2)) (TmSucc (TmVar 0)))
                                               (sub_N1_tm (TmVar 2) (TmVar 0))))
        by (apply sub_N1_succ_succ_nd; [exact HD3 | exact Hn'3 | exact Hk']).
      assert (HfR : has_type (TyN1 :: G3) (TmSucc (sub_N1_tm (TmSucc (TmVar 3)) (TmSucc (TmVar 0)))) TyN1)
        by (apply has_type_Succ, has_type_sub_N1_tm; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply has_type_Succ, T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G3 D3 TyN1 TyN1 _ _ _ HfR Hkeq) as HR1;
        unfold tm_subst0 in HR1; rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in HR1; cbn [tm_subst scons] in HR1.
      assert (HR2 : muIPV_nd G3 D3 (FmEq TyN1 (sub_N1_tm (TmSucc (TmVar 2)) (TmSucc (TmSucc (TmVar 0))))
                                               (sub_N1_tm (TmVar 2) (TmSucc (TmVar 0)))))
        by (apply sub_N1_succ_succ_nd; [exact HD3 | exact Hn'3 | apply has_type_Succ; exact Hk']).
      eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | eapply ipv_eq_trans; [exact Hstep_k' |]]].
      apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | apply ipv_succ_cong_nd; exact HR2].
Qed.

Lemma sub_N1_succ_step_nd : forall G Delta n k,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  has_type G k TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc k) n) ->
  muIPV_nd G Delta (FmEq TyN1 (sub_N1_tm n k) (TmSucc (sub_N1_tm n (TmSucc k)))).
Proof.
  intros G Delta n k HDel Hn Hk Hsk.
  assert (Hk_le : muIPV_nd G Delta (FmSub TyN1 TyN1 k n))
    by (eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HDel | exact Hk] | exact Hsk]).
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn sub_N1_succ_step_prv) as Hall.
  rewrite fm_subst_BForallSub in Hall; cbn [fm_subst] in Hall;
    rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in Hall;
    cbn [tm_subst up_tm scons] in Hall.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 k n _ Hk Hn Hall Hk_le) as Himp.
  unfold fm_subst0 in Himp; cbn [fm_subst] in Himp;
    rewrite ?tm_subst_Succ_local, ?tm_subst_sub_N1_tm, ?tm_subst_Succ_local in Himp;
    cbn [tm_subst scons] in Himp; rewrite ?tm_subst_scons_shift in Himp.
  eapply ND_ImpE; [exact Himp | exact Hsk].
Qed.

(** Unary word term [\mathsf{TmUnaryW2}(n) = \mathsf{ff}^n : \mathsf{W}_2] of length [n : \mathsf{N}_1] *)
Definition unary_w2_step : tm :=
  TmCase (TmVar 0) (TmNil TyTwo) (TmCons TyTwo TmFalse (TmVar 0)).

Definition unary_w2_bound (k : tm) : tm :=
  TmAdd (TmMul k (nat_tally 5)) (nat_tally 3).

Definition TmUnaryW2B (b n : tm) : tm :=
  TmIter FN1 TyW2 n unary_w2_step b.

Definition TmUnaryW2 (n : tm) : tm :=
  TmUnaryW2B (unary_w2_bound n) n.

Lemma has_type_unary_w2_step : forall G,
  wf_ctx G = true ->
  has_type (TySum TyOne TyW2 :: G) unary_w2_step TyW2.
Proof.
  intros G Hctx; unfold unary_w2_step.
  apply T_Case with (sigma := TyOne) (tau := TyW2).
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
  - apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]].
  - apply has_type_Cons;
      [ apply has_type_False; apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]
      | apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]] | reflexivity] ].
Qed.

Lemma has_type_unary_w2_bound : forall G k,
  has_type G k TyN1 ->
  has_type G (unary_w2_bound k) TyN1.
Proof.
  intros G k Hk; pose proof (has_type_wf_ctx _ _ _ Hk) as Hctx.
  unfold unary_w2_bound; apply T_Add;
    [ apply T_Mul; [exact Hk | apply has_type_nat_tally; exact Hctx]
    | apply has_type_nat_tally; exact Hctx ].
Qed.

Lemma has_type_TmUnaryW2B : forall G rho_b b n,
  has_type G b rho_b ->
  has_type G n TyN1 ->
  has_type G (TmUnaryW2B b n) TyW2.
Proof.
  intros G rho_b b n Hb Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  unfold TmUnaryW2B.
  eapply T_Iter with (tau := rho_b);
    [ reflexivity | exact Hn | apply has_type_unary_w2_step; exact Hctx | exact Hb ].
Qed.

Lemma has_type_TmUnaryW2 : forall G n,
  has_type G n TyN1 ->
  has_type G (TmUnaryW2 n) TyW2.
Proof.
  intros G n Hn; unfold TmUnaryW2; eapply has_type_TmUnaryW2B;
    [ apply has_type_unary_w2_bound; exact Hn | exact Hn ].
Qed.

Lemma tm_ren_unary_w2_step : forall xi,
  tm_ren (up_ren xi) unary_w2_step = unary_w2_step.
Proof. intro xi; reflexivity. Qed.

Lemma tm_subst_unary_w2_step : forall sig,
  tm_subst (up_tm sig) unary_w2_step = unary_w2_step.
Proof. intro sig; reflexivity. Qed.

Lemma tm_ren_TmUnaryW2B : forall xi b n,
  tm_ren xi (TmUnaryW2B b n) = TmUnaryW2B (tm_ren xi b) (tm_ren xi n).
Proof. intros xi b n; reflexivity. Qed.

Lemma tm_subst_TmUnaryW2B : forall sig b n,
  tm_subst sig (TmUnaryW2B b n) = TmUnaryW2B (tm_subst sig b) (tm_subst sig n).
Proof. intros sig b n; reflexivity. Qed.

Lemma tm_ren_unary_w2_bound : forall xi k,
  tm_ren xi (unary_w2_bound k) = unary_w2_bound (tm_ren xi k).
Proof. intros xi k; reflexivity. Qed.

Lemma tm_subst_unary_w2_bound : forall sig k,
  tm_subst sig (unary_w2_bound k) = unary_w2_bound (tm_subst sig k).
Proof. intros sig k; reflexivity. Qed.

Lemma tm_ren_TmUnaryW2 : forall xi n,
  tm_ren xi (TmUnaryW2 n) = TmUnaryW2 (tm_ren xi n).
Proof. intros xi n; reflexivity. Qed.

Lemma tm_subst_TmUnaryW2 : forall sig n,
  tm_subst sig (TmUnaryW2 n) = TmUnaryW2 (tm_subst sig n).
Proof. intros sig n; reflexivity. Qed.

Lemma unary_w2_bound_mono_nd : forall G Delta k n,
  Forall (wf_fm G) Delta ->
  has_type G k TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 k n) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (unary_w2_bound k) (TmNorm (unary_w2_bound n))).
Proof.
  intros G Delta k n HDel Hk Hn Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hk) as Hctx.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 (nat_tally 5) k n _
                HDel (has_type_nat_tally 5 G Hctx) Hk Hn mul_le_mono_r_prv) as Hmul.
  cbn [fm_subst tm_subst scons] in Hmul.
  assert (H3 : has_type G (nat_tally 3) TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (Hub : muIPV_nd G Delta (FmSub TyN1 TyN1 (unary_w2_bound k) (unary_w2_bound n))).
  { unfold unary_w2_bound; apply ipv_add_le_mono_nd;
      [ eapply ND_ImpE; [exact Hmul | exact Hsub]
      | apply sub_refl_nd; [reflexivity | exact HDel | exact H3] ]. }
  eapply ipv_sub_trans;
    [ exact Hub
    | apply tally_le_own_norm_nd; [exact HDel | apply has_type_unary_w2_bound; exact Hn] ].
Qed.

Lemma tm_subst0_unary_w2_step : forall x,
  tm_subst0 x unary_w2_step = TmCase x (TmNil TyTwo) (TmCons TyTwo TmFalse (TmVar 0)).
Proof. intro x; reflexivity. Qed.

Lemma unary_w2_zero_eq_nd : forall G Delta rho_b b,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (TmUnaryW2B b TmZeroN1) (TmNil TyTwo)).
Proof.
  intros G Delta rho_b b HDel Hb Hbound.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (has_type_closed _ _ _ Hb) as Hcb.
  assert (Hv : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  set (g := TmUnaryW2B (tm_shift b) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyW2)
    by (eapply has_type_TmUnaryW2B;
          [ apply has_type_weaken; [reflexivity | exact Hb]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hd5a : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyW2)
                     (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [g])
                     (TmInl TyOne TyW2 (TmMap TyOne TmUnit [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2]
                                            [g] TmUnit Hctx eq_refl eq_refl eq_refl eq_refl eq_refl
                                            (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)) (T_Unit G Hctx))]).
  assert (Hd5b : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [g]) TmUnit))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_One Intuitionistic G [TyN1] [TyW2] [g]
                                            Hctx eq_refl eq_refl eq_refl (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)))]).
  assert (Hfi : has_type (TyOne :: G) (TmInl TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
    by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyOne (TySum TyOne TyW2) _ _ _ Hfi Hd5b) as Hci;
    unfold tm_subst0 in Hci; simpl in Hci.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne TyW2)
                        (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [g])
                        (TmInl TyOne TyW2 TmUnit)))
    by (eapply ipv_eq_trans; [exact Hd5a | exact Hci]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyW2) TyW2 unary_w2_step _ _
                (has_type_unary_w2_step G Hctx) Hmap_eq) as Hcs.
  rewrite (tm_subst0_unary_w2_step (TmInl TyOne TyW2 TmUnit)) in Hcs.
  pose proof (Ax_D3_BetaL Intuitionistic G TyOne TyW2 TyW2 TmUnit
                (TmNil TyTwo) (TmCons TyTwo TmFalse (TmVar 0))
                eq_refl (T_Unit G Hctx)
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyW2 :: G) TyTwo TmFalse (TmVar 0)
                   (has_type_False _ (wf_ctx_cons TyW2 G eq_refl Hctx))
                   (T_Var (TyW2 :: G) 0 TyW2 (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; cbn [tm_subst] in Hax.
  assert (Hcand : muIPV_nd G Delta
                    (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) unary_w2_step b)
                               (TmNil TyTwo))).
  { unfold iter_step_cand; rewrite tm_ren_unary_w2_step.
    change (TmIter FN1 TyW2 (TmVar 0) unary_w2_step (tm_shift b)) with g.
    eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HDel | exact Hax]]. }
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) unary_w2_step b)) (TmNorm b))
                         (FmEq TyW2 (TmUnaryW2B b TmZeroN1)
                                    (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) unary_w2_step b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyW2 rho_b _ unary_w2_step b eq_refl eq_refl Hv (has_type_unary_w2_step G Hctx) Hb)]).
  assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hfn Hcand) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  eapply ipv_eq_trans;
    [ eapply ND_ImpE; [exact HI1 | eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | exact Hbound]]
    | exact Hcand ].
Qed.

Lemma unary_w2_succ_eq_nd : forall G Delta rho_b b m,
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFalse (TmUnaryW2B b m))) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (TmUnaryW2B b (TmSucc m)) (TmCons TyTwo TmFalse (TmUnaryW2B b m))).
Proof.
  intros G Delta rho_b b m HDel Hb Hm Hbound.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hv : has_type G (TmInr TyOne TyN1 m) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hm]).
  set (g := TmUnaryW2B (tm_shift b) (TmVar 0)).
  assert (Hg : has_type (TyN1 :: G) g TyW2)
    by (eapply has_type_TmUnaryW2B;
          [ apply has_type_weaken; [reflexivity | exact Hb]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  assert (Hd5a : muIPV_nd G Delta
                   (FmEq (TySum TyOne TyW2)
                     (TmMap FN1 (TmInr TyOne TyN1 m) [g])
                     (TmInr TyOne TyW2 (TmMap (TyVar 0) m [g]))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [g] m
                                            Hctx eq_refl eq_refl eq_refl eq_refl eq_refl
                                            (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _)) Hm)]).
  assert (Hd5b : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) m [g]) (tm_subst0 m g)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D5_Var Intuitionistic G [TyN1] [TyW2] [g] 0 TyN1 TyW2 g m
                                            Hctx eq_refl eq_refl eq_refl (TB_Cons _ _ _ _ _ _ _ Hg (TB_Nil _))
                                            eq_refl eq_refl eq_refl Hm)]).
  assert (Hsub_g : tm_subst0 m g = TmUnaryW2B b m)
    by (unfold g, tm_subst0; rewrite tm_subst_TmUnaryW2B; cbn [tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
  rewrite Hsub_g in Hd5b.
  assert (Hfi : has_type (TyW2 :: G) (TmInr TyOne TyW2 (TmVar 0)) (TySum TyOne TyW2))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyW2 (TySum TyOne TyW2) _ _ _ Hfi Hd5b) as Hci;
    unfold tm_subst0 in Hci; simpl in Hci.
  assert (Hmap_eq : muIPV_nd G Delta
                      (FmEq (TySum TyOne TyW2)
                        (TmMap FN1 (TmInr TyOne TyN1 m) [g])
                        (TmInr TyOne TyW2 (TmUnaryW2B b m))))
    by (eapply ipv_eq_trans; [exact Hd5a | exact Hci]).
  pose proof (ipv_eq_cong G Delta (TySum TyOne TyW2) TyW2 unary_w2_step _ _
                (has_type_unary_w2_step G Hctx) Hmap_eq) as Hcs.
  rewrite (tm_subst0_unary_w2_step (TmInr TyOne TyW2 (TmUnaryW2B b m))) in Hcs.
  assert (Hu : has_type G (TmUnaryW2B b m) TyW2) by (eapply has_type_TmUnaryW2B; eauto).
  pose proof (Ax_D3_BetaR Intuitionistic G TyOne TyW2 TyW2 (TmUnaryW2B b m)
                (TmNil TyTwo) (TmCons TyTwo TmFalse (TmVar 0))
                eq_refl Hu
                (has_type_Nil (TyOne :: G) TyTwo eq_refl (wf_ctx_cons TyOne G eq_refl Hctx))
                (has_type_Cons (TyW2 :: G) TyTwo TmFalse (TmVar 0)
                   (has_type_False _ (wf_ctx_cons TyW2 G eq_refl Hctx))
                   (T_Var (TyW2 :: G) 0 TyW2 (wf_ctx_cons TyW2 G eq_refl Hctx) eq_refl))) as Hax.
  unfold tm_subst0 in Hax; cbn [tm_subst scons] in Hax.
  assert (Hcand : muIPV_nd G Delta
                    (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 m) unary_w2_step b)
                               (TmCons TyTwo TmFalse (TmUnaryW2B b m)))).
  { unfold iter_step_cand; rewrite tm_ren_unary_w2_step.
    change (TmIter FN1 TyW2 (TmVar 0) unary_w2_step (tm_shift b)) with g.
    eapply ipv_eq_trans; [exact Hcs | apply ND_Ax; [exact HDel | exact Hax]]. }
  assert (HI1 : muIPV_nd G Delta
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 m) unary_w2_step b)) (TmNorm b))
                         (FmEq TyW2 (TmUnaryW2B b (TmSucc m))
                                    (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 m) unary_w2_step b))))
    by (apply ND_Ax; [exact HDel | apply (Ax_I1 Intuitionistic G FN1 TyW2 rho_b _ unary_w2_step b eq_refl eq_refl Hv (has_type_unary_w2_step G Hctx) Hb)]).
  assert (Hfn : has_type (TyW2 :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyW2 TyN1 _ _ _ Hfn Hcand) as Hnc; unfold tm_subst0 in Hnc; simpl in Hnc.
  eapply ipv_eq_trans;
    [ eapply ND_ImpE; [exact HI1 | eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc | exact Hbound]]
    | exact Hcand ].
Qed.

Local Opaque TmUnaryW2B.

Theorem unary_w2_len_spec_prv :
  muIPV_prv [TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
      (FmAnd (FmEq TyN1 (TmListLen TyTwo (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (TmVar 0))
             (FmEq TyN1 (TmNorm (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (unary_w2_bound (TmVar 0))))).
Proof.
  set (phi :=
    FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
      (FmAnd (FmEq TyN1 (TmListLen TyTwo (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (TmVar 0))
             (FmEq TyN1 (TmNorm (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (unary_w2_bound (TmVar 0))))).
  apply (n1_ind_apply [TyN1] phi).
  - apply WF_Imp.
    + apply WF_Sub; apply T_Var; [solve_ctx | reflexivity | solve_ctx | reflexivity].
    + apply WF_And; apply WF_Eq.
      * apply has_type_ListLen; eapply has_type_TmUnaryW2B;
          [apply has_type_unary_w2_bound, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
      * apply T_Var; [solve_ctx | reflexivity].
      * eapply T_Norm; eapply has_type_TmUnaryW2B;
          [apply has_type_unary_w2_bound, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]].
      * apply has_type_unary_w2_bound, T_Var; [solve_ctx | reflexivity].
  - unfold phi; solve_d0.
  - (* Base k = 0 *)
    unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_ListLen, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound;
      cbn [tm_subst scons].
    set (G1 := [TyN1]).
    assert (Hn : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    apply ND_ImpI; [apply WF_Sub; [apply has_type_ZeroN1; reflexivity | exact Hn] |].
    set (D1 := [FmSub TyN1 TyN1 TmZeroN1 (TmVar 0)]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_ZeroN1; reflexivity | exact Hn] | constructor]).
    assert (Hub0 : muIPV_nd G1 D1 (FmEq TyN1 (unary_w2_bound TmZeroN1) (nat_tally 3))).
    { unfold unary_w2_bound.
      assert (Hm0 : muIPV_nd G1 D1 (FmEq TyN1 (TmMul TmZeroN1 (nat_tally 5)) TmZeroN1))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulZero Intuitionistic G1 _ (has_type_nat_tally 5 G1 eq_refl))]).
      assert (Ha0 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd TmZeroN1 (nat_tally 3)) (nat_tally 3)))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddZero Intuitionistic G1 _ (has_type_nat_tally 3 G1 eq_refl))]).
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hm0 | apply ND_EqI; [exact HD1 | apply has_type_nat_tally; reflexivity]]
        | exact Ha0 ]. }
    assert (Hnil_norm : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmNil TyTwo)) (unary_w2_bound TmZeroN1))).
    { eapply ipv_eq_trans;
        [ apply norm_Nil_eq_3_nd; [reflexivity | reflexivity | exact HD1]
        | apply ipv_eq_sym; exact Hub0 ]. }
    assert (Hguard0 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (unary_w2_bound (TmVar 0))))).
    { eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; exact Hnil_norm
        | apply unary_w2_bound_mono_nd;
            [exact HD1 | apply has_type_ZeroN1; reflexivity | exact Hn | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]] ]. }
    pose proof (unary_w2_zero_eq_nd G1 D1 TyN1 (unary_w2_bound (TmVar 0)) HD1
                  (has_type_unary_w2_bound G1 _ Hn) Hguard0) as Hu0.
    apply ND_AndI.
    + assert (Hfl : has_type (TyW2 :: G1) (TmListLen TyTwo (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hfl Hu0) as Hcl;
        unfold tm_subst0 in Hcl; rewrite !tm_subst_ListLen in Hcl; cbn [tm_subst scons] in Hcl.
      eapply ipv_eq_trans; [exact Hcl | apply list_len_nil_nd; [reflexivity | reflexivity | exact HD1]].
    + assert (Hfn : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hfn Hu0) as Hcn;
        unfold tm_subst0 in Hcn; cbn [tm_subst scons] in Hcn.
      eapply ipv_eq_trans; [exact Hcn | exact Hnil_norm].
  - (* Step k = S m *)
    unfold phi at 2; cbn [fm_subst]; rewrite !tm_subst_ListLen, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound;
      cbn [tm_subst scons].
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [solve_ctx | reflexivity]).
    assert (Hwphi : wf_fm G1 phi).
    { apply WF_Imp; [apply WF_Sub; auto |].
      apply WF_And; apply WF_Eq;
        [ apply has_type_ListLen; eapply has_type_TmUnaryW2B; [apply has_type_unary_w2_bound; exact Hn | exact Hm]
        | exact Hm
        | eapply T_Norm; eapply has_type_TmUnaryW2B; [apply has_type_unary_w2_bound; exact Hn | exact Hm]
        | apply has_type_unary_w2_bound; exact Hm ]. }
    apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn] |].
    set (D1 := [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 1); phi]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [apply has_type_Succ; exact Hm | exact Hn] |
          constructor; [exact Hwphi | constructor]]).
    assert (Hm_le_n : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
      by (eapply ipv_sub_trans;
            [ apply n_sub_succ_n_nd; [exact HD1 | exact Hm]
            | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity] ]).
    assert (HIH : muIPV_nd G1 D1
      (FmAnd (FmEq TyN1 (TmListLen TyTwo (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (TmVar 0))
             (FmEq TyN1 (TmNorm (TmUnaryW2B (unary_w2_bound (TmVar 1)) (TmVar 0))) (unary_w2_bound (TmVar 0)))))
      by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity] | exact Hm_le_n]).
    set (b := unary_w2_bound (TmVar 1)).
    assert (Hb : has_type G1 b TyN1) by (apply has_type_unary_w2_bound; exact Hn).
    assert (Hum : has_type G1 (TmUnaryW2B b (TmVar 0)) TyW2) by (eapply has_type_TmUnaryW2B; eauto).
    assert (HubS : muIPV_nd G1 D1
                     (FmEq TyN1 (unary_w2_bound (TmSucc (TmVar 0)))
                                (TmAdd (nat_tally 5) (unary_w2_bound (TmVar 0))))).
    { unfold unary_w2_bound.
      assert (Hms : muIPV_nd G1 D1 (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (nat_tally 5))
                                              (TmAdd (nat_tally 5) (TmMul (TmVar 0) (nat_tally 5)))))
        by (apply ND_Ax; [exact HD1 | apply (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm (has_type_nat_tally 5 G1 ltac:(solve_ctx)))]).
      pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1 (nat_tally 5) (TmMul (TmVar 0) (nat_tally 5)) (nat_tally 3) _
                    HD1 (has_type_nat_tally 5 G1 ltac:(solve_ctx))
                    (T_Mul G1 _ _ Hm (has_type_nat_tally 5 G1 ltac:(solve_ctx)))
                    (has_type_nat_tally 3 G1 ltac:(solve_ctx)) add_assoc_prv) as Hassoc.
      cbn [fm_subst tm_subst scons] in Hassoc.
      eapply ipv_eq_trans;
        [ apply ipv_add_cong_nd; [exact Hms | apply ND_EqI; [exact HD1 | apply has_type_nat_tally; solve_ctx]]
        | exact Hassoc ]. }
    assert (Hcons_norm : muIPV_nd G1 D1
                           (FmEq TyN1 (TmNorm (TmCons TyTwo TmFalse (TmUnaryW2B b (TmVar 0))))
                                      (unary_w2_bound (TmSucc (TmVar 0))))).
    { eapply ipv_eq_trans;
        [ apply norm_ConsW2_eq_nd; [exact HD1 | apply has_type_False; solve_ctx | exact Hum]
        | eapply ipv_eq_trans;
            [ apply ipv_add_cong_nd;
                [ apply ND_EqI; [exact HD1 | apply has_type_nat_tally; solve_ctx]
                | exact (ND_AndE2 _ _ _ _ _ _ HIH) ]
            | apply ipv_eq_sym; exact HubS ] ]. }
    assert (HguardS : muIPV_nd G1 D1
                        (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo TmFalse (TmUnaryW2B b (TmVar 0))))
                                         (TmNorm b))).
    { eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; exact Hcons_norm
        | apply unary_w2_bound_mono_nd;
            [exact HD1 | apply has_type_Succ; exact Hm | exact Hn | apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]] ]. }
    pose proof (unary_w2_succ_eq_nd G1 D1 TyN1 b (TmVar 0) HD1 Hb Hm HguardS) as HuS.
    apply ND_AndI.
    + assert (Hfl : has_type (TyW2 :: G1) (TmListLen TyTwo (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hfl HuS) as Hcl;
        unfold tm_subst0 in Hcl; rewrite !tm_subst_ListLen in Hcl; cbn [tm_subst scons] in Hcl.
      eapply ipv_eq_trans; [exact Hcl |].
      eapply ipv_eq_trans;
        [ apply list_len_cons_nd; [exact HD1 | apply has_type_False; solve_ctx | exact Hum]
        | apply ipv_succ_cong_nd; exact (ND_AndE1 _ _ _ _ _ _ HIH) ].
    + assert (Hfn : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 TyW2 TyN1 _ _ _ Hfn HuS) as Hcn;
        unfold tm_subst0 in Hcn; cbn [tm_subst scons] in Hcn.
      eapply ipv_eq_trans; [exact Hcn | exact Hcons_norm].
Qed.

Lemma unary_w2_len_eq_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLen TyTwo (TmUnaryW2 n)) n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst2 G Delta TyN1 TyN1 n n _ HDel Hn Hn unary_w2_len_spec_prv) as H.
  cbn [fm_subst] in H; rewrite !tm_subst_ListLen, !tm_subst_TmUnaryW2B, !tm_subst_unary_w2_bound in H;
    cbn [tm_subst scons] in H.
  exact (ND_AndE1 _ _ _ _ _ _
           (ND_ImpE _ _ _ _ _ _ H (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn))).
Qed.

Local Opaque TmUnaryW2.

(** *** Axiom Schemas for Theorem 7.6 ([\Pi^\prec_i\text{-}\mathsf{IND}], [\Sigma^\prec_i\text{-}\mathsf{LIND}], [\Sigma^\prec_i\text{-}\mathsf{PIND}], [\Sigma^\prec_i\text{-}\|\cdot\|\text{-}\mathsf{MIN}]) *)

Definition LIND_fm (phi : fm) (n : tm) : fm :=
  FmImp
    (FmAnd (fm_subst0 TmZeroN1 phi)
      (FmBForallSub TyN1 TyN1 n
        (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))
    (fm_subst0 n phi).

Definition PIND_fm (phi : fm) (w : tm) : fm :=
  FmImp
    (FmAnd (fm_subst0 (TmNil TyTwo) phi)
      (FmBForallSub TyW2 TyW2 w
        (FmAnd
          (FmImp phi (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
          (FmImp phi (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) phi)))))
    (fm_subst0 w phi).

Definition NormMIN_fm (sigma : ty) (t : tm) (phi : fm) : fm :=
  FmImp
    (FmBExistsPrec sigma t phi)
    (FmBExistsPrec sigma t
      (FmAnd phi
        (FmBForallPrec sigma (tm_shift t)
          (FmImp
            (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
            (FmNot (fm_ren (up_ren S) phi)))))).

Lemma wf_fm_LIND_fm : forall G phi n,
  has_type G n TyN1 ->
  wf_fm (TyN1 :: G) phi ->
  wf_fm G (LIND_fm phi n).
Proof.
  intros G phi n Hn Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  unfold LIND_fm; apply WF_Imp.
  - apply WF_And.
    + eapply wf_fm_subst0; [exact Hwphi | apply has_type_ZeroN1; exact Hctx].
    + eapply wf_fm_BForallSub; [reflexivity | exact Hn |].
      apply WF_Imp; [exact Hwphi |].
      eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | exact Hctx] |].
      intros [|k] ty Hk; simpl in *.
      * inversion Hk; subst; apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
      * apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | exact Hk].
  - eapply wf_fm_subst0; [exact Hwphi | exact Hn].
Qed.

Lemma wf_fm_PIND_fm : forall G phi w,
  has_type G w TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm G (PIND_fm phi w).
Proof.
  intros G phi w Hw Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  assert (Hctx1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  unfold PIND_fm; apply WF_Imp.
  - apply WF_And.
    + eapply wf_fm_subst0; [exact Hwphi | apply has_type_Nil; [reflexivity | exact Hctx]].
    + eapply wf_fm_BForallSub; [reflexivity | exact Hw |].
      apply WF_And; apply WF_Imp; try exact Hwphi;
        (eapply wf_fm_subst; [exact Hwphi | exact Hctx1 |]);
        (intros [|k] ty Hk; simpl in *;
          [ inversion Hk; subst; apply has_type_Cons;
              [ (apply has_type_False; exact Hctx1) || (apply has_type_True; exact Hctx1)
              | apply T_Var; [exact Hctx1 | reflexivity] ]
          | apply T_Var; [exact Hctx1 | exact Hk] ]).
  - eapply wf_fm_subst0; [exact Hwphi | exact Hw].
Qed.

Lemma wf_fm_NormMIN_fm : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (NormMIN_fm sigma t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hwphi.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hctx2 : wf_ctx (sigma :: sigma :: G) = true) by (apply wf_ctx_cons; auto).
  unfold NormMIN_fm; apply WF_Imp.
  - eapply wf_fm_BExistsPrec; [exact Hsig | exact Ht | exact Hwphi].
  - eapply wf_fm_BExistsPrec; [exact Hsig | exact Ht |].
    apply WF_And; [exact Hwphi |].
    eapply wf_fm_BForallPrec; [exact Hsig | eapply has_type_weaken; eauto |].
    apply WF_Imp.
    + apply wf_fm_StrictSub; eapply T_Norm; apply T_Var; [exact Hctx2 | reflexivity | exact Hctx2 | reflexivity].
    + apply wf_fm_Not.
      apply (wf_fm_ren (sigma :: G) (sigma :: sigma :: G) (up_ren S) phi Hwphi Hctx2).
      intros [|k] ty Hk; exact Hk.
Qed.

Inductive muPi2_IND_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_Pi2_IND_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muPi2_IND_axiom i G phi
| Ax_Pi2_IND_Ind : forall G tau rho u psi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) psi ->
    is_PiPrec i psi ->
    muPi2_IND_axiom i G (SubInd_fm Classical tau rho u psi).

Definition muPi2_IND_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muPi2_IND_axiom i).

Definition muPi2_IND_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muPi2_IND_axiom i).

Lemma muPi2_IND_axiom_wf : forall i G phi,
  muPi2_IND_axiom i G phi ->
  wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 tau rho u psi Htau Hu Hwf _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - eapply wf_fm_SubInd; eauto.
Qed.

Inductive muSi2_LIND_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_LIND_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muSi2_LIND_axiom i G phi
| Ax_LIND_Ind : forall G n phi,
    has_type G n TyN1 ->
    wf_fm (TyN1 :: G) phi ->
    is_SigmaPrec i phi ->
    muSi2_LIND_axiom i G (LIND_fm phi n).

Definition muSi2_LIND_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muSi2_LIND_axiom i).

Definition muSi2_LIND_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muSi2_LIND_axiom i).

Lemma muSi2_LIND_axiom_wf : forall i G phi,
  muSi2_LIND_axiom i G phi ->
  wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 n psi Hn Hwf _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - apply wf_fm_LIND_fm; auto.
Qed.

Inductive muSi2_PIND_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_PIND_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muSi2_PIND_axiom i G phi
| Ax_PIND_Ind : forall G w phi,
    has_type G w TyW2 ->
    wf_fm (TyW2 :: G) phi ->
    is_SigmaPrec i phi ->
    muSi2_PIND_axiom i G (PIND_fm phi w).

Definition muSi2_PIND_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muSi2_PIND_axiom i).

Definition muSi2_PIND_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muSi2_PIND_axiom i).

Lemma muSi2_PIND_axiom_wf : forall i G phi,
  muSi2_PIND_axiom i G phi ->
  wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 w psi Hw Hwf _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - apply wf_fm_PIND_fm; auto.
Qed.

Inductive muSi2_NormMIN_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_NormMIN_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muSi2_NormMIN_axiom i G phi
| Ax_NormMIN_Min : forall G sigma tau t phi,
    is_closed sigma = true ->
    has_type G t tau ->
    wf_fm (sigma :: G) phi ->
    is_SigmaPrec i phi ->
    muSi2_NormMIN_axiom i G (NormMIN_fm sigma t phi).

Definition muSi2_NormMIN_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muSi2_NormMIN_axiom i).

Definition muSi2_NormMIN_nd (i : nat) : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muSi2_NormMIN_axiom i).

Lemma muSi2_NormMIN_axiom_wf : forall i G phi,
  muSi2_NormMIN_axiom i G phi ->
  wf_fm G phi.
Proof.
  intros i G phi [G0 psi Hbase | G0 sigma tau t psi Hsig Ht Hwf _].
  - apply muPV_axiom_wf with (m := Classical); exact Hbase.
  - eapply wf_fm_NormMIN_fm; eauto.
Qed.

(** *** Generic Proof-Translation Helpers for Theorem 7.6 *)

Lemma cl_hilbert_transfer : forall (Ax1 Ax2 : ctx -> fm -> Prop),
  (forall G0 psi, Ax1 G0 psi -> hilbert_prv Classical Ax2 G0 psi) ->
  forall G phi, hilbert_prv Classical Ax1 G phi -> hilbert_prv Classical Ax2 G phi.
Proof.
  intros Ax1 Ax2 Htr G phi Hprv; induction Hprv.
  - apply Htr; exact H.
  - apply H_Top; exact H.
  - apply H_BotE; exact H.
  - apply H_K; auto.
  - apply H_S; auto.
  - apply H_AndI; auto.
  - apply H_AndE1; auto.
  - apply H_AndE2; auto.
  - apply H_OrI1; auto.
  - apply H_OrI2; auto.
  - apply H_OrE; auto.
  - apply H_LEM; auto.
  - eapply H_ForallElim; eauto.
  - eapply H_ExistsIntro; eauto.
  - apply H_EqRefl; exact H.
  - apply H_EqRepl; auto.
  - apply H_Weak; auto.
  - eapply H_MP; [exact IHHprv1 | exact IHHprv2].
  - apply H_ForallGen; auto.
  - apply H_ExistsElim; auto.
Qed.

Lemma n1_cases_or_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmOr (FmEq TyN1 n TmZeroN1)
          (FmBExistsSub TyN1 TyN1 n (FmEq TyN1 (tm_shift n) (TmSucc (TmVar 0))))).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  set (ExS := FmBExistsSub TyN1 TyN1 n (FmEq TyN1 (tm_shift n) (TmSucc (TmVar 0)))).
  assert (HwExS : wf_fm G ExS).
  { eapply wf_fm_BExistsSub; [reflexivity | exact Hn |].
    apply WF_Eq;
      [ apply has_type_weaken; [reflexivity | exact Hn]
      | apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]. }
  assert (HwGoal : wf_fm G (FmOr (FmEq TyN1 n TmZeroN1) ExS))
    by (apply WF_Or; [apply WF_Eq; [exact Hn | apply has_type_ZeroN1; exact Hctx] | exact HwExS]).
  apply (n1_cases_nd G Delta n _ HDel Hn HwGoal).
  - apply ND_OrI1; [exact HwExS |].
    apply ND_Hyp;
      [ exact Hctx
      | constructor; [apply WF_Eq; [exact Hn | apply has_type_ZeroN1; exact Hctx] | exact HDel]
      | left; reflexivity ].
  - set (G1 := TyN1 :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hns : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
    set (D1 := FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
               :: FmEq TyN1 (tm_shift n) (TmSucc (TmVar 0))
               :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1).
    { constructor; [apply WF_Sub; auto |].
      constructor; [apply WF_Eq; [exact Hns | apply has_type_Succ; exact Hk] |].
      apply Forall_map_fm_shift; [reflexivity | exact HDel]. }
    change (fm_shift (FmOr (FmEq TyN1 n TmZeroN1) ExS))
      with (FmOr (FmEq TyN1 (tm_shift n) TmZeroN1) (fm_shift ExS)).
    apply ND_OrI2; [apply WF_Eq; [exact Hns | apply has_type_ZeroN1; exact Hctx1] |].
    assert (HshExS : fm_shift ExS =
                     FmBExistsSub TyN1 TyN1 (tm_shift n)
                       (FmEq TyN1 (tm_shift (tm_shift n)) (TmSucc (TmVar 0)))).
    { unfold ExS, fm_shift; rewrite fm_ren_BExistsSub; cbn [fm_ren];
        rewrite tm_ren_Succ_local; cbn [tm_ren up_ren]; rewrite up_ren_tm_shift; reflexivity. }
    rewrite HshExS.
    eapply (ipv_bexists_sub_intro G1 D1 TyN1 TyN1 (TmVar 0) (tm_shift n)
              (FmEq TyN1 (tm_shift (tm_shift n)) (TmSucc (TmVar 0))));
      [ apply WF_Eq;
          [ apply has_type_weaken; [reflexivity | exact Hns]
          | apply has_type_Succ, T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx1] | reflexivity] ]
      | exact Hk
      | exact Hns
      | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]
      | unfold fm_subst0; cbn [fm_subst]; rewrite tm_subst_Succ_local, tm_subst_scons_shift;
          cbn [tm_subst scons]; apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] ].
Qed.

Lemma fm_ren_as_subst_local : forall xi phi,
  fm_ren xi phi = fm_subst (fun i => TmVar (xi i)) phi.
Proof.
  intros xi phi; rewrite <- (fm_subst_id phi) at 1; rewrite fm_ren_subst; reflexivity.
Qed.

Lemma tm_ren_as_subst_local : forall xi t,
  tm_ren xi t = tm_subst (fun i => TmVar (xi i)) t.
Proof.
  intros xi t; rewrite <- (tm_subst_id t) at 1; rewrite tm_ren_subst; reflexivity.
Qed.

Lemma fm_subst_up_scons_up_ren_S : forall t0 f,
  fm_subst (up_tm (scons t0 TmVar)) (fm_ren (up_ren S) f) = f.
Proof.
  intros t0 f; rewrite fm_subst_ren; transitivity (fm_subst TmVar f);
    [ apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id ].
Qed.

Lemma fm_subst_up_step_up_ren_S : forall t_step f,
  fm_subst (up_tm (scons t_step (fun j => TmVar (S j)))) (fm_ren (up_ren S) f) =
  fm_ren (up_ren S) f.
Proof.
  intros t_step f; rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) f).
  apply fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma tm_subst_step_shift : forall t_step u,
  tm_subst (scons t_step (fun j => TmVar (S j))) (tm_shift u) = tm_shift u.
Proof.
  intros t_step u; unfold tm_shift; rewrite tm_subst_ren, (tm_ren_as_subst_local S u).
  apply tm_subst_ext; intro j; reflexivity.
Qed.

Lemma fm_ren_Not_local : forall xi p,
  fm_ren xi (FmNot p) = FmNot (fm_ren xi p).
Proof. intros; reflexivity. Qed.

Lemma fm_subst_Not_local : forall sig p,
  fm_subst sig (FmNot p) = FmNot (fm_subst sig p).
Proof. intros; reflexivity. Qed.

Lemma fm_subst_0_up_ren_S : forall f,
  fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) f) = f.
Proof. exact fm_subst0_Var0_up_ren_S. Qed.

Section Theorem76NDHelpers.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.
  Hypothesis HAx_base : forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi.

  Lemma cl_bforall_prec_intro_local : forall G Delta sigma tau t phi,
    is_closed sigma = true ->
    has_type G t tau ->
    Forall (wf_fm G) Delta ->
    nd_prv Classical Ax (sigma :: G) (FmPrec (TmVar 0) (tm_shift t) :: map fm_shift Delta) phi ->
    nd_prv Classical Ax G Delta (FmBForallPrec sigma t phi).
  Proof.
    intros G Delta sigma tau t phi Hsig Ht HDel Hbody; pose proof HAx_wf as _.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    apply ND_ForallI; [exact Hsig | exact Hctx | exact HDel |].
    apply ND_ImpI;
      [ eapply wf_fm_Prec;
          [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | eapply has_type_weaken; eauto ]
      | exact Hbody ].
  Qed.

  Lemma cl_bforall_prec_elim_local : forall G Delta sigma tau s t phi,
    has_type G s sigma ->
    has_type G t tau ->
    nd_prv Classical Ax G Delta (FmBForallPrec sigma t phi) ->
    nd_prv Classical Ax G Delta (FmPrec s t) ->
    nd_prv Classical Ax G Delta (fm_subst0 s phi).
  Proof.
    intros G Delta sigma tau s t phi Hs Ht Hall Hpr; pose proof HAx_wf as _.
    pose proof (ND_ForallE _ _ _ _ _ _ _ Hs Hall) as Himp.
    unfold fm_subst0 in Himp; cbn [fm_subst] in Himp; unfold FmPrec in Himp;
      cbn [fm_subst tm_subst scons] in Himp; rewrite tm_subst_scons_shift in Himp.
    eapply ND_ImpE; [exact Himp | exact Hpr].
  Qed.

  Lemma cl_bexists_prec_intro_local : forall G Delta sigma tau s t phi,
    has_type G s sigma ->
    has_type G t tau ->
    wf_fm (sigma :: G) phi ->
    nd_prv Classical Ax G Delta (FmPrec s t) ->
    nd_prv Classical Ax G Delta (fm_subst0 s phi) ->
    nd_prv Classical Ax G Delta (FmBExistsPrec sigma t phi).
  Proof.
    intros G Delta sigma tau s t phi Hs Ht Hwphi Hpr Hphi; pose proof HAx_wf as _.
    pose proof (has_type_closed _ _ _ Hs) as Hsig.
    pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    assert (HwAnd : wf_fm (sigma :: G) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi)).
    { apply WF_And; [| exact Hwphi].
      eapply wf_fm_Prec;
        [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | eapply has_type_weaken; eauto ]. }
    apply (ND_ExistsI Classical Ax G Delta sigma (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi) s HwAnd Hs).
    unfold fm_subst0; cbn [fm_subst]; unfold FmPrec; cbn [fm_subst tm_subst scons];
      rewrite tm_subst_scons_shift.
    apply ND_AndI; [exact Hpr | exact Hphi].
  Qed.

  Lemma cl_bexists_prec_elim_local : forall G Delta sigma tau t phi psi,
    is_closed sigma = true ->
    has_type G t tau ->
    wf_fm G psi ->
    nd_prv Classical Ax G Delta (FmBExistsPrec sigma t phi) ->
    nd_prv Classical Ax (sigma :: G)
      (FmPrec (TmVar 0) (tm_shift t) :: phi :: map fm_shift Delta)
      (fm_shift psi) ->
    nd_prv Classical Ax G Delta psi.
  Proof.
    intros G Delta sigma tau t phi psi Hsig Ht Hwpsi Hex Hbody.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    destruct (nd_wf _ _ _ _ _ HAx_wf Hex) as [_ [HDel HwEx]].
    inversion HwEx; subst.
    assert (HwAnd : wf_fm (sigma :: G) (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi)) by assumption.
    destruct (wf_fm_and_inv _ _ _ HwAnd) as [HwPr Hwphi].
    eapply ND_ExistsE; [exact Hwpsi | exact Hex |].
    set (D1 := FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi :: map fm_shift Delta).
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HD1 : Forall (wf_fm (sigma :: G)) D1)
      by (constructor; [exact HwAnd | apply Forall_map_fm_shift; auto]).
    assert (Hand : nd_prv Classical Ax (sigma :: G) D1 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    eapply ND_ImpE.
    - eapply ND_ImpE.
      + apply (nd_weaken1 Classical Ax HAx_wf (sigma :: G) (map fm_shift Delta)
                 (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi)); [exact HwAnd |].
        apply ND_ImpI; [exact Hwphi | apply ND_ImpI; [exact HwPr | exact Hbody]].
      + exact (ND_AndE2 _ _ _ _ _ _ Hand).
    - exact (ND_AndE1 _ _ _ _ _ _ Hand).
  Qed.

  (** 1. [SubInd_fm Classical TyN1 TyN1 n f] implies [LIND_fm f n] for any formula [f]. *)
  Lemma cl_subind_n1_to_lind_nd : forall G Delta n f,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    wf_fm (TyN1 :: G) f ->
    nd_prv Classical Ax G Delta (SubInd_fm Classical TyN1 TyN1 n f) ->
    nd_prv Classical Ax G Delta (LIND_fm f n).
  Proof.
    intros G Delta n f HDel Hn Hwf Hsubind.
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    set (Prem := FmAnd (fm_subst0 TmZeroN1 f)
                   (FmBForallSub TyN1 TyN1 n
                     (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f)))).
    assert (HwLIND : wf_fm G (LIND_fm f n)) by (apply wf_fm_LIND_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwLIND) as [HwPrem Hwfn].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := Prem :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
    assert (Hstep_all : nd_prv Classical Ax G D1
                          (FmBForallSub TyN1 TyN1 n
                            (FmImp (FmBForallStrictSub TyN1 TyN1 (TmVar 0) (fm_ren (up_ren S) f)) f))).
    { apply (nd_bforall_sub_intro Classical Ax HAx_wf); [reflexivity | exact Hn | exact HD1 |].
      set (G1 := TyN1 :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hns : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
      assert (Hwf_up : wf_fm (TyN1 :: G1) (fm_ren (up_ren S) f)).
      { apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) f Hwf);
          [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | intros [|k] ty Hk; exact Hk]. }
      set (IH1 := FmBForallStrictSub TyN1 TyN1 (TmVar 0) (fm_ren (up_ren S) f)).
      assert (HwIH1 : wf_fm G1 IH1) by (eapply wf_fm_BForallStrictSub; [reflexivity | exact Hx | exact Hwf_up]).
      apply ND_ImpI; [exact HwIH1 |].
      set (D2 := IH1 :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [exact HwIH1 | constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
      pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D2 _ HD2 (n1_cases_or_nd G1 D2 (TmVar 0) HD2 Hx)) as Hor.
      eapply ND_OrE; [exact Hor | |].
      - (* Case x = 0 *)
        set (D3 := FmEq TyN1 (TmVar 0) TmZeroN1 :: D2).
        assert (HD3 : Forall (wf_fm G1) D3)
          by (constructor; [apply WF_Eq; [exact Hx | apply has_type_ZeroN1; exact Hctx1] | exact HD2]).
        assert (HPrem1 : nd_prv Classical Ax G1 D3 (fm_shift Prem))
          by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; right; right; left; reflexivity]).
        assert (Hf0 : nd_prv Classical Ax G1 D3 (fm_shift (fm_subst0 TmZeroN1 f)))
          by exact (ND_AndE1 _ _ _ _ _ _ HPrem1).
        set (f_up := fm_ren (up_ren S) f).
        assert (Hsub0_f : fm_subst0 TmZeroN1 f_up = fm_shift (fm_subst0 TmZeroN1 f)).
        { unfold f_up, fm_subst0, fm_shift; rewrite fm_subst_ren, fm_ren_subst.
          apply fm_subst_ext; intros [|j]; reflexivity. }
        assert (Hsubx_f : fm_subst0 (TmVar 0) f_up = f).
        { unfold f_up, fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar f);
            [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]. }
        assert (Hx0 : nd_prv Classical Ax G1 D3 (FmEq TyN1 TmZeroN1 (TmVar 0))).
        { eapply (nd_eq_sym Classical Ax HAx_wf);
            [ exact Hx | apply has_type_ZeroN1; exact Hctx1
            | apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity] ]. }
        rewrite <- Hsubx_f.
        eapply ND_EqE; [exact Hwf_up | exact Hx0 | rewrite Hsub0_f; exact Hf0].
      - (* Case x = S x' with x' \sqsubseteq x *)
        set (ExS := FmBExistsSub TyN1 TyN1 (TmVar 0) (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
        assert (HwExS : wf_fm G1 ExS).
        { eapply wf_fm_BExistsSub; [reflexivity | exact Hx |].
          apply WF_Eq;
            [ apply T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity]
            | apply has_type_Succ, T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity] ]. }
        eapply (nd_bexists_sub_elim Classical Ax HAx_wf G1 (ExS :: D2) TyN1 TyN1 (TmVar 0)
                  (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))) f);
          [ exact Hwf | exact Hx
          | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwExS | exact HD2] | left; reflexivity] |].
        set (G2 := TyN1 :: G1).
        assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
        assert (Hx' : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
        assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
        assert (Hn2 : has_type G2 (tm_shift (tm_shift n)) TyN1)
          by (repeat (apply has_type_weaken; [reflexivity |]); exact Hn).
        set (D3 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)
                   :: FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))
                   :: map fm_shift (ExS :: D2)).
        assert (HD3 : Forall (wf_fm G2) D3).
        { constructor; [apply WF_Sub; auto |].
          constructor; [apply WF_Eq; [exact Hx2 | apply has_type_Succ; exact Hx'] |].
          apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwExS | exact HD2]]. }
        assert (Hstrict : nd_prv Classical Ax G2 D3 (FmStrictSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
        { unfold FmStrictSub; cbn [ty_eqb]; apply ND_AndI;
            [ apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity] |].
          apply ND_ImpI; [apply WF_Eq; auto |].
          set (D4 := FmEq TyN1 (TmVar 0) (TmVar 1) :: D3).
          assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Eq; auto | exact HD3]).
          assert (Heq_sx : nd_prv Classical Ax G2 D4 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
          { eapply (nd_eq_trans Classical Ax HAx_wf);
              [ apply has_type_Succ; exact Hx' | exact Hx2 | exact Hx'
              | eapply (nd_eq_sym Classical Ax HAx_wf);
                  [exact Hx2 | apply has_type_Succ; exact Hx' | apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; left; reflexivity]]
              | eapply (nd_eq_sym Classical Ax HAx_wf);
                  [exact Hx' | exact Hx2 | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity]] ]. }
          assert (Hsub_sx : nd_prv Classical Ax G2 D4 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
          { eapply (nd_sub_eq_l Classical Ax HAx_wf);
              [ exact Hx' | apply has_type_Succ; exact Hx' | exact Hx'
              | eapply (nd_eq_sym Classical Ax HAx_wf); [apply has_type_Succ; exact Hx' | exact Hx' | exact Heq_sx]
              | exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G2 D4 _ HD4 (sub_refl_nd TyN1 G2 D4 (TmVar 0) eq_refl HD4 Hx')) ]. }
          eapply ND_ImpE;
            [ exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G2 D4 _ HD4 (succ_not_sub_self_nd G2 D4 (TmVar 0) HD4 Hx'))
            | exact Hsub_sx ]. }
        assert (HIH_sh : nd_prv Classical Ax G2 D3
                           (FmBForallStrictSub TyN1 TyN1 (TmVar 1) (fm_ren (up_ren S) (fm_ren (up_ren S) f)))).
        { pose proof (ND_Hyp Classical Ax G2 D3 (fm_shift IH1) Hctx2 HD3
                        (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Hh.
          unfold IH1, fm_shift in Hh; rewrite fm_ren_BForallStrictSub in Hh; cbn [tm_ren] in Hh; exact Hh. }
        pose proof (nd_bforall_strict_elim Classical Ax HAx_wf G2 D3 TyN1 TyN1 (TmVar 0) (TmVar 1) _
                      Hx' Hx2 HIH_sh Hstrict) as Hfx'.
        assert (Hsub_fx' : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) f)) =
                           fm_subst (scons (TmVar 0) (fun k => TmVar (S (S k)))) f).
        { unfold fm_subst0; rewrite !fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
        rewrite Hsub_fx' in Hfx'.
        assert (Hx'_le_n : nd_prv Classical Ax G2 D3 (FmSub TyN1 TyN1 (TmVar 0) (tm_shift (tm_shift n)))).
        { eapply ND_ImpE;
            [ apply ND_Ax; [exact HD3 | apply HAx_base, (Ax_S5_Trans Classical G2 TyN1 TyN1 TyN1 _ _ _ Hx' Hx2 Hn2)]
            | apply ND_AndI;
                [ apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]
                | apply ND_Hyp; [exact Hctx2 | exact HD3 | right; right; right; right; left; reflexivity] ] ]. }
        assert (HPrem2 : nd_prv Classical Ax G2 D3 (fm_shift (fm_shift Prem)))
          by (apply ND_Hyp; [exact Hctx2 | exact HD3 | right; right; right; right; right; left; reflexivity]).
        assert (Hstep2 : nd_prv Classical Ax G2 D3
          (fm_shift (fm_shift (FmBForallSub TyN1 TyN1 n
            (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f))))))
          by exact (ND_AndE2 _ _ _ _ _ _ HPrem2).
        assert (Hstep2_eq :
          fm_shift (fm_shift (FmBForallSub TyN1 TyN1 n
            (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f)))) =
          FmBForallSub TyN1 TyN1 (tm_shift (tm_shift n))
            (FmImp (fm_ren (up_ren (fun k => S (S k))) f)
                   (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) f))).
        { unfold fm_shift; rewrite !fm_ren_BForallSub; cbn [fm_ren]; f_equal; f_equal.
          - rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity.
          - rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; simpl; [reflexivity | reflexivity]. }
        rewrite Hstep2_eq in Hstep2.
        pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G2 D3 TyN1 TyN1 (TmVar 0) (tm_shift (tm_shift n)) _
                      Hx' Hn2 Hstep2 Hx'_le_n) as Himp_x'.
        assert (Himp_eq :
          fm_subst0 (TmVar 0)
            (FmImp (fm_ren (up_ren (fun k => S (S k))) f)
                   (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) f)) =
          FmImp (fm_subst (scons (TmVar 0) (fun k => TmVar (S (S k)))) f)
                (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) f)).
        { unfold fm_subst0; cbn [fm_subst]; f_equal.
          - rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity.
          - rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity. }
        rewrite Himp_eq in Himp_x'.
        pose proof (ND_ImpE _ _ _ _ _ _ Himp_x' Hfx') as Hfsx'.
        set (f_up2 := fm_subst (scons (TmVar 0) (fun k => TmVar (S (S (S k))))) f).
        assert (Hwf_up2 : wf_fm (TyN1 :: G2) f_up2).
        { unfold f_up2; eapply wf_fm_subst; [exact Hwf | apply wf_ctx_cons; [reflexivity | exact Hctx2] |].
          intros [|k] ty Hk; simpl in *; [inversion Hk; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity] |
                                          apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | exact Hk]]. }
        assert (Hsub_sx' : fm_subst0 (TmSucc (TmVar 0)) f_up2 =
                           fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) f).
        { unfold f_up2, fm_subst0; rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity. }
        assert (Hsub_x1 : fm_subst0 (TmVar 1) f_up2 = fm_shift f).
        { unfold f_up2, fm_subst0, fm_shift; rewrite fm_subst_comp, (fm_ren_as_subst_local S f).
          apply fm_subst_ext; intros [|j]; reflexivity. }
        assert (Hsx'_eq_x1 : nd_prv Classical Ax G2 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
        { eapply (nd_eq_sym Classical Ax HAx_wf);
            [ exact Hx2 | apply has_type_Succ; exact Hx'
            | apply ND_Hyp; [exact Hctx2 | exact HD3 | right; left; reflexivity] ]. }
        rewrite <- Hsub_x1.
        eapply ND_EqE; [exact Hwf_up2 | exact Hsx'_eq_x1 | rewrite Hsub_sx'; exact Hfsx']. }
    assert (Hall : nd_prv Classical Ax G D1 (FmBForallSub TyN1 TyN1 n f))
      by (eapply ND_ImpE;
            [ apply (nd_weaken1 Classical Ax HAx_wf G Delta Prem); [exact HwPrem | exact Hsubind]
            | exact Hstep_all ]).
    exact (nd_bforall_sub_elim Classical Ax HAx_wf G D1 TyN1 TyN1 n n f Hn Hn Hall
             (cl_from_muIPV_nd Ax HAx_wf HAx_base G D1 _ HD1 (sub_refl_nd TyN1 G D1 n eq_refl HD1 Hn))).
  Qed.

  (** 2. Order-reversal on [\mathsf{TyN}_1]: [LIND_fm (\neg f(n \ominus k)) n] implies [LIND_fm f n]. *)
  Lemma cl_lind_order_reversal_nd : forall G Delta n f,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    wf_fm (TyN1 :: G) f ->
    nd_prv Classical Ax G Delta
      (LIND_fm (FmNot (fm_subst (scons (sub_N1_tm (tm_shift n) (TmVar 0)) (fun j => TmVar (S j))) f)) n) ->
    nd_prv Classical Ax G Delta (LIND_fm f n).
  Proof.
    intros G Delta n f HDel Hn Hwf Hlind_rev.
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    set (chi := FmNot (fm_subst (scons (sub_N1_tm (tm_shift n) (TmVar 0)) (fun j => TmVar (S j))) f)).
    assert (Hctx1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hwchi : wf_fm (TyN1 :: G) chi).
    { apply wf_fm_Not; eapply wf_fm_subst; [exact Hwf | exact Hctx1 |].
      intros [|j] ty Hj; simpl in *.
      - inversion Hj; subst; apply has_type_sub_N1_tm;
          [apply has_type_weaken; [reflexivity | exact Hn] | apply T_Var; [exact Hctx1 | reflexivity]].
      - apply T_Var; [exact Hctx1 | exact Hj]. }
    assert (Hchi_sub : forall t0,
      fm_subst0 t0 chi = FmNot (fm_subst0 (sub_N1_tm n t0) f)).
    { intro t0; unfold chi, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_comp.
      apply fm_subst_ext; intros [|j]; simpl;
        [rewrite tm_subst_sub_N1_tm; cbn [tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity | reflexivity]. }
    assert (Hchi_step :
      fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) chi =
      FmNot (fm_subst (scons (sub_N1_tm (tm_shift n) (TmSucc (TmVar 0))) (fun j => TmVar (S j))) f)).
    { unfold chi; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_comp.
      apply fm_subst_ext; intros [|j]; simpl;
        [rewrite tm_subst_sub_N1_tm, tm_subst_step_shift; reflexivity | reflexivity]. }
    set (Prem := FmAnd (fm_subst0 TmZeroN1 f)
                   (FmBForallSub TyN1 TyN1 n
                     (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f)))).
    assert (HwLIND : wf_fm G (LIND_fm f n)) by (apply wf_fm_LIND_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwLIND) as [HwPrem Hwfn].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := Prem :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
    apply (cl_by_contra_nd Ax HAx_wf G D1 (fm_subst0 n f) HD1 Hwfn).
    set (D2 := FmNot (fm_subst0 n f) :: D1).
    assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; exact Hwfn | exact HD1]).
    (* Prove chi(0) *)
    assert (Hchi0 : nd_prv Classical Ax G D2 (fm_subst0 TmZeroN1 chi)).
    { rewrite (Hchi_sub TmZeroN1).
      assert (Heq_n0 : nd_prv Classical Ax G D2 (FmEq TyN1 n (sub_N1_tm n TmZeroN1))).
      { eapply (nd_eq_sym Classical Ax HAx_wf);
          [ apply has_type_sub_N1_tm; [exact Hn | apply has_type_ZeroN1; exact Hctx] | exact Hn
          | exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G D2 _ HD2 (sub_N1_zero_nd G D2 n HD2 Hn)) ]. }
      assert (HwNotf : wf_fm (TyN1 :: G) (FmNot f)) by (apply wf_fm_Not; exact Hwf).
      change (FmNot (fm_subst0 (sub_N1_tm n TmZeroN1) f)) with (fm_subst0 (sub_N1_tm n TmZeroN1) (FmNot f)).
      eapply ND_EqE; [exact HwNotf | exact Heq_n0 |].
      change (fm_subst0 n (FmNot f)) with (FmNot (fm_subst0 n f)).
      apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]. }
    (* Prove \forall k \sqsubseteq n. (chi(k) -> chi(S k)) *)
    assert (Hchi_ind : nd_prv Classical Ax G D2
                         (FmBForallSub TyN1 TyN1 n
                           (FmImp chi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) chi)))).
    { apply (nd_bforall_sub_intro Classical Ax HAx_wf); [reflexivity | exact Hn | exact HD2 |].
      set (G1 := TyN1 :: G).
      assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hns : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
      apply ND_ImpI; [exact Hwchi |].
      set (D3 := chi :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [exact Hwchi | constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [reflexivity | exact HD2]]]).
      rewrite Hchi_step.
      set (Goal_k := FmNot (fm_subst (scons (sub_N1_tm (tm_shift n) (TmSucc (TmVar 0))) (fun j => TmVar (S j))) f)).
      assert (HwGoal_k : wf_fm G1 Goal_k).
      { apply wf_fm_Not; eapply wf_fm_subst; [exact Hwf | exact Hctx1 |].
        intros [|j] ty Hj; simpl in *;
          [inversion Hj; subst; apply has_type_sub_N1_tm; [exact Hns | apply has_type_Succ; exact Hk] |
           apply T_Var; [exact Hctx1 | exact Hj]]. }
      assert (HwEq_kn : wf_fm G1 (FmEq TyN1 (TmVar 0) (tm_shift n))) by (apply WF_Eq; auto).
      eapply ND_OrE; [apply ND_LEM; [reflexivity | exact HD3 | exact HwEq_kn] | |].
      - (* Subcase k = n: chi(k) = ~f(n - k) = ~f(n - n) = ~f(0), contradicting f(0) in Prem! *)
        set (D4 := FmEq TyN1 (TmVar 0) (tm_shift n) :: D3).
        assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [exact HwEq_kn | exact HD3]).
        apply ND_BotE; [exact HwGoal_k |].
        assert (Heq_sub0 : nd_prv Classical Ax G1 D4
                             (FmEq TyN1 (sub_N1_tm (tm_shift n) (TmVar 0)) TmZeroN1)).
        { assert (Hf_sub : has_type (TyN1 :: G1) (sub_N1_tm (tm_shift (tm_shift n)) (TmVar 0)) TyN1)
            by (apply has_type_sub_N1_tm;
                  [apply has_type_weaken; [reflexivity | exact Hns] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
          pose proof (nd_eq_cong Classical Ax HAx_wf G1 D4 TyN1 TyN1 _ (TmVar 0) (tm_shift n) Hf_sub Hk Hns
                        (ND_Hyp Classical Ax G1 D4 _ Hctx1 HD4 (or_introl eq_refl))) as Hc1.
          unfold tm_subst0 in Hc1; rewrite !tm_subst_sub_N1_tm in Hc1; cbn [tm_subst scons] in Hc1;
            rewrite !tm_subst_scons_shift in Hc1.
          eapply (nd_eq_trans Classical Ax HAx_wf);
            [ apply has_type_sub_N1_tm; [exact Hns | exact Hk]
            | apply has_type_sub_N1_tm; [exact Hns | exact Hns]
            | apply has_type_ZeroN1; exact Hctx1
            | exact Hc1
            | exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D4 _ HD4 (sub_N1_diag_nd G1 D4 (tm_shift n) HD4 Hns)) ]. }
        set (f_up := fm_ren (up_ren S) f).
        assert (Hwf_up : wf_fm (TyN1 :: G1) f_up)
          by (apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) f Hwf (wf_ctx_cons TyN1 G1 eq_refl Hctx1));
              intros [|j] ty Hj; exact Hj).
        assert (Hnot_sub : fm_subst0 (sub_N1_tm (tm_shift n) (TmVar 0)) (FmNot f_up) = chi).
        { unfold chi, f_up, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_ren;
            apply fm_subst_ext; intros [|j]; reflexivity. }
        assert (Hnot_0 : fm_subst0 TmZeroN1 (FmNot f_up) = FmNot (fm_shift (fm_subst0 TmZeroN1 f))).
        { unfold f_up, fm_subst0, fm_shift; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_ren, fm_ren_subst;
            apply fm_subst_ext; intros [|j]; reflexivity. }
        assert (Hnotf0 : nd_prv Classical Ax G1 D4 (FmNot (fm_shift (fm_subst0 TmZeroN1 f)))).
        { rewrite <- Hnot_0.
          eapply ND_EqE; [apply wf_fm_Not; exact Hwf_up | exact Heq_sub0 |].
          rewrite Hnot_sub; apply ND_Hyp; [exact Hctx1 | exact HD4 | right; left; reflexivity]. }
        assert (HPrem_sh : nd_prv Classical Ax G1 D4 (fm_shift Prem))
          by (apply ND_Hyp; [exact Hctx1 | exact HD4 | right; right; right; right; left; reflexivity]).
        eapply ND_ImpE; [exact Hnotf0 | exact (ND_AndE1 _ _ _ _ _ _ HPrem_sh)].
      - (* Subcase k <> n: S k \sqsubseteq n, so n - k = S(n - S k), contrapose Prem step at m := n - S k! *)
        set (D4 := FmNot (FmEq TyN1 (TmVar 0) (tm_shift n)) :: D3).
        assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; exact HwEq_kn | exact HD3]).
        assert (Hsk_le : nd_prv Classical Ax G1 D4 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (tm_shift n))).
        { pose proof (n1_strict_le_succ_nd G1 [FmSub TyN1 TyN1 (TmVar 0) (tm_shift n); FmNot (FmEq TyN1 (TmVar 0) (tm_shift n))]
                        (TmVar 0) (tm_shift n)
                        (Forall_cons _ (WF_Sub _ _ _ _ _ Hk Hns) (Forall_cons _ (wf_fm_Not _ _ HwEq_kn) (Forall_nil _)))
                        Hk Hns
                        (ND_Hyp Intuitionistic _ G1 _ _ Hctx1
                           (Forall_cons _ (WF_Sub _ _ _ _ _ Hk Hns) (Forall_cons _ (wf_fm_Not _ _ HwEq_kn) (Forall_nil _)))
                           (or_introl eq_refl))
                        (ND_Hyp Intuitionistic _ G1 _ _ Hctx1
                           (Forall_cons _ (WF_Sub _ _ _ _ _ Hk Hns) (Forall_cons _ (wf_fm_Not _ _ HwEq_kn) (Forall_nil _)))
                           (or_intror (or_introl eq_refl)))) as Hsl_ipv.
          pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 _ _
                        (Forall_cons _ (WF_Sub _ _ _ _ _ Hk Hns) (Forall_cons _ (wf_fm_Not _ _ HwEq_kn) (Forall_nil _)))
                        Hsl_ipv) as Hsl_cl.
          eapply ND_WeakHyp; [exact HD4 | | exact Hsl_cl].
          intros psi [H1 | [H2 | []]]; subst; [right; right; left; reflexivity | left; reflexivity]. }
        assert (Heq_step : nd_prv Classical Ax G1 D4
                             (FmEq TyN1 (TmSucc (sub_N1_tm (tm_shift n) (TmSucc (TmVar 0))))
                                        (sub_N1_tm (tm_shift n) (TmVar 0)))).
        { pose proof (sub_N1_succ_step_nd G1 [FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (tm_shift n)]
                        (tm_shift n) (TmVar 0)
                        (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ Hk) Hns) (Forall_nil _))
                        Hns Hk
                        (ND_Hyp Intuitionistic _ G1 _ _ Hctx1
                           (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ Hk) Hns) (Forall_nil _))
                           (or_introl eq_refl))) as Hsp_ipv.
          pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 _ _
                        (Forall_cons _ (WF_Sub _ _ _ _ _ (has_type_Succ _ _ Hk) Hns) (Forall_nil _))
                        (ipv_eq_sym _ _ _ _ _ Hsp_ipv)) as Hsp_cl.
          eapply ND_ImpE;
            [ apply ND_WeakHyp with (Delta1 := []); [exact HD4 | intros _ [] |];
                apply ND_ImpI; [apply WF_Sub; [apply has_type_Succ; exact Hk | exact Hns] | exact Hsp_cl]
            | exact Hsk_le ]. }
        set (m_tm := sub_N1_tm (tm_shift n) (TmSucc (TmVar 0))).
        assert (Hm_ty : has_type G1 m_tm TyN1) by (apply has_type_sub_N1_tm; [exact Hns | apply has_type_Succ; exact Hk]).
        assert (Hm_le_n : nd_prv Classical Ax G1 D4 (FmSub TyN1 TyN1 m_tm (tm_shift n)))
          by exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D4 _ HD4 (sub_N1_le_nd G1 D4 (tm_shift n) (TmSucc (TmVar 0)) HD4 Hns (has_type_Succ _ _ Hk))).
        assert (HPrem_sh : nd_prv Classical Ax G1 D4 (fm_shift Prem))
          by (apply ND_Hyp; [exact Hctx1 | exact HD4 | right; right; right; right; left; reflexivity]).
        assert (Hstep_sh : nd_prv Classical Ax G1 D4
          (fm_shift (FmBForallSub TyN1 TyN1 n
            (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f)))))
          by exact (ND_AndE2 _ _ _ _ _ _ HPrem_sh).
        assert (Hstep_sh_eq :
          fm_shift (FmBForallSub TyN1 TyN1 n
            (FmImp f (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) f))) =
          FmBForallSub TyN1 TyN1 (tm_shift n)
            (FmImp (fm_ren (up_ren S) f)
                   (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) f))).
        { unfold fm_shift; rewrite fm_ren_BForallSub; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal;
            rewrite fm_ren_subst; apply fm_subst_ext; intros [|j]; reflexivity. }
        rewrite Hstep_sh_eq in Hstep_sh.
        pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G1 D4 TyN1 TyN1 m_tm (tm_shift n) _
                      Hm_ty Hns Hstep_sh Hm_le_n) as Himp_m.
        set (f_up := fm_ren (up_ren S) f) in *.
        assert (Hwf_up : wf_fm (TyN1 :: G1) f_up)
          by (apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) f Hwf (wf_ctx_cons TyN1 G1 eq_refl Hctx1));
              intros [|j] ty Hj; exact Hj).
        assert (Himp_m_eq :
          fm_subst0 m_tm (FmImp f_up (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) f)) =
          FmImp (fm_subst (scons m_tm (fun j => TmVar (S j))) f)
                (fm_subst0 (TmSucc m_tm) f_up)).
        { unfold f_up, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal.
          - rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity.
          - rewrite fm_subst_comp, fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
        rewrite Himp_m_eq in Himp_m.
        assert (Hchi_eq : fm_subst0 (sub_N1_tm (tm_shift n) (TmVar 0)) f_up =
                          fm_subst (scons (sub_N1_tm (tm_shift n) (TmVar 0)) (fun j => TmVar (S j))) f).
        { unfold f_up, fm_subst0; rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
        unfold Goal_k; fold m_tm.
        destruct (wf_fm_imp_inv _ _ _ HwGoal_k) as [Hwfm _].
        apply ND_ImpI; [exact Hwfm |].
        set (D5 := fm_subst (scons m_tm (fun j => TmVar (S j))) f :: D4).
        assert (HD5 : Forall (wf_fm G1) D5) by (constructor; [exact Hwfm | exact HD4]).
        pose proof (ND_ImpE _ _ _ _ _ _
                      (nd_weaken1 Classical Ax HAx_wf G1 D4 _ _ Hwfm Himp_m)
                      (ND_Hyp Classical Ax G1 D5 _ Hctx1 HD5 (or_introl eq_refl))) as Hfsm.
        assert (Hfk : nd_prv Classical Ax G1 D5
                        (fm_subst (scons (sub_N1_tm (tm_shift n) (TmVar 0)) (fun j => TmVar (S j))) f)).
        { rewrite <- Hchi_eq.
          eapply ND_EqE;
            [ exact Hwf_up
            | exact (nd_weaken1 Classical Ax HAx_wf G1 D4 _ _ Hwfm Heq_step)
            | exact Hfsm ]. }
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx1 | exact HD5 | right; right; left; reflexivity]
          | exact Hfk ]. }
    assert (Hchin : nd_prv Classical Ax G D2 (fm_subst0 n chi)).
    { eapply ND_ImpE;
        [ eapply ND_WeakHyp; [exact HD2 | intros psi H; right; right; exact H | exact Hlind_rev]
        | apply ND_AndI; [exact Hchi0 | exact Hchi_ind] ]. }
    rewrite (Hchi_sub n) in Hchin.
    assert (HwNotf : wf_fm (TyN1 :: G) (FmNot f)) by (apply wf_fm_Not; exact Hwf).
    assert (Hnotf0 : nd_prv Classical Ax G D2 (FmNot (fm_subst0 TmZeroN1 f))).
    { change (FmNot (fm_subst0 TmZeroN1 f)) with (fm_subst0 TmZeroN1 (FmNot f)).
      eapply ND_EqE;
        [ exact HwNotf
        | exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G D2 _ HD2 (sub_N1_diag_nd G D2 n HD2 Hn))
        | exact Hchin ]. }
    assert (HPrem : nd_prv Classical Ax G D2 Prem)
      by (apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]).
    eapply ND_ImpE; [exact Hnotf0 | exact (ND_AndE1 _ _ _ _ _ _ HPrem)].
  Qed.

  (** 3. Norm-stratification: [LIND_fm (\forall x^\tau \sqsubseteq u.\, \|x\|_\tau \sqsubseteq k \to f(x)) \|u\|_\rho]
         implies [SubInd_fm Classical tau rho u f] across arbitrary closed sorts [\tau, \rho]. *)
  Lemma cl_norm_strat_subind_nd : forall G Delta tau rho u f,
    is_closed tau = true ->
    Forall (wf_fm G) Delta ->
    has_type G u rho ->
    wf_fm (tau :: G) f ->
    nd_prv Classical Ax G Delta
      (LIND_fm
        (FmBForallSub tau rho (tm_shift u)
          (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                 (fm_ren (up_ren S) f)))
        (TmNorm u)) ->
    nd_prv Classical Ax G Delta (SubInd_fm Classical tau rho u f).
  Proof.
    intros G Delta tau rho u f Htau HDel Hu Hwf Hlind.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_closed _ _ _ Hu) as Hrho.
    assert (Hnu : has_type G (TmNorm u) TyN1) by (eapply T_Norm; exact Hu).
    set (Phi := FmBForallSub tau rho (tm_shift u)
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                         (fm_ren (up_ren S) f))).
    assert (HPhi_sub0 : forall tk,
      fm_subst0 tk Phi =
      FmBForallSub tau rho u
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift tk)) f)).
    { intro tk; unfold Phi, fm_subst0; rewrite fm_subst_BForallSub; rewrite ?fm_subst_Not_local; cbn [fm_subst tm_subst up_tm scons];
        rewrite tm_subst_scons_shift, fm_subst_up_scons_up_ren_S; reflexivity. }
    assert (HPhi_step :
      fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Phi =
      FmBForallSub tau rho (tm_shift u)
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmSucc (TmVar 1)))
               (fm_ren (up_ren S) f))).
    { unfold Phi; rewrite fm_subst_BForallSub; rewrite ?fm_subst_Not_local; cbn [fm_subst tm_subst up_tm scons];
        rewrite tm_subst_step_shift, fm_subst_up_step_up_ren_S; reflexivity. }
    assert (HwSubInd : wf_fm G (SubInd_fm Classical tau rho u f))
      by (eapply wf_fm_SubInd; eauto).
    unfold SubInd_fm; simpl ind_hyp_ante.
    set (Prem := FmBForallSub tau rho u
                   (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) f)) f)).
    destruct (wf_fm_imp_inv _ _ _ HwSubInd) as [HwPrem _].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := Prem :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
    (* Base case: Phi(0) vacuously by norm_pos_nd *)
    assert (HPhi0 : nd_prv Classical Ax G D1 (fm_subst0 TmZeroN1 Phi)).
    { rewrite (HPhi_sub0 TmZeroN1); cbn [tm_shift tm_ren].
      apply (nd_bforall_sub_intro Classical Ax HAx_wf); [exact Htau | exact Hu | exact HD1 |].
      set (G1 := tau :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G1 (TmVar 0) tau) by (apply T_Var; [exact Hctx1 | reflexivity]).
      apply ND_ImpI; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_ZeroN1; exact Hctx1] |].
      set (D2 := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) TmZeroN1
                 :: FmSub tau rho (TmVar 0) (tm_shift u)
                 :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_ZeroN1; exact Hctx1] |
            constructor; [apply WF_Sub; [exact Hx | eapply has_type_weaken; eauto] |
            apply Forall_map_fm_shift; auto]]).
      apply ND_BotE; [exact Hwf |].
      assert (H1_le_0 : nd_prv Classical Ax G1 D2 (FmSub TyN1 TyN1 (TmSucc TmZeroN1) TmZeroN1)).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply HAx_base, (Ax_S5_Trans Classical G1 TyN1 TyN1 TyN1 _ _ _
                            (has_type_Succ _ _ (has_type_ZeroN1 G1 Hctx1)) (T_Norm _ _ _ Hx) (has_type_ZeroN1 G1 Hctx1))]
          | apply ND_AndI;
              [ exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D2 _ HD2 (norm_pos_nd tau G1 D2 (TmVar 0) HD2 Hx))
              | apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity] ] ]. }
      eapply ND_ImpE;
        [ exact (cl_from_muIPV_nd Ax HAx_wf HAx_base G1 D2 _ HD2
                   (succ_not_sub_self_nd G1 D2 TmZeroN1 HD2 (has_type_ZeroN1 G1 Hctx1)))
        | exact H1_le_0 ]. }
    (* Step case: \forall m \sqsubseteq ||u||. (Phi(m) -> Phi(S m)) *)
    assert (HPhi_ind : nd_prv Classical Ax G D1
                         (FmBForallSub TyN1 TyN1 (TmNorm u)
                           (FmImp Phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Phi)))).
    { apply (nd_bforall_sub_intro Classical Ax HAx_wf); [reflexivity | exact Hnu | exact HD1 |].
      set (G1 := TyN1 :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hus : has_type G1 (tm_shift u) rho) by (apply has_type_weaken; [reflexivity | exact Hu]).
      assert (HwPhi : wf_fm G1 Phi).
      { eapply wf_fm_BForallSub; [exact Htau | exact Hus |].
        apply WF_Imp;
          [ apply WF_Sub; [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] |
                           apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]
          | apply (wf_fm_ren (tau :: G) (tau :: G1) (up_ren S) f Hwf (wf_ctx_cons tau G1 Htau Hctx1));
              intros [|j] ty Hj; exact Hj ]. }
      apply ND_ImpI; [exact HwPhi |].
      rewrite HPhi_step.
      set (D2 := Phi :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift (TmNorm u)) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2)
        by (constructor; [exact HwPhi | constructor; [apply WF_Sub; [exact Hm | apply has_type_weaken; [reflexivity | exact Hnu]] | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
      apply (nd_bforall_sub_intro Classical Ax HAx_wf); [exact Htau | exact Hus | exact HD2 |].
      set (G2 := tau :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G2 (TmVar 0) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hm2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hu2 : has_type G2 (tm_shift (tm_shift u)) rho) by (apply has_type_weaken; [exact Htau | exact Hus]).
      apply ND_ImpI; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_Succ; exact Hm2] |].
      set (D3 := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmSucc (TmVar 1))
                 :: FmSub tau rho (TmVar 0) (tm_shift (tm_shift u))
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G2) D3)
        by (constructor; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_Succ; exact Hm2] |
            constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]]).
      assert (HPrem_sh : nd_prv Classical Ax G2 D3 (fm_shift (fm_shift Prem)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD3 | right; right; right; right; left; reflexivity]).
      assert (HPrem_sh_eq :
        fm_shift (fm_shift Prem) =
        FmBForallSub tau rho (tm_shift (tm_shift u))
          (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) f)))
                 (fm_ren (up_ren (fun j => S (S j))) f))).
      { unfold Prem, fm_shift; rewrite !fm_ren_BForallSub; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal.
        - rewrite !fm_ren_BForallStrictSub; cbn [tm_ren]; f_equal;
            rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity.
        - rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
      rewrite HPrem_sh_eq in HPrem_sh.
      pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G2 D3 tau rho (TmVar 0) (tm_shift (tm_shift u)) _
                    Hx Hu2 HPrem_sh (ND_Hyp Classical Ax G2 D3 _ Hctx2 HD3 (or_intror (or_introl eq_refl)))) as Himp_x.
      assert (Himp_x_eq :
        fm_subst0 (TmVar 0)
          (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) f)))
                 (fm_ren (up_ren (fun j => S (S j))) f)) =
        FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) f)))
              (fm_ren (up_ren S) f)).
      { unfold fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; rewrite fm_subst_BForallStrictSub; cbn [tm_subst scons]; f_equal.
        - f_equal; rewrite !fm_subst_ren, (fm_ren_as_subst_local (up_ren S) (fm_ren (up_ren S) f));
            rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity.
        - rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) f);
            apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_x_eq in Himp_x.
      eapply ND_ImpE; [exact Himp_x |].
      apply (nd_bforall_strict_intro Classical Ax HAx_wf); [exact Htau | exact Hx | exact HD3 |].
      set (G3 := tau :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      assert (Hy : has_type G3 (TmVar 0) tau) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) tau) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hm3 : has_type G3 (TmVar 2) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hu3 : has_type G3 (tm_shift (tm_shift (tm_shift u))) rho) by (apply has_type_weaken; [exact Htau | exact Hu2]).
      set (D4 := FmStrictSub tau tau (TmVar 0) (TmVar 1) :: map fm_shift D3).
      assert (HD4 : Forall (wf_fm G3) D4)
        by (constructor; [apply wf_fm_StrictSub; auto | apply Forall_map_fm_shift; auto]).
      assert (Hstr : nd_prv Classical Ax G3 D4 (FmStrictSub tau tau (TmVar 0) (TmVar 1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD4 | left; reflexivity]).
      unfold FmStrictSub in Hstr; rewrite ty_eqb_refl in Hstr.
      pose proof (ND_AndE1 _ _ _ _ _ _ Hstr) as Hy_sub_x.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hstr) as Hy_neq_x.
      assert (Hy_sub_u : nd_prv Classical Ax G3 D4 (FmSub tau rho (TmVar 0) (tm_shift (tm_shift (tm_shift u))))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD4 | apply HAx_base, (Ax_S5_Trans Classical G3 tau tau rho _ _ _ Hy Hx3 Hu3)]
          | apply ND_AndI; [exact Hy_sub_x | apply ND_Hyp; [exact Hctx3 | exact HD4 | right; right; left; reflexivity]] ]. }
      assert (Hsny_le_nx : nd_prv Classical Ax G3 D4 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 1)))).
      { pose proof (strict_sub_norm_lt_nd tau G3 [FmSub tau tau (TmVar 0) (TmVar 1); FmNot (FmEq tau (TmVar 0) (TmVar 1))]
                      (TmVar 0) (TmVar 1) Htau
                      (Forall_cons _ (WF_Sub _ _ _ _ _ Hy Hx3) (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hy Hx3)) (Forall_nil _)))
                      Hy Hx3
                      (ND_Hyp Intuitionistic _ G3 _ _ Hctx3
                         (Forall_cons _ (WF_Sub _ _ _ _ _ Hy Hx3) (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hy Hx3)) (Forall_nil _)))
                         (or_introl eq_refl))
                      (ND_Hyp Intuitionistic _ G3 _ _ Hctx3
                         (Forall_cons _ (WF_Sub _ _ _ _ _ Hy Hx3) (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hy Hx3)) (Forall_nil _)))
                         (or_intror (or_introl eq_refl)))) as Hlt_ipv.
        pose proof (cl_from_muIPV_nd Ax HAx_wf HAx_base G3 _ _
                      (Forall_cons _ (WF_Sub _ _ _ _ _ Hy Hx3) (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ Hy Hx3)) (Forall_nil _)))
                      Hlt_ipv) as Hlt_cl.
        apply ND_ImpE with (phi := FmSub tau tau (TmVar 0) (TmVar 1));
          [ apply ND_ImpE with (phi := FmNot (FmEq tau (TmVar 0) (TmVar 1)));
              [ apply ND_WeakHyp with (Delta1 := []); [exact HD4 | intros _ [] |];
                  apply ND_ImpI; [apply wf_fm_Not, WF_Eq; [exact Hy | exact Hx3] |
                                  apply ND_ImpI; [apply WF_Sub; [exact Hy | exact Hx3] | exact Hlt_cl]]
              | exact Hy_neq_x ]
          | exact Hy_sub_x ]. }
      assert (Hsny_le_sm : nd_prv Classical Ax G3 D4 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmVar 2)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD4 | apply HAx_base, (Ax_S5_Trans Classical G3 TyN1 TyN1 TyN1 _ _ _
                            (has_type_Succ _ _ (T_Norm _ _ _ Hy)) (T_Norm _ _ _ Hx3) (has_type_Succ _ _ Hm3))]
          | apply ND_AndI; [exact Hsny_le_nx | apply ND_Hyp; [exact Hctx3 | exact HD4 | right; left; reflexivity]] ]. }
      assert (Hny_le_m : nd_prv Classical Ax G3 D4 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))).
      { eapply ND_ImpE;
          [ exact (ND_AndE1 _ _ _ _ _ _
                     (cl_from_muIPV_nd Ax HAx_wf HAx_base G3 D4 _ HD4
                        (succ_cancel_nd G3 D4 (TmNorm (TmVar 0)) (TmVar 2) HD4 (T_Norm _ _ _ Hy) Hm3)))
          | exact Hsny_le_sm ]. }
      assert (HPhi_sh : nd_prv Classical Ax G3 D4 (fm_shift (fm_shift Phi)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD4 | right; right; right; left; reflexivity]).
      assert (HPhi_sh_eq :
        fm_shift (fm_shift Phi) =
        FmBForallSub tau rho (tm_shift (tm_shift (tm_shift u)))
          (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3))
                 (fm_ren (up_ren (fun j => S (S (S j)))) f))).
      { unfold Phi, fm_shift; rewrite !fm_ren_BForallSub; cbn [fm_ren tm_ren]; f_equal; f_equal;
          rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
      rewrite HPhi_sh_eq in HPhi_sh.
      pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G3 D4 tau rho (TmVar 0) (tm_shift (tm_shift (tm_shift u))) _
                    Hy Hu3 HPhi_sh Hy_sub_u) as Himp_y.
      assert (Himp_y_eq :
        fm_subst0 (TmVar 0)
          (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3))
                 (fm_ren (up_ren (fun j => S (S (S j)))) f)) =
        FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
              (fm_ren (up_ren S) (fm_ren (up_ren S) f))).
      { unfold fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst tm_subst scons]; f_equal;
          rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) (fm_ren (up_ren S) f));
          rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_y_eq in Himp_y.
      eapply ND_ImpE; [exact Himp_y | exact Hny_le_m]. }
    assert (HPhi_nu : nd_prv Classical Ax G D1 (fm_subst0 (TmNorm u) Phi)).
    { eapply ND_ImpE;
        [ apply (nd_weaken1 Classical Ax HAx_wf G Delta Prem); [exact HwPrem | exact Hlind]
        | apply ND_AndI; [exact HPhi0 | exact HPhi_ind] ]. }
    rewrite (HPhi_sub0 (TmNorm u)) in HPhi_nu.
    apply (nd_bforall_sub_intro Classical Ax HAx_wf); [exact Htau | exact Hu | exact HD1 |].
    set (G1 := tau :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) tau) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hus : has_type G1 (tm_shift u) rho) by (apply has_type_weaken; [exact Htau | exact Hu]).
    set (D2 := FmSub tau rho (TmVar 0) (tm_shift u) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
    pose proof (nd_weaken_hyps Classical Ax G1 (map fm_shift D1) _ HAx_wf
                  (ND_Weak Classical Ax G D1 tau _ Htau HPhi_nu) D2 HD2
                  (fun psi H => or_intror H)) as HPhi_nu1.
    assert (HPhi_nu1_eq :
      fm_shift (FmBForallSub tau rho u (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (TmNorm u))) f)) =
      FmBForallSub tau rho (tm_shift u)
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (tm_shift (TmNorm u)))) (fm_ren (up_ren S) f))).
    { unfold fm_shift; rewrite fm_ren_BForallSub; cbn [fm_ren tm_ren];
        rewrite up_ren_tm_shift; reflexivity. }
    rewrite HPhi_nu1_eq in HPhi_nu1.
    pose proof (nd_bforall_sub_elim Classical Ax HAx_wf G1 D2 tau rho (TmVar 0) (tm_shift u) _
                  Hx Hus HPhi_nu1 (ND_Hyp Classical Ax G1 D2 _ Hctx1 HD2 (or_introl eq_refl))) as Himp_fx.
    unfold fm_subst0 in Himp_fx; rewrite ?fm_subst_Not_local; cbn [fm_subst tm_subst scons] in Himp_fx;
      rewrite tm_subst_scons_shift, fm_subst_0_up_ren_S in Himp_fx.
    eapply ND_ImpE; [exact Himp_fx |].
    apply ND_ImpE with (phi := FmSub tau rho (TmVar 0) (tm_shift u));
      [ apply ND_Ax; [exact HD2 | apply HAx_base, (Ax_S5_NormMono Classical G1 tau rho (TmVar 0) (tm_shift u) Hx Hus)]
      | apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity] ].
  Qed.
End Theorem76NDHelpers.

(** *** Theory Inclusions Forming the Complete 6-Way Equivalence Cycle *)

(** Edge 1: [\mu S^{S i}_2] proves [\Sigma^\prec_{S i}\text{-}\mathsf{PIND}] *)
Lemma muSi2_PIND_to_muSi2 : forall i G chi,
  muSi2_PIND_prv (S i) G chi ->
  muSi2_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi [G0 phi Hbase | G0 w phi Hw Hwphi Hsig].
  - apply H_Ax, Ax_Si2_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S i)) (muSi2_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
                   (FmBForallSub TyW2 TyW2 w
                     (FmAnd
                       (FmImp phi (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
                       (FmImp phi (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) phi))))).
    assert (HwPIND : wf_fm G0 (PIND_fm phi w)) by (apply wf_fm_PIND_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwPIND) as [HwPrem _].
    apply ND_ImpI; [exact HwPrem |].
    set (D0 := [Prem]).
    assert (HD0 : Forall (wf_fm G0) D0) by (constructor; [exact HwPrem | constructor]).
    apply (cl_bounded_list_ind_nd (muSi2_axiom (S i)) G0 D0 TyTwo w phi
             (muSi2_axiom_wf (S i)) (@Ax_Si2_Base (S i)) eq_refl HD0 Hw Hwphi).
    + apply ND_Ax; [exact HD0 | apply Ax_Si2_Ind; [reflexivity | exact Hw | exact Hwphi | exact Hsig]].
    + set (D1 := FmSub TyW2 TyW2 (TmNil TyTwo) w :: D0).
      assert (HD1 : Forall (wf_fm G0) D1)
        by (constructor; [apply WF_Sub; [apply has_type_Nil; auto | exact Hw] | exact HD0]).
      exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Classical _ G0 D1 Prem Hctx HD1 (or_intror (or_introl eq_refl)))).
    + set (G2 := TyW2 :: TyTwo :: G0).
      assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx).
      assert (Hv : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hb : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw2 : has_type G2 (tm_shift (tm_shift w)) TyW2)
        by (repeat (apply has_type_weaken; [reflexivity |]); exact Hw).
      set (D2 := FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift w))
                 :: fm_ren (up_ren S) phi
                 :: map fm_shift (map fm_shift D0)).
      assert (Hwf_up : wf_fm G2 (fm_ren (up_ren S) phi))
        by (apply (wf_fm_ren (TyW2 :: G0) G2 (up_ren S) phi Hwphi Hctx2); intros [|j] ty Hj; exact Hj).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; [apply has_type_Cons; auto | exact Hw2] |
            constructor; [exact Hwf_up | repeat (apply Forall_map_fm_shift; [reflexivity |]); exact HD0]]).
      assert (Hv_sub_w : muSi2_nd (S i) G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift w)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply Ax_Si2_Base, (Ax_S5_Trans Classical G2 TyW2 TyW2 TyW2 _ _ _
                            Hv (has_type_Cons _ _ _ _ Hb Hv) Hw2)]
          | apply ND_AndI;
              [ exact (cl_from_muIPV_nd _ (muSi2_axiom_wf (S i)) (@Ax_Si2_Base (S i)) G2 D2 _ HD2
                         (cons_tail_sub_nd G2 D2 TyTwo (TmVar 1) (TmVar 0) eq_refl HD2 Hb Hv))
              | apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity] ] ]. }
      assert (HPrem2 : muSi2_nd (S i) G2 D2 (fm_shift (fm_shift Prem)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; left; reflexivity]).
      assert (Hstep2 : muSi2_nd (S i) G2 D2
        (fm_shift (fm_shift
          (FmBForallSub TyW2 TyW2 w
            (FmAnd
              (FmImp phi (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
              (FmImp phi (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) phi)))))))
        by exact (ND_AndE2 _ _ _ _ _ _ HPrem2).
      assert (Hstep2_eq :
        fm_shift (fm_shift
          (FmBForallSub TyW2 TyW2 w
            (FmAnd
              (FmImp phi (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
              (FmImp phi (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) phi))))) =
        FmBForallSub TyW2 TyW2 (tm_shift (tm_shift w))
          (FmAnd
            (FmImp (fm_ren (up_ren (fun k => S (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi))
            (FmImp (fm_ren (up_ren (fun k => S (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi)))).
      { unfold fm_shift; rewrite !fm_ren_BForallSub; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal; f_equal;
          [ rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity
          | rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; reflexivity
          | rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity
          | rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; reflexivity ]. }
      rewrite Hstep2_eq in Hstep2.
      pose proof (nd_bforall_sub_elim Classical _ (muSi2_axiom_wf (S i)) G2 D2 TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift w)) _
                    Hv Hw2 Hstep2 Hv_sub_w) as Hinst.
      assert (Hinst_eq :
        fm_subst0 (TmVar 0)
          (FmAnd
            (FmImp (fm_ren (up_ren (fun k => S (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi))
            (FmImp (fm_ren (up_ren (fun k => S (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S (S (S k))))) phi))) =
        FmAnd
          (FmImp (fm_ren (up_ren S) phi)
                 (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S (S k)))) phi))
          (FmImp (fm_ren (up_ren S) phi)
                 (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S (S k)))) phi))).
      { unfold fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; f_equal;
          [ rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi); apply fm_subst_ext; intros [|j]; reflexivity
          | rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity
          | rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi); apply fm_subst_ext; intros [|j]; reflexivity
          | rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity ]. }
      rewrite Hinst_eq in Hinst.
      assert (Hphiv : muSi2_nd (S i) G2 D2 (fm_ren (up_ren S) phi))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hinst) Hphiv) as Hff.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hinst) Hphiv) as Htt.
      set (phi_b := fm_subst (scons (TmCons TyTwo (TmVar 0) (TmVar 1)) (fun k => TmVar (S (S (S k))))) phi).
      assert (Hwphi_b : wf_fm (TyTwo :: G2) phi_b).
      { unfold phi_b; eapply wf_fm_subst; [exact Hwphi | apply wf_ctx_cons; [reflexivity | exact Hctx2] |].
        intros [|k] ty Hk; simpl in *;
          [ inversion Hk; subst; apply has_type_Cons; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | exact Hk] ]. }
      assert (Hsub_b : forall d,
        tm_ren S d = d ->
        fm_subst0 d phi_b = fm_subst (scons (TmCons TyTwo d (TmVar 0)) (fun k => TmVar (S (S k)))) phi).
      { intros d Hd; unfold phi_b, fm_subst0; rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; simpl; [| reflexivity].
        unfold TmCons; cbn [tm_subst scons]; reflexivity. }
      assert (Hsub_v1 : fm_subst0 (TmVar 1) phi_b =
                        fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun k => TmVar (S (S k)))) phi).
      { unfold phi_b, fm_subst0; rewrite fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity. }
      pose proof (cl_from_muIPV_nd _ (muSi2_axiom_wf (S i)) (@Ax_Si2_Base (S i)) G2 D2 _ HD2
                    (two_exhaust_nd G2 D2 (TmVar 1) HD2 Hb)) as Hb_or.
      eapply ND_OrE; [exact Hb_or | |].
      * set (D3 := FmEq TyTwo (TmVar 1) TmFalse :: D2).
        assert (HD3 : Forall (wf_fm G2) D3)
          by (constructor; [apply WF_Eq; [exact Hb | apply has_type_False; exact Hctx2] | exact HD2]).
        rewrite <- Hsub_v1.
        eapply ND_EqE;
          [ exact Hwphi_b
          | eapply (nd_eq_sym Classical _ (muSi2_axiom_wf (S i)));
              [exact Hb | apply has_type_False; exact Hctx2 | apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]]
          | rewrite (Hsub_b TmFalse eq_refl);
            apply (nd_weaken1 Classical _ (muSi2_axiom_wf (S i))); [apply WF_Eq; [exact Hb | apply has_type_False; exact Hctx2] | exact Hff] ].
      * set (D3 := FmEq TyTwo (TmVar 1) TmTrue :: D2).
        assert (HD3 : Forall (wf_fm G2) D3)
          by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; exact Hctx2] | exact HD2]).
        rewrite <- Hsub_v1.
        eapply ND_EqE;
          [ exact Hwphi_b
          | eapply (nd_eq_sym Classical _ (muSi2_axiom_wf (S i)));
              [exact Hb | apply has_type_True; exact Hctx2 | apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]]
          | rewrite (Hsub_b TmTrue eq_refl);
            apply (nd_weaken1 Classical _ (muSi2_axiom_wf (S i))); [apply WF_Eq; [exact Hb | apply has_type_True; exact Hctx2] | exact Htt] ].
Qed.

(** Edge 2: [\Sigma^\prec_{S i}\text{-}\mathsf{PIND}] proves [\Sigma^\prec_{S i}\text{-}\mathsf{LIND}] via [\mathsf{TmUnaryW2}] *)
Lemma muSi2_LIND_to_PIND : forall i G chi,
  muSi2_LIND_prv (S i) G chi ->
  muSi2_PIND_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi [G0 phi Hbase | G0 n phi Hn Hwphi Hsig].
  - apply H_Ax, Ax_PIND_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_PIND_axiom (S i)) (muSi2_PIND_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    assert (HctxW : wf_ctx (TyW2 :: G0) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    set (phi_w := FmImp (FmSub TyN1 TyN1 (TmListLen TyTwo (TmVar 0)) (tm_shift n))
                        (fm_subst (scons (TmListLen TyTwo (TmVar 0)) (fun k => TmVar (S k))) phi)).
    assert (Hwphi_w : wf_fm (TyW2 :: G0) phi_w).
    { apply WF_Imp.
      - apply WF_Sub;
          [ apply has_type_ListLen, T_Var; [exact HctxW | reflexivity]
          | apply has_type_weaken; [reflexivity | exact Hn] ].
      - eapply wf_fm_subst; [exact Hwphi | exact HctxW |].
        intros [|k] ty Hk; simpl in *;
          [ inversion Hk; subst; apply has_type_ListLen, T_Var; [exact HctxW | reflexivity]
          | apply T_Var; [exact HctxW | exact Hk] ]. }
    assert (Hsig_w : is_SigmaPrec (S i) phi_w).
    { apply SP_Imp.
      - apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Sub.
      - apply (proj1 is_PH_subst); exact Hsig. }
    assert (Hphi_w_sub0 : forall w0,
      fm_subst0 w0 phi_w =
      FmImp (FmSub TyN1 TyN1 (TmListLen TyTwo w0) n)
            (fm_subst0 (TmListLen TyTwo w0) phi)).
    { intro w0; unfold phi_w, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; rewrite !tm_subst_ListLen;
        cbn [tm_subst scons]; rewrite tm_subst_scons_shift; f_equal; rewrite fm_subst_comp.
      apply fm_subst_ext; intros [|j]; simpl; [rewrite tm_subst_ListLen; reflexivity | reflexivity]. }
    assert (Hphi_w_cons : forall d,
      tm_subst (scons (TmCons TyTwo d (TmVar 0)) (fun k => TmVar (S k))) d = d ->
      fm_subst (scons (TmCons TyTwo d (TmVar 0)) (fun k => TmVar (S k))) phi_w =
      FmImp (FmSub TyN1 TyN1 (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) (tm_shift n))
            (fm_subst (scons (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) (fun k => TmVar (S k))) phi)).
    { intros d _; unfold phi_w; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; rewrite !tm_subst_ListLen, tm_subst_step_shift;
        cbn [tm_subst scons]; f_equal; rewrite fm_subst_comp.
      apply fm_subst_ext; intros [|j]; simpl; [rewrite tm_subst_ListLen; reflexivity | reflexivity]. }
    set (Prem := FmAnd (fm_subst0 TmZeroN1 phi)
                   (FmBForallSub TyN1 TyN1 n
                     (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))).
    assert (HwLIND : wf_fm G0 (LIND_fm phi n)) by (apply wf_fm_LIND_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwLIND) as [HwPrem _].
    apply ND_ImpI; [exact HwPrem |].
    set (D0 := [Prem]).
    assert (HD0 : Forall (wf_fm G0) D0) by (constructor; [exact HwPrem | constructor]).
    assert (Hun : has_type G0 (TmUnaryW2 n) TyW2) by (apply has_type_TmUnaryW2; exact Hn).
    assert (Hpind : muSi2_PIND_nd (S i) G0 D0 (PIND_fm phi_w (TmUnaryW2 n)))
      by (apply ND_Ax; [exact HD0 | apply Ax_PIND_Ind; [exact Hun | exact Hwphi_w | exact Hsig_w]]).
    (* Base phi_w(Nil) *)
    assert (Hbase_w : muSi2_PIND_nd (S i) G0 D0 (fm_subst0 (TmNil TyTwo) phi_w)).
    { rewrite (Hphi_w_sub0 (TmNil TyTwo)).
      apply ND_ImpI; [apply WF_Sub; [apply has_type_ListLen, has_type_Nil; auto | exact Hn] |].
      set (D1 := FmSub TyN1 TyN1 (TmListLen TyTwo (TmNil TyTwo)) n :: D0).
      assert (HD1 : Forall (wf_fm G0) D1)
        by (constructor; [apply WF_Sub; [apply has_type_ListLen, has_type_Nil; auto | exact Hn] | exact HD0]).
      assert (Heq0 : muSi2_PIND_nd (S i) G0 D1 (FmEq TyN1 TmZeroN1 (TmListLen TyTwo (TmNil TyTwo)))).
      { eapply (nd_eq_sym Classical _ (muSi2_PIND_axiom_wf (S i)));
          [ apply has_type_ListLen, has_type_Nil; auto | apply has_type_ZeroN1; exact Hctx
          | exact (cl_from_muIPV_nd _ (muSi2_PIND_axiom_wf (S i)) (@Ax_PIND_Base (S i)) G0 D1 _ HD1
                     (list_len_nil_nd G0 D1 TyTwo eq_refl Hctx HD1)) ]. }
      eapply ND_EqE;
        [ exact Hwphi | exact Heq0
        | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Classical _ G0 D1 Prem Hctx HD1 (or_intror (or_introl eq_refl)))) ]. }
    (* Step helper for d = ff or d = tt *)
    assert (Hstep_bit : forall d,
      has_type (TyW2 :: G0) d TyTwo ->
      tm_subst (scons (TmCons TyTwo d (TmVar 0)) (fun k => TmVar (S k))) d = d ->
      forall D1,
        Forall (wf_fm (TyW2 :: G0)) D1 ->
        In (fm_shift Prem) D1 ->
        muSi2_PIND_nd (S i) (TyW2 :: G0) D1
          (FmImp phi_w (fm_subst (scons (TmCons TyTwo d (TmVar 0)) (fun k => TmVar (S k))) phi_w))).
    { intros d Hd Hdsub D1 HD1 HinPrem.
      rewrite (Hphi_w_cons d Hdsub).
      assert (Hv : has_type (TyW2 :: G0) (TmVar 0) TyW2) by (apply T_Var; [exact HctxW | reflexivity]).
      assert (Hns : has_type (TyW2 :: G0) (tm_shift n) TyN1) by (apply has_type_weaken; [reflexivity | exact Hn]).
      assert (Hlv : has_type (TyW2 :: G0) (TmListLen TyTwo (TmVar 0)) TyN1) by (apply has_type_ListLen; exact Hv).
      assert (Hlc : has_type (TyW2 :: G0) (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) TyN1)
        by (apply has_type_ListLen, has_type_Cons; auto).
      apply ND_ImpI; [exact Hwphi_w |].
      apply ND_ImpI; [apply WF_Sub; [exact Hlc | exact Hns] |].
      set (D2 := FmSub TyN1 TyN1 (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) (tm_shift n) :: phi_w :: D1).
      assert (HD2 : Forall (wf_fm (TyW2 :: G0)) D2)
        by (constructor; [apply WF_Sub; auto | constructor; [exact Hwphi_w | exact HD1]]).
      assert (Hlen_eq : muSi2_PIND_nd (S i) (TyW2 :: G0) D2
                          (FmEq TyN1 (TmListLen TyTwo (TmCons TyTwo d (TmVar 0)))
                                     (TmSucc (TmListLen TyTwo (TmVar 0)))))
        by exact (cl_from_muIPV_nd _ (muSi2_PIND_axiom_wf (S i)) (@Ax_PIND_Base (S i)) _ D2 _ HD2
                    (list_len_cons_nd (TyW2 :: G0) D2 TyTwo d (TmVar 0) HD2 Hd Hv)).
      assert (Hslv_le : muSi2_PIND_nd (S i) (TyW2 :: G0) D2
                          (FmSub TyN1 TyN1 (TmSucc (TmListLen TyTwo (TmVar 0))) (tm_shift n))).
      { eapply (nd_sub_eq_l Classical _ (muSi2_PIND_axiom_wf (S i)));
          [ exact Hlc | apply has_type_Succ; exact Hlv | exact Hns
          | exact Hlen_eq
          | apply ND_Hyp; [exact HctxW | exact HD2 | left; reflexivity] ]. }
      assert (Hlv_le : muSi2_PIND_nd (S i) (TyW2 :: G0) D2
                         (FmSub TyN1 TyN1 (TmListLen TyTwo (TmVar 0)) (tm_shift n))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply Ax_PIND_Base, (Ax_S5_Trans Classical (TyW2 :: G0) TyN1 TyN1 TyN1 _ _ _
                            Hlv (has_type_Succ _ _ Hlv) Hns)]
          | apply ND_AndI;
              [ exact (cl_from_muIPV_nd _ (muSi2_PIND_axiom_wf (S i)) (@Ax_PIND_Base (S i)) _ D2 _ HD2
                         (n_sub_succ_n_nd (TyW2 :: G0) D2 _ HD2 Hlv))
              | exact Hslv_le ] ]. }
      assert (Hphi_lv : muSi2_PIND_nd (S i) (TyW2 :: G0) D2
                          (fm_subst (scons (TmListLen TyTwo (TmVar 0)) (fun k => TmVar (S k))) phi))
        by (eapply ND_ImpE; [apply ND_Hyp; [exact HctxW | exact HD2 | right; left; reflexivity] | exact Hlv_le]).
      assert (HPrem_sh : muSi2_PIND_nd (S i) (TyW2 :: G0) D2 (fm_shift Prem))
        by (apply ND_Hyp; [exact HctxW | exact HD2 | right; right; exact HinPrem]).
      assert (Hstep_sh : muSi2_PIND_nd (S i) (TyW2 :: G0) D2
        (fm_shift (FmBForallSub TyN1 TyN1 n
          (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
        by exact (ND_AndE2 _ _ _ _ _ _ HPrem_sh).
      assert (Hstep_sh_eq :
        fm_shift (FmBForallSub TyN1 TyN1 n
          (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) phi))) =
        FmBForallSub TyN1 TyN1 (tm_shift n)
          (FmImp (fm_ren (up_ren S) phi)
                 (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) phi))).
      { unfold fm_shift; rewrite fm_ren_BForallSub; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal;
          rewrite fm_ren_subst; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Hstep_sh_eq in Hstep_sh.
      pose proof (nd_bforall_sub_elim Classical _ (muSi2_PIND_axiom_wf (S i)) (TyW2 :: G0) D2
                    TyN1 TyN1 (TmListLen TyTwo (TmVar 0)) (tm_shift n) _ Hlv Hns Hstep_sh Hlv_le) as Himp_lv.
      set (phi_up := fm_ren (up_ren S) phi) in *.
      assert (Hwphi_up : wf_fm (TyN1 :: TyW2 :: G0) phi_up)
        by (apply (wf_fm_ren (TyN1 :: G0) (TyN1 :: TyW2 :: G0) (up_ren S) phi Hwphi (wf_ctx_cons TyN1 _ eq_refl HctxW));
            intros [|j] ty Hj; exact Hj).
      assert (Himp_lv_eq :
        fm_subst0 (TmListLen TyTwo (TmVar 0))
          (FmImp phi_up (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S k)))) phi)) =
        FmImp (fm_subst (scons (TmListLen TyTwo (TmVar 0)) (fun k => TmVar (S k))) phi)
              (fm_subst0 (TmSucc (TmListLen TyTwo (TmVar 0))) phi_up)).
      { unfold phi_up, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal.
        - rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity.
        - rewrite fm_subst_comp, fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_lv_eq in Himp_lv.
      pose proof (ND_ImpE _ _ _ _ _ _ Himp_lv Hphi_lv) as Hphi_slv.
      assert (Hgoal_eq : fm_subst0 (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) phi_up =
                         fm_subst (scons (TmListLen TyTwo (TmCons TyTwo d (TmVar 0))) (fun k => TmVar (S k))) phi).
      { unfold phi_up, fm_subst0; rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite <- Hgoal_eq.
      eapply ND_EqE;
        [ exact Hwphi_up
        | eapply (nd_eq_sym Classical _ (muSi2_PIND_axiom_wf (S i))); [exact Hlc | apply has_type_Succ; exact Hlv | exact Hlen_eq]
        | exact Hphi_slv ]. }
    assert (Hstep_w : muSi2_PIND_nd (S i) G0 D0
      (FmBForallSub TyW2 TyW2 (TmUnaryW2 n)
        (FmAnd
          (FmImp phi_w (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi_w))
          (FmImp phi_w (fm_subst (scons (TmCons TyTwo TmTrue  (TmVar 0)) (fun k => TmVar (S k))) phi_w))))).
    { apply (nd_bforall_sub_intro Classical _ (muSi2_PIND_axiom_wf (S i))); [reflexivity | exact Hun | exact HD0 |].
      set (D1 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift (TmUnaryW2 n)) :: map fm_shift D0).
      assert (HD1 : Forall (wf_fm (TyW2 :: G0)) D1)
        by (constructor; [apply WF_Sub; [apply T_Var; [exact HctxW | reflexivity] | apply has_type_weaken; [reflexivity | exact Hun]] |
            apply Forall_map_fm_shift; [reflexivity | exact HD0]]).
      apply ND_AndI;
        [ apply (Hstep_bit TmFalse (has_type_False _ HctxW) eq_refl D1 HD1 (or_intror (or_introl eq_refl)))
        | apply (Hstep_bit TmTrue  (has_type_True  _ HctxW) eq_refl D1 HD1 (or_intror (or_introl eq_refl))) ]. }
    assert (Hconc_w : muSi2_PIND_nd (S i) G0 D0 (fm_subst0 (TmUnaryW2 n) phi_w))
      by (eapply ND_ImpE; [exact Hpind | apply ND_AndI; [exact Hbase_w | exact Hstep_w]]).
    rewrite (Hphi_w_sub0 (TmUnaryW2 n)) in Hconc_w.
    assert (Hlen_un : muSi2_PIND_nd (S i) G0 D0 (FmEq TyN1 (TmListLen TyTwo (TmUnaryW2 n)) n))
      by exact (cl_from_muIPV_nd _ (muSi2_PIND_axiom_wf (S i)) (@Ax_PIND_Base (S i)) G0 D0 _ HD0
                  (unary_w2_len_eq_nd G0 D0 n HD0 Hn)).
    assert (Hlen_le_n : muSi2_PIND_nd (S i) G0 D0 (FmSub TyN1 TyN1 (TmListLen TyTwo (TmUnaryW2 n)) n)).
    { eapply (nd_sub_eq_l Classical _ (muSi2_PIND_axiom_wf (S i)));
        [ exact Hn | apply has_type_ListLen; exact Hun | exact Hn
        | eapply (nd_eq_sym Classical _ (muSi2_PIND_axiom_wf (S i))); [apply has_type_ListLen; exact Hun | exact Hn | exact Hlen_un]
        | exact (cl_from_muIPV_nd _ (muSi2_PIND_axiom_wf (S i)) (@Ax_PIND_Base (S i)) G0 D0 _ HD0
                   (sub_refl_nd TyN1 G0 D0 n eq_refl HD0 Hn)) ]. }
    eapply ND_EqE; [exact Hwphi | exact Hlen_un | eapply ND_ImpE; [exact Hconc_w | exact Hlen_le_n]].
Qed.

(** Edge 3: [\Sigma^\prec_{S i}\text{-}\mathsf{LIND}] proves [\Pi^\prec_{S i}\text{-}\mathsf{IND}] via order-reversal + norm-stratification *)
Lemma muPi2_IND_to_LIND : forall i G chi,
  muPi2_IND_prv (S i) G chi ->
  muSi2_LIND_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hbase | G0 tau rho u psi Htau Hu Hwpsi Hpi].
  - apply H_Ax, Ax_LIND_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_LIND_axiom (S i)) (muSi2_LIND_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (Hnu : has_type G0 (TmNorm u) TyN1) by (eapply T_Norm; exact Hu).
    set (Psi := FmBForallSub tau rho (tm_shift u)
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                         (fm_ren (up_ren S) psi))).
    assert (HwPsi : wf_fm (TyN1 :: G0) Psi).
    { eapply wf_fm_BForallSub; [exact Htau | apply has_type_weaken; [reflexivity | exact Hu] |].
      apply WF_Imp;
        [ apply WF_Sub;
            [ eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]
            | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] ]
        | apply (wf_fm_ren (tau :: G0) (tau :: TyN1 :: G0) (up_ren S) psi Hwpsi);
            [repeat (apply wf_ctx_cons; auto); exact Hctx | intros [|j] ty Hj; exact Hj] ]. }
    assert (Hpi_Psi : is_PiPrec (S i) Psi).
    { apply PP_BForallSub, PP_Imp;
        [ apply (proj1 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), SP_Zero, D0_Sub
        | apply (proj2 is_PH_ren); exact Hpi ]. }
    apply (cl_norm_strat_subind_nd (muSi2_LIND_axiom (S i)) (muSi2_LIND_axiom_wf (S i)) (@Ax_LIND_Base (S i))
             G0 [] tau rho u psi Htau (Forall_nil _) Hu Hwpsi).
    apply (cl_lind_order_reversal_nd (muSi2_LIND_axiom (S i)) (muSi2_LIND_axiom_wf (S i)) (@Ax_LIND_Base (S i))
             G0 [] (TmNorm u) Psi (Forall_nil _) Hnu HwPsi).
    apply ND_Ax; [constructor | apply Ax_LIND_Ind].
    + exact Hnu.
    + apply wf_fm_Not; eapply wf_fm_subst; [exact HwPsi | apply wf_ctx_cons; [reflexivity | exact Hctx] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_sub_N1_tm;
            [apply has_type_weaken; [reflexivity | exact Hnu] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | exact Hj] ].
    + apply is_SigmaPrec_Not, (proj2 is_PH_subst); exact Hpi_Psi.
Qed.

(** Edge 4: [\Pi^\prec_{S i}\text{-}\mathsf{IND}] proves [\mu S^{S i}_2] via [\Pi^\prec_{S i}\text{-}\mathsf{LIND}] + order-reversal + norm-stratification *)
Lemma muSi2_to_Pi2_IND : forall i G chi,
  muSi2_prv (S i) G chi ->
  muPi2_IND_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hbase | G0 tau rho u phi Htau Hu Hwphi Hsig].
  - apply H_Ax, Ax_Pi2_IND_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (Hnu : has_type G0 (TmNorm u) TyN1) by (eapply T_Norm; exact Hu).
    set (Phi := FmBForallSub tau rho (tm_shift u)
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                         (fm_ren (up_ren S) phi))).
    assert (HwPhi : wf_fm (TyN1 :: G0) Phi).
    { eapply wf_fm_BForallSub; [exact Htau | apply has_type_weaken; [reflexivity | exact Hu] |].
      apply WF_Imp;
        [ apply WF_Sub;
            [ eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]
            | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] ]
        | apply (wf_fm_ren (tau :: G0) (tau :: TyN1 :: G0) (up_ren S) phi Hwphi);
            [repeat (apply wf_ctx_cons; auto); exact Hctx | intros [|j] ty Hj; exact Hj] ]. }
    assert (Hsig_Phi : is_SigmaPrec (S i) Phi).
    { apply SP_BForallSub, SP_Imp;
        [ apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Sub
        | apply (proj1 is_PH_ren); exact Hsig ]. }
    set (chi_rev := FmNot (fm_subst (scons (sub_N1_tm (tm_shift (TmNorm u)) (TmVar 0)) (fun j => TmVar (S j))) Phi)).
    assert (Hwchi_rev : wf_fm (TyN1 :: G0) chi_rev).
    { apply wf_fm_Not; eapply wf_fm_subst; [exact HwPhi | apply wf_ctx_cons; [reflexivity | exact Hctx] |].
      intros [|j] ty Hj; simpl in *;
        [ inversion Hj; subst; apply has_type_sub_N1_tm;
            [apply has_type_weaken; [reflexivity | exact Hnu] | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]]
        | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | exact Hj] ]. }
    assert (Hpi_rev : is_PiPrec (S i) chi_rev).
    { unfold chi_rev, FmNot; apply PP_Imp;
        [ apply (proj1 is_PH_subst); exact Hsig_Phi
        | apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Bot ]. }
    apply (cl_norm_strat_subind_nd (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
             G0 [] tau rho u phi Htau (Forall_nil _) Hu Hwphi).
    apply (cl_lind_order_reversal_nd (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
             G0 [] (TmNorm u) Phi (Forall_nil _) Hnu HwPhi).
    apply (cl_subind_n1_to_lind_nd (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
             G0 [] (TmNorm u) chi_rev (Forall_nil _) Hnu Hwchi_rev).
    apply ND_Ax; [constructor | apply Ax_Pi2_IND_Ind; [reflexivity | exact Hnu | exact Hwchi_rev | exact Hpi_rev]].
Qed.

(** Edge 5: [\Pi^\prec_{S i}\text{-}\mathsf{IND}] proves [\Sigma^\prec_{S i}\text{-}\|\cdot\|\text{-}\mathsf{MIN}] *)
Lemma muSi2_NormMIN_to_Pi2_IND : forall i G chi,
  muSi2_NormMIN_prv (S i) G chi ->
  muPi2_IND_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hbase | G0 sigma tau t phi Hsig_cl Ht Hwphi Hsig].
  - apply H_Ax, Ax_Pi2_IND_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    assert (Hnt : has_type G0 (TmNorm t) TyN1) by (eapply T_Norm; exact Ht).
    assert (HwNM : wf_fm G0 (NormMIN_fm sigma t phi)) by (eapply wf_fm_NormMIN_fm; eauto).
    destruct (wf_fm_imp_inv _ _ _ HwNM) as [HwEx HwMin].
    apply ND_ImpI; [exact HwEx |].
    set (D1 := [FmBExistsPrec sigma t phi]).
    assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [exact HwEx | constructor]).
    apply (cl_by_contra_nd _ (muPi2_IND_axiom_wf (S i)) G0 D1 _ HD1 HwMin).
    set (MinConc := FmBExistsPrec sigma t
                      (FmAnd phi
                        (FmBForallPrec sigma (tm_shift t)
                          (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                                 (FmNot (fm_ren (up_ren S) phi)))))).
    set (D2 := FmNot MinConc :: D1).
    assert (HD2 : Forall (wf_fm G0) D2) by (constructor; [apply wf_fm_Not; exact HwMin | exact HD1]).
    set (Theta := FmBForallPrec sigma (tm_shift t)
                    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                           (FmNot (fm_ren (up_ren S) phi)))).
    assert (HwTheta : wf_fm (TyN1 :: G0) Theta).
    { eapply wf_fm_BForallPrec; [exact Hsig_cl | apply has_type_weaken; [reflexivity | exact Ht] |].
      apply WF_Imp;
        [ apply WF_Sub;
            [ eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]
            | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] ]
        | apply wf_fm_Not, (wf_fm_ren (sigma :: G0) (sigma :: TyN1 :: G0) (up_ren S) phi Hwphi);
            [repeat (apply wf_ctx_cons; auto); exact Hctx | intros [|j] ty Hj; exact Hj] ]. }
    assert (Hpi_Theta : is_PiPrec (S i) Theta).
    { apply PP_BForallPrec, PP_Imp;
        [ apply (proj1 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), SP_Zero, D0_Sub
        | unfold FmNot; apply PP_Imp;
            [ apply (proj1 is_PH_ren); exact Hsig
            | apply (proj2 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), PP_Zero, D0_Bot ] ]. }
    assert (HTheta_sub0 : forall tk,
      fm_subst0 tk Theta =
      FmBForallPrec sigma t
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift tk)) (FmNot phi))).
    { intro tk; unfold Theta, fm_subst0; rewrite fm_subst_BForallPrec; cbn [fm_subst tm_subst up_tm scons];
        rewrite ?fm_subst_Not_local, tm_subst_scons_shift; f_equal; f_equal; f_equal; apply fm_subst_up_scons_up_ren_S. }
    assert (HTheta_step :
      fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Theta =
      FmBForallPrec sigma (tm_shift t)
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmSucc (TmVar 1)))
               (FmNot (fm_ren (up_ren S) phi)))).
    { unfold Theta; rewrite fm_subst_BForallPrec; cbn [fm_subst tm_subst up_tm scons];
        rewrite ?fm_subst_Not_local, tm_subst_step_shift; f_equal; f_equal; f_equal; apply fm_subst_up_step_up_ren_S. }
    (* Base Theta(0) *)
    assert (HTheta0 : muPi2_IND_nd (S i) G0 D2 (fm_subst0 TmZeroN1 Theta)).
    { rewrite (HTheta_sub0 TmZeroN1); cbn [tm_shift tm_ren].
      eapply (cl_bforall_prec_intro_local _ (muPi2_IND_axiom_wf (S i))); [exact Hsig_cl | exact Ht | exact HD2 |].
      set (G1 := sigma :: G0).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      apply ND_ImpI; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_ZeroN1; exact Hctx1] |].
      set (D3 := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) TmZeroN1
                 :: FmPrec (TmVar 0) (tm_shift t)
                 :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_ZeroN1; exact Hctx1] |
            constructor; [eapply wf_fm_Prec; [exact Hx | eapply has_type_weaken; eauto] |
            apply Forall_map_fm_shift; auto]]).
      apply ND_BotE; [apply wf_fm_Not; exact Hwphi |].
      assert (H1_le_0 : muPi2_IND_nd (S i) G1 D3 (FmSub TyN1 TyN1 (TmSucc TmZeroN1) TmZeroN1)).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD3 | apply Ax_Pi2_IND_Base, (Ax_S5_Trans Classical G1 TyN1 TyN1 TyN1 _ _ _
                            (has_type_Succ _ _ (has_type_ZeroN1 G1 Hctx1)) (T_Norm _ _ _ Hx) (has_type_ZeroN1 G1 Hctx1))]
          | apply ND_AndI;
              [ exact (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G1 D3 _ HD3
                         (norm_pos_nd sigma G1 D3 (TmVar 0) HD3 Hx))
              | apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity] ] ]. }
      eapply ND_ImpE;
        [ exact (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G1 D3 _ HD3
                   (succ_not_sub_self_nd G1 D3 TmZeroN1 HD3 (has_type_ZeroN1 G1 Hctx1)))
        | exact H1_le_0 ]. }
    (* Step \forall m \sqsubseteq ||t||. (Theta(m) -> Theta(S m)) *)
    assert (HTheta_ind : muPi2_IND_nd (S i) G0 D2
                           (FmBForallSub TyN1 TyN1 (TmNorm t)
                             (FmImp Theta (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Theta)))).
    { apply (nd_bforall_sub_intro Classical _ (muPi2_IND_axiom_wf (S i))); [reflexivity | exact Hnt | exact HD2 |].
      set (G1 := TyN1 :: G0).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hts : has_type G1 (tm_shift t) tau) by (apply has_type_weaken; [reflexivity | exact Ht]).
      apply ND_ImpI; [exact HwTheta |].
      rewrite HTheta_step.
      set (D3 := Theta :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift (TmNorm t)) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [exact HwTheta | constructor; [apply WF_Sub; [exact Hm | apply has_type_weaken; [reflexivity | exact Hnt]] | apply Forall_map_fm_shift; auto]]).
      eapply (cl_bforall_prec_intro_local _ (muPi2_IND_axiom_wf (S i))); [exact Hsig_cl | exact Hts | exact HD3 |].
      set (G2 := sigma :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type G2 (TmVar 0) sigma) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hm2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Ht2 : has_type G2 (tm_shift (tm_shift t)) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Hts]).
      assert (Hwphi_up : wf_fm G2 (fm_ren (up_ren S) phi))
        by (apply (wf_fm_ren (sigma :: G0) G2 (up_ren S) phi Hwphi Hctx2); intros [|j] ty Hj; exact Hj).
      apply ND_ImpI; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_Succ; exact Hm2] |].
      apply ND_ImpI; [exact Hwphi_up |].
      set (D4 := fm_ren (up_ren S) phi
                 :: FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmSucc (TmVar 1))
                 :: FmPrec (TmVar 0) (tm_shift (tm_shift t))
                 :: map fm_shift D3).
      assert (HD4 : Forall (wf_fm G2) D4)
        by (constructor; [exact Hwphi_up |
            constructor; [apply WF_Sub; [eapply T_Norm; exact Hx | apply has_type_Succ; exact Hm2] |
            constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]]).
      (* x witnesses fm_shift (fm_shift MinConc), contradicting ~MinConc! *)
      assert (HMin_sh : muPi2_IND_nd (S i) G2 D4 (fm_shift (fm_shift MinConc))).
      { assert (HMin_sh_eq :
          fm_shift (fm_shift MinConc) =
          FmBExistsPrec sigma (tm_shift (tm_shift t))
            (FmAnd (fm_ren (up_ren (fun j => S (S j))) phi)
              (FmBForallPrec sigma (tm_shift (tm_shift (tm_shift t)))
                (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                       (FmNot (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) phi))))))).
        { unfold MinConc, fm_shift; rewrite !fm_ren_BExistsPrec; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal.
          - rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity.
          - rewrite !fm_ren_BForallPrec; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; rewrite !up_ren_tm_shift; f_equal;
              rewrite !fm_ren_StrictSub; cbn [tm_ren]; f_equal; f_equal;
              rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
        rewrite HMin_sh_eq.
        eapply (cl_bexists_prec_intro_local _ (muPi2_IND_axiom_wf (S i)) G2 D4 sigma tau (TmVar 0) (tm_shift (tm_shift t))).
        - exact Hx.
        - exact Ht2.
        - apply WF_And.
          + apply (wf_fm_ren (sigma :: G0) (sigma :: G2) (up_ren (fun j => S (S j))) phi Hwphi (wf_ctx_cons sigma G2 Hsig_cl Hctx2));
              intros [|j] ty Hj; exact Hj.
          + eapply wf_fm_BForallPrec; [exact Hsig_cl | eapply has_type_weaken; eauto |].
            apply WF_Imp;
              [ apply wf_fm_StrictSub; eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity | repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]
              | apply wf_fm_Not, (wf_fm_ren (sigma :: G2) (sigma :: sigma :: G2) (up_ren S));
                  [ apply (wf_fm_ren (sigma :: G0) (sigma :: G2) (up_ren (fun j => S (S j))) phi Hwphi (wf_ctx_cons sigma G2 Hsig_cl Hctx2));
                      intros [|j] ty Hj; exact Hj
                  | repeat (apply wf_ctx_cons; auto); exact Hctx
                  | intros [|j] ty Hj; exact Hj ] ].
        - apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; left; reflexivity].
        - unfold fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; rewrite fm_subst_BForallPrec; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local;
            rewrite fm_subst_StrictSub; cbn [tm_subst up_tm scons]; rewrite tm_subst_scons_shift.
          apply ND_AndI.
          + replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren (fun j => S (S j))) phi))
              with (fm_ren (up_ren S) phi);
              [ apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity]
              | rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) phi);
                apply fm_subst_ext; intros [|j]; reflexivity ].
          + eapply (cl_bforall_prec_intro_local _ (muPi2_IND_axiom_wf (S i))); [exact Hsig_cl | exact Ht2 | exact HD4 |].
            set (G3 := sigma :: G2).
            assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
            assert (Hx' : has_type G3 (TmVar 0) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Hx3 : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Hm3 : has_type G3 (TmVar 2) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
            assert (Ht3 : has_type G3 (tm_shift (tm_shift (tm_shift t))) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Ht2]).
            apply ND_ImpI; [apply wf_fm_StrictSub; eapply T_Norm; eauto |].
            set (D5 := FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))
                       :: FmPrec (TmVar 0) (tm_shift (tm_shift (tm_shift t)))
                       :: map fm_shift D4).
            assert (HD5 : Forall (wf_fm G3) D5)
              by (constructor; [apply wf_fm_StrictSub; eapply T_Norm; eauto |
                  constructor; [eapply wf_fm_Prec; eauto | apply Forall_map_fm_shift; auto]]).
            assert (Hstr : muPi2_IND_nd (S i) G3 D5 (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))))
              by (apply ND_Hyp; [exact Hctx3 | exact HD5 | left; reflexivity]).
            unfold FmStrictSub in Hstr; cbn [ty_eqb] in Hstr.
            pose proof (ND_AndE1 _ _ _ _ _ _ Hstr) as Hnx'_le_nx.
            pose proof (ND_AndE2 _ _ _ _ _ _ Hstr) as Hnx'_neq_nx.
            assert (Hsnx'_le_nx : muPi2_IND_nd (S i) G3 D5 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 1)))).
            { pose proof (n1_strict_le_succ_nd G3
                            [FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1));
                             FmNot (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))]
                            (TmNorm (TmVar 0)) (TmNorm (TmVar 1))
                            (Forall_cons _ (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))
                               (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))) (Forall_nil _)))
                            (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3)
                            (ND_Hyp Intuitionistic _ G3 _ _ Hctx3
                               (Forall_cons _ (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))
                                  (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))) (Forall_nil _)))
                               (or_introl eq_refl))
                            (ND_Hyp Intuitionistic _ G3 _ _ Hctx3
                               (Forall_cons _ (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))
                                  (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))) (Forall_nil _)))
                               (or_intror (or_introl eq_refl)))) as Hsl_ipv.
              pose proof (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G3 _ _
                            (Forall_cons _ (WF_Sub _ _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))
                               (Forall_cons _ (wf_fm_Not _ _ (WF_Eq _ _ _ _ (T_Norm _ _ _ Hx') (T_Norm _ _ _ Hx3))) (Forall_nil _)))
                            Hsl_ipv) as Hsl_cl.
              apply ND_ImpE with (phi := FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)));
                [ apply ND_ImpE with (phi := FmNot (FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1))));
                    [ apply ND_WeakHyp with (Delta1 := []); [exact HD5 | intros _ [] |];
                        apply ND_ImpI; [apply wf_fm_Not, WF_Eq; [exact (T_Norm _ _ _ Hx') | exact (T_Norm _ _ _ Hx3)] |
                                        apply ND_ImpI; [apply WF_Sub; [exact (T_Norm _ _ _ Hx') | exact (T_Norm _ _ _ Hx3)] | exact Hsl_cl]]
                    | exact Hnx'_neq_nx ]
                | exact Hnx'_le_nx ]. }
            assert (Hsnx'_le_sm : muPi2_IND_nd (S i) G3 D5 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmSucc (TmVar 2)))).
            { eapply ND_ImpE;
                [ apply ND_Ax; [exact HD5 | apply Ax_Pi2_IND_Base, (Ax_S5_Trans Classical G3 TyN1 TyN1 TyN1 _ _ _
                                  (has_type_Succ _ _ (T_Norm _ _ _ Hx')) (T_Norm _ _ _ Hx3) (has_type_Succ _ _ Hm3))]
                | apply ND_AndI; [exact Hsnx'_le_nx | apply ND_Hyp; [exact Hctx3 | exact HD5 | right; right; right; left; reflexivity]] ]. }
            assert (Hnx'_le_m : muPi2_IND_nd (S i) G3 D5 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))).
            { eapply ND_ImpE;
                [ exact (ND_AndE1 _ _ _ _ _ _
                           (cl_from_muIPV_nd _ (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i)) G3 D5 _ HD5
                              (succ_cancel_nd G3 D5 (TmNorm (TmVar 0)) (TmVar 2) HD5 (T_Norm _ _ _ Hx') Hm3)))
                | exact Hsnx'_le_sm ]. }
            assert (HTheta_sh : muPi2_IND_nd (S i) G3 D5 (fm_shift (fm_shift Theta)))
              by (apply ND_Hyp; [exact Hctx3 | exact HD5 | right; right; right; right; right; left; reflexivity]).
            assert (HTheta_sh_eq :
              fm_shift (fm_shift Theta) =
              FmBForallPrec sigma (tm_shift (tm_shift (tm_shift t)))
                (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3))
                       (FmNot (fm_ren (up_ren (fun j => S (S (S j)))) phi)))).
            { unfold Theta, fm_shift; rewrite !fm_ren_BForallPrec; cbn [fm_ren tm_ren];
                rewrite !fm_ren_Not_local; f_equal; f_equal; f_equal;
                rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
            rewrite HTheta_sh_eq in HTheta_sh.
            pose proof (cl_bforall_prec_elim_local _ (muPi2_IND_axiom_wf (S i)) G3 D5 sigma tau
                          (TmVar 0) (tm_shift (tm_shift (tm_shift t))) _
                          Hx' Ht3 HTheta_sh
                          (ND_Hyp Classical _ G3 D5 _ Hctx3 HD5 (or_intror (or_introl eq_refl)))) as Himp_x'.
            assert (Himp_x'_eq :
              fm_subst0 (TmVar 0)
                (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 3))
                       (FmNot (fm_ren (up_ren (fun j => S (S (S j)))) phi))) =
              FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))
                    (FmNot (fm_subst (up_tm (scons (TmVar 0) TmVar))
                             (fm_ren (up_ren S) (fm_ren (up_ren (fun j => S (S j))) phi))))).
            { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite ?fm_subst_Not_local; do 2 f_equal;
                rewrite !fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity. }
            rewrite Himp_x'_eq in Himp_x'.
            eapply ND_ImpE; [exact Himp_x' | exact Hnx'_le_m]. }
      assert (Hnot_Min_sh : muPi2_IND_nd (S i) G2 D4 (FmNot (fm_shift (fm_shift MinConc))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; right; right; right; left; reflexivity]).
      eapply ND_ImpE; [exact Hnot_Min_sh | exact HMin_sh]. }
    (* Apply Pi-LIND to Theta up to ||t|| *)
    assert (Hlind_Theta : muPi2_IND_nd (S i) G0 D2 (LIND_fm Theta (TmNorm t))).
    { apply (cl_subind_n1_to_lind_nd (muPi2_IND_axiom (S i)) (muPi2_IND_axiom_wf (S i)) (@Ax_Pi2_IND_Base (S i))
               G0 D2 (TmNorm t) Theta HD2 Hnt HwTheta).
      apply ND_Ax; [exact HD2 | apply Ax_Pi2_IND_Ind; [reflexivity | exact Hnt | exact HwTheta | exact Hpi_Theta]]. }
    assert (HTheta_nt : muPi2_IND_nd (S i) G0 D2 (fm_subst0 (TmNorm t) Theta))
      by (eapply ND_ImpE; [exact Hlind_Theta | apply ND_AndI; [exact HTheta0 | exact HTheta_ind]]).
    rewrite (HTheta_sub0 (TmNorm t)) in HTheta_nt.
    eapply (cl_bexists_prec_elim_local _ (muPi2_IND_axiom_wf (S i)) G0 D2 sigma tau t phi FmBot);
      [ exact Hsig_cl | exact Ht | apply WF_Bot; exact Hctx
      | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
    set (G1 := sigma :: G0).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hts : has_type G1 (tm_shift t) tau) by (apply has_type_weaken; [exact Hsig_cl | exact Ht]).
    set (D3 := FmPrec (TmVar 0) (tm_shift t) :: phi :: map fm_shift D2).
    assert (HD3 : Forall (wf_fm G1) D3)
      by (constructor; [eapply wf_fm_Prec; eauto | constructor; [exact Hwphi | apply Forall_map_fm_shift; auto]]).
    pose proof (nd_weaken_hyps Classical _ G1 (map fm_shift D2) _ (muPi2_IND_axiom_wf (S i))
                  (ND_Weak Classical _ G0 D2 sigma _ Hsig_cl HTheta_nt) D3 HD3
                  (fun psi H => or_intror (or_intror H))) as HTheta_nt1.
    assert (HTheta_nt1_eq :
      fm_shift (FmBForallPrec sigma t (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (TmNorm t))) (FmNot phi))) =
      FmBForallPrec sigma (tm_shift t)
        (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift (tm_shift (TmNorm t)))) (FmNot (fm_ren (up_ren S) phi)))).
    { unfold fm_shift; rewrite fm_ren_BForallPrec; cbn [fm_ren tm_ren];
        rewrite ?fm_ren_Not_local, up_ren_tm_shift; reflexivity. }
    rewrite HTheta_nt1_eq in HTheta_nt1.
    pose proof (cl_bforall_prec_elim_local _ (muPi2_IND_axiom_wf (S i)) G1 D3 sigma tau (TmVar 0) (tm_shift t) _
                  Hx Hts HTheta_nt1 (ND_Hyp Classical _ G1 D3 _ Hctx1 HD3 (or_introl eq_refl))) as Himp_x.
    unfold fm_subst0 in Himp_x; cbn [fm_subst tm_subst scons] in Himp_x;
      rewrite ?fm_subst_Not_local, tm_subst_scons_shift, fm_subst_0_up_ren_S in Himp_x.
    pose proof (ND_ImpE _ _ _ _ _ _ Himp_x (ND_Hyp Classical _ G1 D3 _ Hctx1 HD3 (or_introl eq_refl))) as Hnotphi.
    eapply ND_ImpE; [exact Hnotphi | apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]].
Qed.

(** Edge 6: [\Sigma^\prec_{S i}\text{-}\|\cdot\|\text{-}\mathsf{MIN}] proves [\Pi^\prec_{S i}\text{-}\mathsf{IND}] *)
Lemma muPi2_IND_to_NormMIN : forall i G chi,
  muPi2_IND_prv (S i) G chi ->
  muSi2_NormMIN_prv (S i) G chi.
Proof.
  intros i; apply cl_hilbert_transfer.
  intros G psi0 [G0 phi Hbase | G0 tau rho u psi Htau Hu Hwpsi Hpi].
  - apply H_Ax, Ax_NormMIN_Base; exact Hbase.
  - apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_NormMIN_axiom (S i)) (muSi2_NormMIN_axiom_wf (S i)) G0 _)).
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (Hnu : has_type G0 (TmNorm u) TyN1) by (eapply T_Norm; exact Hu).
    set (Psi := FmBForallSub tau rho (tm_shift u)
                  (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 1))
                         (fm_ren (up_ren S) psi))).
    assert (HwPsi : wf_fm (TyN1 :: G0) Psi).
    { eapply wf_fm_BForallSub; [exact Htau | apply has_type_weaken; [reflexivity | exact Hu] |].
      apply WF_Imp;
        [ apply WF_Sub;
            [ eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity]
            | apply T_Var; [repeat (apply wf_ctx_cons; auto); exact Hctx | reflexivity] ]
        | apply (wf_fm_ren (tau :: G0) (tau :: TyN1 :: G0) (up_ren S) psi Hwpsi);
            [repeat (apply wf_ctx_cons; auto); exact Hctx | intros [|j] ty Hj; exact Hj] ]. }
    assert (Hpi_Psi : is_PiPrec (S i) Psi).
    { apply PP_BForallSub, PP_Imp;
        [ apply (proj1 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), SP_Zero, D0_Sub
        | apply (proj2 is_PH_ren); exact Hpi ]. }
    apply (cl_norm_strat_subind_nd (muSi2_NormMIN_axiom (S i)) (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i))
             G0 [] tau rho u psi Htau (Forall_nil _) Hu Hwpsi).
    (* Deduce LIND_fm Psi (TmNorm u) from NormMIN_fm TyN1 (TmNorm u) (m \sqsubseteq ||u|| \land \neg Psi(m)) *)
    set (n := TmNorm u).
    set (Prem := FmAnd (fm_subst0 TmZeroN1 Psi)
                   (FmBForallSub TyN1 TyN1 n
                     (FmImp Psi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Psi)))).
    assert (HwLIND : wf_fm G0 (LIND_fm Psi n)) by (apply wf_fm_LIND_fm; auto).
    destruct (wf_fm_imp_inv _ _ _ HwLIND) as [HwPrem HwPsin].
    apply ND_ImpI; [exact HwPrem |].
    set (D1 := [Prem]).
    assert (HD1 : Forall (wf_fm G0) D1) by (constructor; [exact HwPrem | constructor]).
    apply (cl_by_contra_nd _ (muSi2_NormMIN_axiom_wf (S i)) G0 D1 _ HD1 HwPsin).
    set (D2 := FmNot (fm_subst0 n Psi) :: D1).
    assert (HD2 : Forall (wf_fm G0) D2) by (constructor; [apply wf_fm_Not; exact HwPsin | exact HD1]).
    set (cexf := FmAnd (FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)) (FmNot Psi)).
    assert (Hwcexf : wf_fm (TyN1 :: G0) cexf)
      by (apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] | apply has_type_weaken; [reflexivity | exact Hnu]] | apply wf_fm_Not; exact HwPsi]).
    assert (Hsig_cexf : is_SigmaPrec (S i) cexf)
      by (apply SP_And; [apply (proj1 (is_PH_mono 0 (S i) _ (Nat.le_0_l (S i)))), SP_Zero, D0_Sub | apply is_SigmaPrec_Not; exact Hpi_Psi]).
    assert (Hnm_ax : muSi2_NormMIN_nd (S i) G0 D2 (NormMIN_fm TyN1 n cexf))
      by (apply ND_Ax; [exact HD2 | eapply Ax_NormMIN_Min; [reflexivity | exact Hnu | exact Hwcexf | exact Hsig_cexf]]).
    assert (Hex_cex : muSi2_NormMIN_nd (S i) G0 D2 (FmBExistsPrec TyN1 n cexf)).
    { eapply (cl_bexists_prec_intro_local _ (muSi2_NormMIN_axiom_wf (S i)) G0 D2 TyN1 TyN1 n n cexf);
        [ exact Hnu | exact Hnu | exact Hwcexf
        | exact (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G0 D2 _ HD2
                   (sub_refl_nd TyN1 G0 D2 (TmNorm n) eq_refl HD2 (T_Norm _ _ _ Hnu)))
        | unfold cexf, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift;
          apply ND_AndI;
            [ exact (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G0 D2 _ HD2
                       (sub_refl_nd TyN1 G0 D2 n eq_refl HD2 Hnu))
            | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ] ]. }
    pose proof (ND_ImpE _ _ _ _ _ _ Hnm_ax Hex_cex) as Hmin_cex.
    eapply (cl_bexists_prec_elim_local _ (muSi2_NormMIN_axiom_wf (S i)) G0 D2 TyN1 TyN1 n _ FmBot);
      [ reflexivity | exact Hnu | apply WF_Bot; exact Hctx | exact Hmin_cex |].
    set (G1 := TyN1 :: G0).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
    assert (Hm0 : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hns : has_type G1 (tm_shift n) TyN1) by (apply has_type_weaken; [reflexivity | exact Hnu]).
    set (MinBody := FmAnd cexf
                      (FmBForallPrec TyN1 (tm_shift n)
                        (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                               (FmNot (fm_ren (up_ren S) cexf))))).
    assert (HwMinBody : wf_fm G1 MinBody).
    { apply WF_And; [exact Hwcexf |].
      eapply wf_fm_BForallPrec; [reflexivity | exact Hns |].
      apply WF_Imp;
        [ apply wf_fm_StrictSub; eapply T_Norm; apply T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity | repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity]
        | apply wf_fm_Not, (wf_fm_ren G1 (TyN1 :: G1) (up_ren S) cexf Hwcexf (wf_ctx_cons TyN1 G1 eq_refl Hctx1));
            intros [|j] ty Hj; exact Hj ]. }
    set (D3 := FmPrec (TmVar 0) (tm_shift n) :: MinBody :: map fm_shift D2).
    assert (HD3 : Forall (wf_fm G1) D3)
      by (constructor; [eapply wf_fm_Prec; eauto | constructor; [exact HwMinBody | apply Forall_map_fm_shift; auto]]).
    pose proof (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G1 D3 _ HD3
                  (n1_cases_or_nd G1 D3 (TmVar 0) HD3 Hm0)) as Hor.
    eapply ND_OrE; [exact Hor | |].
    + (* Case m0 = 0: ~Psi(m0) contradicts Psi(0) in Prem! *)
      set (D4 := FmEq TyN1 (TmVar 0) TmZeroN1 :: D3).
      assert (HD4 : Forall (wf_fm G1) D4)
        by (constructor; [apply WF_Eq; [exact Hm0 | apply has_type_ZeroN1; exact Hctx1] | exact HD3]).
      assert (HnotPsim0 : muSi2_NormMIN_nd (S i) G1 D4 (FmNot Psi))
        by exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Classical _ G1 D4 MinBody Hctx1 HD4 (or_intror (or_intror (or_introl eq_refl)))))).
      set (Psi_up := fm_ren (up_ren S) Psi).
      assert (HwPsi_up : wf_fm (TyN1 :: G1) Psi_up)
        by (apply (wf_fm_ren G1 (TyN1 :: G1) (up_ren S) Psi HwPsi (wf_ctx_cons TyN1 G1 eq_refl Hctx1));
            intros [|j] ty Hj; exact Hj).
      assert (Hsub_v0 : fm_subst0 (TmVar 0) (FmNot Psi_up) = FmNot Psi).
      { unfold Psi_up, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_ren;
          transitivity (fm_subst TmVar Psi); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id]. }
      assert (Hsub_z0 : fm_subst0 TmZeroN1 (FmNot Psi_up) = FmNot (fm_shift (fm_subst0 TmZeroN1 Psi))).
      { unfold Psi_up, fm_subst0, fm_shift; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal; rewrite fm_subst_ren, fm_ren_subst;
          apply fm_subst_ext; intros [|j]; reflexivity. }
      assert (HnotPsi0 : muSi2_NormMIN_nd (S i) G1 D4 (FmNot (fm_shift (fm_subst0 TmZeroN1 Psi)))).
      { rewrite <- Hsub_z0.
        eapply ND_EqE;
          [ apply wf_fm_Not; exact HwPsi_up
          | apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
          | rewrite Hsub_v0; exact HnotPsim0 ]. }
      assert (HPrem1 : muSi2_NormMIN_nd (S i) G1 D4 (fm_shift Prem))
        by (apply ND_Hyp; [exact Hctx1 | exact HD4 | right; right; right; right; left; reflexivity]).
      eapply ND_ImpE; [exact HnotPsi0 | exact (ND_AndE1 _ _ _ _ _ _ HPrem1)].
    + (* Case m0 = S m' with m' \sqsubseteq m0 *)
      set (ExS := FmBExistsSub TyN1 TyN1 (TmVar 0) (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
      assert (HwExS : wf_fm G1 ExS).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hm0 |].
        apply WF_Eq;
          [ apply T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity]
          | apply has_type_Succ, T_Var; [repeat (apply wf_ctx_cons; [reflexivity |]); exact Hctx | reflexivity] ]. }
      eapply (nd_bexists_sub_elim Classical _ (muSi2_NormMIN_axiom_wf (S i)) G1 (ExS :: D3) TyN1 TyN1 (TmVar 0)
                (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))) FmBot);
        [ apply WF_Bot; exact Hctx1 | exact Hm0
        | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwExS | exact HD3] | left; reflexivity] |].
      set (G2 := TyN1 :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx1]).
      assert (Hm' : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hm02 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hn2 : has_type G2 (tm_shift (tm_shift n)) TyN1) by (apply has_type_weaken; [reflexivity | exact Hns]).
      set (D4 := FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)
                 :: FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0))
                 :: map fm_shift (ExS :: D3)).
      assert (HD4 : Forall (wf_fm G2) D4).
      { constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; [exact Hm02 | apply has_type_Succ; exact Hm'] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwExS | exact HD3]]. }
      assert (HMin2 : muSi2_NormMIN_nd (S i) G2 D4 (fm_shift MinBody))
        by (apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; right; right; left; reflexivity]).
      assert (Hm0_le_n : muSi2_NormMIN_nd (S i) G2 D4 (FmSub TyN1 TyN1 (TmVar 1) (tm_shift (tm_shift n))))
        by exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ HMin2)).
      assert (Hnot_Psi_m0 : muSi2_NormMIN_nd (S i) G2 D4 (FmNot (fm_shift Psi)))
        by exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ HMin2)).
      assert (Hm'_le_n : muSi2_NormMIN_nd (S i) G2 D4 (FmSub TyN1 TyN1 (TmVar 0) (tm_shift (tm_shift n)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD4 | apply Ax_NormMIN_Base, (Ax_S5_Trans Classical G2 TyN1 TyN1 TyN1 _ _ _ Hm' Hm02 Hn2)]
          | apply ND_AndI; [apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity] | exact Hm0_le_n] ]. }
      assert (Hm'_prec_n : muSi2_NormMIN_nd (S i) G2 D4 (FmPrec (TmVar 0) (tm_shift (tm_shift n)))).
      { unfold FmPrec; eapply ND_ImpE;
          [ apply ND_Ax; [exact HD4 | apply Ax_NormMIN_Base, (Ax_S5_NormMono Classical G2 TyN1 TyN1 _ _ Hm' Hn2)]
          | exact Hm'_le_n ]. }
      (* ||m'|| \sqsubset ||m0|| since m0 = S m' so ||m0|| = S(S(||m'||))! *)
      assert (Hnm0_eq : muSi2_NormMIN_nd (S i) G2 D4
                          (FmEq TyN1 (TmNorm (TmVar 1)) (TmSucc (TmSucc (TmNorm (TmVar 0)))))).
      { assert (Hf_n : has_type (TyN1 :: G2) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (nd_eq_cong Classical _ (muSi2_NormMIN_axiom_wf (S i)) G2 D4 TyN1 TyN1
                      (TmNorm (TmVar 0)) (TmVar 1) (TmSucc (TmVar 0)) Hf_n Hm02 (has_type_Succ _ _ Hm')
                      (ND_Hyp Classical _ G2 D4 _ Hctx2 HD4 (or_intror (or_introl eq_refl)))) as Hc1.
        unfold tm_subst0 in Hc1; cbn [tm_subst scons] in Hc1.
        eapply (nd_eq_trans Classical _ (muSi2_NormMIN_axiom_wf (S i)));
          [ eapply T_Norm; exact Hm02 | eapply T_Norm; apply has_type_Succ; exact Hm'
          | apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hm'
          | exact Hc1
          | exact (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G2 D4 _ HD4
                     (norm_Succ_eq_nd G2 D4 (TmVar 0) HD4 Hm')) ]. }
      assert (Hnorm_lt : muSi2_NormMIN_nd (S i) G2 D4
                           (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))).
      { unfold FmStrictSub; cbn [ty_eqb]; apply ND_AndI.
        - eapply ND_ImpE;
            [ apply ND_Ax; [exact HD4 | apply Ax_NormMIN_Base, (Ax_S5_NormMono Classical G2 TyN1 TyN1 _ _ Hm' Hm02)]
            | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity] ].
        - apply ND_ImpI; [apply WF_Eq; eapply T_Norm; eauto |].
          set (D5 := FmEq TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)) :: D4).
          assert (HD5 : Forall (wf_fm G2) D5) by (constructor; [apply WF_Eq; eapply T_Norm; eauto | exact HD4]).
          assert (Heq_ss : muSi2_NormMIN_nd (S i) G2 D5
                             (FmEq TyN1 (TmSucc (TmSucc (TmNorm (TmVar 0)))) (TmNorm (TmVar 0)))).
          { eapply (nd_eq_trans Classical _ (muSi2_NormMIN_axiom_wf (S i)));
              [ apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hm'
              | eapply T_Norm; exact Hm02 | eapply T_Norm; exact Hm'
              | eapply (nd_eq_sym Classical _ (muSi2_NormMIN_axiom_wf (S i)));
                  [ eapply T_Norm; exact Hm02 | apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hm'
                  | apply (nd_weaken1 Classical _ (muSi2_NormMIN_axiom_wf (S i))); [apply WF_Eq; eapply T_Norm; eauto | exact Hnm0_eq] ]
              | eapply (nd_eq_sym Classical _ (muSi2_NormMIN_axiom_wf (S i)));
                  [ eapply T_Norm; exact Hm' | eapply T_Norm; exact Hm02
                  | apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity] ] ]. }
          assert (Hs_le_self : muSi2_NormMIN_nd (S i) G2 D5
                                 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 0))) (TmNorm (TmVar 0)))).
          { eapply (nd_sub_eq_r Classical _ (muSi2_NormMIN_axiom_wf (S i)));
              [ apply has_type_Succ; eapply T_Norm; exact Hm'
              | apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hm'
              | eapply T_Norm; exact Hm'
              | exact Heq_ss
              | exact (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G2 D5 _ HD5
                         (n_sub_succ_n_nd G2 D5 _ HD5 (has_type_Succ _ _ (T_Norm _ _ _ Hm')))) ]. }
          eapply ND_ImpE;
            [ exact (cl_from_muIPV_nd _ (muSi2_NormMIN_axiom_wf (S i)) (@Ax_NormMIN_Base (S i)) G2 D5 _ HD5
                       (succ_not_sub_self_nd G2 D5 _ HD5 (T_Norm _ _ _ Hm')))
            | exact Hs_le_self ]. }
      (* Instantiate minimality at m' *)
      assert (Hmin_all : muSi2_NormMIN_nd (S i) G2 D4
        (fm_shift (FmBForallPrec TyN1 (tm_shift n)
          (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                 (FmNot (fm_ren (up_ren S) cexf))))))
        by exact (ND_AndE2 _ _ _ _ _ _ HMin2).
      assert (Hmin_all_eq :
        fm_shift (FmBForallPrec TyN1 (tm_shift n)
          (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                 (FmNot (fm_ren (up_ren S) cexf)))) =
        FmBForallPrec TyN1 (tm_shift (tm_shift n))
          (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                 (FmNot (fm_ren (up_ren (fun j => S (S j))) cexf)))).
      { unfold fm_shift; rewrite fm_ren_BForallPrec; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; rewrite fm_ren_StrictSub;
          cbn [tm_ren]; do 3 f_equal; rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity. }
      rewrite Hmin_all_eq in Hmin_all.
      pose proof (cl_bforall_prec_elim_local _ (muSi2_NormMIN_axiom_wf (S i)) G2 D4 TyN1 TyN1
                    (TmVar 0) (tm_shift (tm_shift n)) _ Hm' Hn2 Hmin_all Hm'_prec_n) as Himp_m'.
      assert (Himp_m'_eq :
        fm_subst0 (TmVar 0)
          (FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2)))
                 (FmNot (fm_ren (up_ren (fun j => S (S j))) cexf))) =
        FmImp (FmStrictSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
              (FmNot (FmAnd (FmSub TyN1 TyN1 (TmVar 0) (tm_shift (tm_shift n)))
                            (FmNot (fm_ren (up_ren S) Psi))))).
      { unfold cexf, fm_subst0; cbn [fm_ren]; rewrite ?fm_ren_Not_local;
          cbn [fm_subst]; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local;
          rewrite fm_subst_StrictSub; cbn [tm_subst scons]; do 3 f_equal.
        - unfold tm_shift; rewrite !tm_ren_comp, !tm_subst_ren, (tm_ren_as_subst_local (fun i => S (S i)) n);
            cbn [tm_subst up_ren scons]; reflexivity.
        - f_equal; rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) Psi);
            apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_m'_eq in Himp_m'.
      pose proof (ND_ImpE _ _ _ _ _ _ Himp_m' Hnorm_lt) as Hnot_cex_m'.
      assert (HwPsi_m' : wf_fm G2 (fm_ren (up_ren S) Psi))
        by (apply (wf_fm_ren G1 G2 (up_ren S) Psi HwPsi Hctx2); intros [|j] ty Hj; exact Hj).
      assert (HPsi_m' : muSi2_NormMIN_nd (S i) G2 D4 (fm_ren (up_ren S) Psi)).
      { apply (cl_by_contra_nd _ (muSi2_NormMIN_axiom_wf (S i)) G2 D4 _ HD4 HwPsi_m').
        set (D5 := FmNot (fm_ren (up_ren S) Psi) :: D4).
        assert (HD5 : Forall (wf_fm G2) D5) by (constructor; [apply wf_fm_Not; exact HwPsi_m' | exact HD4]).
        eapply ND_ImpE;
          [ apply (nd_weaken1 Classical _ (muSi2_NormMIN_axiom_wf (S i))); [apply wf_fm_Not; exact HwPsi_m' | exact Hnot_cex_m']
          | apply ND_AndI;
              [ apply (nd_weaken1 Classical _ (muSi2_NormMIN_axiom_wf (S i))); [apply wf_fm_Not; exact HwPsi_m' | exact Hm'_le_n]
              | apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity] ] ]. }
      (* Step from Psi(m') to Psi(S m') = Psi(m0), contradicting ~Psi(m0)! *)
      assert (HPrem2 : muSi2_NormMIN_nd (S i) G2 D4 (fm_shift (fm_shift Prem)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD4 | right; right; right; right; right; right; left; reflexivity]).
      assert (Hstep2 : muSi2_NormMIN_nd (S i) G2 D4
        (fm_shift (fm_shift (FmBForallSub TyN1 TyN1 n
          (FmImp Psi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Psi))))))
        by exact (ND_AndE2 _ _ _ _ _ _ HPrem2).
      assert (Hstep2_eq :
        fm_shift (fm_shift (FmBForallSub TyN1 TyN1 n
          (FmImp Psi (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S k))) Psi)))) =
        FmBForallSub TyN1 TyN1 (tm_shift (tm_shift n))
          (FmImp (fm_ren (up_ren (fun k => S (S k))) Psi)
                 (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) Psi))).
      { unfold fm_shift; rewrite !fm_ren_BForallSub; rewrite ?fm_ren_Not_local; cbn [fm_ren]; rewrite ?fm_ren_Not_local; f_equal; f_equal;
          [ rewrite !fm_ren_comp; apply fm_ren_ext; intros [|j]; reflexivity
          | rewrite !fm_ren_subst; apply fm_subst_ext; intros [|j]; reflexivity ]. }
      rewrite Hstep2_eq in Hstep2.
      pose proof (nd_bforall_sub_elim Classical _ (muSi2_NormMIN_axiom_wf (S i)) G2 D4
                    TyN1 TyN1 (TmVar 0) (tm_shift (tm_shift n)) _ Hm' Hn2 Hstep2 Hm'_le_n) as Himp_step.
      set (Psi_up2 := fm_subst (scons (TmVar 0) (fun k => TmVar (S (S (S k))))) Psi).
      assert (HwPsi_up2 : wf_fm (TyN1 :: G2) Psi_up2).
      { unfold Psi_up2; eapply wf_fm_subst; [exact HwPsi | apply wf_ctx_cons; [reflexivity | exact Hctx2] |].
        intros [|k] ty Hk; simpl in *;
          [ inversion Hk; subst; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | reflexivity]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx2] | exact Hk] ]. }
      assert (Himp_step_eq :
        fm_subst0 (TmVar 0)
          (FmImp (fm_ren (up_ren (fun k => S (S k))) Psi)
                 (fm_subst (scons (TmSucc (TmVar 0)) (fun k => TmVar (S (S (S k))))) Psi)) =
        FmImp (fm_ren (up_ren S) Psi) (fm_subst0 (TmSucc (TmVar 0)) Psi_up2)).
      { unfold Psi_up2, fm_subst0; rewrite ?fm_subst_Not_local; cbn [fm_subst]; rewrite ?fm_subst_Not_local; f_equal.
        - rewrite fm_subst_ren, (fm_ren_as_subst_local (up_ren S) Psi);
            apply fm_subst_ext; intros [|j]; reflexivity.
        - rewrite !fm_subst_comp; apply fm_subst_ext; intros [|j]; reflexivity. }
      rewrite Himp_step_eq in Himp_step.
      pose proof (ND_ImpE _ _ _ _ _ _ Himp_step HPsi_m') as HPsi_sm'.
      assert (Hsub_m0 : fm_subst0 (TmVar 1) Psi_up2 = fm_shift Psi).
      { unfold Psi_up2, fm_subst0, fm_shift; rewrite fm_subst_comp, (fm_ren_as_subst_local S Psi);
          apply fm_subst_ext; intros [|j]; reflexivity. }
      assert (HPsi_m0 : muSi2_NormMIN_nd (S i) G2 D4 (fm_shift Psi)).
      { rewrite <- Hsub_m0.
        eapply ND_EqE;
          [ exact HwPsi_up2
          | eapply (nd_eq_sym Classical _ (muSi2_NormMIN_axiom_wf (S i)));
              [exact Hm02 | apply has_type_Succ; exact Hm' | apply ND_Hyp; [exact Hctx2 | exact HD4 | right; left; reflexivity]]
          | exact HPsi_sm' ]. }
      eapply ND_ImpE; [exact Hnot_Psi_m0 | exact HPsi_m0].
Qed.

(** ** Master Statement of Theorem 7.6 ([\mathsf{thm:mu-si2-equiv}]):
       For every [i >= 1] ([i = S i']), all six axiomatizations prove the exact same formulas! *)
Theorem thm_7_6_muSi2_equivalences : forall i G chi,
  (muSi2_prv (S i) G chi <-> muHatSi2_prv (S i) G chi) /\
  (muSi2_prv (S i) G chi <-> muPi2_IND_prv (S i) G chi) /\
  (muSi2_prv (S i) G chi <-> muSi2_LIND_prv (S i) G chi) /\
  (muSi2_prv (S i) G chi <-> muSi2_PIND_prv (S i) G chi) /\
  (muSi2_prv (S i) G chi <-> muSi2_NormMIN_prv (S i) G chi).
Proof.
  intros i G chi.
  assert (H_Si_to_Pi : muSi2_prv (S i) G chi -> muPi2_IND_prv (S i) G chi)
    by apply muSi2_to_Pi2_IND.
  assert (H_Pi_to_LIND : muPi2_IND_prv (S i) G chi -> muSi2_LIND_prv (S i) G chi)
    by apply muPi2_IND_to_LIND.
  assert (H_LIND_to_PIND : muSi2_LIND_prv (S i) G chi -> muSi2_PIND_prv (S i) G chi)
    by apply muSi2_LIND_to_PIND.
  assert (H_PIND_to_Si : muSi2_PIND_prv (S i) G chi -> muSi2_prv (S i) G chi)
    by apply muSi2_PIND_to_muSi2.
  assert (H_NM_to_Pi : muSi2_NormMIN_prv (S i) G chi -> muPi2_IND_prv (S i) G chi)
    by apply muSi2_NormMIN_to_Pi2_IND.
  assert (H_Pi_to_NM : muPi2_IND_prv (S i) G chi -> muSi2_NormMIN_prv (S i) G chi)
    by apply muPi2_IND_to_NormMIN.
  split; [symmetry; apply muHatSi2_iff_muSi2 |].
  split; [split; [exact H_Si_to_Pi | intro H; exact (H_PIND_to_Si (H_LIND_to_PIND (H_Pi_to_LIND H)))] |].
  split; [split; [intro H; exact (H_Pi_to_LIND (H_Si_to_Pi H)) | intro H; exact (H_PIND_to_Si (H_LIND_to_PIND H))] |].
  split; [split; [intro H; exact (H_LIND_to_PIND (H_Pi_to_LIND (H_Si_to_Pi H))) | exact H_PIND_to_Si] |].
  split; [intro H; exact (H_Pi_to_NM (H_Si_to_Pi H)) | intro H; exact (H_PIND_to_Si (H_LIND_to_PIND (H_Pi_to_LIND (H_NM_to_Pi H))))].
Qed.
