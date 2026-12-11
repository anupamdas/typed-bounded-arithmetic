From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export Types Terms Semantics Formulas ProofSystems BasicTheory ExamplesFP SerializationFP FPCompleteness PropReflection.

(** * Section 5.1: Boolean Characteristic Terms and Constructive Decidability of [\Delta^{\sqsubset}_0] *)

(** ** Lemma 5.1(a) ([lem:char-primitives](a)): Constructive Boolean Equality Across All Sorts *)

Definition eq_tm (sigma : ty) (x y : tm) : tm := eq_sort_tm sigma x y.

Lemma has_type_eq_tm : forall sigma G x y,
  is_closed sigma = true ->
  has_type G x sigma ->
  has_type G y sigma ->
  has_type G (eq_tm sigma x y) TyTwo.
Proof. exact has_type_eq_sort_tm. Qed.

Lemma tm_ren_eq_tm : forall sigma xi x y,
  is_closed sigma = true ->
  tm_ren xi (eq_tm sigma x y) = eq_tm sigma (tm_ren xi x) (tm_ren xi y).
Proof. exact tm_ren_eq_sort_tm. Qed.

Lemma tm_subst_eq_tm : forall sigma sig x y,
  is_closed sigma = true ->
  tm_subst sig (eq_tm sigma x y) = eq_tm sigma (tm_subst sig x) (tm_subst sig y).
Proof. exact tm_subst_eq_sort_tm. Qed.

Theorem lemma_5_1_a_eq_iff_nd : forall sigma G Delta x y,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G y sigma ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (eq_tm sigma x y) TmTrue)
           (FmEq sigma x y)).
Proof. exact eq_sort_tm_iff_nd. Qed.

Theorem lemma_5_1_a_eq_iff_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [sigma; sigma]
    (FmIff (FmEq TyTwo (eq_tm sigma (TmVar 0) (TmVar 1)) TmTrue)
           (FmEq sigma (TmVar 0) (TmVar 1))).
Proof. exact eq_sort_tm_iff_prv. Qed.

Local Opaque eq_sort_tm eq_tm.
Arguments eq_sort_tm : simpl never.
Arguments eq_tm : simpl never.

(** ** Generic List Membership [\mathsf{mem\_list}_\sigma(x, \ell) : \mathsf{2}] and Basic Laws in [\mu\mathsf{IPV}] *)

Definition TmMemList (sigma : ty) (x ell : tm) : tm :=
  TmListCata sigma TyTwo ell
    TmFalse
    (TmOrB (eq_tm sigma (tm_shift x) (TmFst (TmVar 0))) (TmSnd (TmVar 0)))
    (mu_free_bound TyTwo).

Lemma has_type_MemList : forall sigma G x ell,
  is_closed sigma = true ->
  has_type G x sigma ->
  has_type G ell (TyList sigma) ->
  has_type G (TmMemList sigma x ell) TyTwo.
Proof.
  intros sigma G x ell Hs Hx Hell.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (HctxP : wf_ctx (TyProd sigma TyTwo :: G) = true)
    by (apply wf_ctx_cons; [apply is_closed_Prod; [exact Hs | reflexivity] | exact Hctx]).
  eapply has_type_ListCata;
    [ exact Hs | reflexivity | exact Hell
    | apply has_type_False; exact Hctx
    | | apply has_type_mu_free_bound; exact Hctx ].
  apply has_type_OrB;
    [ apply (has_type_eq_tm sigma);
        [ exact Hs
        | apply has_type_weaken; [apply is_closed_Prod; [exact Hs | reflexivity] | exact Hx]
        | eapply T_Fst; apply T_Var; [exact HctxP | reflexivity] ]
    | eapply T_Snd; apply T_Var; [exact HctxP | reflexivity] ].
Qed.

Lemma tm_ren_MemList : forall sigma xi x ell,
  is_closed sigma = true ->
  tm_ren xi (TmMemList sigma x ell) = TmMemList sigma (tm_ren xi x) (tm_ren xi ell).
Proof.
  intros sigma xi x ell Hs; unfold TmMemList; rewrite tm_ren_ListCata; f_equal.
  rewrite tm_ren_OrB, (tm_ren_eq_tm sigma _ _ _ Hs); cbn [tm_ren up_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro i; reflexivity.
Qed.

Lemma tm_subst_MemList : forall sigma sig x ell,
  is_closed sigma = true ->
  tm_subst sig (TmMemList sigma x ell) = TmMemList sigma (tm_subst sig x) (tm_subst sig ell).
Proof.
  intros sigma sig x ell Hs; unfold TmMemList; rewrite tm_subst_ListCata; f_equal.
  rewrite tm_subst_OrB, (tm_subst_eq_tm sigma _ _ _ Hs); cbn [tm_subst up_tm scons]; f_equal; f_equal.
  exact (up_tm_tm_shift sig x).
Qed.

Lemma memList_nil_nd : forall sigma G Delta x,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  muIPV_nd G Delta (FmEq TyTwo (TmMemList sigma x (TmNil sigma)) TmFalse).
Proof.
  intros sigma G Delta x Hs HDel Hx.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (HctxP : wf_ctx (TyProd sigma TyTwo :: G) = true)
    by (apply wf_ctx_cons; [apply is_closed_Prod; [exact Hs | reflexivity] | exact Hctx]).
  unfold TmMemList; apply list_cata_mu_free_nil_nd;
    [ exact Hs | reflexivity | reflexivity | exact HDel | apply has_type_False; exact Hctx |].
  apply has_type_OrB;
    [ apply (has_type_eq_tm sigma);
        [ exact Hs
        | apply has_type_weaken; [apply is_closed_Prod; [exact Hs | reflexivity] | exact Hx]
        | eapply T_Fst; apply T_Var; [exact HctxP | reflexivity] ]
    | eapply T_Snd; apply T_Var; [exact HctxP | reflexivity] ].
Qed.

Lemma memList_cons_nd : forall sigma G Delta x a ell,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G a sigma ->
  has_type G ell (TyList sigma) ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmMemList sigma x (TmCons sigma a ell))
                (TmOrB (eq_tm sigma x a) (TmMemList sigma x ell))).
Proof.
  intros sigma G Delta x a ell Hs HDel Hx Ha Hell.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (HcP : is_closed (TyProd sigma TyTwo) = true)
    by (apply is_closed_Prod; [exact Hs | reflexivity]).
  assert (HctxP : wf_ctx (TyProd sigma TyTwo :: G) = true)
    by (apply wf_ctx_cons; [exact HcP | exact Hctx]).
  pose proof (list_cata_mu_free_cons_nd G Delta sigma TyTwo TmFalse
    (TmOrB (eq_tm sigma (tm_shift x) (TmFst (TmVar 0))) (TmSnd (TmVar 0))) a ell
    Hs eq_refl eq_refl HDel (has_type_False G Hctx)
    ltac:(apply has_type_OrB;
            [ apply (has_type_eq_tm sigma); [exact Hs | apply has_type_weaken; [exact HcP | exact Hx] | eapply T_Fst; apply T_Var; [exact HctxP | reflexivity]]
            | eapply T_Snd; apply T_Var; [exact HctxP | reflexivity] ])
    Ha Hell) as Hbeta.
  fold (TmMemList sigma x (TmCons sigma a ell)) (TmMemList sigma x ell) in Hbeta.
  unfold tm_subst0 in Hbeta;
    rewrite tm_subst_OrB, (tm_subst_eq_tm sigma _ _ _ Hs), !tm_subst_scons_shift in Hbeta;
    cbn [tm_subst scons] in Hbeta.
  eapply ipv_eq_trans; [exact Hbeta |].
  set (rl := TmMemList sigma x ell).
  assert (Hrl : has_type G rl TyTwo) by (apply has_type_MemList; auto).
  assert (Hfst : muIPV_nd G Delta (FmEq sigma (TmFst (TmPair a rl)) a))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G sigma TyTwo a rl Ha Hrl)]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyTwo (TmSnd (TmPair a rl)) rl))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G sigma TyTwo a rl Ha Hrl)]).
  assert (Hf1 : has_type (sigma :: G)
    (TmOrB (eq_tm sigma (tm_shift x) (TmVar 0)) (tm_shift (TmSnd (TmPair a rl)))) TyTwo)
    by (apply has_type_OrB;
          [ apply (has_type_eq_tm sigma); [exact Hs | apply has_type_weaken; [exact Hs | exact Hx] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]
          | apply has_type_weaken; [exact Hs | eapply T_Snd; apply T_Pair; eauto] ]).
  assert (Hf2 : has_type (TyTwo :: G) (TmOrB (tm_shift (eq_tm sigma x a)) (TmVar 0)) TyTwo)
    by (apply has_type_OrB;
          [ apply has_type_weaken; [reflexivity | apply (has_type_eq_tm sigma); auto]
          | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ]).
  pose proof (ipv_eq_cong G Delta sigma TyTwo _ _ _ Hf1 Hfst) as H1.
  pose proof (ipv_eq_cong G Delta TyTwo TyTwo _ _ _ Hf2 Hsnd) as H2.
  unfold tm_subst0 in H1, H2;
    repeat rewrite tm_subst_OrB in H1; repeat rewrite tm_subst_OrB in H2;
    repeat rewrite (tm_subst_eq_tm sigma _ _ _ Hs) in H1;
    repeat rewrite tm_subst_scons_shift in H1; repeat rewrite tm_subst_scons_shift in H2;
    cbn [tm_subst scons] in H1, H2.
  eapply ipv_eq_trans; [exact H1 | exact H2].
Qed.

Local Opaque TmMemList.
Arguments TmMemList : simpl never.

Lemma orB_false_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmOrB TmFalse b) b).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  exact (ifB_false_nd G Delta TyTwo TmTrue b HDel (has_type_True G Hctx) Hb).
Qed.

Lemma orB_true_l_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmOrB TmTrue b) TmTrue).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  exact (ifB_true_nd G Delta TyTwo TmTrue b HDel (has_type_True G Hctx) Hb).
Qed.

(** [\mathsf{mem\_list}_\sigma(x, \mathsf{app}(\ell_1, \ell_2)) = \mathsf{tt} \;\leftrightarrow\; \mathsf{mem\_list}_\sigma(x, \ell_1) = \mathsf{tt} \lor \mathsf{mem\_list}_\sigma(x, \ell_2) = \mathsf{tt}] *)
Lemma memList_app_eq_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [TyList sigma; TyList sigma; sigma]
    (FmEq TyTwo
      (TmMemList sigma (TmVar 2) (TmApp sigma (TmVar 0) (TmVar 1)))
      (TmOrB (TmMemList sigma (TmVar 2) (TmVar 0))
             (TmMemList sigma (TmVar 2) (TmVar 1)))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  set (G := [TyList sigma; sigma]).
  assert (HctxG : wf_ctx G = true) by (unfold G; repeat (apply wf_ctx_cons; auto); reflexivity).
  set (phi := FmEq TyTwo
                (TmMemList sigma (TmVar 2) (TmApp sigma (TmVar 0) (TmVar 1)))
                (TmOrB (TmMemList sigma (TmVar 2) (TmVar 0))
                       (TmMemList sigma (TmVar 2) (TmVar 1)))).
  assert (HwPhi : wf_fm (TyList sigma :: G) phi).
  { assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hv0 : has_type (TyList sigma :: G) (TmVar 0) (TyList sigma)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hv1 : has_type (TyList sigma :: G) (TmVar 1) (TyList sigma)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hv2 : has_type (TyList sigma :: G) (TmVar 2) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
    apply WF_Eq;
      [ apply has_type_MemList; [exact Hs | exact Hv2 | apply has_type_App; auto]
      | apply has_type_OrB; apply has_type_MemList; auto ]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList sigma) phi)).
  { apply ND_ForallI; [exact HcL | exact HctxG | constructor |].
    rewrite <- (fm_subst0_Var0_up_ren_S phi).
    apply (ipv_list_ind_nd (TyList sigma :: G) [] sigma (TmVar 0) (fm_ren (up_ren S) phi) Hs (Forall_nil _)
             (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl));
      [ apply (wf_fm_ren (TyList sigma :: G) (TyList sigma :: TyList sigma :: G) (up_ren S) phi HwPhi);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
      | apply D0_Eq
      | | ].
    - (* nil *)
      unfold phi, fm_subst0; cbn [fm_ren fm_subst];
        rewrite !tm_ren_OrB, !(tm_ren_MemList sigma _ _ _ Hs), !tm_ren_App;
        rewrite !tm_subst_OrB, !(tm_subst_MemList sigma _ _ _ Hs), !tm_subst_App;
        cbn [tm_ren tm_subst up_ren scons].
      assert (Hx : has_type (TyList sigma :: G) (TmVar 2) sigma) by (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      assert (Hl2 : has_type (TyList sigma :: G) (TmVar 1) (TyList sigma)) by (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (app_nil_nd (TyList sigma :: G) [] sigma (TmVar 1) Hs (Forall_nil _) Hl2) as Hnil_app.
      assert (Hf_m : has_type (TyList sigma :: TyList sigma :: G) (TmMemList sigma (TmVar 3) (TmVar 0)) TyTwo)
        by (apply has_type_MemList; [exact Hs | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity] | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]]).
      pose proof (ipv_eq_cong (TyList sigma :: G) [] (TyList sigma) TyTwo _ _ _ Hf_m Hnil_app) as H1;
        unfold tm_subst0 in H1; repeat rewrite (tm_subst_MemList sigma _ _ _ Hs) in H1; cbn [tm_subst scons] in H1.
      pose proof (memList_nil_nd sigma (TyList sigma :: G) [] (TmVar 2) Hs (Forall_nil _) Hx) as Hmn.
      assert (Hf_o : has_type (TyTwo :: TyList sigma :: G) (TmOrB (TmVar 0) (TmMemList sigma (TmVar 3) (TmVar 2))) TyTwo)
        by (apply has_type_OrB; [apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity] | apply has_type_MemList; [exact Hs | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity] | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]]]).
      pose proof (ipv_eq_cong (TyList sigma :: G) [] TyTwo TyTwo _ _ _ Hf_o (ipv_eq_sym _ _ _ _ _ Hmn)) as H2;
        unfold tm_subst0 in H2; repeat rewrite tm_subst_OrB in H2; repeat rewrite (tm_subst_MemList sigma _ _ _ Hs) in H2;
        cbn [tm_subst scons] in H2.
      pose proof (orB_false_l_nd (TyList sigma :: G) [] (TmMemList sigma (TmVar 2) (TmVar 1))
                    (Forall_nil _) (has_type_MemList sigma _ _ _ Hs Hx Hl2)) as H3.
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact H3 | exact H2]].
    - (* cons a l1 *)
      set (G3 := TyList sigma :: sigma :: TyList sigma :: G).
      assert (Hctx3 : wf_ctx G3 = true) by (unfold G3, G; repeat (apply wf_ctx_cons; auto); reflexivity).
      assert (Hl1 : has_type G3 (TmVar 0) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha  : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hl2 : has_type G3 (TmVar 3) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx  : has_type G3 (TmVar 4) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      unfold phi; cbn [fm_ren fm_subst map];
        rewrite !tm_ren_OrB, !(tm_ren_MemList sigma _ _ _ Hs), !tm_ren_App;
        cbn [tm_ren up_ren];
        rewrite !tm_subst_OrB, !(tm_subst_MemList sigma _ _ _ Hs), !tm_subst_App;
        cbn [tm_subst up_ren scons].
      set (IH := FmEq TyTwo
                   (TmMemList sigma (TmVar 4) (TmApp sigma (TmVar 0) (TmVar 3)))
                   (TmOrB (TmMemList sigma (TmVar 4) (TmVar 0))
                          (TmMemList sigma (TmVar 4) (TmVar 3)))).
      assert (HwIH : wf_fm G3 IH)
        by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_App; auto] | apply has_type_OrB; apply has_type_MemList; auto]).
      set (D := [IH]); assert (HD : Forall (wf_fm G3) D) by (constructor; [exact HwIH | constructor]).
      pose proof (app_cons_nd G3 D sigma (TmVar 1) (TmVar 0) (TmVar 3) Hs HD Ha Hl1 Hl2) as Hac.
      assert (Hf_m : has_type (TyList sigma :: G3) (TmMemList sigma (TmVar 5) (TmVar 0)) TyTwo)
        by (apply has_type_MemList; [exact Hs | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G3 D (TyList sigma) TyTwo _ _ _ Hf_m Hac) as H1;
        unfold tm_subst0 in H1; repeat rewrite (tm_subst_MemList sigma _ _ _ Hs) in H1; cbn [tm_subst scons] in H1.
      pose proof (memList_cons_nd sigma G3 D (TmVar 4) (TmVar 1) (TmApp sigma (TmVar 0) (TmVar 3))
                    Hs HD Hx Ha (has_type_App _ _ _ _ Hs Hl1 Hl2)) as H2.
      assert (Hf_o1 : has_type (TyTwo :: G3) (TmOrB (tm_shift (eq_tm sigma (TmVar 4) (TmVar 1))) (TmVar 0)) TyTwo)
        by (apply has_type_OrB; [apply has_type_weaken; [reflexivity | apply (has_type_eq_tm sigma); auto] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G3 D TyTwo TyTwo _ _ _ Hf_o1 (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 D _ Hctx3 HD (or_introl eq_refl))) as H3;
        unfold tm_subst0 in H3; repeat rewrite tm_subst_OrB in H3; repeat rewrite tm_subst_scons_shift in H3; cbn [tm_subst scons] in H3.
      (* OrB associativity: OrB e (OrB m1 m2) = OrB (OrB e m1) m2 by two_exhaust_nd on e *)
      set (e  := eq_tm sigma (TmVar 4) (TmVar 1)).
      set (m1 := TmMemList sigma (TmVar 4) (TmVar 0)).
      set (m2 := TmMemList sigma (TmVar 4) (TmVar 3)).
      assert (He  : has_type G3 e TyTwo)  by (apply (has_type_eq_tm sigma); auto).
      assert (Hm1 : has_type G3 m1 TyTwo) by (apply has_type_MemList; auto).
      assert (Hm2 : has_type G3 m2 TyTwo) by (apply has_type_MemList; auto).
      assert (Hor_assoc : muIPV_nd G3 D (FmEq TyTwo (TmOrB e (TmOrB m1 m2)) (TmOrB (TmOrB e m1) m2))).
      { eapply ND_OrE; [exact (two_exhaust_nd G3 D e HD He) | |].
        - set (Df := FmEq TyTwo e TmFalse :: D).
          assert (HDf : Forall (wf_fm G3) Df) by (constructor; [apply WF_Eq; [exact He | apply has_type_False; exact Hctx3] | exact HD]).
          assert (HfoL : has_type (TyTwo :: G3) (TmOrB (TmVar 0) (tm_shift (TmOrB m1 m2))) TyTwo)
            by (apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | apply has_type_OrB; auto]]).
          assert (HfoR : has_type (TyTwo :: G3) (TmOrB (TmOrB (TmVar 0) (tm_shift m1)) (tm_shift m2)) TyTwo)
            by (apply has_type_OrB; [apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | exact Hm1]] | apply has_type_weaken; [reflexivity | exact Hm2]]).
          pose proof (ipv_eq_cong G3 Df TyTwo TyTwo _ _ _ HfoL (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 Df _ Hctx3 HDf (or_introl eq_refl))) as HL1.
          pose proof (ipv_eq_cong G3 Df TyTwo TyTwo _ _ _ HfoR (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 Df _ Hctx3 HDf (or_introl eq_refl))) as HR1.
          unfold tm_subst0 in HL1, HR1; repeat rewrite tm_subst_OrB in HL1; repeat rewrite tm_subst_OrB in HR1;
            repeat rewrite tm_subst_scons_shift in HL1; repeat rewrite tm_subst_scons_shift in HR1;
            cbn [tm_subst scons] in HL1, HR1.
          pose proof (orB_false_l_nd G3 Df (TmOrB m1 m2) HDf (has_type_OrB _ _ _ Hm1 Hm2)) as HL2.
          pose proof (orB_false_l_nd G3 Df m1 HDf Hm1) as Hfm1.
          assert (HfoR2 : has_type (TyTwo :: G3) (TmOrB (TmVar 0) (tm_shift m2)) TyTwo)
            by (apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | exact Hm2]]).
          pose proof (ipv_eq_cong G3 Df TyTwo TyTwo _ _ _ HfoR2 Hfm1) as HR2;
            unfold tm_subst0 in HR2; repeat rewrite tm_subst_OrB in HR2; repeat rewrite tm_subst_scons_shift in HR2; cbn [tm_subst scons] in HR2.
          eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | exact HR2]]].
        - set (Dt := FmEq TyTwo e TmTrue :: D).
          assert (HDt : Forall (wf_fm G3) Dt) by (constructor; [apply WF_Eq; [exact He | apply has_type_True; exact Hctx3] | exact HD]).
          assert (HfoL : has_type (TyTwo :: G3) (TmOrB (TmVar 0) (tm_shift (TmOrB m1 m2))) TyTwo)
            by (apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | apply has_type_OrB; auto]]).
          assert (HfoR : has_type (TyTwo :: G3) (TmOrB (TmOrB (TmVar 0) (tm_shift m1)) (tm_shift m2)) TyTwo)
            by (apply has_type_OrB; [apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | exact Hm1]] | apply has_type_weaken; [reflexivity | exact Hm2]]).
          pose proof (ipv_eq_cong G3 Dt TyTwo TyTwo _ _ _ HfoL (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 Dt _ Hctx3 HDt (or_introl eq_refl))) as HL1.
          pose proof (ipv_eq_cong G3 Dt TyTwo TyTwo _ _ _ HfoR (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 Dt _ Hctx3 HDt (or_introl eq_refl))) as HR1.
          unfold tm_subst0 in HL1, HR1; repeat rewrite tm_subst_OrB in HL1; repeat rewrite tm_subst_OrB in HR1;
            repeat rewrite tm_subst_scons_shift in HL1; repeat rewrite tm_subst_scons_shift in HR1;
            cbn [tm_subst scons] in HL1, HR1.
          pose proof (orB_true_l_nd G3 Dt (TmOrB m1 m2) HDt (has_type_OrB _ _ _ Hm1 Hm2)) as HL2.
          pose proof (orB_true_l_nd G3 Dt m1 HDt Hm1) as Htm1.
          assert (HfoR2 : has_type (TyTwo :: G3) (TmOrB (TmVar 0) (tm_shift m2)) TyTwo)
            by (apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | exact Hm2]]).
          pose proof (ipv_eq_cong G3 Dt TyTwo TyTwo _ _ _ HfoR2 Htm1) as HR2;
            unfold tm_subst0 in HR2; repeat rewrite tm_subst_OrB in HR2; repeat rewrite tm_subst_scons_shift in HR2; cbn [tm_subst scons] in HR2.
          pose proof (orB_true_l_nd G3 Dt m2 HDt Hm2) as HR3.
          eapply ipv_eq_trans; [exact HL1 | eapply ipv_eq_trans; [exact HL2 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact HR1 | eapply ipv_eq_trans; [exact HR2 | exact HR3]]]]. }
      pose proof (memList_cons_nd sigma G3 D (TmVar 4) (TmVar 1) (TmVar 0) Hs HD Hx Ha Hl1) as Hmc1;
        fold e m1 in Hmc1.
      assert (Hf_o2 : has_type (TyTwo :: G3) (TmOrB (TmVar 0) (tm_shift m2)) TyTwo)
        by (apply has_type_OrB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; [reflexivity | exact Hm2]]).
      pose proof (ipv_eq_cong G3 D TyTwo TyTwo _ _ _ Hf_o2 (ipv_eq_sym _ _ _ _ _ Hmc1)) as H4;
        unfold tm_subst0 in H4; repeat rewrite tm_subst_OrB in H4; repeat rewrite tm_subst_scons_shift in H4; cbn [tm_subst scons] in H4.
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | eapply ipv_eq_trans; [exact H3 | eapply ipv_eq_trans; [exact Hor_assoc | exact H4]]]]. }
  pose proof (ND_Weak _ _ G [] (TyList sigma) _ HcL Hall) as Hall1.
  change (fm_shift (FmForall (TyList sigma) phi)) with (FmForall (TyList sigma) (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma memList_app_eq_nd : forall sigma G Delta x l1 l2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G l1 (TyList sigma) ->
  has_type G l2 (TyList sigma) ->
  muIPV_nd G Delta
    (FmEq TyTwo (TmMemList sigma x (TmApp sigma l1 l2))
                (TmOrB (TmMemList sigma x l1) (TmMemList sigma x l2))).
Proof.
  intros sigma G Delta x l1 l2 Hs HDel Hx Hl1 Hl2.
  pose proof (ipv_inst3 G Delta (TyList sigma) (TyList sigma) sigma l1 l2 x _
                HDel Hl1 Hl2 Hx (memList_app_eq_prv sigma Hs)) as H.
  cbn [fm_subst] in H;
    rewrite !(tm_subst_MemList sigma _ _ _ Hs), tm_subst_App, tm_subst_OrB, !(tm_subst_MemList sigma _ _ _ Hs) in H;
    cbn [tm_subst scons] in H; exact H.
Qed.

Lemma memList_app_iff_nd : forall sigma G Delta x l1 l2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G l1 (TyList sigma) ->
  has_type G l2 (TyList sigma) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList sigma x (TmApp sigma l1 l2)) TmTrue)
           (FmOr (FmEq TyTwo (TmMemList sigma x l1) TmTrue)
                 (FmEq TyTwo (TmMemList sigma x l2) TmTrue))).
Proof.
  intros sigma G Delta x l1 l2 Hs HDel Hx Hl1 Hl2.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  pose proof (memList_app_eq_nd sigma G Delta x l1 l2 Hs HDel Hx Hl1 Hl2) as Heq.
  pose proof (orB_true_iff_nd G Delta (TmMemList sigma x l1) (TmMemList sigma x l2) HDel
                (has_type_MemList sigma _ _ _ Hs Hx Hl1)
                (has_type_MemList sigma _ _ _ Hs Hx Hl2)) as Hor.
  assert (HwL : wf_fm G (FmEq TyTwo (TmMemList sigma x (TmApp sigma l1 l2)) TmTrue))
    by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_App; auto] | apply has_type_True; exact Hctx]).
  assert (HwR : wf_fm G (FmOr (FmEq TyTwo (TmMemList sigma x l1) TmTrue) (FmEq TyTwo (TmMemList sigma x l2) TmTrue)))
    by (apply WF_Or; (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx])).
  apply ND_AndI.
  - apply ND_ImpI; [exact HwL |].
    assert (HD1 : Forall (wf_fm G) (FmEq TyTwo (TmMemList sigma x (TmApp sigma l1 l2)) TmTrue :: Delta)) by (constructor; auto).
    eapply (nd_iff_l _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwL Hor)).
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym; apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwL | exact Heq]
      | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
  - apply ND_ImpI; [exact HwR |].
    assert (HD1 : Forall (wf_fm G) (FmOr (FmEq TyTwo (TmMemList sigma x l1) TmTrue) (FmEq TyTwo (TmMemList sigma x l2) TmTrue) :: Delta)) by (constructor; auto).
    eapply ipv_eq_trans;
      [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwR | exact Heq]
      | eapply (nd_iff_r _ _ _ _ _ _ (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ _ _ HwR Hor));
        apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] ].
Qed.

(** [\mathsf{mem\_list}_\sigma(x, \ell) = \mathsf{tt} \;\longrightarrow\; x \sqsubseteq_{\sigma, \sigma^*} \ell] in [\mu\mathsf{IPV}]. *)
Lemma memList_implies_sub_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [TyList sigma; sigma]
    (FmImp (FmEq TyTwo (TmMemList sigma (TmVar 1) (TmVar 0)) TmTrue)
           (FmSub sigma (TyList sigma) (TmVar 1) (TmVar 0))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  set (G := [sigma]).
  assert (HctxG : wf_ctx G = true) by (unfold G; apply wf_ctx_cons; auto).
  set (phi := FmImp (FmEq TyTwo (TmMemList sigma (TmVar 1) (TmVar 0)) TmTrue)
                    (FmSub sigma (TyList sigma) (TmVar 1) (TmVar 0))).
  assert (HwPhi : wf_fm (TyList sigma :: G) phi).
  { assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Imp;
      [ apply WF_Eq; [apply has_type_MemList; [exact Hs | apply T_Var; [exact Hctx1 | reflexivity] | apply T_Var; [exact Hctx1 | reflexivity]] | apply has_type_True; exact Hctx1]
      | apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | apply T_Var; [exact Hctx1 | reflexivity]] ]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList sigma) phi)).
  { apply ND_ForallI; [exact HcL | exact HctxG | constructor |].
    rewrite <- (fm_subst0_Var0_up_ren_S phi).
    apply (ipv_list_ind_nd (TyList sigma :: G) [] sigma (TmVar 0) (fm_ren (up_ren S) phi) Hs (Forall_nil _)
             (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl));
      [ apply (wf_fm_ren (TyList sigma :: G) (TyList sigma :: TyList sigma :: G) (up_ren S) phi HwPhi);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
      | apply D0_Imp; [apply D0_Eq | apply D0_Sub]
      | | ].
    - (* nil *)
      unfold phi, fm_subst0; cbn [fm_ren fm_subst];
        rewrite !(tm_ren_MemList sigma _ _ _ Hs); cbn [tm_ren up_ren];
        rewrite !(tm_subst_MemList sigma _ _ _ Hs); cbn [tm_subst scons TmTrue].
      assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
      assert (Hx : has_type (TyList sigma :: G) (TmVar 1) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (HwM : wf_fm (TyList sigma :: G) (FmEq TyTwo (TmMemList sigma (TmVar 1) (TmNil sigma)) TmTrue))
        by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx1]).
      apply ND_ImpI; [exact HwM |].
      set (D := [FmEq TyTwo (TmMemList sigma (TmVar 1) (TmNil sigma)) TmTrue]).
      assert (HD : Forall (wf_fm (TyList sigma :: G)) D) by (constructor; [exact HwM | constructor]).
      apply ND_BotE; [apply WF_Sub; [exact Hx | apply has_type_Nil; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx1 | exact HD] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, memList_nil_nd; [exact Hs | exact HD | exact Hx]
        | apply ND_Hyp; [exact Hctx1 | exact HD | left; reflexivity] ].
    - (* cons a l *)
      set (G3 := TyList sigma :: sigma :: TyList sigma :: G).
      assert (Hctx3 : wf_ctx G3 = true) by (unfold G3, G; repeat (apply wf_ctx_cons; auto); reflexivity).
      assert (Hl : has_type G3 (TmVar 0) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx : has_type G3 (TmVar 3) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      unfold phi; cbn [fm_ren fm_subst map];
        rewrite !(tm_ren_MemList sigma _ _ _ Hs); cbn [tm_ren up_ren];
        rewrite !(tm_subst_MemList sigma _ _ _ Hs); cbn [tm_subst up_ren scons TmTrue].
      set (IH := FmImp (FmEq TyTwo (TmMemList sigma (TmVar 3) (TmVar 0)) TmTrue)
                       (FmSub sigma (TyList sigma) (TmVar 3) (TmVar 0))).
      assert (HwIH : wf_fm G3 IH)
        by (apply WF_Imp; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx3] | apply WF_Sub; auto]).
      assert (HwM : wf_fm G3 (FmEq TyTwo (TmMemList sigma (TmVar 3) (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue))
        by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Cons; auto] | apply has_type_True; exact Hctx3]).
      apply ND_ImpI; [exact HwM |].
      set (D := [FmEq TyTwo (TmMemList sigma (TmVar 3) (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue; IH]).
      assert (HD : Forall (wf_fm G3) D) by (constructor; [exact HwM | constructor; [exact HwIH | constructor]]).
      assert (Hor : muIPV_nd G3 D
        (FmOr (FmEq TyTwo (eq_tm sigma (TmVar 3) (TmVar 1)) TmTrue)
              (FmEq TyTwo (TmMemList sigma (TmVar 3) (TmVar 0)) TmTrue))).
      { eapply (nd_iff_l _ _ _ _ _ _
                  (orB_true_iff_nd G3 D _ _ HD
                    (has_type_eq_tm sigma G3 _ _ Hs Hx Ha)
                    (has_type_MemList sigma G3 _ _ Hs Hx Hl))).
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, memList_cons_nd; [exact Hs | exact HD | exact Hx | exact Ha | exact Hl]
          | apply ND_Hyp; [exact Hctx3 | exact HD | left; reflexivity] ]. }
      eapply ND_OrE; [exact Hor | |].
      + set (Da := FmEq TyTwo (eq_tm sigma (TmVar 3) (TmVar 1)) TmTrue :: D).
        assert (HDa : Forall (wf_fm G3) Da)
          by (constructor; [apply WF_Eq; [apply (has_type_eq_tm sigma); auto | apply has_type_True; exact Hctx3] | exact HD]).
        pose proof (nd_iff_l _ _ _ _ _ _
                      (lemma_5_1_a_eq_iff_nd sigma G3 Da (TmVar 3) (TmVar 1) Hs HDa Hx Ha)
                      (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 Da _ Hctx3 HDa (or_introl eq_refl))) as Hxa.
        eapply ipv_sub_eq_l;
          [ apply ipv_eq_sym; exact Hxa
          | exact (hd_sub_cons_nd G3 Da sigma (TmVar 1) (TmVar 0) HDa Ha Hl) ].
      + set (Dl := FmEq TyTwo (TmMemList sigma (TmVar 3) (TmVar 0)) TmTrue :: D).
        assert (HDl : Forall (wf_fm G3) Dl)
          by (constructor; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; exact Hctx3] | exact HD]).
        assert (Hx_l : muIPV_nd G3 Dl (FmSub sigma (TyList sigma) (TmVar 3) (TmVar 0)))
          by (eapply ND_ImpE;
                [ apply ND_Hyp; [exact Hctx3 | exact HDl | right; right; left; reflexivity]
                | apply ND_Hyp; [exact Hctx3 | exact HDl | left; reflexivity] ]).
        eapply ipv_sub_trans; [exact Hx_l | exact (tl_sub_cons_nd G3 Dl sigma (TmVar 1) (TmVar 0) HDl Ha Hl)]. }
  pose proof (ND_Weak _ _ G [] (TyList sigma) _ HcL Hall) as Hall1.
  change (fm_shift (FmForall (TyList sigma) phi)) with (FmForall (TyList sigma) (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma memList_implies_sub_nd : forall sigma G Delta x ell,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G ell (TyList sigma) ->
  muIPV_nd G Delta (FmEq TyTwo (TmMemList sigma x ell) TmTrue) ->
  muIPV_nd G Delta (FmSub sigma (TyList sigma) x ell).
Proof.
  intros sigma G Delta x ell Hs HDel Hx Hell Hm.
  pose proof (ipv_inst2 G Delta (TyList sigma) sigma ell x _ HDel Hell Hx
                (memList_implies_sub_prv sigma Hs)) as H.
  cbn [fm_subst] in H; rewrite (tm_subst_MemList sigma _ _ _ Hs) in H; cbn [tm_subst scons TmTrue] in H.
  exact (ND_ImpE _ _ _ _ _ _ H Hm).
Qed.

(** ** List Length Additivity and List Norm Bound from Length in [\mu\mathsf{IPV}] *)

Local Opaque TmListLen TmApp nat_tally.
Arguments TmListLen : simpl never.
Arguments TmApp : simpl never.
Arguments nat_tally : simpl never.

Lemma list_len_app_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [TyList sigma; TyList sigma]
    (FmEq TyN1 (TmListLen sigma (TmApp sigma (TmVar 0) (TmVar 1)))
               (TmAdd (TmListLen sigma (TmVar 0)) (TmListLen sigma (TmVar 1)))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  set (G := [TyList sigma]).
  assert (HctxG : wf_ctx G = true) by (unfold G; apply wf_ctx_cons; auto).
  set (phi := FmEq TyN1
                (TmListLen sigma (TmApp sigma (TmVar 0) (TmVar 1)))
                (TmAdd (TmListLen sigma (TmVar 0)) (TmListLen sigma (TmVar 1)))).
  assert (HwPhi : wf_fm (TyList sigma :: G) phi).
  { assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Eq;
      [ apply has_type_ListLen, has_type_App; [exact Hs | apply T_Var; [exact Hctx1 | reflexivity] | apply T_Var; [exact Hctx1 | reflexivity]]
      | apply T_Add; apply has_type_ListLen, T_Var; [exact Hctx1 | reflexivity | exact Hctx1 | reflexivity] ]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList sigma) phi)).
  { apply ND_ForallI; [exact HcL | exact HctxG | constructor |].
    rewrite <- (fm_subst0_Var0_up_ren_S phi).
    apply (ipv_list_ind_nd (TyList sigma :: G) [] sigma (TmVar 0) (fm_ren (up_ren S) phi) Hs (Forall_nil _)
             (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl));
      [ apply (wf_fm_ren (TyList sigma :: G) (TyList sigma :: TyList sigma :: G) (up_ren S) phi HwPhi);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
      | apply D0_Eq
      | | ].
    - (* nil *)
      unfold phi, fm_subst0; cbn [fm_ren fm_subst tm_ren tm_subst];
        rewrite !tm_ren_ListLen, !tm_ren_App; cbn [tm_ren tm_subst up_ren];
        rewrite !tm_subst_ListLen, !tm_subst_App; cbn [tm_ren tm_subst up_ren scons].
      assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
      assert (Hl2 : has_type (TyList sigma :: G) (TmVar 1) (TyList sigma)) by (apply T_Var; [exact Hctx1 | reflexivity]).
      pose proof (app_nil_nd (TyList sigma :: G) [] sigma (TmVar 1) Hs (Forall_nil _) Hl2) as Ha0.
      assert (Hf_l : has_type (TyList sigma :: TyList sigma :: G) (TmListLen sigma (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]).
      pose proof (ipv_eq_cong (TyList sigma :: G) [] (TyList sigma) TyN1 _ _ _ Hf_l Ha0) as H1;
        unfold tm_subst0 in H1; repeat rewrite tm_subst_ListLen in H1; cbn [tm_subst scons] in H1.
      pose proof (list_len_nil_nd (TyList sigma :: G) [] sigma Hs Hctx1 (Forall_nil _)) as Hln.
      pose proof (ipv_add_cong_nd (TyList sigma :: G) [] _ _ (TmListLen sigma (TmVar 1)) (TmListLen sigma (TmVar 1))
                    Hln (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ (Forall_nil _) (has_type_ListLen _ _ _ Hl2))) as H2.
      pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) (TyList sigma :: G) [] _ (Forall_nil _)
                    (Ax_N1_AddZero Intuitionistic (TyList sigma :: G) (TmListLen sigma (TmVar 1)) (has_type_ListLen _ _ _ Hl2))) as H3.
      eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; eapply ipv_eq_trans; [exact H2 | exact H3]].
    - (* cons a l1 *)
      set (G3 := TyList sigma :: sigma :: TyList sigma :: G).
      assert (Hctx3 : wf_ctx G3 = true) by (unfold G3, G; repeat (apply wf_ctx_cons; auto); reflexivity).
      assert (Hl1 : has_type G3 (TmVar 0) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha  : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hl2 : has_type G3 (TmVar 3) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      unfold phi; cbn [fm_ren fm_subst tm_ren tm_subst map];
        rewrite !tm_ren_ListLen, !tm_ren_App; cbn [tm_ren tm_subst up_ren];
        rewrite !tm_subst_ListLen, !tm_subst_App; cbn [tm_subst up_ren scons].
      set (IH := FmEq TyN1 (TmListLen sigma (TmApp sigma (TmVar 0) (TmVar 3)))
                           (TmAdd (TmListLen sigma (TmVar 0)) (TmListLen sigma (TmVar 3)))).
      assert (HwIH : wf_fm G3 IH)
        by (apply WF_Eq; [apply has_type_ListLen, has_type_App; auto | apply T_Add; apply has_type_ListLen; auto]).
      set (D := [IH]); assert (HD : Forall (wf_fm G3) D) by (constructor; [exact HwIH | constructor]).
      pose proof (app_cons_nd G3 D sigma (TmVar 1) (TmVar 0) (TmVar 3) Hs HD Ha Hl1 Hl2) as Hac.
      assert (Hf_l : has_type (TyList sigma :: G3) (TmListLen sigma (TmVar 0)) TyN1)
        by (apply has_type_ListLen, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G3 D (TyList sigma) TyN1 _ _ _ Hf_l Hac) as H1;
        unfold tm_subst0 in H1; repeat rewrite tm_subst_ListLen in H1; cbn [tm_subst scons] in H1.
      pose proof (list_len_cons_nd G3 D sigma (TmVar 1) (TmApp sigma (TmVar 0) (TmVar 3))
                    HD Ha (has_type_App _ _ _ _ Hs Hl1 Hl2)) as H2.
      pose proof (ipv_succ_cong_nd G3 D _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G3 D _ Hctx3 HD (or_introl eq_refl))) as H3.
      pose proof (ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G3 D _ HD
                    (Ax_N1_AddSucc Intuitionistic G3 (TmListLen sigma (TmVar 0)) (TmListLen sigma (TmVar 3))
                       (has_type_ListLen _ _ _ Hl1) (has_type_ListLen _ _ _ Hl2))) as H4.
      pose proof (list_len_cons_nd G3 D sigma (TmVar 1) (TmVar 0) HD Ha Hl1) as Hlc1.
      pose proof (ipv_add_cong_nd G3 D _ _ (TmListLen sigma (TmVar 3)) (TmListLen sigma (TmVar 3))
                    (ipv_eq_sym _ _ _ _ _ Hlc1)
                    (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD (has_type_ListLen _ _ _ Hl2))) as H5.
      eapply ipv_eq_trans; [exact H1 | eapply ipv_eq_trans; [exact H2 | eapply ipv_eq_trans; [exact H3 | eapply ipv_eq_trans; [apply ipv_eq_sym; exact H4 | exact H5]]]]. }
  pose proof (ND_Weak _ _ G [] (TyList sigma) _ HcL Hall) as Hall1.
  change (fm_shift (FmForall (TyList sigma) phi)) with (FmForall (TyList sigma) (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma list_len_app_nd : forall sigma G Delta l1 l2,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G l1 (TyList sigma) ->
  has_type G l2 (TyList sigma) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmListLen sigma (TmApp sigma l1 l2))
               (TmAdd (TmListLen sigma l1) (TmListLen sigma l2))).
Proof.
  intros sigma G Delta l1 l2 Hs HDel Hl1 Hl2.
  pose proof (ipv_inst2 G Delta (TyList sigma) (TyList sigma) l1 l2 _ HDel Hl1 Hl2
                (list_len_app_prv sigma Hs)) as H.
  cbn [fm_subst tm_subst] in H; rewrite !tm_subst_ListLen, tm_subst_App in H; cbn [tm_subst scons] in H; exact H.
Qed.

Lemma norm_Nil_3_nd : forall sigma G Delta,
  is_closed sigma = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil sigma)) (nat_tally 3)).
Proof.
  intros sigma G Delta Hs Hctx HDel.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  pose proof (is_closed_Prod sigma (TyList sigma) Hs HcL) as HcP.
  assert (Hu : has_type G TmUnit TyOne) by (apply T_Unit; exact Hctx).
  assert (Hinl : has_type G (TmInl TyOne (TyProd sigma (TyList sigma)) TmUnit) (unfold_mu (FList sigma)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | exact Hu]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil sigma)) (TmSucc (TmNorm (TmInl TyOne (TyProd sigma (TyList sigma)) TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G (FList sigma) _ HcL Hinl)]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInl TyOne (TyProd sigma (TyList sigma)) TmUnit)) (TmSucc (TmNorm TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne (TyProd sigma (TyList sigma)) TmUnit HcP Hu)]).
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (nat_tally 1)))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Unit Intuitionistic G Hctx)]).
  eapply ipv_eq_trans;
    [ exact H1
    | change (nat_tally 3) with (TmSucc (TmSucc (nat_tally 1)));
      apply ipv_succ_cong_nd; eapply ipv_eq_trans; [exact H2 | apply ipv_succ_cong_nd; exact H3] ].
Qed.

(** Key list norm bound:
    [\big(\forall x^\sigma \sqsubseteq_{\sigma,\sigma^*} \ell.\; \|x\|_\sigma \sqsubseteq N\big) \;\longrightarrow\; \|\ell\|_{\sigma^*} \sqsubseteq \underline{3} \oplus \big(\mathsf{len}(\ell) \otimes (\underline{3} \oplus N)\big)] *)
Lemma list_norm_bound_from_len_prv : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [TyList sigma; TyN1]
    (FmImp
      (FmBForallSub sigma (TyList sigma) (TmVar 0)
        (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      (FmSub TyN1 TyN1
        (TmNorm (TmVar 0))
        (TmAdd (nat_tally 3)
               (TmMul (TmListLen sigma (TmVar 0))
                      (TmAdd (nat_tally 3) (TmVar 1)))))).
Proof.
  intros sigma Hs; apply ipv_to_prv.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  set (G := [TyN1]).
  assert (HctxG : wf_ctx G = true) by reflexivity.
  set (phi :=
    FmImp
      (FmBForallSub sigma (TyList sigma) (TmVar 0)
        (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))
      (FmSub TyN1 TyN1
        (TmNorm (TmVar 0))
        (TmAdd (nat_tally 3)
               (TmMul (TmListLen sigma (TmVar 0))
                      (TmAdd (nat_tally 3) (TmVar 1)))))).
  assert (HwPhi : wf_fm (TyList sigma :: G) phi).
  { assert (Hctx1 : wf_ctx (TyList sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hctx2 : wf_ctx (sigma :: TyList sigma :: G) = true) by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp.
    - eapply wf_fm_BForallSub; [exact Hs | apply T_Var; [exact Hctx1 | reflexivity] |].
      apply WF_Sub; [eapply T_Norm; apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity]].
    - apply WF_Sub;
        [ eapply T_Norm; apply T_Var; [exact Hctx1 | reflexivity]
        | apply T_Add; [apply has_type_nat_tally; exact Hctx1 | apply T_Mul; [apply has_type_ListLen, T_Var; [exact Hctx1 | reflexivity] | apply T_Add; [apply has_type_nat_tally; exact Hctx1 | apply T_Var; [exact Hctx1 | reflexivity]]]] ]. }
  assert (Hall : muIPV_nd G [] (FmForall (TyList sigma) phi)).
  { apply ND_ForallI; [exact HcL | exact HctxG | constructor |].
    rewrite <- (fm_subst0_Var0_up_ren_S phi).
    apply (ipv_list_ind_nd (TyList sigma :: G) [] sigma (TmVar 0) (fm_ren (up_ren S) phi) Hs (Forall_nil _)
             (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl));
      [ apply (wf_fm_ren (TyList sigma :: G) (TyList sigma :: TyList sigma :: G) (up_ren S) phi HwPhi);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
      | apply is_Delta0_ren, D0_Imp; [apply D0_BForallSub, D0_Sub | apply D0_Sub]
      | | ].
    - (* nil *)
      unfold phi, fm_subst0; cbn [fm_ren]; rewrite fm_ren_BForallSub; cbn [fm_ren tm_ren];
        rewrite !tm_ren_ListLen, !tm_ren_nat_tally; cbn [tm_ren up_ren];
        cbn [fm_subst]; rewrite fm_subst_BForallSub; cbn [fm_subst tm_subst];
        rewrite !tm_subst_ListLen, !tm_subst_nat_tally; cbn [tm_subst up_tm scons].
      set (G1 := TyList sigma :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (unfold G1, G; repeat (apply wf_ctx_cons; auto)).
      assert (HN : has_type G1 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (HwPrem : wf_fm G1 (FmBForallSub sigma (TyList sigma) (TmNil sigma) (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2)))).
      { eapply wf_fm_BForallSub; [exact Hs | apply has_type_Nil; auto |].
        apply WF_Sub; [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]. }
      apply ND_ImpI; [exact HwPrem |].
      set (D := [FmBForallSub sigma (TyList sigma) (TmNil sigma) (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 2))]).
      assert (HD : Forall (wf_fm G1) D) by (constructor; [exact HwPrem | constructor]).
      pose proof (norm_Nil_3_nd sigma G1 D Hs Hctx1 HD) as Hnn.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnn |].
      pose proof (ipv_inst2 G1 D TyN1 TyN1 (nat_tally 3)
                    (TmMul (TmListLen sigma (TmNil sigma)) (TmAdd (nat_tally 3) (TmVar 1))) _ HD
                    (has_type_nat_tally 3 G1 Hctx1)
                    (T_Mul _ _ _ (has_type_ListLen _ _ _ (has_type_Nil _ _ Hs Hctx1))
                                 (T_Add _ _ _ (has_type_nat_tally 3 G1 Hctx1) HN))
                    le_add_r_prv) as Hle.
      cbn [fm_subst tm_subst scons] in Hle; exact Hle.
    - (* cons a l *)
      set (G3 := TyList sigma :: sigma :: TyList sigma :: G).
      assert (Hctx3 : wf_ctx G3 = true) by (unfold G3, G; repeat (apply wf_ctx_cons; auto)).
      assert (Hl : has_type G3 (TmVar 0) (TyList sigma)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha : has_type G3 (TmVar 1) sigma) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (HN : has_type G3 (TmVar 3) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      unfold phi; cbn [fm_ren map]; rewrite !fm_ren_BForallSub; cbn [fm_ren tm_ren];
        rewrite !tm_ren_ListLen, !tm_ren_nat_tally; cbn [tm_ren up_ren];
        cbn [fm_subst]; rewrite !fm_subst_BForallSub; cbn [fm_subst tm_subst];
        rewrite !tm_subst_ListLen, !tm_subst_nat_tally; cbn [tm_subst up_ren up_tm scons].
      set (P_l := FmBForallSub sigma (TyList sigma) (TmVar 0) (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 4))).
      set (C_l := FmSub TyN1 TyN1 (TmNorm (TmVar 0))
                    (TmAdd (nat_tally 3) (TmMul (TmListLen sigma (TmVar 0)) (TmAdd (nat_tally 3) (TmVar 3))))).
      set (IH := FmImp P_l C_l).
      set (P_al := FmBForallSub sigma (TyList sigma) (TmCons sigma (TmVar 1) (TmVar 0))
                     (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 4))).
      assert (HwPl : wf_fm G3 P_l)
        by (eapply wf_fm_BForallSub; [exact Hs | exact Hl | apply WF_Sub; [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      assert (HwCl : wf_fm G3 C_l)
        by (apply WF_Sub; [eapply T_Norm; exact Hl | apply T_Add; [apply has_type_nat_tally; exact Hctx3 | apply T_Mul; [apply has_type_ListLen; auto | apply T_Add; [apply has_type_nat_tally; exact Hctx3 | exact HN]]]]).
      assert (HwPal : wf_fm G3 P_al)
        by (eapply wf_fm_BForallSub; [exact Hs | apply has_type_Cons; auto | apply WF_Sub; [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      apply ND_ImpI; [exact HwPal |].
      set (D := [P_al; IH]); assert (HD : Forall (wf_fm G3) D) by (constructor; [exact HwPal | constructor; [apply WF_Imp; auto | constructor]]).
      assert (HPal_h : muIPV_nd G3 D P_al) by (apply ND_Hyp; [exact Hctx3 | exact HD | left; reflexivity]).
      (* 1. ||a|| <= N *)
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D sigma (TyList sigma) (TmVar 1) (TmCons sigma (TmVar 1) (TmVar 0))
                    (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 4))
                    Ha (has_type_Cons _ _ _ _ Ha Hl) HPal_h
                    (hd_sub_cons_nd G3 D sigma (TmVar 1) (TmVar 0) HD Ha Hl)) as Ha_le_N;
        unfold fm_subst0 in Ha_le_N; cbn [fm_subst tm_subst scons] in Ha_le_N.
      (* 2. P_l holds via x <= l <= a :: l *)
      assert (HPl_d : muIPV_nd G3 D P_l).
      { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hs | exact Hl | exact HD |].
        set (G4 := sigma :: G3).
        assert (Hctx4 : wf_ctx G4 = true) by (apply wf_ctx_cons; auto).
        set (D4 := FmSub sigma (TyList sigma) (TmVar 0) (TmVar 1) :: map fm_shift D).
        assert (Hx0 : has_type G4 (TmVar 0) sigma) by (apply T_Var; [exact Hctx4 | reflexivity]).
        assert (Hl0 : has_type G4 (TmVar 1) (TyList sigma)) by (apply T_Var; [exact Hctx4 | reflexivity]).
        assert (Ha0 : has_type G4 (TmVar 2) sigma) by (apply T_Var; [exact Hctx4 | reflexivity]).
        assert (HD4 : Forall (wf_fm G4) D4)
          by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [exact Hs | exact HD]]).
        assert (Hx_al : muIPV_nd G4 D4 (FmSub sigma (TyList sigma) (TmVar 0) (TmCons sigma (TmVar 2) (TmVar 1))))
          by (eapply ipv_sub_trans;
                [ apply ND_Hyp; [exact Hctx4 | exact HD4 | left; reflexivity]
                | exact (tl_sub_cons_nd G4 D4 sigma (TmVar 2) (TmVar 1) HD4 Ha0 Hl0) ]).
        assert (HPal4 : muIPV_nd G4 D4
          (FmBForallSub sigma (TyList sigma) (TmCons sigma (TmVar 2) (TmVar 1))
            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmVar 5)))).
        { assert (Hp0 : muIPV_nd G4 D4 (fm_shift P_al))
            by (apply ND_Hyp; [exact Hctx4 | exact HD4 | right; left; reflexivity]).
          unfold P_al, fm_shift in Hp0; rewrite fm_ren_BForallSub in Hp0; cbn [fm_ren tm_ren up_ren] in Hp0; exact Hp0. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G4 D4 sigma (TyList sigma) (TmVar 0) (TmCons sigma (TmVar 2) (TmVar 1)) _
                      Hx0 (has_type_Cons _ _ _ _ Ha0 Hl0) HPal4 Hx_al) as Hx_N.
        unfold fm_subst0 in Hx_N; cbn [fm_subst tm_subst scons] in Hx_N; exact Hx_N. }
      assert (HCl_d : muIPV_nd G3 D C_l)
        by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx3 | exact HD | right; left; reflexivity] | exact HPl_d]).
      (* 3. Combine ||a :: l|| = 3 + (||a|| + ||l||) <= 3 + len(a :: l) * (3 + N) *)
      set (K3 := nat_tally 3); set (M := TmAdd K3 (TmVar 3)); set (L := TmListLen sigma (TmVar 0)).
      assert (HK3 : has_type G3 K3 TyN1) by (apply has_type_nat_tally; exact Hctx3).
      assert (HM  : has_type G3 M TyN1)  by (apply T_Add; auto).
      assert (HL  : has_type G3 L TyN1)  by (apply has_type_ListLen; auto).
      pose proof (norm_Cons_eq_nd G3 D sigma (TmVar 1) (TmVar 0) HD Ha Hl) as Hnc.
      pose proof (add_3_l_eq_nd G3 D (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))) HD
                    (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hl))) as H3_eq.
      (* ||a :: l|| = 3 + (||a|| + ||l||) *)
      assert (Hnal : muIPV_nd G3 D
        (FmEq TyN1 (TmNorm (TmCons sigma (TmVar 1) (TmVar 0)))
                   (TmAdd K3 (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))
        by (eapply ipv_eq_trans; [exact Hnc | apply ipv_eq_sym; exact H3_eq]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnal |].
      (* Rewrite RHS: 3 + len(a :: l) * M = 3 + ((L * M) + M) = 3 + (M + L * M) ... *)
      pose proof (list_len_cons_nd G3 D sigma (TmVar 1) (TmVar 0) HD Ha Hl) as Hlc; fold L in Hlc.
      pose proof (ipv_mul_cong_nd G3 D _ _ M M Hlc (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD HM)) as Hml1.
      assert (HsuccL_M : muIPV_nd G3 D (FmEq TyN1 (TmMul (TmSucc L) M) (TmAdd M (TmMul L M))))
        by (apply ND_Ax; [exact HD | exact (Ax_N1_MulSucc Intuitionistic G3 L M HL HM)]).
      pose proof (ipv_add_cong_nd G3 D K3 K3 _ _
                    (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD HK3)
                    (ipv_eq_trans _ _ _ _ _ _ Hml1 HsuccL_M)) as Hrhs1.
      (* Now 3 + (M + L*M) = M + (3 + L*M) via associativity & commutativity! *)
      assert (Hswap : muIPV_nd G3 D
        (FmEq TyN1 (TmAdd K3 (TmAdd M (TmMul L M)))
                   (TmAdd (TmAdd K3 (TmVar 3)) (TmAdd K3 (TmMul L M))))).
      { pose proof (ipv_inst3 G3 D TyN1 TyN1 TyN1 K3 M (TmMul L M) _ HD HK3 HM (T_Mul _ _ _ HL HM) add_assoc_prv) as Ha1;
          cbn [fm_subst tm_subst scons] in Ha1.
        pose proof (ipv_inst2 G3 D TyN1 TyN1 K3 M _ HD HK3 HM add_comm_prv) as Hcm;
          cbn [fm_subst tm_subst scons] in Hcm.
        pose proof (ipv_add_cong_nd G3 D _ _ (TmMul L M) (TmMul L M) Hcm
                      (ND_EqI Intuitionistic (muPV_axiom Intuitionistic) _ _ _ _ HD (T_Mul _ _ _ HL HM))) as Ha2.
        pose proof (ipv_inst3 G3 D TyN1 TyN1 TyN1 M K3 (TmMul L M) _ HD HM HK3 (T_Mul _ _ _ HL HM) add_assoc_prv) as Ha3;
          cbn [fm_subst tm_subst scons] in Ha3.
        eapply ipv_eq_trans; [apply ipv_eq_sym; exact Ha1 | eapply ipv_eq_trans; [exact Ha2 | exact Ha3]]. }
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hrhs1 | exact Hswap] |].
      (* Also 3 + (||a|| + ||l||) = (3 + ||a||) + ||l|| by add_assoc_prv *)
      pose proof (ipv_inst3 G3 D TyN1 TyN1 TyN1 K3 (TmNorm (TmVar 1)) (TmNorm (TmVar 0)) _ HD
                    HK3 (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hl) add_assoc_prv) as Hal_assoc;
        cbn [fm_subst tm_subst scons] in Hal_assoc.
      eapply ipv_sub_eq_l; [exact Hal_assoc |].
      apply ipv_add_le_mono_nd.
      + apply ipv_add_le_mono_nd;
          [ apply sub_refl_nd; [reflexivity | exact HD | exact HK3]
          | exact Ha_le_N ].
      + exact HCl_d. }
  pose proof (ND_Weak _ _ G [] (TyList sigma) _ HcL Hall) as Hall1.
  change (fm_shift (FmForall (TyList sigma) phi)) with (FmForall (TyList sigma) (fm_ren (up_ren S) phi)) in Hall1.
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0)
                (T_Var (TyList sigma :: G) 0 (TyList sigma) ltac:(apply wf_ctx_cons; auto) eq_refl) Hall1) as Hinst.
  rewrite fm_subst0_Var0_up_ren_S in Hinst; exact Hinst.
Qed.

Lemma list_norm_bound_from_len_nd : forall sigma G Delta ell N,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList sigma) ->
  has_type G N TyN1 ->
  muIPV_nd G Delta
    (FmBForallSub sigma (TyList sigma) ell
      (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (tm_shift N))) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm ell)
      (TmAdd (nat_tally 3)
             (TmMul (TmListLen sigma ell)
                    (TmAdd (nat_tally 3) N)))).
Proof.
  intros sigma G Delta ell N Hs HDel Hell HN Hsub.
  pose proof (ipv_inst2 G Delta (TyList sigma) TyN1 ell N _ HDel Hell HN
                (list_norm_bound_from_len_prv sigma Hs)) as H.
  cbn [fm_subst] in H; rewrite fm_subst_BForallSub in H; cbn [fm_subst tm_subst] in H;
    rewrite !tm_subst_ListLen, !tm_subst_nat_tally in H; cbn [tm_subst up_tm scons] in H.
  exact (ND_ImpE _ _ _ _ _ _ H Hsub).
Qed.
(* ========================================================================= *)
(** ** Part 2: Substructure Enumerator, Bounded Search [\mathsf{find}_{\sigma,\tau}], and [\mathsf{sub}_{\sigma,\tau}] (Lemma 5.1(b)) *)
(* ========================================================================= *)

(** *** Quadratic Arithmetic Helpers on [\mathsf{N}_1] *)

Lemma ipv_mul_le_mono_nd : forall G Delta a1 a2 b1 b2,
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul a1 b1) (TmMul a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 Ha Hb.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [_ [HDel Hwa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hb) as [_ [_ Hwb]].
  inversion Hwa; inversion Hwb; subst.
  assert (Ha1 : has_type G a1 TyN1) by assumption.
  assert (Ha2 : has_type G a2 TyN1) by assumption.
  assert (Hb1 : has_type G b1 TyN1) by assumption.
  assert (Hb2 : has_type G b2 TyN1) by assumption.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 b1 a1 a2 _ HDel Hb1 Ha1 Ha2 mul_le_mono_r_prv) as Hm1.
  cbn [fm_subst tm_subst scons] in Hm1.
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 a2 b1 b2 _ HDel Ha2 Hb1 Hb2 mul_le_mono_l_prv) as Hm2.
  cbn [fm_subst tm_subst scons] in Hm2.
  eapply ipv_sub_trans; [eapply ND_ImpE; [exact Hm1 | exact Ha] | eapply ND_ImpE; [exact Hm2 | exact Hb]].
Qed.

Theorem n_le_n_sq_prv :
  muIPV_prv [TyN1] (FmSub TyN1 TyN1 (TmVar 0) (TmMul (TmVar 0) (TmVar 0))).
Proof.
  apply (n1_ind_apply [] (FmSub TyN1 TyN1 (TmVar 0) (TmMul (TmVar 0) (TmVar 0)))).
  - apply WF_Sub; [apply T_Var; reflexivity | apply T_Mul; apply T_Var; reflexivity].
  - apply D0_Sub.
  - unfold fm_subst0; cbn [fm_subst tm_subst scons].
    apply ipv_zero_le_nd; [constructor | apply T_Mul; apply has_type_ZeroN1; reflexivity].
  - cbn [fm_subst tm_subst scons].
    set (G1 := [TyN1]); set (D1 := [FmSub TyN1 TyN1 (TmVar 0) (TmMul (TmVar 0) (TmVar 0))]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hsm : has_type G1 (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hm).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hm | apply T_Mul; auto] | constructor]).
    assert (Hms : muIPV_nd G1 D1
      (FmEq TyN1 (TmMul (TmSucc (TmVar 0)) (TmSucc (TmVar 0)))
                 (TmAdd (TmSucc (TmVar 0)) (TmMul (TmVar 0) (TmSucc (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_N1_MulSucc Intuitionistic G1 _ _ Hm Hsm)]).
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hms |].
    apply ipv_le_add_r_nd; [exact HD1 | exact Hsm | apply T_Mul; auto].
Qed.

Lemma n_le_mul8_sq_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmMul (nat_tally 8) (TmMul n n))).
Proof.
  intros G Delta n HDel Hn.
  pose proof (ipv_inst1 G Delta TyN1 n _ HDel Hn n_le_n_sq_prv) as Hsq.
  cbn [fm_subst tm_subst scons] in Hsq.
  eapply ipv_sub_trans; [exact Hsq | apply id_le_mul8_nd; [exact HDel | apply T_Mul; auto]].
Qed.

(** [3 + S m \sqsubseteq 8 * S m] and [3 + (S m + 8 * m^2) \sqsubseteq 8 * (S m)^2] *)
Lemma three_add_succ_le_mul8_succ_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmAdd (nat_tally 3) (TmSucc m))
      (TmMul (nat_tally 8) (TmSucc m))).
Proof.
  intros G Delta m HDel Hm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (H0_le_m : muIPV_nd G Delta (FmSub TyN1 TyN1 TmZeroN1 m))
    by (apply ipv_zero_le_nd; [exact HDel | exact Hm]).
  (* s5_le_mul8_succ_nd with a := TmZeroN1, b := m gives S^5(0) = 5 <= 8 * S m; Wait:
     Wait: 3 + S m = S^3(S m) = S^4(m), while 8 * S m = 8 + 8 * m!
     Even simpler: 0 <= 8 * m -> S^5(0) <= 8 * S m only bounds 5, whereas we want 3 + S m <= 8 * S m!
     Use m <= 8 * m (id_le_mul8_nd) + s5_le_mul8_succ_nd: S^5(m) <= 8 * S m, and 3 + S m = S^4(m) <= S^5(m)! *)
  pose proof (id_le_mul8_nd G Delta m HDel Hm) as Hm8.
  pose proof (s5_le_mul8_succ_nd G Delta m m HDel Hm Hm Hm8) as Hs5.
  pose proof (add_3_l_eq_nd G Delta (TmSucc m) HDel (has_type_Succ _ _ Hm)) as H3eq.
  eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact H3eq |].
  eapply ipv_sub_trans; [apply n_sub_succ_n_nd; [exact HDel | repeat apply has_type_Succ; exact Hm] | exact Hs5].
Qed.

Lemma quad8_succ_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmAdd (nat_tally 3) (TmAdd (TmSucc m) (TmMul (nat_tally 8) (TmMul m m))))
      (TmMul (nat_tally 8) (TmMul (TmSucc m) (TmSucc m)))).
Proof.
  intros G Delta m HDel Hm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  set (sm := TmSucc m); set (K3 := nat_tally 3); set (K8 := nat_tally 8).
  assert (Hsm : has_type G sm TyN1) by (apply has_type_Succ; exact Hm).
  assert (HK3 : has_type G K3 TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (HK8 : has_type G K8 TyN1) by (apply has_type_nat_tally; exact Hctx).
  assert (Hmm : has_type G (TmMul m m) TyN1) by (apply T_Mul; auto).
  (* 3 + (sm + 8 * m^2) = (3 + sm) + 8 * m^2 *)
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 K3 sm (TmMul K8 (TmMul m m)) _ HDel
                HK3 Hsm (T_Mul _ _ _ HK8 Hmm) add_assoc_prv) as Hassoc;
    cbn [fm_subst tm_subst scons] in Hassoc.
  eapply ipv_sub_eq_l; [exact Hassoc |].
  (* (3 + sm) + 8 * m^2 <= 8 * sm + 8 * m^2 = 8 * (sm + m^2) <= 8 * (sm * sm) *)
  pose proof (three_add_succ_le_mul8_succ_nd G Delta m HDel Hm) as H1; fold K3 K8 sm in H1.
  assert (Hsum_le : muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmAdd (TmAdd K3 sm) (TmMul K8 (TmMul m m)))
      (TmAdd (TmMul K8 sm) (TmMul K8 (TmMul m m)))))
    by (apply ipv_add_le_mono_nd; [exact H1 | apply sub_refl_nd; [reflexivity | exact HDel | apply T_Mul; auto]]).
  eapply ipv_sub_trans; [exact Hsum_le |].
  pose proof (mul8_add_eq_nd G Delta sm (TmMul m m) HDel Hsm Hmm) as Hdist; fold K8 in Hdist.
  eapply ipv_sub_eq_l; [exact Hdist |].
  apply mul8_mono_nd; [exact HDel | apply T_Add; auto | apply T_Mul; auto |].
  (* sm + m * m <= sm + m * sm = sm * sm *)
  assert (Hms : muIPV_nd G Delta (FmEq TyN1 (TmMul sm sm) (TmAdd sm (TmMul m sm))))
    by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulSucc Intuitionistic G m sm Hm Hsm)]).
  eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hms |].
  apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | exact Hsm] |].
  apply ipv_mul_le_mono_nd;
    [ apply sub_refl_nd; [reflexivity | exact HDel | exact Hm]
    | apply n_sub_succ_n_nd; [exact HDel | exact Hm] ].
Qed.

Lemma quad8_pair_nd : forall G Delta m1 m2,
  Forall (wf_fm G) Delta ->
  has_type G m1 TyN1 ->
  has_type G m2 TyN1 ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmAdd (nat_tally 3)
        (TmAdd (TmSucc (TmAdd m1 m2))
          (TmAdd (TmMul (nat_tally 8) (TmMul m1 m1))
                 (TmMul (nat_tally 8) (TmMul m2 m2)))))
      (TmMul (nat_tally 8)
        (TmMul (TmSucc (TmAdd m1 m2)) (TmSucc (TmAdd m1 m2))))).
Proof.
  intros G Delta m1 m2 HDel Hm1 Hm2.
  pose proof (has_type_wf_ctx _ _ _ Hm1) as Hctx.
  set (s := TmAdd m1 m2); set (K8 := nat_tally 8).
  assert (Hs : has_type G s TyN1) by (apply T_Add; auto).
  assert (HK8 : has_type G K8 TyN1) by (apply has_type_nat_tally; exact Hctx).
  (* m1*m1 + m2*m2 <= m1*s + m2*s = s*s *)
  assert (Hm1_s : muIPV_nd G Delta (FmSub TyN1 TyN1 m1 s))
    by (apply ipv_le_add_r_nd; [exact HDel | exact Hm1 | exact Hm2]).
  assert (Hm2_s : muIPV_nd G Delta (FmSub TyN1 TyN1 m2 s))
    by (apply ipv_le_add_l_nd; [exact HDel | exact Hm1 | exact Hm2]).
  assert (Hsq1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul m1 m1) (TmMul m1 s)))
    by (apply ipv_mul_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | exact Hm1] | exact Hm1_s]).
  assert (Hsq2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmMul m2 m2) (TmMul m2 s)))
    by (apply ipv_mul_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | exact Hm2] | exact Hm2_s]).
  pose proof (ipv_inst3 G Delta TyN1 TyN1 TyN1 m1 m2 s _ HDel Hm1 Hm2 Hs mul_distrib_r_prv) as Hdr;
    cbn [fm_subst tm_subst scons] in Hdr; fold s in Hdr.
  assert (Hsq_sum : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmAdd (TmMul m1 m1) (TmMul m2 m2)) (TmMul s s)))
    by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hdr | apply ipv_add_le_mono_nd; [exact Hsq1 | exact Hsq2]]).
  pose proof (mul8_add_eq_nd G Delta (TmMul m1 m1) (TmMul m2 m2) HDel (T_Mul _ _ _ Hm1 Hm1) (T_Mul _ _ _ Hm2 Hm2)) as H8d;
    fold K8 in H8d.
  assert (H8_sum : muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmAdd (TmMul K8 (TmMul m1 m1)) (TmMul K8 (TmMul m2 m2)))
                     (TmMul K8 (TmMul s s)))).
  { eapply ipv_sub_eq_l; [exact H8d |].
    apply mul8_mono_nd; [exact HDel | apply T_Add; apply T_Mul; auto | apply T_Mul; auto | exact Hsq_sum]. }
  eapply ipv_sub_trans; [| exact (quad8_succ_nd G Delta s HDel Hs)].
  apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] |].
  apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Succ; exact Hs] | exact H8_sum].
Qed.

(** *** Pair-Quadratic Unconditional [\beta]-Unfolding Principle for [\mathsf{TmIter}] *)

Local Opaque nat_tally.
Arguments nat_tally : simpl never.

Definition psubs_mu_bound : tm :=
  let n := TmNorm (TmVar 0) in
  TmSucc (TmAdd n (TmMul (nat_tally 8) (TmMul n n))).

Lemma has_type_psubs_mu_bound : forall A G,
  is_closed A = true ->
  wf_ctx G = true ->
  has_type (A :: G) psubs_mu_bound TyN1.
Proof.
  intros A G HA Hctx; unfold psubs_mu_bound.
  assert (Hn : has_type (A :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  apply has_type_Succ, T_Add; [exact Hn |].
  apply T_Mul; [apply has_type_nat_tally; apply wf_ctx_cons; auto | apply T_Mul; exact Hn].
Qed.

Lemma subst0_psubs_mu_bound : forall t,
  tm_subst0 t psubs_mu_bound =
  TmSucc (TmAdd (TmNorm t) (TmMul (nat_tally 8) (TmMul (TmNorm t) (TmNorm t)))).
Proof.
  intro t; unfold psubs_mu_bound, tm_subst0, TmSucc; cbn [tm_subst scons];
    rewrite tm_subst_nat_tally; reflexivity.
Qed.

Lemma psubs_mu_bound_mono_nd : forall A G Delta w1 w2,
  Forall (wf_fm G) Delta ->
  has_type G w1 A ->
  has_type G w2 A ->
  muIPV_nd G Delta (FmSub A A w1 w2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 w1 psubs_mu_bound) (tm_subst0 w2 psubs_mu_bound)).
Proof.
  intros A G Delta w1 w2 HDel Hw1 Hw2 Hsub.
  rewrite !subst0_psubs_mu_bound.
  pose proof (ipv_norm_mono G Delta A A w1 w2 Hsub) as Hn.
  apply ipv_succ_mono, ipv_add_le_mono_nd; [exact Hn |].
  apply mul8_mono_nd; [exact HDel | apply T_Mul; eapply T_Norm; eauto | apply T_Mul; eapply T_Norm; eauto |].
  apply ipv_mul_le_mono_nd; exact Hn.
Qed.

Section IterPairQuadBound.
  Variable F rho1 rho2 : ty.
  Variable step : tm.

  Let P := TyProd rho1 rho2.

  Hypothesis HcMu : is_closed (TyMu F) = true.
  Hypothesis Hc1  : is_closed rho1 = true.
  Hypothesis Hc2  : is_closed rho2 = true.
  Hypothesis Hstep : has_type [ty_subst0 P F] step P.

  Hypothesis Hstep_quad : forall G Delta v g,
    Forall (wf_fm G) Delta ->
    has_type G v (unfold_mu F) ->
    has_type (TyMu F :: G) g P ->
    muIPV_nd (TyMu F :: G)
      (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift v) :: map fm_shift Delta)
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst g)) (TmNorm (TmVar 0)))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd g))
               (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))) ->
    muIPV_nd G Delta
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (tm_subst0 (TmMap F v [g]) step)))
                              (TmNorm (TmIn F v)))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd (tm_subst0 (TmMap F v [g]) step)))
               (TmMul (nat_tally 8) (TmMul (TmNorm (TmIn F v)) (TmNorm (TmIn F v)))))).

  Local Lemma pq_cP : is_closed P = true.
  Proof. unfold P, is_closed in *; simpl; rewrite Hc1, Hc2; reflexivity. Qed.

  Local Lemma pq_step_any : forall G, wf_ctx G = true -> has_type (ty_subst0 P F :: G) step P.
  Proof.
    intros G Hctx; apply closed1_weaken_ctx;
      [apply is_closed_subst0; [exact pq_cP | exact HcMu] | exact Hctx | exact Hstep].
  Qed.

  Local Lemma pq_B_typed : forall G w, has_type G w (TyMu F) -> has_type G (tm_subst0 w psubs_mu_bound) TyN1.
  Proof.
    intros G w Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    eapply has_type_subst0_tm; [apply has_type_psubs_mu_bound; [exact HcMu | exact Hctx] | exact Hw].
  Qed.

  Local Lemma pq_iter_typed : forall G w b0,
    has_type G w (TyMu F) -> has_type G b0 TyN1 -> has_type G (TmIter F P w step b0) P.
  Proof.
    intros G w b0 Hw Hb0; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    eapply T_Iter with (tau := TyN1); [exact pq_cP | exact Hw | apply pq_step_any; exact Hctx | exact Hb0].
  Qed.

  Local Lemma pq_iter_ren : forall xi w b0,
    tm_ren xi (TmIter F P w step b0) = TmIter F P (tm_ren xi w) step (tm_ren xi b0).
  Proof. intros; simpl; rewrite (closed1_ren_up _ _ step xi Hstep); reflexivity. Qed.

  Local Lemma pq_iter_subst : forall sig w b0,
    tm_subst sig (TmIter F P w step b0) = TmIter F P (tm_subst sig w) step (tm_subst sig b0).
  Proof. intros; simpl; rewrite (closed1_subst_up _ _ step sig Hstep); reflexivity. Qed.

  Local Lemma pq_cand_eq : forall v b0,
    iter_step_cand F P v step b0 =
    tm_subst0 (TmMap F v [TmIter F P (TmVar 0) step (tm_shift b0)]) step.
  Proof. intros; unfold iter_step_cand; rewrite (closed1_ren_up _ _ step S Hstep); reflexivity. Qed.

  Local Lemma pq_pair_le_bound_nd : forall G Delta w r,
    Forall (wf_fm G) Delta ->
    has_type G w (TyMu F) ->
    has_type G r P ->
    muIPV_nd G Delta
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst r)) (TmNorm w))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd r))
               (TmMul (nat_tally 8) (TmMul (TmNorm w) (TmNorm w))))) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm r) (tm_subst0 w psubs_mu_bound)).
  Proof.
    intros G Delta w r HDel Hw Hr Hinv.
    pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
    rewrite subst0_psubs_mu_bound.
    assert (Hr1 : has_type G (TmFst r) rho1) by (eapply T_Fst; exact Hr).
    assert (Hr2 : has_type G (TmSnd r) rho2) by (eapply T_Snd; exact Hr).
    assert (Heta : muIPV_nd G Delta (FmEq P r (TmPair (TmFst r) (TmSnd r))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Eta Intuitionistic G rho1 rho2 r Hr)]).
    assert (Hf_n : has_type (P :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [exact pq_cP | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta P TyN1 _ _ _ Hf_n Heta) as Hn1; unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hn2 : muIPV_nd G Delta
      (FmEq TyN1 (TmNorm (TmPair (TmFst r) (TmSnd r)))
                 (TmSucc (TmAdd (TmNorm (TmFst r)) (TmNorm (TmSnd r))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_N2_Pair Intuitionistic G rho1 rho2 _ _ Hr1 Hr2)]).
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hn1 | exact Hn2] |].
    apply ipv_succ_mono, ipv_add_le_mono_nd;
      [ exact (ND_AndE1 _ _ _ _ _ _ Hinv) | exact (ND_AndE2 _ _ _ _ _ _ Hinv) ].
  Qed.

  Local Lemma pq_fixed_inv_and_unfold_nd : forall G Delta u b0,
    Forall (wf_fm G) Delta ->
    has_type G u (TyMu F) ->
    has_type G b0 TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u psubs_mu_bound) b0) ->
    muIPV_nd G Delta
      (FmBForallSub (TyMu F) (TyMu F) u
        (FmAnd
          (FmAnd
            (FmSub TyN1 TyN1 (TmNorm (TmFst (TmIter F P (TmVar 0) step (tm_shift b0)))) (TmNorm (TmVar 0)))
            (FmSub TyN1 TyN1 (TmNorm (TmSnd (TmIter F P (TmVar 0) step (tm_shift b0))))
              (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))
          (FmEq P
            (TmIter F P (TmVar 0) step (tm_shift b0))
            (tm_subst0
              (TmMap F (TmOut (TmVar 0))
                [TmIter F P (TmVar 0) step (tm_shift (tm_shift b0))])
              step)))).
  Proof.
    intros G Delta u b0 HDel Hu Hb0 HBu.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof pq_cP as HcP.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    set (it1 := TmIter F P (TmVar 0) step (tm_shift b0)).
    set (phi :=
      FmAnd
        (FmAnd
          (FmSub TyN1 TyN1 (TmNorm (TmFst it1)) (TmNorm (TmVar 0)))
          (FmSub TyN1 TyN1 (TmNorm (TmSnd it1))
            (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))
        (FmEq P it1
          (tm_subst0
            (TmMap F (TmOut (TmVar 0))
              [TmIter F P (TmVar 0) step (tm_shift (tm_shift b0))])
            step))).
    assert (Hit1_t : has_type (TyMu F :: G) it1 P)
      by (apply pq_iter_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (HwPhi : wf_fm (TyMu F :: G) phi).
    { apply WF_And.
      - apply WF_And.
        + apply WF_Sub; [eapply T_Norm; eapply T_Fst; exact Hit1_t | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]].
        + apply WF_Sub; [eapply T_Norm; eapply T_Snd; exact Hit1_t |].
          apply T_Mul; [apply has_type_nat_tally; solve_ctx | apply T_Mul; (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity])].
      - apply WF_Eq; [exact Hit1_t |].
        eapply has_type_subst0_tm; [apply pq_step_any; solve_ctx |].
        rewrite (ty_subst0_eq_ty_inst1 P F).
        apply (T_Map (TyMu F :: G) F [TyMu F] [P] (TmOut (TmVar 0)) _
                 ltac:(solve_ctx) HwfF
                 ltac:(simpl; rewrite HcMu; reflexivity)
                 ltac:(simpl; rewrite HcP; reflexivity) eq_refl
                 ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F);
                       exact (T_Out (TyMu F :: G) F (TmVar 0) (T_Var (TyMu F :: G) 0 (TyMu F) ltac:(solve_ctx) eq_refl)))).
        apply TB_Cons; [| apply TB_Nil].
        apply pq_iter_typed;
          [ apply T_Var; [solve_ctx | reflexivity]
          | apply has_type_weaken; [exact HcMu | apply has_type_weaken; [exact HcMu | exact Hb0]] ]. }
    assert (Hd0Phi : is_Delta0 phi)
      by (apply D0_And; [apply D0_And; apply D0_Sub | apply D0_Eq]).
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic (TyMu F) (TyMu F) u phi))
      by (apply ND_Ax; [exact HDel | exact (Ax_SubInd Intuitionistic G (TyMu F) (TyMu F) u phi HcMu Hu HwPhi Hd0Phi)]).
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
    assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u)))
      by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
    set (g_br := TmIter F P (TmVar 0) step (tm_shift (tm_shift b0))).
    assert (Hg_br : has_type (TyMu F :: G1) g_br P)
      by (apply pq_iter_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hbr_inv :
      muIPV_nd (TyMu F :: G1)
        (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1)
        (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst g_br)) (TmNorm (TmVar 0)))
               (FmSub TyN1 TyN1 (TmNorm (TmSnd g_br))
                 (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))).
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
      unfold phi in Hinst; cbn [fm_ren] in Hinst.
      pose proof (ND_AndE1 _ _ _ _ _ _ Hinst) as Hinst1.
      assert (Heq_p1 :
        FmAnd (FmSub TyN1 TyN1 (tm_ren (up_ren S) (TmNorm (TmFst it1))) (tm_ren (up_ren S) (TmNorm (TmVar 0))))
              (FmSub TyN1 TyN1 (tm_ren (up_ren S) (TmNorm (TmSnd it1)))
                (tm_ren (up_ren S) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))) =
        FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst g_br)) (TmNorm (TmVar 0)))
              (FmSub TyN1 TyN1 (TmNorm (TmSnd g_br))
                (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
      { unfold it1, g_br.
        assert (Hsh_eq : tm_ren (up_ren S) (tm_shift b0) = tm_shift (tm_shift b0))
          by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity).
        assert (Hit_r : tm_ren (up_ren S) (TmIter F P (TmVar 0) step (tm_shift b0)) =
                        TmIter F P (TmVar 0) step (tm_shift (tm_shift b0)))
          by (rewrite pq_iter_ren, Hsh_eq; reflexivity).
        change (tm_ren (up_ren S) (TmNorm (TmFst (TmIter F P (TmVar 0) step (tm_shift b0)))))
          with (TmNorm (TmFst (tm_ren (up_ren S) (TmIter F P (TmVar 0) step (tm_shift b0))))).
        change (tm_ren (up_ren S) (TmNorm (TmSnd (TmIter F P (TmVar 0) step (tm_shift b0)))))
          with (TmNorm (TmSnd (tm_ren (up_ren S) (TmIter F P (TmVar 0) step (tm_shift b0))))).
        change (tm_ren (up_ren S) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
          with (TmMul (tm_ren (up_ren S) (nat_tally 8)) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))).
        rewrite !Hit_r, tm_ren_nat_tally; reflexivity. }
      rewrite Heq_p1 in Hinst1; exact Hinst1. }
    pose proof (Hstep_quad G1 D1 (TmOut (TmVar 0)) g_br HD1 Hout Hg_br Hbr_inv) as Hcand_inv_in.
    set (cand := tm_subst0 (TmMap F (TmOut (TmVar 0)) [g_br]) step).
    assert (Hcand_t : has_type G1 cand P).
    { unfold cand; eapply has_type_subst0_tm; [apply pq_step_any; solve_ctx |].
      rewrite (ty_subst0_eq_ty_inst1 P F).
      apply (T_Map G1 F [TyMu F] [P] (TmOut (TmVar 0)) [g_br]
               ltac:(solve_ctx) HwfF
               ltac:(simpl; rewrite HcMu; reflexivity)
               ltac:(simpl; rewrite HcP; reflexivity) eq_refl
               ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F); exact Hout)
               (TB_Cons _ _ _ _ _ _ _ Hg_br (TB_Nil _))). }
    pose proof (pq_pair_le_bound_nd G1 D1 (TmIn F (TmOut (TmVar 0))) cand HD1
                  (T_In G1 F (TmOut (TmVar 0)) HcMu Hout) Hcand_t Hcand_inv_in) as Hcand_le_Bin.
    assert (Heta : muIPV_nd G1 D1 (FmEq (TyMu F) (TmIn F (TmOut (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F (TmVar 0) Hw)]).
    assert (Hf_B : has_type (TyMu F :: G1) (tm_subst0 (TmVar 0) psubs_mu_bound) TyN1)
      by (apply pq_B_typed; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 (TyMu F) TyN1 _ _ _ Hf_B Heta) as HB_eta.
    unfold tm_subst0 in HB_eta at 1 3;
      rewrite !(closed1_subst0_subst _ _ psubs_mu_bound (TmVar 0) _ (has_type_psubs_mu_bound (TyMu F) [] HcMu eq_refl)) in HB_eta.
    cbn [tm_subst scons] in HB_eta.
    assert (Hcand_le_Bw : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm cand) (tm_subst0 (TmVar 0) psubs_mu_bound)))
      by (eapply ipv_sub_eq_r; [exact HB_eta | exact Hcand_le_Bin]).
    assert (HBw_le_Bu : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (TmVar 0) psubs_mu_bound) (tm_subst0 (tm_shift u) psubs_mu_bound)))
      by (apply (psubs_mu_bound_mono_nd (TyMu F)); [exact HD1 | exact Hw | apply has_type_weaken; auto | exact Hw_sub_u]).
    assert (HBu_1 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (tm_shift u) psubs_mu_bound) (tm_shift b0))).
    { pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu HBu) as Hsh.
      unfold fm_shift in Hsh at 2; cbn [fm_ren] in Hsh;
        rewrite (closed1_subst0_ren _ _ psubs_mu_bound u S (has_type_psubs_mu_bound (TyMu F) [] HcMu eq_refl)) in Hsh.
      eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsh);
        [exact HD1 | intros p Hp; right; right; exact Hp]. }
    assert (Hcand_le_norm_b0 : muIPV_nd G1 D1
      (FmSub TyN1 TyN1 (TmNorm (iter_step_cand F P (TmOut (TmVar 0)) step (tm_shift b0)))
                       (TmNorm (tm_shift b0)))).
    { rewrite pq_cand_eq; fold g_br cand.
      eapply ipv_sub_trans; [exact Hcand_le_Bw |].
      eapply ipv_sub_trans; [exact HBw_le_Bu |].
      eapply ipv_sub_trans; [exact HBu_1 | apply tally_le_own_norm_nd; [exact HD1 | exact Hb0_1]]. }
    assert (Hi1 : muIPV_nd G1 D1
      (FmEq P
        (TmIter F P (TmIn F (TmOut (TmVar 0))) step (tm_shift b0))
        (iter_step_cand F P (TmOut (TmVar 0)) step (tm_shift b0)))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_I1 Intuitionistic G1 F P TyN1 (TmOut (TmVar 0)) step (tm_shift b0)
                                             HcMu HcP Hout (pq_step_any G1 ltac:(solve_ctx)) Hb0_1)]
        | exact Hcand_le_norm_b0 ]. }
    rewrite pq_cand_eq in Hi1; fold g_br cand in Hi1.
    pose proof (ipv_eq_cong G1 D1 (TyMu F) P g_br _ _ Hg_br (ipv_eq_sym _ _ _ _ _ Heta)) as Hcit.
    unfold g_br, tm_subst0 in Hcit; rewrite !pq_iter_subst in Hcit; cbn [tm_subst scons] in Hcit.
    repeat rewrite tm_subst_scons_shift in Hcit.
    assert (Heq_unfold : muIPV_nd G1 D1 (FmEq P it1 cand))
      by (eapply ipv_eq_trans; [exact Hcit | exact Hi1]).
    (* Transfer Hcand_inv_in from (cand, TmIn F (TmOut w)) to (it1, w) via Heq_unfold and Heta *)
    assert (Hf_n_mu : has_type (TyMu F :: G1) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 (TyMu F) TyN1 _ _ _ Hf_n_mu Heta) as Hn_eta;
      unfold tm_subst0 in Hn_eta; simpl in Hn_eta.
    assert (Hf_nfst : has_type (P :: G1) (TmNorm (TmFst (TmVar 0))) TyN1)
      by (eapply T_Norm; eapply T_Fst; apply T_Var; [solve_ctx | reflexivity]).
    assert (Hf_nsnd : has_type (P :: G1) (TmNorm (TmSnd (TmVar 0))) TyN1)
      by (eapply T_Norm; eapply T_Snd; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G1 D1 P TyN1 _ _ _ Hf_nfst Heq_unfold) as Hnfst_eq;
      unfold tm_subst0 in Hnfst_eq; simpl in Hnfst_eq.
    pose proof (ipv_eq_cong G1 D1 P TyN1 _ _ _ Hf_nsnd Heq_unfold) as Hnsnd_eq;
      unfold tm_subst0 in Hnsnd_eq; simpl in Hnsnd_eq.
    pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                  (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                  (ipv_mul_cong_nd G1 D1 _ _ _ _ Hn_eta Hn_eta)) as Hsq_eta.
    apply ND_AndI; [| exact Heq_unfold].
    apply ND_AndI.
    - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst_eq |].
      eapply ipv_sub_eq_r; [exact Hn_eta | exact (ND_AndE1 _ _ _ _ _ _ Hcand_inv_in)].
    - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd_eq |].
      eapply ipv_sub_eq_r; [exact Hsq_eta | exact (ND_AndE2 _ _ _ _ _ _ Hcand_inv_in)].
  Qed.

  Local Lemma pq_two_bounds_eq_nd : forall G Delta u b1 b2,
    Forall (wf_fm G) Delta ->
    has_type G u (TyMu F) ->
    has_type G b1 TyN1 ->
    has_type G b2 TyN1 ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u psubs_mu_bound) b1) ->
    muIPV_nd G Delta (FmSub TyN1 TyN1 (tm_subst0 u psubs_mu_bound) b2) ->
    muIPV_nd G Delta (FmEq P (TmIter F P u step b1) (TmIter F P u step b2)).
  Proof.
    intros G Delta u b1 b2 HDel Hu Hb1 Hb2 HBu1 HBu2.
    pose proof pq_cP as HcP.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    pose proof (pq_fixed_inv_and_unfold_nd G Delta u b1 HDel Hu Hb1 HBu1) as Hall1.
    pose proof (pq_fixed_inv_and_unfold_nd G Delta u b2 HDel Hu Hb2 HBu2) as Hall2.
    set (phi := FmEq P (TmIter F P (TmVar 0) step (tm_shift b1))
                       (TmIter F P (TmVar 0) step (tm_shift b2))).
    assert (HwPhi : wf_fm (TyMu F :: G) phi).
    { apply WF_Eq; apply pq_iter_typed;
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
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub (TyMu F) (TyMu F) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu Hall1) as H1_sh.
      pose proof (ND_Weak _ _ G Delta (TyMu F) _ HcMu Hall2) as H2_sh.
      pose proof (nd_weaken_hyps _ _ G1 (map fm_shift Delta) _ (muPV_axiom_wf Intuitionistic)
                    H1_sh D1 HD1 (fun p Hp => or_intror (or_intror Hp))) as H1_d1.
      pose proof (nd_weaken_hyps _ _ G1 (map fm_shift Delta) _ (muPV_axiom_wf Intuitionistic)
                    H2_sh D1 HD1 (fun p Hp => or_intror (or_intror Hp))) as H2_d1.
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
      set (g1 := TmIter F P (TmVar 0) step (tm_shift (tm_shift b1))).
      set (g2 := TmIter F P (TmVar 0) step (tm_shift (tm_shift b2))).
      assert (Hmap_eq : muIPV_nd G1 D1
        (FmEq (ty_inst [P] F) (TmMap F (TmOut (TmVar 0)) [g1]) (TmMap F (TmOut (TmVar 0)) [g2]))).
      { apply (map_ext_nd F G1 D1 [TyMu F] [P] [g1] [g2] (TmOut (TmVar 0))
                 HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcP; reflexivity) eq_refl HD1
                 (TB_Cons _ _ _ _ _ _ _ (pq_iter_typed _ _ _ (T_Var (TyMu F :: G1) 0 (TyMu F) ltac:(solve_ctx) eq_refl) (has_type_weaken _ _ _ _ HcMu (has_type_weaken _ _ _ _ HcMu Hb1))) (TB_Nil _))
                 (TB_Cons _ _ _ _ _ _ _ (pq_iter_typed _ _ _ (T_Var (TyMu F :: G1) 0 (TyMu F) ltac:(solve_ctx) eq_refl) (has_type_weaken _ _ _ _ HcMu (has_type_weaken _ _ _ _ HcMu Hb2))) (TB_Nil _))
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
        assert (Heq_p : fm_ren (up_ren S) phi = FmEq P g1 g2).
        { unfold phi, g1, g2; cbn [fm_ren]; rewrite !pq_iter_ren; cbn [tm_ren up_ren].
          f_equal; f_equal; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
        rewrite Heq_p in Hinst; exact Hinst. }
      rewrite <- (ty_subst0_eq_ty_inst1 P F) in Hmap_eq.
      pose proof (ipv_eq_cong G1 D1 (ty_subst0 P F) P step _ _
                    (pq_step_any G1 ltac:(solve_ctx)) Hmap_eq) as Hstep_eq.
      eapply ipv_eq_trans; [exact Heq1 | eapply ipv_eq_trans; [exact Hstep_eq | apply ipv_eq_sym; exact Heq2]]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (TyMu F) (TyMu F) u u phi Hu Hu Hall
                  (sub_refl_nd (TyMu F) G Delta u HcMu HDel Hu)) as Hres.
    unfold phi, fm_subst0 in Hres; cbn [fm_subst] in Hres; rewrite !pq_iter_subst in Hres.
    cbn [tm_subst scons] in Hres; repeat rewrite tm_subst_scons_shift in Hres; exact Hres.
  Qed.

  Theorem iter_pair_quad_beta_nd : forall G Delta v,
    Forall (wf_fm G) Delta ->
    has_type G v (unfold_mu F) ->
    muIPV_nd G Delta
      (FmEq P
        (TmIter F P (TmIn F v) step (tm_subst0 (TmIn F v) psubs_mu_bound))
        (tm_subst0
          (TmMap F v [TmIter F P (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound)])
          step)).
  Proof.
    intros G Delta v HDel Hv.
    pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
    pose proof pq_cP as HcP.
    assert (HwfF : wf_ty 1 F = true) by exact HcMu.
    assert (Hin : has_type G (TmIn F v) (TyMu F)) by (apply T_In; [exact HcMu | exact Hv]).
    assert (HBin : has_type G (tm_subst0 (TmIn F v) psubs_mu_bound) TyN1) by (apply pq_B_typed; exact Hin).
    pose proof (pq_fixed_inv_and_unfold_nd G Delta (TmIn F v) (tm_subst0 (TmIn F v) psubs_mu_bound) HDel Hin HBin
                  (sub_refl_nd TyN1 G Delta _ eq_refl HDel HBin)) as Hall.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (TyMu F) (TyMu F) (TmIn F v) (TmIn F v) _ Hin Hin Hall
                  (sub_refl_nd (TyMu F) G Delta _ HcMu HDel Hin)) as Hres.
    pose proof (ND_AndE2 _ _ _ _ _ _ Hres) as Heq0.
    unfold fm_subst0 in Heq0; cbn [fm_subst] in Heq0.
    rewrite pq_iter_subst, (closed1_subst0_subst _ _ step _ _ Hstep) in Heq0.
    change (tm_subst (scons (TmIn F v) TmVar)
              (TmMap F (TmOut (TmVar 0))
                [TmIter F P (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound)))]))
      with (TmMap F (TmOut (TmIn F v))
              [tm_subst (up_tm (scons (TmIn F v) TmVar))
                (TmIter F P (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound))))]) in Heq0.
    change (tm_subst (scons (TmIn F v) TmVar) (TmVar 0)) with (TmIn F v) in Heq0.
    rewrite tm_subst_scons_shift in Heq0.
    assert (Hbr_sub :
      tm_subst (up_tm (scons (TmIn F v) TmVar))
        (TmIter F P (TmVar 0) step (tm_shift (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound)))) =
      TmIter F P (TmVar 0) step (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound))).
    { rewrite pq_iter_subst; cbn [tm_subst up_tm]; f_equal.
      rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
    rewrite Hbr_sub in Heq0.
    assert (Hbeta_out : muIPV_nd G Delta (FmEq (unfold_mu F) (TmOut (TmIn F v)) v))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G F v HcMu Hv)]).
    set (g_big := TmIter F P (TmVar 0) step (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound))).
    set (g_self := TmIter F P (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound)).
    assert (Hg_big : has_type (TyMu F :: G) g_big P)
      by (apply pq_iter_typed; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Hg_self : has_type (TyMu F :: G) g_self P)
      by (apply pq_iter_typed; [apply T_Var; [solve_ctx | reflexivity] | apply pq_B_typed; apply T_Var; [solve_ctx | reflexivity]]).
    assert (Hf_out : has_type (unfold_mu F :: G)
                       (tm_subst0 (TmMap F (TmVar 0) [tm_ren (up_ren S) g_big]) step) P).
    { eapply has_type_subst0_tm; [apply pq_step_any; apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx] |].
      rewrite (ty_subst0_eq_ty_inst1 P F).
      apply (T_Map (unfold_mu F :: G) F [TyMu F] [P] (TmVar 0) _
               ltac:(apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx])
               HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcP; reflexivity) eq_refl
               ltac:(rewrite <- (ty_subst0_eq_ty_inst1 (TyMu F) F);
                     exact (T_Var (unfold_mu F :: G) 0 (unfold_mu F)
                              ltac:(apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMu | exact Hctx]) eq_refl))
               (has_type_branches_weaken G (unfold_mu F) [TyMu F] [P] [g_big] Hctx
                  (is_closed_unfold_mu F HcMu) ltac:(simpl; rewrite HcMu; reflexivity)
                  (TB_Cons _ _ _ _ _ _ _ Hg_big (TB_Nil _)))). }
    pose proof (ipv_eq_cong G Delta (unfold_mu F) P _ _ _ Hf_out Hbeta_out) as Hcout.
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
      (FmEq (ty_inst [P] F) (TmMap F v [g_big]) (TmMap F v [g_self]))).
    { apply (map_ext_nd F G Delta [TyMu F] [P] [g_big] [g_self] v
               HwfF ltac:(simpl; rewrite HcMu; reflexivity) ltac:(simpl; rewrite HcP; reflexivity) eq_refl HDel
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
      assert (HBw_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (tm_subst0 (TmVar 0) psubs_mu_bound) (tm_shift (tm_subst0 (TmIn F v) psubs_mu_bound)))).
      { unfold tm_shift at 1; rewrite (closed1_subst0_ren _ _ psubs_mu_bound (TmIn F v) S (has_type_psubs_mu_bound (TyMu F) [] HcMu eq_refl)).
        apply (psubs_mu_bound_mono_nd (TyMu F)); [exact HD1 | exact Hw | exact Hin1 | exact Hw_sub_in]. }
      apply pq_two_bounds_eq_nd;
        [ exact HD1
        | exact Hw
        | apply has_type_weaken; auto
        | apply pq_B_typed; exact Hw
        | exact HBw_le
        | apply sub_refl_nd; [reflexivity | exact HD1 | apply pq_B_typed; exact Hw] ]. }
    rewrite <- (ty_subst0_eq_ty_inst1 P F) in Hmap_eq.
    pose proof (ipv_eq_cong G Delta (ty_subst0 P F) P step _ _
                  (pq_step_any G Hctx) Hmap_eq) as Hstep_eq.
    eapply ipv_eq_trans; [exact Heq0 | eapply ipv_eq_trans; [exact Hcout | exact Hstep_eq]].
  Qed.
End IterPairQuadBound.
(** *** Conditional Self-Prepend Helper [\mathsf{prepend\_self}] *)

Definition prepend_self (rho sigma : ty) (v rest : tm) : tm :=
  if ty_eq_dec rho sigma then TmCons sigma v rest else rest.

Lemma has_type_prepend_self : forall G rho sigma v rest,
  is_closed sigma = true ->
  has_type G v rho ->
  has_type G rest (TyList sigma) ->
  has_type G (prepend_self rho sigma v rest) (TyList sigma).
Proof.
  intros G rho sigma v rest Hs Hv Hrest; unfold prepend_self.
  destruct (ty_eq_dec rho sigma) as [-> | _]; [apply has_type_Cons; auto | exact Hrest].
Qed.

Lemma tm_ren_prepend_self : forall xi rho sigma v rest,
  tm_ren xi (prepend_self rho sigma v rest) =
  prepend_self rho sigma (tm_ren xi v) (tm_ren xi rest).
Proof.
  intros; unfold prepend_self; destruct (ty_eq_dec rho sigma); reflexivity.
Qed.

Lemma tm_subst_prepend_self : forall sub rho sigma v rest,
  tm_subst sub (prepend_self rho sigma v rest) =
  prepend_self rho sigma (tm_subst sub v) (tm_subst sub rest).
Proof.
  intros; unfold prepend_self; destruct (ty_eq_dec rho sigma); reflexivity.
Qed.

Lemma ipv_prepend_self_cong_nd : forall G Delta rho sigma v1 v2 r1 r2,
  is_closed sigma = true ->
  muIPV_nd G Delta (FmEq rho v1 v2) ->
  muIPV_nd G Delta (FmEq (TyList sigma) r1 r2) ->
  muIPV_nd G Delta
    (FmEq (TyList sigma) (prepend_self rho sigma v1 r1) (prepend_self rho sigma v2 r2)).
Proof.
  intros G Delta rho sigma v1 v2 r1 r2 Hs Hv Hr; unfold prepend_self.
  destruct (ty_eq_dec rho sigma) as [-> | _]; [apply ipv_cons_cong_nd; auto | exact Hr].
Qed.

Lemma prepend_self_norm_le_nd : forall G Delta rho sigma v rest,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G v rho ->
  has_type G rest (TyList sigma) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmNorm (prepend_self rho sigma v rest))
      (TmAdd (nat_tally 3) (TmAdd (TmNorm v) (TmNorm rest)))).
Proof.
  intros G Delta rho sigma v rest Hs HDel Hv Hrest; unfold prepend_self.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  destruct (ty_eq_dec rho sigma) as [-> | _].
  - pose proof (norm_Cons_eq_nd G Delta sigma v rest HDel Hv Hrest) as Hnc.
    pose proof (add_3_l_eq_nd G Delta (TmAdd (TmNorm v) (TmNorm rest)) HDel
                  (T_Add _ _ _ (T_Norm _ _ _ Hv) (T_Norm _ _ _ Hrest))) as H3.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnc |].
    eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact H3 |].
    apply sub_refl_nd; [reflexivity | exact HDel | repeat apply has_type_Succ; apply T_Add; eapply T_Norm; eauto].
  - eapply ipv_sub_trans.
    + apply (ipv_le_add_l_nd G Delta (TmNorm v) (TmNorm rest) HDel (T_Norm _ _ _ Hv) (T_Norm _ _ _ Hrest)).
    + apply (ipv_le_add_l_nd G Delta (nat_tally 3) _ HDel (has_type_nat_tally 3 G Hctx)
               (T_Add _ _ _ (T_Norm _ _ _ Hv) (T_Norm _ _ _ Hrest))).
Qed.

Lemma prepend_self_len_le_nd : forall G Delta rho sigma v rest,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G v rho ->
  has_type G rest (TyList sigma) ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1
      (TmListLen sigma (prepend_self rho sigma v rest))
      (TmSucc (TmListLen sigma rest))).
Proof.
  intros G Delta rho sigma v rest Hs HDel Hv Hrest; unfold prepend_self.
  destruct (ty_eq_dec rho sigma) as [-> | _].
  - pose proof (list_len_cons_nd G Delta sigma v rest HDel Hv Hrest) as Hlc.
    eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlc |].
    apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_Succ, has_type_ListLen; auto].
  - apply n_sub_succ_n_nd; [exact HDel | apply has_type_ListLen; auto].
Qed.

Lemma orB_true_iff_nd : forall G Delta a b,
  Forall (wf_fm G) Delta ->
  has_type G a TyTwo ->
  has_type G b TyTwo ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmOrB a b) TmTrue)
           (FmOr (FmEq TyTwo a TmTrue) (FmEq TyTwo b TmTrue))).
Proof.
  intros G Delta a b HDel Ha Hb.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Hor : has_type G (TmOrB a b) TyTwo) by (apply has_type_OrB; auto).
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Eq; auto |].
    set (D1 := FmEq TyTwo (TmOrB a b) TmTrue :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    eapply ND_OrE; [exact (two_exhaust_nd G D1 a HD1 Ha) | |].
    + set (Ef := FmEq TyTwo a TmFalse); assert (HwEf : wf_fm G Ef) by (apply WF_Eq; auto).
      set (D2 := Ef :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      assert (Haf : muIPV_nd G D2 (FmEq TyTwo a TmFalse)) by (apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]).
      assert (Hf_or : has_type (TyTwo :: G) (TmOrB (TmVar 0) (tm_shift b)) TyTwo)
        by (apply has_type_OrB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
      pose proof (ipv_eq_cong G D2 TyTwo TyTwo _ _ _ Hf_or Haf) as Hc.
      unfold tm_subst0 in Hc; rewrite !tm_subst_OrB in Hc; cbn [tm_subst scons] in Hc.
      repeat rewrite tm_subst_scons_shift in Hc.
      pose proof (orB_false_l_nd G D2 b HD2 Hb) as Hfb.
      assert (Hbt : muIPV_nd G D2 (FmEq TyTwo b TmTrue)).
      { eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hfb |].
        eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hc |].
        apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]. }
      apply ND_OrI2; [apply WF_Eq; auto | exact Hbt].
    + set (Et := FmEq TyTwo a TmTrue); assert (HwEt : wf_fm G Et) by (apply WF_Eq; auto).
      apply ND_OrI1; [apply WF_Eq; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
  - apply ND_ImpI; [apply WF_Or; apply WF_Eq; auto |].
    set (D1 := FmOr (FmEq TyTwo a TmTrue) (FmEq TyTwo b TmTrue) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; apply WF_Eq; auto | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + set (Ea := FmEq TyTwo a TmTrue); assert (HwEa : wf_fm G Ea) by (apply WF_Eq; auto).
      set (D2 := Ea :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      assert (Hf_or : has_type (TyTwo :: G) (TmOrB (TmVar 0) (tm_shift b)) TyTwo)
        by (apply has_type_OrB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
      pose proof (ipv_eq_cong G D2 TyTwo TyTwo _ _ _ Hf_or (ND_Hyp _ _ _ _ _ Hctx HD2 (or_introl eq_refl))) as Hc.
      unfold tm_subst0 in Hc; rewrite !tm_subst_OrB in Hc; cbn [tm_subst scons] in Hc.
      repeat rewrite tm_subst_scons_shift in Hc.
      eapply ipv_eq_trans; [exact Hc | apply orB_true_l_nd; [exact HD2 | exact Hb]].
    + set (Eb := FmEq TyTwo b TmTrue); assert (HwEb : wf_fm G Eb) by (apply WF_Eq; auto).
      set (D2 := Eb :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      eapply ND_OrE; [exact (two_exhaust_nd G D2 a HD2 Ha) | |].
      * set (Ef := FmEq TyTwo a TmFalse); assert (HwEf : wf_fm G Ef) by (apply WF_Eq; auto).
        set (D3 := Ef :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
        assert (Hf_or : has_type (TyTwo :: G) (TmOrB (TmVar 0) (tm_shift b)) TyTwo)
          by (apply has_type_OrB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G D3 TyTwo TyTwo _ _ _ Hf_or (ND_Hyp _ _ _ _ _ Hctx HD3 (or_introl eq_refl))) as Hc.
        unfold tm_subst0 in Hc; rewrite !tm_subst_OrB in Hc; cbn [tm_subst scons] in Hc.
        repeat rewrite tm_subst_scons_shift in Hc.
        eapply ipv_eq_trans; [exact Hc | eapply ipv_eq_trans; [apply orB_false_l_nd; [exact HD3 | exact Hb] |]].
        apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity].
      * set (Et := FmEq TyTwo a TmTrue); assert (HwEt : wf_fm G Et) by (apply WF_Eq; auto).
        set (D3 := Et :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
        assert (Hf_or : has_type (TyTwo :: G) (TmOrB (TmVar 0) (tm_shift b)) TyTwo)
          by (apply has_type_OrB; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
        pose proof (ipv_eq_cong G D3 TyTwo TyTwo _ _ _ Hf_or (ND_Hyp _ _ _ _ _ Hctx HD3 (or_introl eq_refl))) as Hc.
        unfold tm_subst0 in Hc; rewrite !tm_subst_OrB in Hc; cbn [tm_subst scons] in Hc.
        repeat rewrite tm_subst_scons_shift in Hc.
        eapply ipv_eq_trans; [exact Hc | apply orB_true_l_nd; [exact HD3 | exact Hb]].
Qed.

Lemma prepend_self_mem_iff_nd : forall G Delta rho sigma x v rest,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G v rho ->
  has_type G rest (TyList sigma) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList sigma x (prepend_self rho sigma v rest)) TmTrue)
           (FmOr (FmGuardEq sigma rho (FmEq sigma x v))
                 (FmEq TyTwo (TmMemList sigma x rest) TmTrue))).
Proof.
  intros G Delta rho sigma x v rest Hs HDel Hx Hv Hrest.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hmr : has_type G (TmMemList sigma x rest) TyTwo) by (apply has_type_MemList; auto).
  unfold prepend_self, FmGuardEq.
  destruct (ty_eq_dec rho sigma) as [Heq | Hneq].
  - subst rho; rewrite ty_eqb_refl.
    pose proof (memList_cons_nd sigma G Delta x v rest Hs HDel Hx Hv Hrest) as Hmc.
    assert (Heqv : has_type G (eq_tm sigma x v) TyTwo) by (apply has_type_eq_tm; auto).
    pose proof (orB_true_iff_nd G Delta (eq_tm sigma x v) (TmMemList sigma x rest) HDel Heqv Hmr) as Hor.
    pose proof (lemma_5_1_a_eq_iff_nd sigma G Delta x v Hs HDel Hx Hv) as Heq_iff.
    assert (HwMc : wf_fm G (FmEq TyTwo (TmMemList sigma x (TmCons sigma v rest)) TmTrue))
      by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Cons; auto] | exact Htt]).
    assert (HwOr : wf_fm G (FmOr (FmEq sigma x v) (FmEq TyTwo (TmMemList sigma x rest) TmTrue)))
      by (apply WF_Or; apply WF_Eq; auto).
    apply ND_AndI.
    + apply ND_ImpI; [exact HwMc |].
      set (D1 := FmEq TyTwo (TmMemList sigma x (TmCons sigma v rest)) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwMc | exact HDel]).
      assert (H1 : muIPV_nd G D1 (FmEq TyTwo (TmOrB (eq_tm sigma x v) (TmMemList sigma x rest)) TmTrue)).
      { eapply ipv_eq_trans; [apply ipv_eq_sym; apply ipv_weaken1; [exact HwMc | exact Hmc] |].
        apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]. }
      pose proof (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwMc Hor) H1) as Hd.
      eapply ND_OrE; [exact Hd | |].
      * set (El := FmEq TyTwo (eq_tm sigma x v) TmTrue).
        assert (HwEl : wf_fm G El) by (apply WF_Eq; auto).
        apply ND_OrI1; [apply WF_Eq; auto |].
        eapply (nd_iff_l _ _ _ _ _ _);
          [ apply ipv_weaken1; [exact HwEl | apply ipv_weaken1; [exact HwMc | exact Heq_iff]]
          | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
      * set (Er := FmEq TyTwo (TmMemList sigma x rest) TmTrue).
        assert (HwEr : wf_fm G Er) by (apply WF_Eq; auto).
        apply ND_OrI2; [apply WF_Eq; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
    + apply ND_ImpI; [exact HwOr |].
      set (D1 := FmOr (FmEq sigma x v) (FmEq TyTwo (TmMemList sigma x rest) TmTrue) :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwOr | exact HDel]).
      assert (Hor_d1 : muIPV_nd G D1 (FmOr (FmEq TyTwo (eq_tm sigma x v) TmTrue) (FmEq TyTwo (TmMemList sigma x rest) TmTrue))).
      { eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
        - set (El := FmEq sigma x v); assert (HwEl : wf_fm G El) by (apply WF_Eq; auto).
          apply ND_OrI1; [apply WF_Eq; auto |].
          eapply (nd_iff_r _ _ _ _ _ _);
            [ apply ipv_weaken1; [exact HwEl | apply ipv_weaken1; [exact HwOr | exact Heq_iff]]
            | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
        - set (Er := FmEq TyTwo (TmMemList sigma x rest) TmTrue); assert (HwEr : wf_fm G Er) by (apply WF_Eq; auto).
          apply ND_OrI2; [apply WF_Eq; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]. }
      pose proof (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwOr Hor) Hor_d1) as H2.
      eapply ipv_eq_trans; [apply ipv_weaken1; [exact HwOr | exact Hmc] | exact H2].
  - assert (Eneq : ty_eqb sigma rho = false)
      by (destruct (ty_eqb sigma rho) eqn:E; [apply ty_eqb_eq in E; subst; congruence | reflexivity]).
    rewrite Eneq.
    apply ND_AndI.
    + apply ND_ImpI; [apply WF_Eq; auto |].
      apply ND_OrI2; [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; auto | exact HDel] | left; reflexivity]].
    + apply ND_ImpI; [apply WF_Or; [apply WF_Bot; exact Hctx | apply WF_Eq; auto] |].
      set (D1 := FmOr FmBot (FmEq TyTwo (TmMemList sigma x rest) TmTrue) :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Or; [apply WF_Bot; exact Hctx | apply WF_Eq; auto] | exact HDel]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
      * apply ND_BotE; [apply WF_Eq; auto | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Bot; exact Hctx | exact HD1] | left; reflexivity]].
      * apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; auto | exact HD1] | left; reflexivity].
Qed.

(** *** Open-Type Paired Substructure Enumerator [\mathsf{psubs\_pair}] *)

Definition pair_sub_ty (sigma a : ty) : ty := TyProd a (TyList sigma).

Lemma is_closed_pair_sub_ty : forall sigma a,
  is_closed sigma = true ->
  is_closed a = true ->
  is_closed (pair_sub_ty sigma a) = true.
Proof.
  intros sigma a Hs Ha; apply is_closed_Prod; [exact Ha | apply is_closed_TyList; exact Hs].
Qed.

Lemma forallb_closed_map_pair_sub : forall sigma alphas,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  forallb is_closed (map (pair_sub_ty sigma) alphas) = true.
Proof.
  intros sigma alphas Hs; induction alphas as [|a alphas IH]; simpl; [ trivial |].
  intro H; apply andb_true_iff in H as [Ha Halp].
  rewrite (is_closed_pair_sub_ty sigma a Hs Ha), (IH Halp); reflexivity.
Qed.

Lemma ty_subst0_up_list_ty_subst : forall c0 cs body,
  wf_ty (S (length cs)) body = true ->
  forallb is_closed cs = true ->
  ty_subst0 c0 (ty_subst (up_ty (list_ty_subst cs)) body) =
  ty_inst (c0 :: cs) body.
Proof.
  intros c0 cs body _ _; unfold ty_subst0, ty_inst; rewrite ty_subst_comp.
  apply ty_subst_ext; intros [|i]; simpl; [reflexivity |].
  exact (ty_subst0_shift c0 (list_ty_subst cs i)).
Qed.

Fixpoint psubs_pair (sigma : ty) (K : ty) (alphas : list ty) {struct K} : tm :=
  match K with
  | TyZero =>
      TmAbsurd (pair_sub_ty sigma TyZero) (TmVar 0)
  | TyOne =>
      TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma))
  | TyVar _ =>
      TmVar 0
  | TySum K1 K2 =>
      let sA1 := ty_inst alphas K1 in
      let sA2 := ty_inst alphas K2 in
      let p1 := psubs_pair sigma K1 alphas in
      let p2 := psubs_pair sigma K2 alphas in
      let v1 := TmInl sA1 sA2 (TmFst p1) in
      let v2 := TmInr sA1 sA2 (TmFst p2) in
      TmCase (TmVar 0)
        (TmPair v1 (prepend_self (TySum sA1 sA2) sigma v1 (TmSnd p1)))
        (TmPair v2 (prepend_self (TySum sA1 sA2) sigma v2 (TmSnd p2)))
  | TyProd K1 K2 =>
      let sA1 := ty_inst alphas K1 in
      let sA2 := ty_inst alphas K2 in
      let p1 := tm_subst0 (TmFst (TmVar 0)) (psubs_pair sigma K1 alphas) in
      let p2 := tm_subst0 (TmSnd (TmVar 0)) (psubs_pair sigma K2 alphas) in
      let v  := TmPair (TmFst p1) (TmFst p2) in
      TmPair v (prepend_self (TyProd sA1 sA2) sigma v (TmApp sigma (TmSnd p1) (TmSnd p2)))
  | TyMu H =>
      let cs  := map (pair_sub_ty sigma) alphas in
      let F_C := ty_subst (up_ty (list_ty_subst cs)) H in
      let F_A := ty_subst (up_ty (list_ty_subst alphas)) H in
      let muA := TyMu F_A in
      let p   := psubs_pair sigma H (muA :: alphas) in
      let v   := TmIn F_A (TmFst p) in
      TmIter F_C (pair_sub_ty sigma muA)
        (TmVar 0)
        (TmPair v (prepend_self muA sigma v (TmSnd p)))
        psubs_mu_bound
  end.

Lemma has_type_psubs_pair : forall K sigma alphas,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  wf_ty (length alphas) K = true ->
  has_type [ty_inst (map (pair_sub_ty sigma) alphas) K]
           (psubs_pair sigma K alphas)
           (pair_sub_ty sigma (ty_inst alphas K)).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros sigma alphas Hs Halp Hwf.
  - pose proof (is_closed_pair_sub_ty sigma TyZero Hs eq_refl) as Hc0.
    change (ty_inst (map (pair_sub_ty sigma) alphas) TyZero) with TyZero.
    change (ty_inst alphas TyZero) with TyZero; simpl.
    apply T_Absurd; [exact Hc0 | apply T_Var; reflexivity].
  - change (ty_inst (map (pair_sub_ty sigma) alphas) TyOne) with TyOne.
    change (ty_inst alphas TyOne) with TyOne; simpl.
    apply T_Pair; [apply T_Unit; reflexivity |].
    apply has_type_prepend_self; [exact Hs | apply T_Unit; reflexivity | apply has_type_Nil; [exact Hs | reflexivity]].
  - simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    assert (Ecj : nth_error (map (pair_sub_ty sigma) alphas) j = Some (pair_sub_ty sigma aj))
      by (rewrite nth_error_map, Eaj; reflexivity).
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    assert (Hcj : is_closed (pair_sub_ty sigma aj) = true) by (apply is_closed_pair_sub_ty; auto).
    unfold ty_inst, list_ty_subst; simpl; rewrite Eaj, Ecj.
    apply T_Var; [apply wf_ctx_cons; [exact Hcj | reflexivity] | reflexivity].
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (cs := map (pair_sub_ty sigma) alphas).
    assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
    assert (Hlen : length cs = length alphas) by (unfold cs; apply map_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sC1 := ty_inst cs K1);     set (sC2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [rewrite Hlen; exact H1 | exact Hcs]).
    assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [rewrite Hlen; exact H2 | exact Hcs]).
    change (ty_inst cs (TySum K1 K2)) with (TySum sC1 sC2).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2).
    simpl psubs_pair; fold sA1 sA2.
    apply T_Case with (sigma := sC1) (tau := sC2).
    + apply T_Var; [solve_ctx | reflexivity].
    + assert (Hp1 : has_type [sC1; TySum sC1 sC2] (psubs_pair sigma K1 alphas) (pair_sub_ty sigma sA1))
        by (apply closed1_weaken_ctx; [exact HsC1 | solve_ctx | apply IH1; auto]).
      assert (Hv1 : has_type [sC1; TySum sC1 sC2] (TmInl sA1 sA2 (TmFst (psubs_pair sigma K1 alphas))) (TySum sA1 sA2))
        by (apply T_Inl; [exact HsA2 | eapply T_Fst; exact Hp1]).
      apply T_Pair; [exact Hv1 | apply has_type_prepend_self; [exact Hs | exact Hv1 | eapply T_Snd; exact Hp1]].
    + assert (Hp2 : has_type [sC2; TySum sC1 sC2] (psubs_pair sigma K2 alphas) (pair_sub_ty sigma sA2))
        by (apply closed1_weaken_ctx; [exact HsC2 | solve_ctx | apply IH2; auto]).
      assert (Hv2 : has_type [sC2; TySum sC1 sC2] (TmInr sA1 sA2 (TmFst (psubs_pair sigma K2 alphas))) (TySum sA1 sA2))
        by (apply T_Inr; [exact HsA1 | eapply T_Fst; exact Hp2]).
      apply T_Pair; [exact Hv2 | apply has_type_prepend_self; [exact Hs | exact Hv2 | eapply T_Snd; exact Hp2]].
  - simpl in Hwf; apply andb_true_iff in Hwf as [H1 H2].
    set (cs := map (pair_sub_ty sigma) alphas).
    assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
    assert (Hlen : length cs = length alphas) by (unfold cs; apply map_length).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    set (sC1 := ty_inst cs K1);     set (sC2 := ty_inst cs K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [rewrite Hlen; exact H1 | exact Hcs]).
    assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [rewrite Hlen; exact H2 | exact Hcs]).
    change (ty_inst cs (TyProd K1 K2)) with (TyProd sC1 sC2).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2).
    simpl psubs_pair; fold sA1 sA2.
    assert (Hp1 : has_type [TyProd sC1 sC2] (tm_subst0 (TmFst (TmVar 0)) (psubs_pair sigma K1 alphas)) (pair_sub_ty sigma sA1)).
    { eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HsC1 | solve_ctx | apply IH1; auto]
        | eapply T_Fst; apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Hp2 : has_type [TyProd sC1 sC2] (tm_subst0 (TmSnd (TmVar 0)) (psubs_pair sigma K2 alphas)) (pair_sub_ty sigma sA2)).
    { eapply has_type_subst0_tm;
        [ apply closed1_weaken_ctx; [exact HsC2 | solve_ctx | apply IH2; auto]
        | eapply T_Snd; apply T_Var; [solve_ctx | reflexivity] ]. }
    assert (Hv : has_type [TyProd sC1 sC2]
                   (TmPair (TmFst (tm_subst0 (TmFst (TmVar 0)) (psubs_pair sigma K1 alphas)))
                           (TmFst (tm_subst0 (TmSnd (TmVar 0)) (psubs_pair sigma K2 alphas))))
                   (TyProd sA1 sA2))
      by (apply T_Pair; [eapply T_Fst; exact Hp1 | eapply T_Fst; exact Hp2]).
    apply T_Pair; [exact Hv |].
    apply has_type_prepend_self; [exact Hs | exact Hv |].
    apply has_type_App; [exact Hs | eapply T_Snd; exact Hp1 | eapply T_Snd; exact Hp2].
  - simpl in Hwf.
    set (cs := map (pair_sub_ty sigma) alphas).
    assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
    assert (Hlen : length cs = length alphas) by (unfold cs; apply map_length).
    set (F_C := ty_subst (up_ty (list_ty_subst cs)) H).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (muC := TyMu F_C); set (muA := TyMu F_A).
    assert (HcMuC : is_closed muC = true)
      by (change muC with (ty_inst cs (TyMu H)); apply is_closed_inst; [simpl; rewrite Hlen; exact Hwf | exact Hcs]).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    assert (HcP : is_closed (pair_sub_ty sigma muA) = true)
      by (apply is_closed_pair_sub_ty; auto).
    assert (HcFs : is_closed (ty_subst0 (pair_sub_ty sigma muA) F_C) = true)
      by (apply is_closed_subst0; [exact HcP | exact HcMuC]).
    change (ty_inst cs (TyMu H)) with muC; change (ty_inst alphas (TyMu H)) with muA.
    simpl psubs_pair; fold cs F_C F_A muA.
    eapply T_Iter with (tau := TyN1).
    + exact HcP.
    + apply T_Var; [apply wf_ctx_cons; [exact HcMuC | reflexivity] | reflexivity].
    + assert (Hp : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C; muC]
                     (psubs_pair sigma H (muA :: alphas))
                     (pair_sub_ty sigma (ty_inst (muA :: alphas) H))).
      { apply closed1_weaken_ctx; [exact HcFs | apply wf_ctx_cons; [exact HcMuC | reflexivity] |].
        unfold F_C; rewrite (ty_subst0_up_list_ty_subst (pair_sub_ty sigma muA) cs H ltac:(rewrite Hlen; exact Hwf) Hcs).
        change (pair_sub_ty sigma muA :: cs) with (map (pair_sub_ty sigma) (muA :: alphas)).
        apply IHH; [exact Hs | simpl; rewrite HcMuA, Halp; reflexivity | simpl; exact Hwf]. }
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (Hv : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C; muC]
                     (TmIn F_A (TmFst (psubs_pair sigma H (muA :: alphas)))) muA).
      { apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact Hp]. }
      apply T_Pair; [exact Hv | apply has_type_prepend_self; [exact Hs | exact Hv | eapply T_Snd; exact Hp]].
    + apply has_type_psubs_mu_bound; [exact HcMuC | reflexivity].
Qed.

(** *** Open-Type Mapped Substructure Enumerator [\mathsf{psubs\_map}] *)

Definition psubs_map (sigma : ty) (alphas : list ty) (K : ty) (u : tm) (bs : list tm) : tm :=
  tm_subst0 (TmMap K u bs) (psubs_pair sigma K alphas).

Lemma has_type_psubs_map_gen : forall K sigma src alphas G u bs,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  wf_ty (length alphas) K = true ->
  has_type G u (ty_inst src K) ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G (psubs_map sigma alphas K u bs) (pair_sub_ty sigma (ty_inst alphas K)).
Proof.
  intros K sigma src alphas G u bs Hs Hsrc Halp Hlen Hwf Hu Hbs.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  assert (HcK : is_closed (ty_inst cs K) = true)
    by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf | exact Hcs]).
  unfold psubs_map.
  eapply has_type_subst0_tm.
  - apply closed1_weaken_ctx; [exact HcK | exact Hctx | apply has_type_psubs_pair; auto].
  - apply (T_Map G K src cs u bs Hctx ltac:(rewrite Hlen; exact Hwf) Hsrc Hcs Hlen_cs Hu Hbs).
Qed.

Lemma psubs_map_ren : forall K sigma alphas u bs xi,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  wf_ty (length alphas) K = true ->
  tm_ren xi (psubs_map sigma alphas K u bs) =
  psubs_map sigma alphas K (tm_ren xi u) (map (tm_ren (up_ren xi)) bs).
Proof.
  intros K sigma alphas u bs xi Hs Halp Hwf; unfold psubs_map.
  rewrite (closed1_subst0_ren _ _ (psubs_pair sigma K alphas) _ xi (has_type_psubs_pair K sigma alphas Hs Halp Hwf));
    reflexivity.
Qed.

Lemma psubs_map_subst : forall K sigma alphas u bs sub,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  wf_ty (length alphas) K = true ->
  tm_subst sub (psubs_map sigma alphas K u bs) =
  psubs_map sigma alphas K (tm_subst sub u) (map (tm_subst (up_tm sub)) bs).
Proof.
  intros K sigma alphas u bs sub Hs Halp Hwf; unfold psubs_map.
  rewrite (closed1_subst0_subst _ _ (psubs_pair sigma K alphas) _ sub (has_type_psubs_pair K sigma alphas Hs Halp Hwf));
    reflexivity.
Qed.

(** *** One-Step Structural Unfolding Equations for [\mathsf{psubs\_map}] *)

Lemma psubs_map_var_eq_nd : forall sigma src alphas G Delta j sj aj bj u bs,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  nth_error src j = Some sj ->
  nth_error alphas j = Some aj ->
  nth_error bs j = Some bj ->
  has_type G u sj ->
  muIPV_nd G Delta (FmEq (pair_sub_ty sigma aj) (psubs_map sigma alphas (TyVar j) u bs) (tm_subst0 u bj)).
Proof.
  intros sigma src alphas G Delta j sj aj bj u bs Hs Hsrc Halp Hlen HDel Hbs Esj Eaj Ebj Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  assert (Ecj : nth_error cs j = Some (pair_sub_ty sigma aj)) by (unfold cs; rewrite nth_error_map, Eaj; reflexivity).
  unfold psubs_map; simpl psubs_pair; unfold tm_subst0 at 1; cbn [tm_subst scons].
  apply ND_Ax; [exact HDel |].
  exact (Ax_D5_Var Intuitionistic G src cs bs j sj (pair_sub_ty sigma aj) bj u Hctx Hsrc Hcs Hlen_cs Hbs Esj Ecj Ebj Hu).
Qed.

Lemma psubs_map_sumL_eq_nd : forall K1 K2 sigma src alphas G Delta v1 bs,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  wf_ty (length alphas) K1 = true ->
  wf_ty (length alphas) K2 = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G v1 (ty_inst src K1) ->
  muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TySum (ty_inst alphas K1) (ty_inst alphas K2)))
      (psubs_map sigma alphas (TySum K1 K2) (TmInl (ty_inst src K1) (ty_inst src K2) v1) bs)
      (let sA1 := ty_inst alphas K1 in
       let sA2 := ty_inst alphas K2 in
       let p1  := psubs_map sigma alphas K1 v1 bs in
       let w1  := TmInl sA1 sA2 (TmFst p1) in
       TmPair w1 (prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)))).
Proof.
  intros K1 K2 sigma src alphas G Delta v1 bs Hs Hsrc Halp Hlen Hwf1 Hwf2 HDel Hbs Hv1.
  pose proof (has_type_wf_ctx _ _ _ Hv1) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  set (sS1 := ty_inst src K1); set (sS2 := ty_inst src K2).
  set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
  set (sC1 := ty_inst cs K1);     set (sC2 := ty_inst cs K2).
  assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
  assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
  assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf1 | exact Hcs]).
  assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf2 | exact Hcs]).
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TySum sC1 sC2)
      (TmMap (TySum K1 K2) (TmInl sS1 sS2 v1) bs)
      (TmInl sC1 sC2 (TmMap K1 v1 bs))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_SumL Intuitionistic G K1 K2 src cs bs v1 Hctx
                                            ltac:(rewrite Hlen; exact Hwf1) ltac:(rewrite Hlen; exact Hwf2)
                                            Hsrc Hcs Hlen_cs Hbs Hv1)]).
  set (PSum := psubs_pair sigma (TySum K1 K2) alphas).
  assert (HPSum : has_type (TySum sC1 sC2 :: G) PSum (pair_sub_ty sigma (TySum sA1 sA2))).
  { apply closed1_weaken_ctx; [solve_closed | exact Hctx |].
    change (TySum sC1 sC2) with (ty_inst cs (TySum K1 K2)).
    change (TySum sA1 sA2) with (ty_inst alphas (TySum K1 K2)).
    apply has_type_psubs_pair; [exact Hs | exact Halp | simpl; rewrite Hwf1, Hwf2; reflexivity]. }
  pose proof (ipv_eq_cong G Delta (TySum sC1 sC2) (pair_sub_ty sigma (TySum sA1 sA2)) PSum _ _ HPSum Hd5) as Hc_d5.
  set (m1 := TmMap K1 v1 bs).
  assert (Hm1 : has_type G m1 sC1)
    by (apply (T_Map G K1 src cs v1 bs Hctx ltac:(rewrite Hlen; exact Hwf1) Hsrc Hcs Hlen_cs Hv1 Hbs)).
  assert (HP1 : has_type [sC1] (psubs_pair sigma K1 alphas) (pair_sub_ty sigma sA1))
    by (apply has_type_psubs_pair; auto).
  assert (HP2 : has_type [sC2] (psubs_pair sigma K2 alphas) (pair_sub_ty sigma sA2))
    by (apply has_type_psubs_pair; auto).
  set (brL := TmPair (TmInl sA1 sA2 (TmFst (psubs_pair sigma K1 alphas)))
                (prepend_self (TySum sA1 sA2) sigma (TmInl sA1 sA2 (TmFst (psubs_pair sigma K1 alphas)))
                              (TmSnd (psubs_pair sigma K1 alphas)))).
  set (brR := TmPair (TmInr sA1 sA2 (TmFst (psubs_pair sigma K2 alphas)))
                (prepend_self (TySum sA1 sA2) sigma (TmInr sA1 sA2 (TmFst (psubs_pair sigma K2 alphas)))
                              (TmSnd (psubs_pair sigma K2 alphas)))).
  assert (HbrL1 : has_type [sC1] brL (pair_sub_ty sigma (TySum sA1 sA2))).
  { unfold brL; apply T_Pair; [apply T_Inl; [exact HsA2 | eapply T_Fst; exact HP1] |].
    apply has_type_prepend_self; [exact Hs | apply T_Inl; [exact HsA2 | eapply T_Fst; exact HP1] | eapply T_Snd; exact HP1]. }
  assert (HbrR1 : has_type [sC2] brR (pair_sub_ty sigma (TySum sA1 sA2))).
  { unfold brR; apply T_Pair; [apply T_Inr; [exact HsA1 | eapply T_Fst; exact HP2] |].
    apply has_type_prepend_self; [exact Hs | apply T_Inr; [exact HsA1 | eapply T_Fst; exact HP2] | eapply T_Snd; exact HP2]. }
  assert (Hbeta : muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
      (tm_subst0 (TmInl sC1 sC2 m1) PSum)
      (tm_subst0 m1 brL))).
  { unfold PSum; simpl psubs_pair; fold sA1 sA2 brL brR.
    unfold tm_subst0 at 1; cbn [tm_subst scons].
    rewrite (closed1_subst_up sC1 _ brL _ HbrL1), (closed1_subst_up sC2 _ brR _ HbrR1).
    apply ND_Ax; [exact HDel |].
    exact (Ax_D3_BetaL Intuitionistic G sC1 sC2 (pair_sub_ty sigma (TySum sA1 sA2)) m1 brL brR HsC2 Hm1
             (closed1_weaken_ctx _ _ _ G HsC1 Hctx HbrL1)
             (closed1_weaken_ctx _ _ _ G HsC2 Hctx HbrR1)). }
  assert (Hrhs : tm_subst0 m1 brL =
    let p1 := psubs_map sigma alphas K1 v1 bs in
    let w1 := TmInl sA1 sA2 (TmFst p1) in
    TmPair w1 (prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1))).
  { unfold brL, tm_subst0, psubs_map; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
  rewrite Hrhs in Hbeta.
  eapply ipv_eq_trans; [exact Hc_d5 | exact Hbeta].
Qed.

Lemma psubs_map_sumR_eq_nd : forall K1 K2 sigma src alphas G Delta v2 bs,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  wf_ty (length alphas) K1 = true ->
  wf_ty (length alphas) K2 = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G v2 (ty_inst src K2) ->
  muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TySum (ty_inst alphas K1) (ty_inst alphas K2)))
      (psubs_map sigma alphas (TySum K1 K2) (TmInr (ty_inst src K1) (ty_inst src K2) v2) bs)
      (let sA1 := ty_inst alphas K1 in
       let sA2 := ty_inst alphas K2 in
       let p2  := psubs_map sigma alphas K2 v2 bs in
       let w2  := TmInr sA1 sA2 (TmFst p2) in
       TmPair w2 (prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)))).
Proof.
  intros K1 K2 sigma src alphas G Delta v2 bs Hs Hsrc Halp Hlen Hwf1 Hwf2 HDel Hbs Hv2.
  pose proof (has_type_wf_ctx _ _ _ Hv2) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  set (sS1 := ty_inst src K1); set (sS2 := ty_inst src K2).
  set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
  set (sC1 := ty_inst cs K1);     set (sC2 := ty_inst cs K2).
  assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
  assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
  assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf1 | exact Hcs]).
  assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf2 | exact Hcs]).
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TySum sC1 sC2)
      (TmMap (TySum K1 K2) (TmInr sS1 sS2 v2) bs)
      (TmInr sC1 sC2 (TmMap K2 v2 bs))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_SumR Intuitionistic G K1 K2 src cs bs v2 Hctx
                                            ltac:(rewrite Hlen; exact Hwf1) ltac:(rewrite Hlen; exact Hwf2)
                                            Hsrc Hcs Hlen_cs Hbs Hv2)]).
  set (PSum := psubs_pair sigma (TySum K1 K2) alphas).
  assert (HPSum : has_type (TySum sC1 sC2 :: G) PSum (pair_sub_ty sigma (TySum sA1 sA2))).
  { apply closed1_weaken_ctx; [solve_closed | exact Hctx |].
    change (TySum sC1 sC2) with (ty_inst cs (TySum K1 K2)).
    change (TySum sA1 sA2) with (ty_inst alphas (TySum K1 K2)).
    apply has_type_psubs_pair; [exact Hs | exact Halp | simpl; rewrite Hwf1, Hwf2; reflexivity]. }
  pose proof (ipv_eq_cong G Delta (TySum sC1 sC2) (pair_sub_ty sigma (TySum sA1 sA2)) PSum _ _ HPSum Hd5) as Hc_d5.
  set (m2 := TmMap K2 v2 bs).
  assert (Hm2 : has_type G m2 sC2)
    by (apply (T_Map G K2 src cs v2 bs Hctx ltac:(rewrite Hlen; exact Hwf2) Hsrc Hcs Hlen_cs Hv2 Hbs)).
  assert (HP1 : has_type [sC1] (psubs_pair sigma K1 alphas) (pair_sub_ty sigma sA1))
    by (apply has_type_psubs_pair; auto).
  assert (HP2 : has_type [sC2] (psubs_pair sigma K2 alphas) (pair_sub_ty sigma sA2))
    by (apply has_type_psubs_pair; auto).
  set (brL := TmPair (TmInl sA1 sA2 (TmFst (psubs_pair sigma K1 alphas)))
                (prepend_self (TySum sA1 sA2) sigma (TmInl sA1 sA2 (TmFst (psubs_pair sigma K1 alphas)))
                              (TmSnd (psubs_pair sigma K1 alphas)))).
  set (brR := TmPair (TmInr sA1 sA2 (TmFst (psubs_pair sigma K2 alphas)))
                (prepend_self (TySum sA1 sA2) sigma (TmInr sA1 sA2 (TmFst (psubs_pair sigma K2 alphas)))
                              (TmSnd (psubs_pair sigma K2 alphas)))).
  assert (HbrL1 : has_type [sC1] brL (pair_sub_ty sigma (TySum sA1 sA2))).
  { unfold brL; apply T_Pair; [apply T_Inl; [exact HsA2 | eapply T_Fst; exact HP1] |].
    apply has_type_prepend_self; [exact Hs | apply T_Inl; [exact HsA2 | eapply T_Fst; exact HP1] | eapply T_Snd; exact HP1]. }
  assert (HbrR1 : has_type [sC2] brR (pair_sub_ty sigma (TySum sA1 sA2))).
  { unfold brR; apply T_Pair; [apply T_Inr; [exact HsA1 | eapply T_Fst; exact HP2] |].
    apply has_type_prepend_self; [exact Hs | apply T_Inr; [exact HsA1 | eapply T_Fst; exact HP2] | eapply T_Snd; exact HP2]. }
  assert (Hbeta : muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
      (tm_subst0 (TmInr sC1 sC2 m2) PSum)
      (tm_subst0 m2 brR))).
  { unfold PSum; simpl psubs_pair; fold sA1 sA2 brL brR.
    unfold tm_subst0 at 1; cbn [tm_subst scons].
    rewrite (closed1_subst_up sC1 _ brL _ HbrL1), (closed1_subst_up sC2 _ brR _ HbrR1).
    apply ND_Ax; [exact HDel |].
    exact (Ax_D3_BetaR Intuitionistic G sC1 sC2 (pair_sub_ty sigma (TySum sA1 sA2)) m2 brL brR HsC1 Hm2
             (closed1_weaken_ctx _ _ _ G HsC1 Hctx HbrL1)
             (closed1_weaken_ctx _ _ _ G HsC2 Hctx HbrR1)). }
  assert (Hrhs : tm_subst0 m2 brR =
    let p2 := psubs_map sigma alphas K2 v2 bs in
    let w2 := TmInr sA1 sA2 (TmFst p2) in
    TmPair w2 (prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2))).
  { unfold brR, tm_subst0, psubs_map; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
  rewrite Hrhs in Hbeta.
  eapply ipv_eq_trans; [exact Hc_d5 | exact Hbeta].
Qed.

Lemma ipv_fst_cong_nd : forall G Delta sigma tau p1 p2,
  muIPV_nd G Delta (FmEq (TyProd sigma tau) p1 p2) ->
  muIPV_nd G Delta (FmEq sigma (TmFst p1) (TmFst p2)).
Proof.
  intros G Delta sigma tau p1 p2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [_ Hw]].
  inversion Hw; subst.
  assert (Hp1 : has_type G p1 (TyProd sigma tau)) by assumption.
  pose proof (has_type_closed _ _ _ Hp1) as HcP.
  assert (Hf : has_type (TyProd sigma tau :: G) (TmFst (TmVar 0)) sigma)
    by (eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyProd sigma tau) sigma _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; simpl in Hc; exact Hc.
Qed.

Lemma ipv_snd_cong_nd : forall G Delta sigma tau p1 p2,
  muIPV_nd G Delta (FmEq (TyProd sigma tau) p1 p2) ->
  muIPV_nd G Delta (FmEq tau (TmSnd p1) (TmSnd p2)).
Proof.
  intros G Delta sigma tau p1 p2 Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [_ Hw]].
  inversion Hw; subst.
  assert (Hp1 : has_type G p1 (TyProd sigma tau)) by assumption.
  pose proof (has_type_closed _ _ _ Hp1) as HcP.
  assert (Hf : has_type (TyProd sigma tau :: G) (TmSnd (TmVar 0)) tau)
    by (eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyProd sigma tau) tau _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; simpl in Hc; exact Hc.
Qed.

Lemma psubs_map_prod_eq_nd : forall K1 K2 sigma src alphas G Delta u bs,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  wf_ty (length alphas) K1 = true ->
  wf_ty (length alphas) K2 = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G u (ty_inst src (TyProd K1 K2)) ->
  muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TyProd (ty_inst alphas K1) (ty_inst alphas K2)))
      (psubs_map sigma alphas (TyProd K1 K2) u bs)
      (let sA1 := ty_inst alphas K1 in
       let sA2 := ty_inst alphas K2 in
       let p1  := psubs_map sigma alphas K1 (TmFst u) bs in
       let p2  := psubs_map sigma alphas K2 (TmSnd u) bs in
       let v   := TmPair (TmFst p1) (TmFst p2) in
       TmPair v (prepend_self (TyProd sA1 sA2) sigma v (TmApp sigma (TmSnd p1) (TmSnd p2))))).
Proof.
  intros K1 K2 sigma src alphas G Delta u bs Hs Hsrc Halp Hlen Hwf1 Hwf2 HDel Hbs Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  set (sS1 := ty_inst src K1); set (sS2 := ty_inst src K2).
  set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
  set (sC1 := ty_inst cs K1);     set (sC2 := ty_inst cs K2).
  assert (HsS1 : is_closed sS1 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf1 | exact Hsrc]).
  assert (HsS2 : is_closed sS2 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf2 | exact Hsrc]).
  assert (HsC1 : is_closed sC1 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf1 | exact Hcs]).
  assert (HsC2 : is_closed sC2 = true) by (apply is_closed_inst; [unfold cs; rewrite map_length; exact Hwf2 | exact Hcs]).
  change (ty_inst src (TyProd K1 K2)) with (TyProd sS1 sS2) in Hu.
  assert (Hu1 : has_type G (TmFst u) sS1) by (eapply T_Fst; exact Hu).
  assert (Hu2 : has_type G (TmSnd u) sS2) by (eapply T_Snd; exact Hu).
  assert (Heta : muIPV_nd G Delta (FmEq (TyProd sS1 sS2) u (TmPair (TmFst u) (TmSnd u))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D2_Eta Intuitionistic G sS1 sS2 u Hu)]).
  assert (Hf_m : has_type (TyProd sS1 sS2 :: G)
                   (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) (TyProd sC1 sC2)).
  { change (TyProd sC1 sC2) with (ty_inst cs (TyProd K1 K2)).
    apply (T_Map (TyProd sS1 sS2 :: G) (TyProd K1 K2) src cs (TmVar 0) _ ltac:(solve_ctx)
             ltac:(simpl; rewrite Hlen, Hwf1, Hwf2; reflexivity) Hsrc Hcs Hlen_cs
             (T_Var (TyProd sS1 sS2 :: G) 0 (TyProd sS1 sS2) ltac:(solve_ctx) eq_refl)
             (has_type_branches_weaken G (TyProd sS1 sS2) src cs bs Hctx ltac:(solve_closed) Hsrc Hbs)). }
  pose proof (ipv_eq_cong G Delta (TyProd sS1 sS2) (TyProd sC1 sC2) _ _ _ Hf_m Heta) as Hcm.
  assert (Hsub_m : forall w,
    tm_subst0 w (TmMap (TyProd K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs)) = TmMap (TyProd K1 K2) w bs).
  { intro w; unfold tm_subst0; cbn [tm_subst scons]; f_equal.
    rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
    apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
      apply tm_subst_ext; intros [|x]; reflexivity. }
  rewrite !Hsub_m in Hcm.
  assert (Hd5 : muIPV_nd G Delta
    (FmEq (TyProd sC1 sC2)
      (TmMap (TyProd K1 K2) (TmPair (TmFst u) (TmSnd u)) bs)
      (TmPair (TmMap K1 (TmFst u) bs) (TmMap K2 (TmSnd u) bs))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_Prod Intuitionistic G K1 K2 src cs bs _ _ Hctx
                                            ltac:(rewrite Hlen; exact Hwf1) ltac:(rewrite Hlen; exact Hwf2)
                                            Hsrc Hcs Hlen_cs Hbs Hu1 Hu2)]).
  set (m1 := TmMap K1 (TmFst u) bs); set (m2 := TmMap K2 (TmSnd u) bs).
  assert (Hm1 : has_type G m1 sC1)
    by (apply (T_Map G K1 src cs (TmFst u) bs Hctx ltac:(rewrite Hlen; exact Hwf1) Hsrc Hcs Hlen_cs Hu1 Hbs)).
  assert (Hm2 : has_type G m2 sC2)
    by (apply (T_Map G K2 src cs (TmSnd u) bs Hctx ltac:(rewrite Hlen; exact Hwf2) Hsrc Hcs Hlen_cs Hu2 Hbs)).
  set (PProd := psubs_pair sigma (TyProd K1 K2) alphas).
  assert (HPProd : has_type (TyProd sC1 sC2 :: G) PProd (pair_sub_ty sigma (TyProd sA1 sA2))).
  { apply closed1_weaken_ctx; [solve_closed | exact Hctx |].
    change (TyProd sC1 sC2) with (ty_inst cs (TyProd K1 K2)).
    change (TyProd sA1 sA2) with (ty_inst alphas (TyProd K1 K2)).
    apply has_type_psubs_pair; [exact Hs | exact Halp | simpl; rewrite Hwf1, Hwf2; reflexivity]. }
  pose proof (ipv_eq_cong G Delta (TyProd sC1 sC2) (pair_sub_ty sigma (TyProd sA1 sA2)) PProd _ _ HPProd
                (ipv_eq_trans _ _ _ _ _ _ Hcm Hd5)) as Hcp.
  assert (HP1 : has_type [sC1] (psubs_pair sigma K1 alphas) (pair_sub_ty sigma sA1))
    by (apply has_type_psubs_pair; auto).
  assert (HP2 : has_type [sC2] (psubs_pair sigma K2 alphas) (pair_sub_ty sigma sA2))
    by (apply has_type_psubs_pair; auto).
  assert (Heq_lhs : tm_subst0 (TmPair m1 m2) PProd =
    let q1 := tm_subst0 (TmFst (TmPair m1 m2)) (psubs_pair sigma K1 alphas) in
    let q2 := tm_subst0 (TmSnd (TmPair m1 m2)) (psubs_pair sigma K2 alphas) in
    let v  := TmPair (TmFst q1) (TmFst q2) in
    TmPair v (prepend_self (TyProd sA1 sA2) sigma v (TmApp sigma (TmSnd q1) (TmSnd q2)))).
  { unfold PProd; simpl psubs_pair; fold sA1 sA2; unfold tm_subst0 at 1; cbn [tm_subst];
      rewrite tm_subst_prepend_self, tm_subst_App; cbn [tm_subst scons].
    rewrite (closed1_subst0_subst sC1 _ (psubs_pair sigma K1 alphas) (TmFst (TmVar 0)) (scons (TmPair m1 m2) TmVar) HP1),
            (closed1_subst0_subst sC2 _ (psubs_pair sigma K2 alphas) (TmSnd (TmVar 0)) (scons (TmPair m1 m2) TmVar) HP2);
      reflexivity. }
  assert (Hf1 : muIPV_nd G Delta (FmEq sC1 (TmFst (TmPair m1 m2)) m1))
    by (apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G sC1 sC2 m1 m2 Hm1 Hm2)]).
  assert (Hf2 : muIPV_nd G Delta (FmEq sC2 (TmSnd (TmPair m1 m2)) m2))
    by (apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G sC1 sC2 m1 m2 Hm1 Hm2)]).
  pose proof (ipv_eq_cong G Delta sC1 (pair_sub_ty sigma sA1) (psubs_pair sigma K1 alphas) _ _
                (closed1_weaken_ctx _ _ _ G HsC1 Hctx HP1) Hf1) as Hc1.
  pose proof (ipv_eq_cong G Delta sC2 (pair_sub_ty sigma sA2) (psubs_pair sigma K2 alphas) _ _
                (closed1_weaken_ctx _ _ _ G HsC2 Hctx HP2) Hf2) as Hc2.
  assert (Hv_eq : muIPV_nd G Delta
    (FmEq (TyProd sA1 sA2)
      (TmPair (TmFst (tm_subst0 (TmFst (TmPair m1 m2)) (psubs_pair sigma K1 alphas)))
              (TmFst (tm_subst0 (TmSnd (TmPair m1 m2)) (psubs_pair sigma K2 alphas))))
      (TmPair (TmFst (psubs_map sigma alphas K1 (TmFst u) bs))
              (TmFst (psubs_map sigma alphas K2 (TmSnd u) bs)))))
    by (apply ipv_pair_cong_nd; [apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hc1 | apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hc2]).
  assert (Hp_red : muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TyProd sA1 sA2))
      (tm_subst0 (TmPair m1 m2) PProd)
      (let p1 := psubs_map sigma alphas K1 (TmFst u) bs in
       let p2 := psubs_map sigma alphas K2 (TmSnd u) bs in
       let v  := TmPair (TmFst p1) (TmFst p2) in
       TmPair v (prepend_self (TyProd sA1 sA2) sigma v (TmApp sigma (TmSnd p1) (TmSnd p2)))))).
  { rewrite Heq_lhs; apply ipv_pair_cong_nd; [exact Hv_eq |].
    apply ipv_prepend_self_cong_nd; [exact Hs | exact Hv_eq |].
    apply ipv_app_cong_nd; [exact Hs | apply ipv_snd_cong_nd with (sigma := sA1); exact Hc1 | apply ipv_snd_cong_nd with (sigma := sA2); exact Hc2]. }
  eapply ipv_eq_trans; [exact Hcp | exact Hp_red].
Qed.

Lemma psubs_map_mu_step_eq_nd : forall H sigma src alphas G Delta bs v0,
  is_closed sigma = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  wf_ty (S (length alphas)) H = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G v0 (unfold_mu (ty_subst (up_ty (list_ty_subst src)) H)) ->
  (forall G0 Delta0 w0,
     Forall (wf_fm G0) Delta0 ->
     has_type G0 w0 (unfold_mu (ty_subst (up_ty (list_ty_subst (map (pair_sub_ty sigma) alphas))) H)) ->
     muIPV_nd G0 Delta0
       (FmEq (pair_sub_ty sigma (TyMu (ty_subst (up_ty (list_ty_subst alphas)) H)))
         (tm_subst0 (TmIn (ty_subst (up_ty (list_ty_subst (map (pair_sub_ty sigma) alphas))) H) w0)
                    (psubs_pair sigma (TyMu H) alphas))
         (let F_A := ty_subst (up_ty (list_ty_subst alphas)) H in
          let muA := TyMu F_A in
          let q   := tm_subst0
                       (TmMap (ty_subst (up_ty (list_ty_subst (map (pair_sub_ty sigma) alphas))) H)
                              w0 [psubs_pair sigma (TyMu H) alphas])
                       (psubs_pair sigma H (muA :: alphas)) in
          let v   := TmIn F_A (TmFst q) in
          TmPair v (prepend_self muA sigma v (TmSnd q))))) ->
  muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TyMu (ty_subst (up_ty (list_ty_subst alphas)) H)))
      (psubs_map sigma alphas (TyMu H) (TmIn (ty_subst (up_ty (list_ty_subst src)) H) v0) bs)
      (let F_A := ty_subst (up_ty (list_ty_subst alphas)) H in
       let muA := TyMu F_A in
       let P   := psubs_map sigma (muA :: alphas) H v0
                    (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs) in
       let v   := TmIn F_A (TmFst P) in
       TmPair v (prepend_self muA sigma v (TmSnd P)))).
Proof.
  intros H sigma src alphas G Delta bs v0 Hs Hsrc Halp Hlen Hwf HDel Hbs Hv0 Hbeta.
  pose proof (has_type_wf_ctx _ _ _ Hv0) as Hctx.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  assert (Hlen_cs : length src = length cs) by (unfold cs; rewrite map_length; exact Hlen).
  set (F_S := ty_subst (up_ty (list_ty_subst src)) H).
  set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
  set (F_C := ty_subst (up_ty (list_ty_subst cs)) H).
  set (muS := TyMu F_S); set (muA := TyMu F_A); set (muC := TyMu F_C).
  assert (HcMuS : is_closed muS = true)
    by (change muS with (ty_inst src (TyMu H)); apply is_closed_inst; [simpl; rewrite Hlen; exact Hwf | exact Hsrc]).
  assert (HcMuA : is_closed muA = true)
    by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
  assert (HcMuC : is_closed muC = true)
    by (change muC with (ty_inst cs (TyMu H)); apply is_closed_inst; [simpl; unfold cs; rewrite map_length; exact Hwf | exact Hcs]).
  assert (HcPmuA : is_closed (pair_sub_ty sigma muA) = true) by (apply is_closed_pair_sub_ty; auto).
  set (P0 := psubs_pair sigma (TyMu H) alphas).
  assert (HP0_1 : has_type [muC] P0 (pair_sub_ty sigma muA))
    by (exact (has_type_psubs_pair (TyMu H) sigma alphas Hs Halp Hwf)).
  assert (HP0_G : has_type (muC :: G) P0 (pair_sub_ty sigma muA))
    by (apply closed1_weaken_ctx; [exact HcMuC | exact Hctx | exact HP0_1]).
  set (M := TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)).
  assert (HM : has_type (muS :: G) M muC).
  { change muC with (ty_inst cs (TyMu H)).
    apply (T_Map (muS :: G) (TyMu H) src cs (TmVar 0) _
             ltac:(apply wf_ctx_cons; [exact HcMuS | exact Hctx])
             ltac:(simpl; rewrite Hlen; exact Hwf) Hsrc Hcs Hlen_cs
             (T_Var (muS :: G) 0 muS ltac:(apply wf_ctx_cons; [exact HcMuS | exact Hctx]) eq_refl)
             (has_type_branches_weaken G muS src cs bs Hctx HcMuS Hsrc Hbs)). }
  assert (Hd5 : muIPV_nd G Delta
    (FmEq muC (TmMap (TyMu H) (TmIn F_S v0) bs) (TmIn F_C (TmMap H v0 (M :: bs)))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_Mu Intuitionistic G H src cs bs v0 Hctx
                                            ltac:(rewrite Hlen; exact Hwf) Hsrc Hcs Hlen_cs Hbs Hv0)]).
  pose proof (ipv_eq_cong G Delta muC (pair_sub_ty sigma muA) P0 _ _ HP0_G Hd5) as Hc1.
  pose proof (unfold_mu_cons_ty_inst src H ltac:(rewrite Hlen; exact Hwf) Hsrc) as HunfS;
    change (ty_inst src (TyMu H)) with muS in HunfS; fold F_S in HunfS.
  pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs) as HunfC;
    change (ty_inst cs (TyMu H)) with muC in HunfC; fold F_C in HunfC.
  pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
    change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
  assert (Hv0' : has_type G v0 (ty_inst (muS :: src) H)) by (rewrite <- HunfS; exact Hv0).
  set (w0 := TmMap H v0 (M :: bs)).
  assert (Hw0' : has_type G w0 (ty_inst (muC :: cs) H)).
  { apply (T_Map G H (muS :: src) (muC :: cs) v0 (M :: bs) Hctx
             ltac:(simpl; rewrite Hlen; exact Hwf)
             ltac:(simpl; rewrite HcMuS, Hsrc; reflexivity)
             ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
             ltac:(simpl; lia) Hv0'
             (TB_Cons G muS muC M src cs bs HM Hbs)). }
  assert (Hw0 : has_type G w0 (unfold_mu F_C)) by (rewrite HunfC; exact Hw0').
  pose proof (Hbeta G Delta w0 HDel Hw0) as Hc2.
  pose proof (map_subst_closed_nd H G Delta [muC] [pair_sub_ty sigma muA] cs [P0] w0
                ltac:(simpl; unfold cs; rewrite map_length; exact Hwf)
                ltac:(simpl; rewrite HcMuC; reflexivity)
                ltac:(simpl; rewrite HcPmuA; reflexivity) Hcs eq_refl HDel
                (TB_Cons G muC (pair_sub_ty sigma muA) P0 [] [] [] HP0_G (TB_Nil G)) Hw0') as Hmsc.
  simpl app in Hmsc; fold F_C in Hmsc.
  pose proof (map_comp_nd H G Delta (muS :: src) (muC :: cs) (pair_sub_ty sigma muA :: cs)
                (M :: bs) (P0 :: id_branches cs) v0
                ltac:(simpl; rewrite Hlen; exact Hwf)
                ltac:(simpl; rewrite HcMuS, Hsrc; reflexivity)
                ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
                ltac:(simpl; rewrite HcPmuA, Hcs; reflexivity)
                ltac:(simpl; lia) eq_refl HDel
                (TB_Cons G muS muC M src cs bs HM Hbs)
                (TB_Cons G muC (pair_sub_ty sigma muA) P0 cs cs (id_branches cs) HP0_G (has_type_id_branches G cs Hctx Hcs))
                Hv0') as Hmc.
  assert (Hcb : comp_branches (M :: bs) (P0 :: id_branches cs) = tm_subst0 M P0 :: bs).
  { simpl; rewrite (comp_br_closed1 muC (pair_sub_ty sigma muA) P0 M HP0_1),
      (comp_branches_id_r bs cs ltac:(rewrite (has_type_branches_length _ _ _ _ Hbs); exact Hlen_cs));
    reflexivity. }
  rewrite Hcb in Hmc.
  assert (Hmid : muIPV_nd G Delta
    (FmEq (ty_inst (map (pair_sub_ty sigma) (muA :: alphas)) H)
      (TmMap F_C w0 [P0])
      (TmMap H v0 (tm_subst0 M P0 :: bs)))).
  { change (map (pair_sub_ty sigma) (muA :: alphas)) with (pair_sub_ty sigma muA :: cs).
    eapply ipv_eq_trans; [exact Hmsc | exact Hmc]. }
  set (PS := psubs_pair sigma H (muA :: alphas)).
  set (t_in_step := let v := TmIn F_A (TmFst PS) in TmPair v (prepend_self muA sigma v (TmSnd PS))).
  set (cH := ty_inst (map (pair_sub_ty sigma) (muA :: alphas)) H).
  assert (HcH : is_closed cH = true)
    by (apply is_closed_inst; [simpl; rewrite map_length; exact Hwf | apply forallb_closed_map_pair_sub; [exact Hs | simpl; rewrite HcMuA, Halp; reflexivity]]).
  assert (HPS1 : has_type [cH] PS (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
    by (apply has_type_psubs_pair; [exact Hs | simpl; rewrite HcMuA, Halp; reflexivity | simpl; exact Hwf]).
  assert (Hf_step1 : has_type [cH] t_in_step (pair_sub_ty sigma muA)).
  { unfold t_in_step; simpl.
    assert (Hv : has_type [cH] (TmIn F_A (TmFst PS)) muA)
      by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPS1]).
    apply T_Pair; [exact Hv | apply has_type_prepend_self; [exact Hs | exact Hv | eapply T_Snd; exact HPS1]]. }
  pose proof (ipv_eq_cong G Delta cH (pair_sub_ty sigma muA) t_in_step _ _
                (closed1_weaken_ctx _ _ _ G HcH Hctx Hf_step1) Hmid) as Hc3.
  assert (Hsub_step : forall t,
    tm_subst0 t t_in_step =
    let q := tm_subst0 t PS in
    let v := TmIn F_A (TmFst q) in
    TmPair v (prepend_self muA sigma v (TmSnd q))).
  { intro t; unfold t_in_step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
  rewrite !Hsub_step in Hc3.
  unfold psubs_map; fold cs F_S F_A F_C muA P0 PS M w0.
  eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | exact Hc3]].
Qed.

(** *** Open-Type Pair-Quadratic Norm Bound and Unconditional [\mu]-Unfolding *)

Lemma lift_branch_quad_hyp : forall G Delta D1 src_j dst_j sigma s_u s_v u v1 bj,
  is_closed sigma = true ->
  is_closed src_j = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm G) D1 ->
  (forall p, In p Delta -> In p D1) ->
  has_type G u s_u ->
  has_type G v1 s_v ->
  muIPV_nd G D1 (FmSub s_v s_u v1 u) ->
  muIPV_nd (src_j :: G)
    (FmSub src_j s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst bj)) (TmNorm (TmVar 0)))
           (FmSub TyN1 TyN1 (TmNorm (TmSnd bj))
             (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))) ->
  has_type (src_j :: G) bj (pair_sub_ty sigma dst_j) ->
  muIPV_nd (src_j :: G)
    (FmSub src_j s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst bj)) (TmNorm (TmVar 0)))
           (FmSub TyN1 TyN1 (TmNorm (TmSnd bj))
             (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
Proof.
  intros G Delta D1 src_j dst_j sigma s_u s_v u v1 bj Hs Hsrc_j HDel HD1 Hinc Hu Hv1 Hsub Hbr _.
  set (G1 := src_j :: G).
  set (D2 := FmSub src_j s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) src_j)
    by (apply T_Var; [apply wf_ctx_cons; [exact Hsrc_j | eapply has_type_wf_ctx; exact Hu] | reflexivity]).
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  assert (Hv1_u : muIPV_nd G1 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift u))).
  { pose proof (ND_Weak _ _ G D1 src_j _ Hsrc_j Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G1 D2 (FmSub src_j s_u (TmVar 0) (tm_shift u))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [apply wf_ctx_cons; [exact Hsrc_j | eapply has_type_wf_ctx; exact Hu] | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr);
    [ constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact HD2]
    | intros p [-> | Hp]; [left; reflexivity | right; right; apply in_map_iff in Hp as [q [<- Hq]]; apply in_map, Hinc; exact Hq] ].
Qed.

Lemma lift_branch_quad_shift_ctx : forall G Delta D1 rho src_j (sigma : ty) s_u s_v u v1 bj,
  is_closed rho = true ->
  is_closed src_j = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) D1 ->
  (forall p, In p (map fm_shift Delta) -> In p D1) ->
  has_type G u s_u ->
  has_type (rho :: G) v1 s_v ->
  muIPV_nd (rho :: G) D1 (FmSub s_v s_u v1 (tm_shift u)) ->
  muIPV_nd (src_j :: G)
    (FmSub src_j s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst bj)) (TmNorm (TmVar 0)))
           (FmSub TyN1 TyN1 (TmNorm (TmSnd bj))
             (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))) ->
  muIPV_nd (src_j :: rho :: G)
    (FmSub src_j s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (tm_ren (up_ren S) bj))) (TmNorm (TmVar 0)))
           (FmSub TyN1 TyN1 (TmNorm (TmSnd (tm_ren (up_ren S) bj)))
             (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
Proof.
  intros G Delta D1 rho src_j sigma s_u s_v u v1 bj Hrho Hsrc_j HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := rho :: G); set (G2 := src_j :: G1).
  set (D2 := FmSub src_j s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G2 (TmVar 0) src_j) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                (src_j :: G) G2 (up_ren S) _ _ Hbr ltac:(solve_ctx)
                (fun k a Hk => match k return nth_error (src_j :: G) k = Some a -> nth_error G2 (up_ren S k) = Some a with
                               | 0 => fun E => E | S k' => fun E => E end Hk)) as Hbr_r.
  cbn [map] in Hbr_r.
  assert (Hren_goal :
    fm_ren (up_ren S)
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst bj)) (TmNorm (TmVar 0)))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd bj))
               (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))) =
    FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (tm_ren (up_ren S) bj))) (TmNorm (TmVar 0)))
          (FmSub TyN1 TyN1 (TmNorm (TmSnd (tm_ren (up_ren S) bj)))
            (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
  { cbn [fm_ren];
      change (tm_ren (up_ren S) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
        with (TmMul (tm_ren (up_ren S) (nat_tally 8)) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))));
      rewrite tm_ren_nat_tally; reflexivity. }
  rewrite Hren_goal in Hbr_r.
  assert (Hren_sub :
    fm_ren (up_ren S) (FmSub src_j s_u (TmVar 0) (tm_shift u)) =
    FmSub src_j s_u (TmVar 0) (tm_shift (tm_shift u))).
  { cbn [fm_ren tm_ren up_ren]; f_equal; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
  rewrite Hren_sub in Hbr_r.
  assert (Hv1_u : muIPV_nd G2 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u)))).
  { pose proof (ND_Weak _ _ G1 D1 src_j _ Hsrc_j Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G2 D2 (FmSub src_j s_u (TmVar 0) (tm_shift (tm_shift u)))).
  { eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] | exact Hv1_u]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr_r).
  - constructor; [apply WF_Sub; [exact Hx0 | repeat (apply has_type_weaken; auto)] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right; apply in_map_iff in Hp as [q [<- Hq]].
    apply in_map_iff in Hq as [q0 [<- Hq0]].
    assert (Heq_sh : fm_ren (up_ren S) (fm_shift q0) = fm_shift (fm_shift q0))
      by (unfold fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro k; reflexivity).
    rewrite Heq_sh; apply in_map, Hinc, in_map; exact Hq0.
Qed.

Lemma psubs_map_quad_bound_nd : forall K sigma G Delta src alphas bs u,
  is_closed sigma = true ->
  wf_ty (length alphas) K = true ->
  forallb is_closed src = true ->
  forallb is_closed alphas = true ->
  length src = length alphas ->
  Forall (wf_fm G) Delta ->
  has_type_branches G src (map (pair_sub_ty sigma) alphas) bs ->
  has_type G u (ty_inst src K) ->
  (forall j sj bj,
     nth_error src j = Some sj ->
     nth_error bs j = Some bj ->
     muIPV_nd (sj :: G)
       (FmSub sj (ty_inst src K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst bj)) (TmNorm (TmVar 0)))
              (FmSub TyN1 TyN1 (TmNorm (TmSnd bj))
                (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))) ->
  muIPV_nd G Delta
    (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas K u bs))) (TmNorm u))
           (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas K u bs)))
             (TmMul (nat_tally 8) (TmMul (TmNorm u) (TmNorm u))))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros sigma G Delta src alphas bs u Hs Hwf Hsrc Halp Hlen HDel Hbs Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_psubs_map_gen TyZero sigma src alphas G u bs Hs Hsrc Halp Hlen Hwf Hu Hbs) as Hpm.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst src TyZero) with TyZero in Hu.
    apply ND_BotE;
      [ apply WF_And;
          [ apply WF_Sub; [eapply T_Norm; eapply T_Fst; exact Hpm | eapply T_Norm; exact Hu]
          | apply WF_Sub; [eapply T_Norm; eapply T_Snd; exact Hpm | apply T_Mul; [apply has_type_nat_tally; exact Hctx | apply T_Mul; eapply T_Norm; exact Hu]] ]
      | apply ND_Ax; [exact HDel | exact (Ax_D1_Zero Intuitionistic G u Hu)] ].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst src TyOne) with TyOne in Hu.
    unfold psubs_map; simpl psubs_pair.
    assert (Heq_p :
      tm_subst0 (TmMap TyOne u bs) (TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma))) =
      TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma)))
      by (unfold tm_subst0, prepend_self; destruct (ty_eq_dec TyOne sigma); reflexivity).
    rewrite Heq_p.
    set (pr := prepend_self TyOne sigma TmUnit (TmNil sigma)).
    assert (Hpr : has_type G pr (TyList sigma))
      by (apply has_type_prepend_self; [exact Hs | apply T_Unit; exact Hctx | apply has_type_Nil; auto]).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hf_n : has_type (TyOne :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta TyOne TyN1 _ _ _ Hf_n Hu1) as Hnu_eq; unfold tm_subst0 in Hnu_eq; simpl in Hnu_eq.
    assert (Hn_unit : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
      by (apply ND_Ax; [exact HDel | exact (Ax_N2_Unit Intuitionistic G Hctx)]).
    assert (Hnu_1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm u) (TmSucc TmZeroN1)))
      by (eapply ipv_eq_trans; [exact Hnu_eq | exact Hn_unit]).
    assert (Hfst : muIPV_nd G Delta (FmEq TyOne (TmFst (TmPair TmUnit pr)) TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    assert (Hsnd : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (TmPair TmUnit pr)) pr))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    pose proof (ipv_eq_cong G Delta TyOne TyN1 _ _ _ Hf_n Hfst) as Hnfst; unfold tm_subst0 in Hnfst; simpl in Hnfst.
    assert (Hf_nl : has_type (TyList sigma :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta (TyList sigma) TyN1 _ _ _ Hf_nl Hsnd) as Hnsnd; unfold tm_subst0 in Hnsnd; simpl in Hnsnd.
    apply ND_AndI.
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnu_eq | apply sub_refl_nd; [reflexivity | exact HDel | apply T_Norm with (sigma := TyOne), T_Unit; exact Hctx]].
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd |].
      pose proof (prepend_self_norm_le_nd G Delta TyOne sigma TmUnit (TmNil sigma) Hs HDel (T_Unit G Hctx) (has_type_Nil G sigma Hs Hctx)) as Hpn.
      eapply ipv_sub_trans; [exact Hpn |].
      (* 3 + (||unit|| + ||nil||) = 3 + (1 + 3), while ||nil|| = 3 <= 8 * 0^2 + ...? Wait:
         Use quad8_succ_nd with m := TmZeroN1!!
         At m = 0, TmSucc 0 = ||TmUnit|| = ||u||!
         ||nil|| = 3? No, wait: 3 + (1 + 3) = 7, while quad8_succ_nd at m = 0 bounds 3 + (1 + 0) = 4 <= 8 * 1^2 = 8!
         Even simpler: ||nil|| = 3, ||unit|| = 1, so 3 + (1 + 3) = 7 <= 8 = 8 * (1 * 1) = 8 * (||u|| * ||u||)! *)
      pose proof (norm_Nil_eq_3_nd G Delta sigma Hs Hctx HDel) as Hnn.
      pose proof (ipv_add_cong_nd G Delta (nat_tally 3) (nat_tally 3) _ _
                    (ND_EqI _ _ _ _ _ _ HDel (has_type_nat_tally 3 G Hctx))
                    (ipv_add_cong_nd G Delta _ _ _ _ Hn_unit Hnn)) as Hlhs_eq.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hlhs_eq |].
      pose proof (ipv_mul_cong_nd G Delta (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HDel (has_type_nat_tally 8 G Hctx))
                    (ipv_mul_cong_nd G Delta _ _ _ _ Hnu_1 Hnu_1)) as Hrhs_eq.
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hrhs_eq |].
      (* Prove 3 + (1 + 3) <= 8 * (1 * 1) directly on closed tallies! *)
      Transparent nat_tally.
      assert (H1_1 : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1)) (TmSucc TmZeroN1))).
      { assert (Ha : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (TmSucc TmZeroN1))
                       (TmAdd (TmSucc TmZeroN1) (TmMul TmZeroN1 (TmSucc TmZeroN1)))))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulSucc Intuitionistic G _ _ (has_type_ZeroN1 G Hctx) (has_type_nat_tally 1 G Hctx))]).
        assert (Hb : muIPV_nd G Delta (FmEq TyN1 (TmMul TmZeroN1 (TmSucc TmZeroN1)) TmZeroN1))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulZero Intuitionistic G _ (has_type_nat_tally 1 G Hctx))]).
        pose proof (ipv_inst1 G Delta TyN1 (TmSucc TmZeroN1) _ HDel (has_type_nat_tally 1 G Hctx) add_zero_r_prv) as Hc;
          cbn [fm_subst tm_subst scons] in Hc;
          change (tm_subst (scons (TmSucc TmZeroN1) TmVar) TmZeroN1) with TmZeroN1 in Hc.
        eapply ipv_eq_trans; [exact Ha | eapply ipv_eq_trans;
          [apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | exact (has_type_nat_tally 1 G Hctx)] | exact Hb] | exact Hc]]. }
      assert (H8_1 : muIPV_nd G Delta (FmEq TyN1 (TmMul (nat_tally 8) (TmSucc TmZeroN1)) (nat_tally 8))).
      { pose proof (ipv_inst2 G Delta TyN1 TyN1 (nat_tally 8) (TmSucc TmZeroN1) _ HDel
                      (has_type_nat_tally 8 G Hctx) (has_type_nat_tally 1 G Hctx) mul_comm_prv) as Hc1;
          cbn [fm_subst tm_subst scons] in Hc1.
        assert (Hc2 : muIPV_nd G Delta (FmEq TyN1 (TmMul (TmSucc TmZeroN1) (nat_tally 8))
                        (TmAdd (nat_tally 8) (TmMul TmZeroN1 (nat_tally 8)))))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulSucc Intuitionistic G _ _ (has_type_ZeroN1 G Hctx) (has_type_nat_tally 8 G Hctx))]).
        assert (Hc3 : muIPV_nd G Delta (FmEq TyN1 (TmMul TmZeroN1 (nat_tally 8)) TmZeroN1))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_MulZero Intuitionistic G _ (has_type_nat_tally 8 G Hctx))]).
        pose proof (ipv_inst1 G Delta TyN1 (nat_tally 8) _ HDel (has_type_nat_tally 8 G Hctx) add_zero_r_prv) as Hc4;
          cbn [fm_subst tm_subst scons] in Hc4;
          change (tm_subst (scons (nat_tally 8) TmVar) TmZeroN1) with TmZeroN1 in Hc4.
        eapply ipv_eq_trans; [exact Hc1 | eapply ipv_eq_trans; [exact Hc2 | eapply ipv_eq_trans;
          [apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | exact (has_type_nat_tally 8 G Hctx)] | exact Hc3] | exact Hc4]]]. }
      eapply ipv_sub_eq_r;
        [ apply ipv_eq_sym; eapply ipv_eq_trans;
            [ apply ipv_mul_cong_nd; [apply ND_EqI; [exact HDel | exact (has_type_nat_tally 8 G Hctx)] | exact H1_1]
            | exact H8_1 ] |].
      (* And 3 + (1 + 3) = 7 <= 8 *)
      assert (H13 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (nat_tally 3)) (nat_tally 4))).
      { assert (Ha : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (nat_tally 3)) (TmSucc (TmAdd TmZeroN1 (nat_tally 3)))))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_ZeroN1 G Hctx) (has_type_nat_tally 3 G Hctx))]).
        assert (Hb : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 (nat_tally 3)) (nat_tally 3)))
          by (apply ND_Ax; [exact HDel | exact (Ax_N1_AddZero Intuitionistic G _ (has_type_nat_tally 3 G Hctx))]).
        eapply ipv_eq_trans; [exact Ha | apply ipv_succ_cong_nd; exact Hb]. }
      pose proof (add_3_l_eq_nd G Delta (nat_tally 4) HDel (has_type_nat_tally 4 G Hctx)) as H34.
      eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym; eapply ipv_eq_trans;
            [ apply ipv_add_cong_nd; [apply ND_EqI; [exact HDel | exact (has_type_nat_tally 3 G Hctx)] | exact H13]
            | exact H34 ] |].
      exact (n_sub_succ_n_nd G Delta (nat_tally 7) HDel (has_type_nat_tally 7 G Hctx)).
      Local Opaque nat_tally.
  - (* TyVar j *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    destruct (nth_error src j) as [sj|] eqn:Esj; [| apply nth_error_None in Esj; lia].
    assert (Ecj : nth_error (map (pair_sub_ty sigma) alphas) j = Some (pair_sub_ty sigma aj))
      by (rewrite nth_error_map, Eaj; reflexivity).
    destruct (has_type_branches_nth G src (map (pair_sub_ty sigma) alphas) bs j sj (pair_sub_ty sigma aj) Hbs Esj Ecj)
      as [bj [Ebj Hbj_t]].
    assert (HinstS : ty_inst src (TyVar j) = sj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Esj; reflexivity).
    assert (Hsj : is_closed sj = true) by (exact (forallb_closed_nth _ _ _ Hsrc Esj)).
    pose proof (Hbr j sj bj Esj Ebj) as Hbr_j.
    rewrite HinstS in Hu, Hbr_j.
    assert (HwSub : wf_fm (sj :: G) (FmSub sj sj (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Huu : muIPV_nd G Delta (fm_subst0 u (FmSub sj sj (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Hsj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta sj u _ _ Hsj HDel Hu HwSub Hbr_j Huu) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst;
      change (tm_subst (scons u TmVar) (TmNorm (TmFst bj))) with (TmNorm (TmFst (tm_subst0 u bj))) in Hinst;
      change (tm_subst (scons u TmVar) (TmNorm (TmSnd bj))) with (TmNorm (TmSnd (tm_subst0 u bj))) in Hinst;
      change (tm_subst (scons u TmVar) (TmNorm (TmVar 0))) with (TmNorm u) in Hinst;
      change (tm_subst (scons u TmVar) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
        with (TmMul (tm_subst (scons u TmVar) (nat_tally 8)) (TmMul (TmNorm u) (TmNorm u))) in Hinst;
      rewrite tm_subst_nat_tally in Hinst.
    pose proof (psubs_map_var_eq_nd sigma src alphas G Delta j sj aj bj u bs
                  Hs Hsrc Halp Hlen HDel Hbs Esj Eaj Ebj Hu) as Hd5.
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    assert (Hf_nf : has_type (pair_sub_ty sigma aj :: G) (TmNorm (TmFst (TmVar 0))) TyN1)
      by (eapply T_Norm; eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [apply is_closed_pair_sub_ty; auto | exact Hctx] | reflexivity]).
    assert (Hf_ns : has_type (pair_sub_ty sigma aj :: G) (TmNorm (TmSnd (TmVar 0))) TyN1)
      by (eapply T_Norm; eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [apply is_closed_pair_sub_ty; auto | exact Hctx] | reflexivity]).
    pose proof (ipv_eq_cong G Delta (pair_sub_ty sigma aj) TyN1 _ _ _ Hf_nf Hd5) as Hnf; unfold tm_subst0 in Hnf at 1 2; simpl in Hnf.
    pose proof (ipv_eq_cong G Delta (pair_sub_ty sigma aj) TyN1 _ _ _ Hf_ns Hd5) as Hns; unfold tm_subst0 in Hns at 1 2; simpl in Hns.
    apply ND_AndI.
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnf | exact (ND_AndE1 _ _ _ _ _ _ Hinst)].
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hns | exact (ND_AndE2 _ _ _ _ _ _ Hinst)].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_psubs_map_gen (TySum K1 K2) sigma src alphas G u bs Hs Hsrc Halp Hlen Hwf Hu Hbs) as Hpm.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (cs := map (pair_sub_ty sigma) alphas).
    assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
    set (sS1 := ty_inst src K1); set (sS2 := ty_inst src K2).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsS1 : is_closed sS1 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf1 | exact Hsrc]).
    assert (HsS2 : is_closed sS2 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf2 | exact Hsrc]).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst src (TySum K1 K2)) with (TySum sS1 sS2) in Hu.
    set (Goal :=
      FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs))) (TmNorm u))
            (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs)))
              (TmMul (nat_tally 8) (TmMul (TmNorm u) (TmNorm u))))).
    assert (HwGoal : wf_fm G Goal).
    { apply WF_And.
      - apply WF_Sub; [eapply T_Norm; eapply T_Fst; exact Hpm | eapply T_Norm; exact Hu].
      - apply WF_Sub; [eapply T_Norm; eapply T_Snd; exact Hpm |].
        apply T_Mul; [apply has_type_nat_tally; exact Hctx | apply T_Mul; eapply T_Norm; exact Hu]. }
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sS1 (TySum sS1 sS2) u
                             (FmEq (TySum sS1 sS2) (tm_shift u) (TmInl sS1 sS2 (TmVar 0))))
                           (FmBExistsSub sS2 (TySum sS1 sS2) u
                             (FmEq (TySum sS1 sS2) (tm_shift u) (TmInr sS1 sS2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Intuitionistic G sS1 sS2 u Hu)]).
    eapply ND_OrE; [exact Hexh | |].
    + set (ExL := FmBExistsSub sS1 (TySum sS1 sS2) u
                    (FmEq (TySum sS1 sS2) (tm_shift u) (TmInl sS1 sS2 (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [exact HsS1 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HsS2 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExL :: Delta) sS1 (TySum sS1 sS2) u
                (FmEq (TySum sS1 sS2) (tm_shift u) (TmInl sS1 sS2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExL :: Delta) ExL Hctx (Forall_cons _ HwExL HDel) (or_introl eq_refl))).
      set (G1 := sS1 :: G).
      set (D1 := FmSub sS1 (TySum sS1 sS2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sS1 sS2) (tm_shift u) (TmInl sS1 sS2 (TmVar 0)) ::
                 map fm_shift (ExL :: Delta)).
      assert (Hv1 : has_type G1 (TmVar 0) sS1) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv1 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsS1 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 src cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren];
        change (tm_ren S (TmNorm (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs))))
          with (TmNorm (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs))));
        change (tm_ren S (TmNorm (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs))))
          with (TmNorm (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs))));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs';
        change (tm_ren S (TmMul (nat_tally 8) (TmMul (TmNorm u) (TmNorm u))))
          with (TmMul (tm_ren S (nat_tally 8)) (TmMul (TmNorm (tm_shift u)) (TmNorm (tm_shift u))));
        rewrite tm_ren_nat_tally;
        change (tm_ren S (TmNorm u)) with (TmNorm (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sS1 sS2) (tm_shift u) (TmInl sS1 sS2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sS1 (TySum sS1 sS2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sS1 sS2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map_gen (TySum K1 K2) sigma src alphas _ _ _ Hs Hsrc Halp Hlen
                     ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sS1 sS2 :: G1) 0 (TySum sS1 sS2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sS1 sS2) src cs bs' ltac:(solve_ctx) ltac:(solve_closed) Hsrc Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sS1 sS2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInl sS1 sS2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInl sS1 sS2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumL_eq_nd K1 K2 sigma src alphas G1 D1 (TmVar 0) bs'
                    Hs Hsrc Halp Hlen Hwf1 Hwf2 HD1 Hbs' Hv1) as HstepL; fold sS1 sS2 sA1 sA2 in HstepL.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p1 := psubs_map sigma alphas K1 (TmVar 0) bs' in
           let w1 := TmInl sA1 sA2 (TmFst p1) in
           TmPair w1 (prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepL]).
      assert (HIH1 : muIPV_nd G1 D1
        (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas K1 (TmVar 0) bs'))) (TmNorm (TmVar 0)))
               (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas K1 (TmVar 0) bs')))
                 (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))).
      { apply (IH1 sigma G1 D1 src alphas bs' (TmVar 0) Hs Hwf1 Hsrc Halp Hlen HD1 Hbs' Hv1).
        intros j sj bj' Esj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_quad_shift_ctx G Delta D1 sS1 sj sigma (TySum sS1 sS2) sS1 u (TmVar 0) bj0
                 HsS1 (forallb_closed_nth _ _ _ Hsrc Esj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv1 Hsub_v1 (Hbr j sj bj0 Esj Ebj0)). }
      set (p1 := psubs_map sigma alphas K1 (TmVar 0) bs').
      assert (Hp1_t : has_type G1 p1 (pair_sub_ty sigma sA1))
        by (apply (has_type_psubs_map_gen K1 sigma src alphas G1 (TmVar 0) bs' Hs Hsrc Halp Hlen Hwf1 Hv1 Hbs')).
      set (w1 := TmInl sA1 sA2 (TmFst p1)).
      assert (Hw1_t : has_type G1 w1 (TySum sA1 sA2)) by (apply T_Inl; [exact HsA2 | eapply T_Fst; exact Hp1_t]).
      set (pr1 := prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)).
      assert (Hpr1_t : has_type G1 pr1 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw1_t | eapply T_Snd; exact Hp1_t]).
      assert (HcPS : is_closed (pair_sub_ty sigma (TySum sA1 sA2)) = true)
        by (apply is_closed_pair_sub_ty; [exact Hs | solve_closed]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w1)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr1)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hf_nA : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nL : has_type (TyList sigma :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nS : has_type (TySum sS1 sS2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nA Hfst_eq) as Hnfst; unfold tm_subst0 in Hnfst; simpl in Hnfst.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nL Hsnd_eq) as Hnsnd; unfold tm_subst0 in Hnsnd; simpl in Hnsnd.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInl sS1 sS2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inl Intuitionistic G1 sS1 sS2 (TmVar 0) HsS2 Hv1)]).
      assert (Hnu : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (tm_shift u)) (TmSucc (TmNorm (TmVar 0)))))
        by (eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2]).
      assert (Hnw1 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm w1) (TmSucc (TmNorm (TmFst p1)))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inl Intuitionistic G1 sA1 sA2 (TmFst p1) HsA2 (T_Fst _ _ _ _ Hp1_t))]).
      assert (Hw1_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm w1) (TmSucc (TmNorm (TmVar 0)))))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnw1 | apply ipv_succ_mono; exact (ND_AndE1 _ _ _ _ _ _ HIH1)]).
      apply ND_AndI.
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnu | exact Hw1_le].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd |].
        pose proof (prepend_self_norm_le_nd G1 D1 (TySum sA1 sA2) sigma w1 (TmSnd p1) Hs HD1 Hw1_t (T_Snd _ _ _ _ Hp1_t)) as Hpn;
          fold pr1 in Hpn.
        eapply ipv_sub_trans; [exact Hpn |].
        assert (Hadd_le : muIPV_nd G1 D1
          (FmSub TyN1 TyN1
            (TmAdd (nat_tally 3) (TmAdd (TmNorm w1) (TmNorm (TmSnd p1))))
            (TmAdd (nat_tally 3) (TmAdd (TmSucc (TmNorm (TmVar 0)))
              (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))))).
        { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; solve_ctx] |].
          apply ipv_add_le_mono_nd; [exact Hw1_le | exact (ND_AndE2 _ _ _ _ _ _ HIH1)]. }
        eapply ipv_sub_trans; [exact Hadd_le |].
        pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                      (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                      (ipv_mul_cong_nd G1 D1 _ _ _ _ Hnu Hnu)) as Hsq_u.
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_u |].
        apply quad8_succ_nd; [exact HD1 | eapply T_Norm; exact Hv1].
    + (* Right sum branch: symmetric *)
      set (ExR := FmBExistsSub sS2 (TySum sS1 sS2) u
                    (FmEq (TySum sS1 sS2) (tm_shift u) (TmInr sS1 sS2 (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [exact HsS2 | exact Hu | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [exact HsS1 | apply T_Var; [solve_ctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G (ExR :: Delta) sS2 (TySum sS1 sS2) u
                (FmEq (TySum sS1 sS2) (tm_shift u) (TmInr sS1 sS2 (TmVar 0))) Goal
                HwGoal Hu (ND_Hyp _ _ G (ExR :: Delta) ExR Hctx (Forall_cons _ HwExR HDel) (or_introl eq_refl))).
      set (G1 := sS2 :: G).
      set (D1 := FmSub sS2 (TySum sS1 sS2) (TmVar 0) (tm_shift u) ::
                 FmEq (TySum sS1 sS2) (tm_shift u) (TmInr sS1 sS2 (TmVar 0)) ::
                 map fm_shift (ExR :: Delta)).
      assert (Hv2 : has_type G1 (TmVar 0) sS2) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv2 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsS2 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 src cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren];
        change (tm_ren S (TmNorm (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs))))
          with (TmNorm (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs))));
        change (tm_ren S (TmNorm (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs))))
          with (TmNorm (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs))));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs';
        change (tm_ren S (TmMul (nat_tally 8) (TmMul (TmNorm u) (TmNorm u))))
          with (TmMul (tm_ren S (nat_tally 8)) (TmMul (TmNorm (tm_shift u)) (TmNorm (tm_shift u))));
        rewrite tm_ren_nat_tally;
        change (tm_ren S (TmNorm u)) with (TmNorm (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sS1 sS2) (tm_shift u) (TmInr sS1 sS2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sS2 (TySum sS1 sS2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sS1 sS2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map_gen (TySum K1 K2) sigma src alphas _ _ _ Hs Hsrc Halp Hlen
                     ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sS1 sS2 :: G1) 0 (TySum sS1 sS2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sS1 sS2) src cs bs' ltac:(solve_ctx) ltac:(solve_closed) Hsrc Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sS1 sS2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInr sS1 sS2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInr sS1 sS2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumR_eq_nd K1 K2 sigma src alphas G1 D1 (TmVar 0) bs'
                    Hs Hsrc Halp Hlen Hwf1 Hwf2 HD1 Hbs' Hv2) as HstepR; fold sS1 sS2 sA1 sA2 in HstepR.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p2 := psubs_map sigma alphas K2 (TmVar 0) bs' in
           let w2 := TmInr sA1 sA2 (TmFst p2) in
           TmPair w2 (prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepR]).
      assert (HIH2 : muIPV_nd G1 D1
        (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas K2 (TmVar 0) bs'))) (TmNorm (TmVar 0)))
               (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas K2 (TmVar 0) bs')))
                 (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0))))))).
      { apply (IH2 sigma G1 D1 src alphas bs' (TmVar 0) Hs Hwf2 Hsrc Halp Hlen HD1 Hbs' Hv2).
        intros j sj bj' Esj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_quad_shift_ctx G Delta D1 sS2 sj sigma (TySum sS1 sS2) sS2 u (TmVar 0) bj0
                 HsS2 (forallb_closed_nth _ _ _ Hsrc Esj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv2 Hsub_v2 (Hbr j sj bj0 Esj Ebj0)). }
      set (p2 := psubs_map sigma alphas K2 (TmVar 0) bs').
      assert (Hp2_t : has_type G1 p2 (pair_sub_ty sigma sA2))
        by (apply (has_type_psubs_map_gen K2 sigma src alphas G1 (TmVar 0) bs' Hs Hsrc Halp Hlen Hwf2 Hv2 Hbs')).
      set (w2 := TmInr sA1 sA2 (TmFst p2)).
      assert (Hw2_t : has_type G1 w2 (TySum sA1 sA2)) by (apply T_Inr; [exact HsA1 | eapply T_Fst; exact Hp2_t]).
      set (pr2 := prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)).
      assert (Hpr2_t : has_type G1 pr2 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw2_t | eapply T_Snd; exact Hp2_t]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w2)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr2)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hf_nA : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nL : has_type (TyList sigma :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nS : has_type (TySum sS1 sS2 :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nA Hfst_eq) as Hnfst; unfold tm_subst0 in Hnfst; simpl in Hnfst.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nL Hsnd_eq) as Hnsnd; unfold tm_subst0 in Hnsnd; simpl in Hnsnd.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInr sS1 sS2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inr Intuitionistic G1 sS1 sS2 (TmVar 0) HsS1 Hv2)]).
      assert (Hnu : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (tm_shift u)) (TmSucc (TmNorm (TmVar 0)))))
        by (eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2]).
      assert (Hnw2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm w2) (TmSucc (TmNorm (TmFst p2)))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inr Intuitionistic G1 sA1 sA2 (TmFst p2) HsA1 (T_Fst _ _ _ _ Hp2_t))]).
      assert (Hw2_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm w2) (TmSucc (TmNorm (TmVar 0)))))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnw2 | apply ipv_succ_mono; exact (ND_AndE1 _ _ _ _ _ _ HIH2)]).
      apply ND_AndI.
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnu | exact Hw2_le].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd |].
        pose proof (prepend_self_norm_le_nd G1 D1 (TySum sA1 sA2) sigma w2 (TmSnd p2) Hs HD1 Hw2_t (T_Snd _ _ _ _ Hp2_t)) as Hpn;
          fold pr2 in Hpn.
        eapply ipv_sub_trans; [exact Hpn |].
        assert (Hadd_le : muIPV_nd G1 D1
          (FmSub TyN1 TyN1
            (TmAdd (nat_tally 3) (TmAdd (TmNorm w2) (TmNorm (TmSnd p2))))
            (TmAdd (nat_tally 3) (TmAdd (TmSucc (TmNorm (TmVar 0)))
              (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))))).
        { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; solve_ctx] |].
          apply ipv_add_le_mono_nd; [exact Hw2_le | exact (ND_AndE2 _ _ _ _ _ _ HIH2)]. }
        eapply ipv_sub_trans; [exact Hadd_le |].
        pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                      (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                      (ipv_mul_cong_nd G1 D1 _ _ _ _ Hnu Hnu)) as Hsq_u.
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_u |].
        apply quad8_succ_nd; [exact HD1 | eapply T_Norm; exact Hv2].
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (sS1 := ty_inst src K1); set (sS2 := ty_inst src K2).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsS1 : is_closed sS1 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf1 | exact Hsrc]).
    assert (HsS2 : is_closed sS2 = true) by (apply is_closed_inst; [rewrite Hlen; exact Hwf2 | exact Hsrc]).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst src (TyProd K1 K2)) with (TyProd sS1 sS2) in Hu.
    assert (Hu1 : has_type G (TmFst u) sS1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sS2) by (eapply T_Snd; exact Hu).
    pose proof (psubs_map_prod_eq_nd K1 K2 sigma src alphas G Delta u bs
                  Hs Hsrc Halp Hlen Hwf1 Hwf2 HDel Hbs Hu) as Hpm_eq; fold sA1 sA2 in Hpm_eq.
    assert (HIH1 : muIPV_nd G Delta
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas K1 (TmFst u) bs))) (TmNorm (TmFst u)))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas K1 (TmFst u) bs)))
               (TmMul (nat_tally 8) (TmMul (TmNorm (TmFst u)) (TmNorm (TmFst u))))))).
    { apply (IH1 sigma G Delta src alphas bs (TmFst u) Hs Hwf1 Hsrc Halp Hlen HDel Hbs Hu1).
      intros j sj bj Esj Ebj.
      destruct (nth_error alphas j) as [aj|] eqn:Eaj;
        [| apply nth_error_None in Eaj; assert (j < length src) by (apply nth_error_Some; rewrite Esj; discriminate); lia].
      destruct (has_type_branches_nth G src (map (pair_sub_ty sigma) alphas) bs j sj (pair_sub_ty sigma aj) Hbs Esj
                  ltac:(rewrite nth_error_map, Eaj; reflexivity)) as [bj' [Ebj' Hbj']].
      rewrite Ebj in Ebj'; inversion Ebj'; subst bj'.
      exact (lift_branch_quad_hyp G Delta Delta sj aj sigma (TyProd sS1 sS2) sS1 u (TmFst u) bj
               Hs (forallb_closed_nth _ _ _ Hsrc Esj) HDel HDel (fun p Hp => Hp)
               Hu Hu1 (fst_sub_nd _ _ _ _ _ HDel Hu) (Hbr j sj bj Esj Ebj) Hbj'). }
    assert (HIH2 : muIPV_nd G Delta
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma alphas K2 (TmSnd u) bs))) (TmNorm (TmSnd u)))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma alphas K2 (TmSnd u) bs)))
               (TmMul (nat_tally 8) (TmMul (TmNorm (TmSnd u)) (TmNorm (TmSnd u))))))).
    { apply (IH2 sigma G Delta src alphas bs (TmSnd u) Hs Hwf2 Hsrc Halp Hlen HDel Hbs Hu2).
      intros j sj bj Esj Ebj.
      destruct (nth_error alphas j) as [aj|] eqn:Eaj;
        [| apply nth_error_None in Eaj; assert (j < length src) by (apply nth_error_Some; rewrite Esj; discriminate); lia].
      destruct (has_type_branches_nth G src (map (pair_sub_ty sigma) alphas) bs j sj (pair_sub_ty sigma aj) Hbs Esj
                  ltac:(rewrite nth_error_map, Eaj; reflexivity)) as [bj' [Ebj' Hbj']].
      rewrite Ebj in Ebj'; inversion Ebj'; subst bj'.
      exact (lift_branch_quad_hyp G Delta Delta sj aj sigma (TyProd sS1 sS2) sS2 u (TmSnd u) bj
               Hs (forallb_closed_nth _ _ _ Hsrc Esj) HDel HDel (fun p Hp => Hp)
               Hu Hu2 (snd_sub_nd _ _ _ _ _ HDel Hu) (Hbr j sj bj Esj Ebj) Hbj'). }
    set (p1 := psubs_map sigma alphas K1 (TmFst u) bs).
    set (p2 := psubs_map sigma alphas K2 (TmSnd u) bs).
    assert (Hp1_t : has_type G p1 (pair_sub_ty sigma sA1))
      by (apply (has_type_psubs_map_gen K1 sigma src alphas G (TmFst u) bs Hs Hsrc Halp Hlen Hwf1 Hu1 Hbs)).
    assert (Hp2_t : has_type G p2 (pair_sub_ty sigma sA2))
      by (apply (has_type_psubs_map_gen K2 sigma src alphas G (TmSnd u) bs Hs Hsrc Halp Hlen Hwf2 Hu2 Hbs)).
    set (v := TmPair (TmFst p1) (TmFst p2)).
    assert (Hv_t : has_type G v (TyProd sA1 sA2)) by (apply T_Pair; [eapply T_Fst; exact Hp1_t | eapply T_Fst; exact Hp2_t]).
    set (app_l := TmApp sigma (TmSnd p1) (TmSnd p2)).
    assert (Happ_t : has_type G app_l (TyList sigma))
      by (apply has_type_App; [exact Hs | eapply T_Snd; exact Hp1_t | eapply T_Snd; exact Hp2_t]).
    set (pr := prepend_self (TyProd sA1 sA2) sigma v app_l).
    assert (Hpr_t : has_type G pr (TyList sigma)) by (apply has_type_prepend_self; auto).
    assert (Hfst_eq : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) (TmFst (psubs_map sigma alphas (TyProd K1 K2) u bs)) v)).
    { eapply ipv_eq_trans;
        [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Hsnd_eq : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TyProd K1 K2) u bs)) pr)).
    { eapply ipv_eq_trans;
        [ apply ipv_snd_cong_nd with (sigma := TyProd sA1 sA2); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Hf_nA : has_type (TyProd sA1 sA2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    assert (Hf_nL : has_type (TyList sigma :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    assert (Hf_nS : has_type (TyProd sS1 sS2 :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nA Hfst_eq) as Hnfst; unfold tm_subst0 in Hnfst; simpl in Hnfst.
    pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nL Hsnd_eq) as Hnsnd; unfold tm_subst0 in Hnsnd; simpl in Hnsnd.
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sS1 sS2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Eta Intuitionistic G sS1 sS2 u Hu)]).
    pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nS Heta) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
    assert (Hnu2 : muIPV_nd G Delta
      (FmEq TyN1 (TmNorm (TmPair (TmFst u) (TmSnd u))) (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_N2_Pair Intuitionistic G sS1 sS2 _ _ Hu1 Hu2)]).
    assert (Hnu : muIPV_nd G Delta (FmEq TyN1 (TmNorm u) (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
      by (eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2]).
    assert (Hnv : muIPV_nd G Delta (FmEq TyN1 (TmNorm v) (TmSucc (TmAdd (TmNorm (TmFst p1)) (TmNorm (TmFst p2))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_N2_Pair Intuitionistic G sA1 sA2 _ _ (T_Fst _ _ _ _ Hp1_t) (T_Fst _ _ _ _ Hp2_t))]).
    assert (Hv_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm v) (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnv | apply ipv_succ_mono, ipv_add_le_mono_nd; [exact (ND_AndE1 _ _ _ _ _ _ HIH1) | exact (ND_AndE1 _ _ _ _ _ _ HIH2)]]).
    apply ND_AndI.
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnu | exact Hv_le].
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd |].
      pose proof (prepend_self_norm_le_nd G Delta (TyProd sA1 sA2) sigma v app_l Hs HDel Hv_t Happ_t) as Hpn; fold pr in Hpn.
      eapply ipv_sub_trans; [exact Hpn |].
      pose proof (ipv_inst2 G Delta (TyList sigma) (TyList sigma) (TmSnd p1) (TmSnd p2) _ HDel
                    (T_Snd _ _ _ _ Hp1_t) (T_Snd _ _ _ _ Hp2_t) (app_norm_le_prv sigma Hs)) as Happ_le;
        cbn [fm_subst] in Happ_le; rewrite !tm_subst_Norm, !tm_subst_Add, tm_subst_App in Happ_le;
        cbn [tm_subst scons] in Happ_le; fold app_l in Happ_le.
      assert (Happ_q : muIPV_nd G Delta
        (FmSub TyN1 TyN1 (TmNorm app_l)
          (TmAdd (TmMul (nat_tally 8) (TmMul (TmNorm (TmFst u)) (TmNorm (TmFst u))))
                 (TmMul (nat_tally 8) (TmMul (TmNorm (TmSnd u)) (TmNorm (TmSnd u)))))))
        by (eapply ipv_sub_trans; [exact Happ_le | apply ipv_add_le_mono_nd; [exact (ND_AndE2 _ _ _ _ _ _ HIH1) | exact (ND_AndE2 _ _ _ _ _ _ HIH2)]]).
      assert (Hadd_le : muIPV_nd G Delta
        (FmSub TyN1 TyN1
          (TmAdd (nat_tally 3) (TmAdd (TmNorm v) (TmNorm app_l)))
          (TmAdd (nat_tally 3)
            (TmAdd (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))
              (TmAdd (TmMul (nat_tally 8) (TmMul (TmNorm (TmFst u)) (TmNorm (TmFst u))))
                     (TmMul (nat_tally 8) (TmMul (TmNorm (TmSnd u)) (TmNorm (TmSnd u))))))))).
      { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDel | apply has_type_nat_tally; exact Hctx] |].
        apply ipv_add_le_mono_nd; [exact Hv_le | exact Happ_q]. }
      eapply ipv_sub_trans; [exact Hadd_le |].
      pose proof (ipv_mul_cong_nd G Delta (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HDel (has_type_nat_tally 8 G Hctx))
                    (ipv_mul_cong_nd G Delta _ _ _ _ Hnu Hnu)) as Hsq_u.
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_u |].
      apply quad8_pair_nd; [exact HDel | eapply T_Norm; exact Hu1 | eapply T_Norm; exact Hu2].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    set (cs := map (pair_sub_ty sigma) alphas).
    assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
    set (F_S := ty_subst (up_ty (list_ty_subst src)) H).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (F_C := ty_subst (up_ty (list_ty_subst cs)) H).
    set (muS := TyMu F_S); set (muA := TyMu F_A); set (muC := TyMu F_C).
    assert (HcMuS : is_closed muS = true)
      by (change muS with (ty_inst src (TyMu H)); apply is_closed_inst; [simpl; rewrite Hlen; exact Hwf | exact Hsrc]).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    assert (HcMuC : is_closed muC = true)
      by (change muC with (ty_inst cs (TyMu H)); apply is_closed_inst; [simpl; unfold cs; rewrite map_length; exact Hwf | exact Hcs]).
    (* Substep A: Prove unconditional beta-unfolding of psubs_pair sigma (TyMu H) alphas on muC via iter_pair_quad_beta_nd *)
    assert (Hbeta_muC : forall G0 Delta0 w0,
      Forall (wf_fm G0) Delta0 ->
      has_type G0 w0 (unfold_mu F_C) ->
      muIPV_nd G0 Delta0
        (FmEq (pair_sub_ty sigma muA)
          (tm_subst0 (TmIn F_C w0) (psubs_pair sigma (TyMu H) alphas))
          (let q := tm_subst0 (TmMap F_C w0 [psubs_pair sigma (TyMu H) alphas])
                              (psubs_pair sigma H (muA :: alphas)) in
           let v := TmIn F_A (TmFst q) in
           TmPair v (prepend_self muA sigma v (TmSnd q))))).
    { intros G0 Delta0 w0 HDel0 Hw0.
      set (PS := psubs_pair sigma H (muA :: alphas)).
      set (step := let v := TmIn F_A (TmFst PS) in TmPair v (prepend_self muA sigma v (TmSnd PS))).
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (HPS_t : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] PS
                        (pair_sub_ty sigma (ty_inst (muA :: alphas) H))).
      { unfold F_C; rewrite (ty_subst0_up_list_ty_subst (pair_sub_ty sigma muA) cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs).
        change (pair_sub_ty sigma muA :: cs) with (map (pair_sub_ty sigma) (muA :: alphas)).
        apply has_type_psubs_pair; [exact Hs | simpl; rewrite HcMuA, Halp; reflexivity | simpl; exact Hwf]. }
      assert (Hstep_t : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] step (pair_sub_ty sigma muA)).
      { unfold step; simpl.
        assert (Hv : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] (TmIn F_A (TmFst PS)) muA)
          by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPS_t]).
        apply T_Pair; [exact Hv | apply has_type_prepend_self; [exact Hs | exact Hv | eapply T_Snd; exact HPS_t]]. }
      pose proof (iter_pair_quad_beta_nd F_C muA (TyList sigma) step HcMuC HcMuA (is_closed_TyList sigma Hs) Hstep_t) as Hipq.
      assert (Hit : muIPV_nd G0 Delta0
        (FmEq (pair_sub_ty sigma muA)
          (TmIter F_C (pair_sub_ty sigma muA) (TmIn F_C w0) step (tm_subst0 (TmIn F_C w0) psubs_mu_bound))
          (tm_subst0 (TmMap F_C w0 [TmIter F_C (pair_sub_ty sigma muA) (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound)]) step))).
      { apply Hipq; [| exact HDel0 | exact Hw0].
        intros Gs Ds vs gs HDs Hvs Hgs Hg_inv.
        pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctxs.
        pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs) as HunfC;
          change (ty_inst cs (TyMu H)) with muC in HunfC; fold F_C in HunfC.
        assert (Hvs' : has_type Gs vs (ty_inst (muC :: cs) H)) by (rewrite <- HunfC; exact Hvs).
        assert (HcPmuA : is_closed (pair_sub_ty sigma muA) = true) by (apply is_closed_pair_sub_ty; auto).
        pose proof (map_subst_closed_nd H Gs Ds [muC] [pair_sub_ty sigma muA] cs [gs] vs
                      ltac:(simpl; unfold cs; rewrite map_length; exact Hwf)
                      ltac:(simpl; rewrite HcMuC; reflexivity)
                      ltac:(simpl; rewrite HcPmuA; reflexivity) Hcs eq_refl HDs
                      (TB_Cons Gs muC (pair_sub_ty sigma muA) gs [] [] [] Hgs (TB_Nil Gs)) Hvs') as Hmsc.
        simpl app in Hmsc; fold F_C in Hmsc.
        set (cH := ty_inst (pair_sub_ty sigma muA :: cs) H).
        assert (HcH_eq : ty_subst0 (pair_sub_ty sigma muA) F_C = cH)
          by (unfold F_C, cH; apply (ty_subst0_up_list_ty_subst _ cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs)).
        assert (HcH : is_closed cH = true)
          by (rewrite <- HcH_eq; apply is_closed_subst0; [exact HcPmuA | exact HcMuC]).
        assert (Hf_st : has_type (cH :: Gs) step (pair_sub_ty sigma muA))
          by (apply closed1_weaken_ctx; [exact HcH | exact Hctxs | rewrite <- HcH_eq; exact Hstep_t]).
        pose proof (ipv_eq_cong Gs Ds cH (pair_sub_ty sigma muA) step _ _ Hf_st Hmsc) as Hcst.
        assert (HPS_cH : has_type [cH] PS (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
          by (rewrite <- HcH_eq; exact HPS_t).
        assert (Hst_sub : forall t,
          tm_subst0 t step =
          let q := tm_subst0 t PS in
          let v := TmIn F_A (TmFst q) in
          TmPair v (prepend_self muA sigma v (TmSnd q))).
        { intro t; unfold step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
        rewrite (Hst_sub (TmMap H vs (gs :: id_branches cs))) in Hcst.
        assert (Hbr_H : has_type_branches Gs (muC :: cs) (map (pair_sub_ty sigma) (muA :: alphas)) (gs :: id_branches cs))
          by (apply TB_Cons; [exact Hgs | apply has_type_id_branches; [exact Hctxs | exact Hcs]]).
        assert (HIH_s : muIPV_nd Gs Ds
          (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs)))) (TmNorm vs))
                 (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs))))
                   (TmMul (nat_tally 8) (TmMul (TmNorm vs) (TmNorm vs)))))).
        { apply (IHH sigma Gs Ds (muC :: cs) (muA :: alphas) (gs :: id_branches cs) vs
                   Hs ltac:(simpl; exact Hwf)
                   ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
                   ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                   ltac:(simpl; unfold cs; rewrite map_length; reflexivity)
                   HDs Hbr_H Hvs').
          intros [|j] sj bj Esj Ebj; simpl in *.
          - inversion Esj; inversion Ebj; subst sj bj; rewrite <- HunfC; exact Hg_inv.
          - unfold cs in Esj; rewrite nth_error_map in Esj.
            destruct (nth_error alphas j) as [aj|] eqn:Eaj; simpl in Esj; [inversion Esj; subst sj | discriminate].
            assert (Ecj : nth_error cs j = Some (pair_sub_ty sigma aj))
              by (unfold cs; rewrite nth_error_map, Eaj; reflexivity).
            pose proof (nth_error_id_branches cs j (pair_sub_ty sigma aj) Ecj) as Eij.
            rewrite Eij in Ebj; inversion Ebj; subst bj.
            assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
            assert (Hcaj : is_closed (pair_sub_ty sigma aj) = true) by (apply is_closed_pair_sub_ty; auto).
            set (G1s := pair_sub_ty sigma aj :: Gs).
            set (D1s := FmSub (pair_sub_ty sigma aj) (ty_inst (muC :: cs) H) (TmVar 0) (tm_shift vs) :: map fm_shift Ds).
            assert (Hz : has_type G1s (TmVar 0) (pair_sub_ty sigma aj)) by (apply T_Var; [solve_ctx | reflexivity]).
            assert (HD1s : Forall (wf_fm G1s) D1s).
            { unfold D1s; constructor;
                [ apply WF_Sub; [exact Hz | apply has_type_weaken; auto]
                | apply Forall_map_fm_shift; [exact Hcaj | exact HDs] ]. }
            apply ND_AndI.
            + exact (ipv_norm_mono G1s D1s _ _ _ _ (fst_sub_nd G1s D1s aj (TyList sigma) (TmVar 0) HD1s Hz)).
            + eapply ipv_sub_trans;
                [ exact (ipv_norm_mono G1s D1s _ _ _ _ (snd_sub_nd G1s D1s aj (TyList sigma) (TmVar 0) HD1s Hz))
                | apply n_le_mul8_sq_nd; [exact HD1s | eapply T_Norm; exact Hz] ]. }
        set (q_s := psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs)).
        assert (Hq_s : has_type Gs q_s (pair_sub_ty sigma (ty_inst (muA :: alphas) H))).
        { apply (has_type_psubs_map_gen H sigma (muC :: cs) (muA :: alphas) Gs vs (gs :: id_branches cs)
                   Hs ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
                   ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                   ltac:(simpl; unfold cs; rewrite map_length; reflexivity)
                   ltac:(simpl; exact Hwf) Hvs' Hbr_H). }
        set (v_s := TmIn F_A (TmFst q_s)).
        assert (Hv_s : has_type Gs v_s muA) by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact Hq_s]).
        set (pr_s := prepend_self muA sigma v_s (TmSnd q_s)).
        assert (Hpr_s : has_type Gs pr_s (TyList sigma))
          by (apply has_type_prepend_self; [exact Hs | exact Hv_s | eapply T_Snd; exact Hq_s]).
        fold PS in q_s; fold q_s v_s pr_s in Hcst.
        assert (Hfst_c : muIPV_nd Gs Ds (FmEq muA (TmFst (tm_subst0 (TmMap F_C vs [gs]) step)) v_s)).
        { eapply ipv_eq_trans;
            [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hcst
            | apply ND_Ax; [exact HDs | exact (Ax_D2_Fst Intuitionistic Gs muA (TyList sigma) v_s pr_s Hv_s Hpr_s)] ]. }
        assert (Hsnd_c : muIPV_nd Gs Ds (FmEq (TyList sigma) (TmSnd (tm_subst0 (TmMap F_C vs [gs]) step)) pr_s)).
        { eapply ipv_eq_trans;
            [ apply ipv_snd_cong_nd with (sigma := muA); exact Hcst
            | apply ND_Ax; [exact HDs | exact (Ax_D2_Snd Intuitionistic Gs muA (TyList sigma) v_s pr_s Hv_s Hpr_s)] ]. }
        assert (Hf_nm : has_type (muA :: Gs) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        assert (Hf_nl : has_type (TyList sigma :: Gs) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong Gs Ds muA TyN1 _ _ _ Hf_nm Hfst_c) as Hnfc; unfold tm_subst0 in Hnfc at 1 2; simpl in Hnfc.
        pose proof (ipv_eq_cong Gs Ds (TyList sigma) TyN1 _ _ _ Hf_nl Hsnd_c) as Hnsc; unfold tm_subst0 in Hnsc at 1 2; simpl in Hnsc.
        assert (Hn_inC : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm (TmIn F_C vs)) (TmSucc (TmNorm vs))))
          by (apply ND_Ax; [exact HDs | exact (Ax_N2_In Intuitionistic Gs F_C vs HcMuC Hvs)]).
        assert (Hn_vs : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm v_s) (TmSucc (TmNorm (TmFst q_s)))))
          by (apply ND_Ax; [exact HDs | exact (Ax_N2_In Intuitionistic Gs F_A (TmFst q_s) HcMuA (ltac:(rewrite HunfA; eapply T_Fst; exact Hq_s)))]).
        assert (Hvs_le : muIPV_nd Gs Ds (FmSub TyN1 TyN1 (TmNorm v_s) (TmSucc (TmNorm vs))))
          by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_vs | apply ipv_succ_mono; exact (ND_AndE1 _ _ _ _ _ _ HIH_s)]).
        apply ND_AndI.
        - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfc |].
          eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_inC | exact Hvs_le].
        - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsc |].
          pose proof (prepend_self_norm_le_nd Gs Ds muA sigma v_s (TmSnd q_s) Hs HDs Hv_s (T_Snd _ _ _ _ Hq_s)) as Hpn;
            fold pr_s in Hpn.
          eapply ipv_sub_trans; [exact Hpn |].
          assert (Hadd_le : muIPV_nd Gs Ds
            (FmSub TyN1 TyN1
              (TmAdd (nat_tally 3) (TmAdd (TmNorm v_s) (TmNorm (TmSnd q_s))))
              (TmAdd (nat_tally 3) (TmAdd (TmSucc (TmNorm vs))
                (TmMul (nat_tally 8) (TmMul (TmNorm vs) (TmNorm vs))))))).
          { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDs | apply has_type_nat_tally; exact Hctxs] |].
            apply ipv_add_le_mono_nd; [exact Hvs_le | exact (ND_AndE2 _ _ _ _ _ _ HIH_s)]. }
          eapply ipv_sub_trans; [exact Hadd_le |].
          pose proof (ipv_mul_cong_nd Gs Ds (nat_tally 8) (nat_tally 8) _ _
                        (ND_EqI _ _ _ _ _ _ HDs (has_type_nat_tally 8 Gs Hctxs))
                        (ipv_mul_cong_nd Gs Ds _ _ _ _ Hn_inC Hn_inC)) as Hsq_in.
          eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_in |].
          apply quad8_succ_nd; [exact HDs | eapply T_Norm; exact Hvs]. }
      assert (Heq_lhs : tm_subst0 (TmIn F_C w0) (psubs_pair sigma (TyMu H) alphas) =
        TmIter F_C (pair_sub_ty sigma muA) (TmIn F_C w0) step (tm_subst0 (TmIn F_C w0) psubs_mu_bound)).
      { simpl psubs_pair; fold cs F_C F_A muA PS step; unfold tm_subst0 at 1; cbn [tm_subst scons]; f_equal.
        exact (closed1_subst_up _ _ step _ Hstep_t). }
      assert (Heq_p0 : TmIter F_C (pair_sub_ty sigma muA) (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound) =
        psubs_pair sigma (TyMu H) alphas).
      { rewrite subst0_psubs_mu_bound; reflexivity. }
      assert (Heq_rhs : tm_subst0 (TmMap F_C w0 [psubs_pair sigma (TyMu H) alphas]) step =
        let q := tm_subst0 (TmMap F_C w0 [psubs_pair sigma (TyMu H) alphas]) PS in
        let v := TmIn F_A (TmFst q) in
        TmPair v (prepend_self muA sigma v (TmSnd q))).
      { unfold step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
      rewrite Heq_p0, Heq_rhs in Hit; rewrite Heq_lhs; exact Hit. }
    (* Substep B: Run SubInd on w <= u : muS to prove the pair-quadratic bound on psubs_map *)
    change (ty_inst src (TyMu H)) with muS in Hu.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muS :: G) src cs bs1) by (apply has_type_branches_weaken; auto).
    set (pm0 := psubs_map sigma alphas (TyMu H) (TmVar 0) bs1).
    set (phi :=
      FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst pm0)) (TmNorm (TmVar 0)))
            (FmSub TyN1 TyN1 (TmNorm (TmSnd pm0))
              (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
    assert (Hpm0_t : has_type (muS :: G) pm0 (pair_sub_ty sigma muA))
      by (apply (has_type_psubs_map_gen (TyMu H) sigma src alphas (muS :: G) (TmVar 0) bs1
                   Hs Hsrc Halp Hlen Hwf (T_Var (muS :: G) 0 muS ltac:(solve_ctx) eq_refl) Hbs1)).
    assert (HwPhi : wf_fm (muS :: G) phi).
    { apply WF_And.
      - apply WF_Sub; [eapply T_Norm; eapply T_Fst; exact Hpm0_t | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]].
      - apply WF_Sub; [eapply T_Norm; eapply T_Snd; exact Hpm0_t |].
        apply T_Mul; [apply has_type_nat_tally; solve_ctx | apply T_Mul; (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity])]. }
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muS muS u phi))
      by (apply ND_Ax; [exact HDel | exact (Ax_SubInd Intuitionistic G muS muS u phi HcMuS Hu HwPhi (D0_And _ _ (D0_Sub _ _ _ _) (D0_Sub _ _ _ _)))]).
    assert (Hall : muIPV_nd G Delta (FmBForallSub muS muS u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuS | exact Hu | exact HDel |].
      set (G1 := muS :: G).
      assert (Hw : has_type G1 (TmVar 0) muS) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_S)) by (apply T_Out; exact Hw).
      set (IH_ante := ind_hyp_ante Intuitionistic muS phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuS | exact Hout |].
        apply (wf_fm_ren G1 (muS :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|x] a Hx; exact Hx]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muS muS (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuS | exact HDel]. }
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub muS muS (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muS (TmIn F_S (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | exact (Ax_D4_Eta Intuitionistic G1 F_S (TmVar 0) Hw)]).
      set (b0 := psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      assert (Hb0_t : has_type (muS :: G1) b0 (pair_sub_ty sigma muA))
        by (apply (has_type_psubs_map_gen (TyMu H) sigma src alphas _ _ _ Hs Hsrc Halp Hlen Hwf
                     (T_Var (muS :: G1) 0 muS ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 muS src cs bs1 ltac:(solve_ctx) HcMuS Hsrc Hbs1))).
      pose proof (ipv_eq_cong G1 D1 muS (pair_sub_ty sigma muA) b0 _ _ Hb0_t (ipv_eq_sym _ _ _ _ _ Heta)) as Hc_eta.
      unfold b0 in Hc_eta; unfold tm_subst0 in Hc_eta at 1 2;
        rewrite !(psubs_map_subst (TyMu H) sigma alphas (TmVar 0) _ _ Hs Halp Hwf) in Hc_eta.
      assert (Hbs1_sub : forall t, map (tm_subst (up_tm (scons t TmVar))) (map (tm_ren (up_ren S)) bs1) = bs1).
      { intro t; rewrite map_map; transitivity (map (fun x => x) bs1); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs1_sub in Hc_eta;
        change (tm_subst (scons (TmVar 0) TmVar) (TmVar 0)) with (TmVar 0) in Hc_eta;
        change (tm_subst (scons (TmIn F_S (TmOut (TmVar 0))) TmVar) (TmVar 0)) with (TmIn F_S (TmOut (TmVar 0))) in Hc_eta.
      pose proof (psubs_map_mu_step_eq_nd H sigma src alphas G1 D1 bs1 (TmOut (TmVar 0))
                    Hs Hsrc Halp Hlen Hwf HD1 Hbs1 Hout Hbeta_muC) as Hstep_eq;
        fold F_S F_A muA b0 in Hstep_eq.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma muA) pm0
          (let P := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1) in
           let v := TmIn F_A (TmFst P) in
           TmPair v (prepend_self muA sigma v (TmSnd P)))))
        by (eapply ipv_eq_trans; [exact Hc_eta | exact Hstep_eq]).
      pose proof (unfold_mu_cons_ty_inst src H ltac:(rewrite Hlen; exact Hwf) Hsrc) as HunfS;
        change (ty_inst src (TyMu H)) with muS in HunfS; fold F_S in HunfS.
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst (muS :: src) H))
        by (rewrite <- HunfS; exact Hout).
      assert (Hbs_ext : has_type_branches G1 (muS :: src) (map (pair_sub_ty sigma) (muA :: alphas)) (b0 :: bs1))
        by (apply TB_Cons; [exact Hb0_t | exact Hbs1]).
      assert (HIH_H : muIPV_nd G1 D1
        (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)))) (TmNorm (TmOut (TmVar 0))))
               (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1))))
                 (TmMul (nat_tally 8) (TmMul (TmNorm (TmOut (TmVar 0))) (TmNorm (TmOut (TmVar 0)))))))).
      { apply (IHH sigma G1 D1 (muS :: src) (muA :: alphas) (b0 :: bs1) (TmOut (TmVar 0))
                 Hs ltac:(simpl; exact Hwf)
                 ltac:(simpl; rewrite HcMuS, Hsrc; reflexivity)
                 ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                 ltac:(simpl; lia) HD1 Hbs_ext Hout').
        intros [|j] sj bj Esj Ebj; simpl in *.
        - inversion Esj; inversion Ebj; subst sj bj; rewrite <- HunfS.
          set (G2 := muS :: G1).
          set (D2 := FmSub muS (unfold_mu F_S) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
              | apply Forall_map_fm_shift; [exact HcMuS | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muS (unfold_mu F_S) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muS (unfold_mu F_S) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        (T_Var G2 0 muS ltac:(solve_ctx) eq_refl)
                        (has_type_weaken _ _ _ _ HcMuS Hout) HIH_w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          assert (Heq_p : fm_ren (up_ren S) phi =
            FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst b0)) (TmNorm (TmVar 0)))
                  (FmSub TyN1 TyN1 (TmNorm (TmSnd b0))
                    (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))).
          { unfold phi, pm0, b0, bs1; cbn [fm_ren].
            assert (Hpm_r : tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)) =
                            psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs)))
              by (rewrite (psubs_map_ren (TyMu H) sigma alphas (TmVar 0) _ (up_ren S) Hs Halp Hwf), map_up_up_S_eq; reflexivity).
            change (tm_ren (up_ren S) (TmNorm (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))))
              with (TmNorm (TmFst (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))).
            change (tm_ren (up_ren S) (TmNorm (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))))
              with (TmNorm (TmSnd (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))).
            change (tm_ren (up_ren S) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
              with (TmMul (tm_ren (up_ren S) (nat_tally 8)) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))).
            rewrite !Hpm_r, tm_ren_nat_tally; reflexivity. }
          rewrite Heq_p in Hinst; exact Hinst.
        - unfold bs1 in Ebj; rewrite nth_error_map in Ebj.
          destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj; [inversion Ebj; subst bj | discriminate].
          rewrite <- HunfS.
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_S) muS (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hw] | exact Hw_sub_u]).
          exact (lift_branch_quad_shift_ctx G Delta D1 muS sj sigma muS (unfold_mu F_S) u (TmOut (TmVar 0)) bj0
                   HcMuS (forallb_closed_nth _ _ _ Hsrc Esj) HDel HD1
                   (fun p Hp => or_intror (or_intror Hp))
                   Hu Hout Hout_sub_u (Hbr j sj bj0 Esj Ebj0)). }
      set (PH := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)).
      assert (HPH_t : has_type G1 PH (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
        by (apply (has_type_psubs_map_gen H sigma (muS :: src) (muA :: alphas) G1 (TmOut (TmVar 0)) (b0 :: bs1)
                     Hs ltac:(simpl; rewrite HcMuS, Hsrc; reflexivity)
                     ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                     ltac:(simpl; lia) ltac:(simpl; exact Hwf) Hout' Hbs_ext)).
      set (vH := TmIn F_A (TmFst PH)).
      assert (HvH_t : has_type G1 vH muA) by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPH_t]).
      set (prH := prepend_self muA sigma vH (TmSnd PH)).
      assert (HprH_t : has_type G1 prH (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact HvH_t | eapply T_Snd; exact HPH_t]).
      assert (Hfst_eq : muIPV_nd G1 D1 (FmEq muA (TmFst pm0) vH)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1 (FmEq (TyList sigma) (TmSnd pm0) prH)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := muA); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      assert (Hf_nA : has_type (muA :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nL : has_type (TyList sigma :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      assert (Hf_nS : has_type (muS :: G1) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nA Hfst_eq) as Hnfst; unfold tm_subst0 in Hnfst; simpl in Hnfst.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nL Hsnd_eq) as Hnsnd; unfold tm_subst0 in Hnsnd; simpl in Hnsnd.
      pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS (ipv_eq_sym _ _ _ _ _ Heta)) as Hnw1; unfold tm_subst0 in Hnw1; simpl in Hnw1.
      assert (Hnw2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmIn F_S (TmOut (TmVar 0)))) (TmSucc (TmNorm (TmOut (TmVar 0))))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_In Intuitionistic G1 F_S (TmOut (TmVar 0)) HcMuS Hout)]).
      assert (Hnw : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmVar 0)) (TmSucc (TmNorm (TmOut (TmVar 0))))))
        by (eapply ipv_eq_trans; [exact Hnw1 | exact Hnw2]).
      assert (HnvH : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm vH) (TmSucc (TmNorm (TmFst PH)))))
        by (apply ND_Ax; [exact HD1 | exact (Ax_N2_In Intuitionistic G1 F_A (TmFst PH) HcMuA (ltac:(rewrite HunfA; eapply T_Fst; exact HPH_t)))]).
      assert (HvH_le : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm vH) (TmSucc (TmNorm (TmOut (TmVar 0))))))
        by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact HnvH | apply ipv_succ_mono; exact (ND_AndE1 _ _ _ _ _ _ HIH_H)]).
      apply ND_AndI.
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfst |].
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnw | exact HvH_le].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsnd |].
        pose proof (prepend_self_norm_le_nd G1 D1 muA sigma vH (TmSnd PH) Hs HD1 HvH_t (T_Snd _ _ _ _ HPH_t)) as Hpn;
          fold prH in Hpn.
        eapply ipv_sub_trans; [exact Hpn |].
        assert (Hadd_le : muIPV_nd G1 D1
          (FmSub TyN1 TyN1
            (TmAdd (nat_tally 3) (TmAdd (TmNorm vH) (TmNorm (TmSnd PH))))
            (TmAdd (nat_tally 3) (TmAdd (TmSucc (TmNorm (TmOut (TmVar 0))))
              (TmMul (nat_tally 8) (TmMul (TmNorm (TmOut (TmVar 0))) (TmNorm (TmOut (TmVar 0))))))))).
        { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HD1 | apply has_type_nat_tally; solve_ctx] |].
          apply ipv_add_le_mono_nd; [exact HvH_le | exact (ND_AndE2 _ _ _ _ _ _ HIH_H)]. }
        eapply ipv_sub_trans; [exact Hadd_le |].
        pose proof (ipv_mul_cong_nd G1 D1 (nat_tally 8) (nat_tally 8) _ _
                      (ND_EqI _ _ _ _ _ _ HD1 (has_type_nat_tally 8 G1 ltac:(solve_ctx)))
                      (ipv_mul_cong_nd G1 D1 _ _ _ _ Hnw Hnw)) as Hsq_w.
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_w |].
        apply quad8_succ_nd; [exact HD1 | eapply T_Norm; exact Hout]. }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muS muS u u phi Hu Hu Hall
                  (sub_refl_nd muS G Delta u HcMuS HDel Hu)) as Hres.
    unfold phi, pm0, fm_subst0 in Hres; cbn [fm_subst] in Hres.
    assert (Hbs1_u : map (tm_subst (up_tm (scons u TmVar))) bs1 = bs).
    { unfold bs1; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
        apply tm_subst_ext; intros [|x]; reflexivity. }
    assert (Hpm_u : tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1) =
                    psubs_map sigma alphas (TyMu H) u bs)
      by (rewrite (psubs_map_subst (TyMu H) sigma alphas (TmVar 0) bs1 (scons u TmVar) Hs Halp Hwf), Hbs1_u; reflexivity).
    change (tm_subst (scons u TmVar) (TmNorm (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))))
      with (TmNorm (TmFst (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))) in Hres.
    change (tm_subst (scons u TmVar) (TmNorm (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))))
      with (TmNorm (TmSnd (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))) in Hres.
    change (tm_subst (scons u TmVar) (TmMul (nat_tally 8) (TmMul (TmNorm (TmVar 0)) (TmNorm (TmVar 0)))))
      with (TmMul (tm_subst (scons u TmVar) (nat_tally 8)) (TmMul (TmNorm u) (TmNorm u))) in Hres.
    change (tm_subst (scons u TmVar) (TmNorm (TmVar 0))) with (TmNorm u) in Hres.
    rewrite !Hpm_u, tm_subst_nat_tally in Hres; exact Hres.
Qed.

(** Standalone unconditional [\beta]-unfolding for [\mathsf{psubs\_map}] on [\mu H] *)
Lemma psubs_map_mu_eq_nd : forall H sigma alphas G Delta bs v0,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  wf_ty (S (length alphas)) H = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (map (pair_sub_ty sigma) alphas) bs ->
  has_type G v0 (unfold_mu (ty_subst (up_ty (list_ty_subst alphas)) H)) ->
  muIPV_nd G Delta
    (FmEq (pair_sub_ty sigma (TyMu (ty_subst (up_ty (list_ty_subst alphas)) H)))
      (psubs_map sigma alphas (TyMu H) (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) v0) bs)
      (let F_A := ty_subst (up_ty (list_ty_subst alphas)) H in
       let muA := TyMu F_A in
       let P   := psubs_map sigma (muA :: alphas) H v0
                    (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs) in
       let v   := TmIn F_A (TmFst P) in
       TmPair v (prepend_self muA sigma v (TmSnd P)))).
Proof.
  intros H sigma alphas G Delta bs v0 Hs Halp Hwf HDel Hbs Hv0.
  apply (psubs_map_mu_step_eq_nd H sigma alphas alphas G Delta bs v0 Hs Halp Halp eq_refl Hwf HDel Hbs Hv0).
  intros G0 Delta0 w0 HDel0 Hw0.
  set (cs := map (pair_sub_ty sigma) alphas).
  assert (Hcs : forallb is_closed cs = true) by (apply forallb_closed_map_pair_sub; auto).
  set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
  set (F_C := ty_subst (up_ty (list_ty_subst cs)) H).
  set (muA := TyMu F_A); set (muC := TyMu F_C).
  assert (HcMuA : is_closed muA = true)
    by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
  assert (HcMuC : is_closed muC = true)
    by (change muC with (ty_inst cs (TyMu H)); apply is_closed_inst; [simpl; unfold cs; rewrite map_length; exact Hwf | exact Hcs]).
  set (PS := psubs_pair sigma H (muA :: alphas)).
  set (step := let v := TmIn F_A (TmFst PS) in TmPair v (prepend_self muA sigma v (TmSnd PS))).
  pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
    change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
  assert (HPS_t : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] PS
                    (pair_sub_ty sigma (ty_inst (muA :: alphas) H))).
  { unfold F_C; rewrite (ty_subst0_up_list_ty_subst (pair_sub_ty sigma muA) cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs).
    change (pair_sub_ty sigma muA :: cs) with (map (pair_sub_ty sigma) (muA :: alphas)).
    apply has_type_psubs_pair; [exact Hs | simpl; rewrite HcMuA, Halp; reflexivity | simpl; exact Hwf]. }
  assert (Hstep_t : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] step (pair_sub_ty sigma muA)).
  { unfold step; simpl.
    assert (Hv : has_type [ty_subst0 (pair_sub_ty sigma muA) F_C] (TmIn F_A (TmFst PS)) muA)
      by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPS_t]).
    apply T_Pair; [exact Hv | apply has_type_prepend_self; [exact Hs | exact Hv | eapply T_Snd; exact HPS_t]]. }
  pose proof (iter_pair_quad_beta_nd F_C muA (TyList sigma) step HcMuC HcMuA (is_closed_TyList sigma Hs) Hstep_t) as Hipq.
  assert (Hit : muIPV_nd G0 Delta0
    (FmEq (pair_sub_ty sigma muA)
      (TmIter F_C (pair_sub_ty sigma muA) (TmIn F_C w0) step (tm_subst0 (TmIn F_C w0) psubs_mu_bound))
      (tm_subst0 (TmMap F_C w0 [TmIter F_C (pair_sub_ty sigma muA) (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound)]) step))).
  { apply Hipq; [| exact HDel0 | exact Hw0].
    intros Gs Ds vs gs HDs Hvs Hgs Hg_inv.
    pose proof (has_type_wf_ctx _ _ _ Hvs) as Hctxs.
    pose proof (unfold_mu_cons_ty_inst cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs) as HunfC;
      change (ty_inst cs (TyMu H)) with muC in HunfC; fold F_C in HunfC.
    assert (Hvs' : has_type Gs vs (ty_inst (muC :: cs) H)) by (rewrite <- HunfC; exact Hvs).
    assert (HcPmuA : is_closed (pair_sub_ty sigma muA) = true) by (apply is_closed_pair_sub_ty; auto).
    pose proof (map_subst_closed_nd H Gs Ds [muC] [pair_sub_ty sigma muA] cs [gs] vs
                  ltac:(simpl; unfold cs; rewrite map_length; exact Hwf)
                  ltac:(simpl; rewrite HcMuC; reflexivity)
                  ltac:(simpl; rewrite HcPmuA; reflexivity) Hcs eq_refl HDs
                  (TB_Cons Gs muC (pair_sub_ty sigma muA) gs [] [] [] Hgs (TB_Nil Gs)) Hvs') as Hmsc.
    simpl app in Hmsc; fold F_C in Hmsc.
    set (cH := ty_inst (pair_sub_ty sigma muA :: cs) H).
    assert (HcH_eq : ty_subst0 (pair_sub_ty sigma muA) F_C = cH)
      by (unfold F_C, cH; apply (ty_subst0_up_list_ty_subst _ cs H ltac:(unfold cs; rewrite map_length; exact Hwf) Hcs)).
    assert (HcH : is_closed cH = true)
      by (rewrite <- HcH_eq; apply is_closed_subst0; [exact HcPmuA | exact HcMuC]).
    assert (Hf_st : has_type (cH :: Gs) step (pair_sub_ty sigma muA))
      by (apply closed1_weaken_ctx; [exact HcH | exact Hctxs | rewrite <- HcH_eq; exact Hstep_t]).
    pose proof (ipv_eq_cong Gs Ds cH (pair_sub_ty sigma muA) step _ _ Hf_st Hmsc) as Hcst.
    assert (HPS_cH : has_type [cH] PS (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
      by (rewrite <- HcH_eq; exact HPS_t).
    assert (Hst_sub : forall t,
      tm_subst0 t step =
      let q := tm_subst0 t PS in
      let v := TmIn F_A (TmFst q) in
      TmPair v (prepend_self muA sigma v (TmSnd q))).
    { intro t; unfold step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
    rewrite (Hst_sub (TmMap H vs (gs :: id_branches cs))) in Hcst.
    assert (Hbr_H : has_type_branches Gs (muC :: cs) (map (pair_sub_ty sigma) (muA :: alphas)) (gs :: id_branches cs))
      by (apply TB_Cons; [exact Hgs | apply has_type_id_branches; [exact Hctxs | exact Hcs]]).
    assert (HIH_s : muIPV_nd Gs Ds
      (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmFst (psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs)))) (TmNorm vs))
             (FmSub TyN1 TyN1 (TmNorm (TmSnd (psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs))))
               (TmMul (nat_tally 8) (TmMul (TmNorm vs) (TmNorm vs)))))).
    { apply (psubs_map_quad_bound_nd H sigma Gs Ds (muC :: cs) (muA :: alphas) (gs :: id_branches cs) vs
               Hs ltac:(simpl; exact Hwf)
               ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
               ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
               ltac:(simpl; unfold cs; rewrite map_length; reflexivity)
               HDs Hbr_H Hvs').
      intros [|j] sj bj Esj Ebj; simpl in *.
      - inversion Esj; inversion Ebj; subst sj bj; rewrite <- HunfC; exact Hg_inv.
      - unfold cs in Esj; rewrite nth_error_map in Esj.
        destruct (nth_error alphas j) as [aj|] eqn:Eaj; simpl in Esj; [inversion Esj; subst sj | discriminate].
        assert (Ecj : nth_error cs j = Some (pair_sub_ty sigma aj))
          by (unfold cs; rewrite nth_error_map, Eaj; reflexivity).
        pose proof (nth_error_id_branches cs j (pair_sub_ty sigma aj) Ecj) as Eij.
        rewrite Eij in Ebj; inversion Ebj; subst bj.
        assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
        assert (Hcaj : is_closed (pair_sub_ty sigma aj) = true) by (apply is_closed_pair_sub_ty; auto).
        set (G1s := pair_sub_ty sigma aj :: Gs).
        set (D1s := FmSub (pair_sub_ty sigma aj) (ty_inst (muC :: cs) H) (TmVar 0) (tm_shift vs) :: map fm_shift Ds).
        assert (Hz : has_type G1s (TmVar 0) (pair_sub_ty sigma aj)) by (apply T_Var; [solve_ctx | reflexivity]).
        assert (HD1s : Forall (wf_fm G1s) D1s).
        { unfold D1s; constructor;
            [ apply WF_Sub; [exact Hz | apply has_type_weaken; auto]
            | apply Forall_map_fm_shift; [exact Hcaj | exact HDs] ]. }
        apply ND_AndI.
        + exact (ipv_norm_mono G1s D1s _ _ _ _ (fst_sub_nd G1s D1s aj (TyList sigma) (TmVar 0) HD1s Hz)).
        + eapply ipv_sub_trans;
            [ exact (ipv_norm_mono G1s D1s _ _ _ _ (snd_sub_nd G1s D1s aj (TyList sigma) (TmVar 0) HD1s Hz))
            | apply n_le_mul8_sq_nd; [exact HD1s | eapply T_Norm; exact Hz] ]. }
    set (q_s := psubs_map sigma (muA :: alphas) H vs (gs :: id_branches cs)).
    assert (Hq_s : has_type Gs q_s (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
      by (apply (has_type_psubs_map_gen H sigma (muC :: cs) (muA :: alphas) Gs vs (gs :: id_branches cs)
                   Hs ltac:(simpl; rewrite HcMuC, Hcs; reflexivity)
                   ltac:(simpl; rewrite HcMuA, Halp; reflexivity)
                   ltac:(simpl; unfold cs; rewrite map_length; reflexivity)
                   ltac:(simpl; exact Hwf) Hvs' Hbr_H)).
    set (v_s := TmIn F_A (TmFst q_s)).
    assert (Hv_s : has_type Gs v_s muA) by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact Hq_s]).
    set (pr_s := prepend_self muA sigma v_s (TmSnd q_s)).
    assert (Hpr_s : has_type Gs pr_s (TyList sigma))
      by (apply has_type_prepend_self; [exact Hs | exact Hv_s | eapply T_Snd; exact Hq_s]).
    fold PS in q_s; fold q_s v_s pr_s in Hcst.
    assert (Hfst_c : muIPV_nd Gs Ds (FmEq muA (TmFst (tm_subst0 (TmMap F_C vs [gs]) step)) v_s)).
    { eapply ipv_eq_trans;
        [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hcst
        | apply ND_Ax; [exact HDs | exact (Ax_D2_Fst Intuitionistic Gs muA (TyList sigma) v_s pr_s Hv_s Hpr_s)] ]. }
    assert (Hsnd_c : muIPV_nd Gs Ds (FmEq (TyList sigma) (TmSnd (tm_subst0 (TmMap F_C vs [gs]) step)) pr_s)).
    { eapply ipv_eq_trans;
        [ apply ipv_snd_cong_nd with (sigma := muA); exact Hcst
        | apply ND_Ax; [exact HDs | exact (Ax_D2_Snd Intuitionistic Gs muA (TyList sigma) v_s pr_s Hv_s Hpr_s)] ]. }
    assert (Hf_nm : has_type (muA :: Gs) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    assert (Hf_nl : has_type (TyList sigma :: Gs) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong Gs Ds muA TyN1 _ _ _ Hf_nm Hfst_c) as Hnfc; unfold tm_subst0 in Hnfc at 1 2; simpl in Hnfc.
    pose proof (ipv_eq_cong Gs Ds (TyList sigma) TyN1 _ _ _ Hf_nl Hsnd_c) as Hnsc; unfold tm_subst0 in Hnsc at 1 2; simpl in Hnsc.
    assert (Hn_inC : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm (TmIn F_C vs)) (TmSucc (TmNorm vs))))
      by (apply ND_Ax; [exact HDs | exact (Ax_N2_In Intuitionistic Gs F_C vs HcMuC Hvs)]).
    assert (Hn_vs : muIPV_nd Gs Ds (FmEq TyN1 (TmNorm v_s) (TmSucc (TmNorm (TmFst q_s)))))
      by (apply ND_Ax; [exact HDs | exact (Ax_N2_In Intuitionistic Gs F_A (TmFst q_s) HcMuA (ltac:(rewrite HunfA; eapply T_Fst; exact Hq_s)))]).
    assert (Hvs_le : muIPV_nd Gs Ds (FmSub TyN1 TyN1 (TmNorm v_s) (TmSucc (TmNorm vs))))
      by (eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_vs | apply ipv_succ_mono; exact (ND_AndE1 _ _ _ _ _ _ HIH_s)]).
    apply ND_AndI.
    - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnfc |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hn_inC | exact Hvs_le].
    - eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hnsc |].
      pose proof (prepend_self_norm_le_nd Gs Ds muA sigma v_s (TmSnd q_s) Hs HDs Hv_s (T_Snd _ _ _ _ Hq_s)) as Hpn;
        fold pr_s in Hpn.
      eapply ipv_sub_trans; [exact Hpn |].
      assert (Hadd_le : muIPV_nd Gs Ds
        (FmSub TyN1 TyN1
          (TmAdd (nat_tally 3) (TmAdd (TmNorm v_s) (TmNorm (TmSnd q_s))))
          (TmAdd (nat_tally 3) (TmAdd (TmSucc (TmNorm vs))
            (TmMul (nat_tally 8) (TmMul (TmNorm vs) (TmNorm vs))))))).
      { apply ipv_add_le_mono_nd; [apply sub_refl_nd; [reflexivity | exact HDs | apply has_type_nat_tally; exact Hctxs] |].
        apply ipv_add_le_mono_nd; [exact Hvs_le | exact (ND_AndE2 _ _ _ _ _ _ HIH_s)]. }
      eapply ipv_sub_trans; [exact Hadd_le |].
      pose proof (ipv_mul_cong_nd Gs Ds (nat_tally 8) (nat_tally 8) _ _
                    (ND_EqI _ _ _ _ _ _ HDs (has_type_nat_tally 8 Gs Hctxs))
                    (ipv_mul_cong_nd Gs Ds _ _ _ _ Hn_inC Hn_inC)) as Hsq_in.
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hsq_in |].
      apply quad8_succ_nd; [exact HDs | eapply T_Norm; exact Hvs]. }
  assert (Heq_lhs : tm_subst0 (TmIn F_C w0) (psubs_pair sigma (TyMu H) alphas) =
    TmIter F_C (pair_sub_ty sigma muA) (TmIn F_C w0) step (tm_subst0 (TmIn F_C w0) psubs_mu_bound)).
  { simpl psubs_pair; fold cs F_C F_A muA PS step; unfold tm_subst0 at 1; cbn [tm_subst scons]; f_equal.
    exact (closed1_subst_up _ _ step _ Hstep_t). }
  assert (Heq_p0 : TmIter F_C (pair_sub_ty sigma muA) (TmVar 0) step (tm_subst0 (TmVar 0) psubs_mu_bound) =
    psubs_pair sigma (TyMu H) alphas)
    by (rewrite subst0_psubs_mu_bound; reflexivity).
  assert (Heq_rhs : tm_subst0 (TmMap F_C w0 [psubs_pair sigma (TyMu H) alphas]) step =
    let q := tm_subst0 (TmMap F_C w0 [psubs_pair sigma (TyMu H) alphas]) PS in
    let v := TmIn F_A (TmFst q) in
    TmPair v (prepend_self muA sigma v (TmSnd q))).
  { unfold step, tm_subst0; cbn [tm_subst]; rewrite tm_subst_prepend_self; cbn [tm_subst]; reflexivity. }
  rewrite Heq_p0, Heq_rhs in Hit; rewrite Heq_lhs; exact Hit.
Qed.
(** *** Semantic Properties of [\mathsf{psubs\_map}]: Projection Identity, Linear Length Bound, and Substructure Membership *)

Lemma has_type_psubs_map : forall K sigma alphas G u bs,
  is_closed sigma = true ->
  forallb is_closed alphas = true ->
  wf_ty (length alphas) K = true ->
  has_type G u (ty_inst alphas K) ->
  has_type_branches G alphas (map (pair_sub_ty sigma) alphas) bs ->
  has_type G (psubs_map sigma alphas K u bs) (pair_sub_ty sigma (ty_inst alphas K)).
Proof.
  intros; eapply has_type_psubs_map_gen; eauto.
Qed.

Lemma lift_branch_fst_len_hyp : forall G Delta D1 aj sigma s_u s_v u v1 bj,
  is_closed aj = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm G) D1 ->
  (forall p, In p Delta -> In p D1) ->
  has_type G u s_u ->
  has_type G v1 s_v ->
  muIPV_nd G D1 (FmSub s_v s_u v1 u) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd bj)) (TmNorm (TmVar 0)))) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd bj)) (TmNorm (TmVar 0)))).
Proof.
  intros G Delta D1 aj sigma s_u s_v u v1 bj Haj HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  set (G1 := aj :: G).
  set (D2 := FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) aj)
    by (apply T_Var; [apply wf_ctx_cons; [exact Haj | eapply has_type_wf_ctx; exact Hu] | reflexivity]).
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  assert (Hv1_u : muIPV_nd G1 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift u))).
  { pose proof (ND_Weak _ _ G D1 aj _ Haj Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G1 D2 (FmSub aj s_u (TmVar 0) (tm_shift u))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [apply wf_ctx_cons; [exact Haj | eapply has_type_wf_ctx; exact Hu] | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr);
    [ constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact HD2]
    | intros p [-> | Hp]; [left; reflexivity | right; right; apply in_map_iff in Hp as [q [<- Hq]]; apply in_map, Hinc; exact Hq] ].
Qed.

Lemma lift_branch_fst_len_shift_ctx : forall G Delta D1 rho aj sigma s_u s_v u v1 bj,
  is_closed sigma = true ->
  is_closed rho = true ->
  is_closed aj = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) D1 ->
  (forall p, In p (map fm_shift Delta) -> In p D1) ->
  has_type G u s_u ->
  has_type (rho :: G) v1 s_v ->
  muIPV_nd (rho :: G) D1 (FmSub s_v s_u v1 (tm_shift u)) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd bj)) (TmNorm (TmVar 0)))) ->
  muIPV_nd (aj :: rho :: G)
    (FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmEq aj (TmFst (tm_ren (up_ren S) bj)) (TmVar 0))
           (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (tm_ren (up_ren S) bj))) (TmNorm (TmVar 0)))).
Proof.
  intros G Delta D1 rho aj sigma s_u s_v u v1 bj Hs Hrho Haj HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := rho :: G); set (G2 := aj :: G1).
  set (D2 := FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G2 (TmVar 0) aj) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                (aj :: G) G2 (up_ren S) _ _ Hbr ltac:(solve_ctx)
                (fun k a Hk => match k return nth_error (aj :: G) k = Some a -> nth_error G2 (up_ren S k) = Some a with
                               | 0 => fun E => E | S k' => fun E => E end Hk)) as Hbr_r.
  cbn [map] in Hbr_r.
  assert (Hren_goal :
    fm_ren (up_ren S)
      (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
             (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd bj)) (TmNorm (TmVar 0)))) =
    FmAnd (FmEq aj (TmFst (tm_ren (up_ren S) bj)) (TmVar 0))
          (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (tm_ren (up_ren S) bj))) (TmNorm (TmVar 0)))).
  { cbn [fm_ren]; rewrite tm_ren_ListLen; reflexivity. }
  rewrite Hren_goal in Hbr_r.
  assert (Hren_sub :
    fm_ren (up_ren S) (FmSub aj s_u (TmVar 0) (tm_shift u)) =
    FmSub aj s_u (TmVar 0) (tm_shift (tm_shift u))).
  { cbn [fm_ren tm_ren up_ren]; f_equal; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
  rewrite Hren_sub in Hbr_r.
  assert (Hv1_u : muIPV_nd G2 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u)))).
  { pose proof (ND_Weak _ _ G1 D1 aj _ Haj Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G2 D2 (FmSub aj s_u (TmVar 0) (tm_shift (tm_shift u)))).
  { eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] | exact Hv1_u]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr_r).
  - constructor; [apply WF_Sub; [exact Hx0 | repeat (apply has_type_weaken; auto)] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right; apply in_map_iff in Hp as [q [<- Hq]].
    apply in_map_iff in Hq as [q0 [<- Hq0]].
    assert (Heq_sh : fm_ren (up_ren S) (fm_shift q0) = fm_shift (fm_shift q0))
      by (unfold fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro k; reflexivity).
    rewrite Heq_sh; apply in_map, Hinc, in_map; exact Hq0.
Qed.

Lemma ipv_list_len_cong_nd : forall sigma G Delta l1 l2,
  is_closed sigma = true ->
  muIPV_nd G Delta (FmEq (TyList sigma) l1 l2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLen sigma l1) (TmListLen sigma l2)).
Proof.
  intros sigma G Delta l1 l2 Hs Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [_ _]].
  assert (Hf : has_type (TyList sigma :: G) (TmListLen sigma (TmVar 0)) TyN1)
    by (apply has_type_ListLen; apply T_Var; [apply wf_ctx_cons; [apply is_closed_TyList; exact Hs | exact Hctx] | reflexivity]).
  pose proof (ipv_eq_cong G Delta (TyList sigma) TyN1 _ _ _ Hf Heq) as Hc.
  unfold tm_subst0 in Hc; rewrite !tm_subst_ListLen in Hc; cbn [tm_subst scons] in Hc; exact Hc.
Qed.

Lemma psubs_map_fst_len_nd : forall K sigma G Delta alphas bs u,
  is_closed sigma = true ->
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (map (pair_sub_ty sigma) alphas) bs ->
  has_type G u (ty_inst alphas K) ->
  (forall j aj bj,
     nth_error alphas j = Some aj ->
     nth_error bs j = Some bj ->
     muIPV_nd (aj :: G)
       (FmSub aj (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
              (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd bj)) (TmNorm (TmVar 0))))) ->
  muIPV_nd G Delta
    (FmAnd (FmEq (ty_inst alphas K) (TmFst (psubs_map sigma alphas K u bs)) u)
           (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas K u bs))) (TmNorm u))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros sigma G Delta alphas bs u Hs Hwf Halp HDel Hbs Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_psubs_map TyZero sigma alphas G u bs Hs Halp Hwf Hu Hbs) as Hpm.
    change (ty_inst alphas TyZero) with TyZero in Hu, Hpm |- *.
    apply ND_BotE;
      [ apply WF_And;
          [ apply WF_Eq; [eapply T_Fst; exact Hpm | exact Hu]
          | apply WF_Sub; [apply has_type_ListLen; eapply T_Snd; exact Hpm | eapply T_Norm; exact Hu] ]
      | apply ND_Ax; [exact HDel | exact (Ax_D1_Zero Intuitionistic G u Hu)] ].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu |- *.
    unfold psubs_map; simpl psubs_pair.
    assert (Heq_p :
      tm_subst0 (TmMap TyOne u bs) (TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma))) =
      TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma)))
      by (unfold tm_subst0, prepend_self; destruct (ty_eq_dec TyOne sigma); reflexivity).
    rewrite Heq_p.
    set (pr := prepend_self TyOne sigma TmUnit (TmNil sigma)).
    assert (Hpr : has_type G pr (TyList sigma))
      by (apply has_type_prepend_self; [exact Hs | apply T_Unit; exact Hctx | apply has_type_Nil; auto]).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hfst : muIPV_nd G Delta (FmEq TyOne (TmFst (TmPair TmUnit pr)) TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    assert (Hsnd : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (TmPair TmUnit pr)) pr))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Hfst | apply ipv_eq_sym; exact Hu1].
    + pose proof (ipv_list_len_cong_nd sigma G Delta _ _ Hs Hsnd) as Hls.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hls |].
      pose proof (prepend_self_len_le_nd G Delta TyOne sigma TmUnit (TmNil sigma) Hs HDel (T_Unit G Hctx) (has_type_Nil G sigma Hs Hctx)) as Hpl;
        fold pr in Hpl.
      eapply ipv_sub_trans; [exact Hpl |].
      pose proof (list_len_nil_nd G Delta sigma Hs Hctx HDel) as Hln.
      assert (Hf_n : has_type (TyOne :: G) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G Delta TyOne TyN1 _ _ _ Hf_n Hu1) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
        by (apply ND_Ax; [exact HDel | exact (Ax_N2_Unit Intuitionistic G Hctx)]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_succ_cong_nd; exact Hln |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2] |].
      apply sub_refl_nd; [reflexivity | exact HDel | exact (has_type_nat_tally 1 G Hctx)].
  - (* TyVar j *)
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    assert (Ecj : nth_error (map (pair_sub_ty sigma) alphas) j = Some (pair_sub_ty sigma aj))
      by (rewrite nth_error_map, Eaj; reflexivity).
    destruct (has_type_branches_nth G alphas (map (pair_sub_ty sigma) alphas) bs j aj (pair_sub_ty sigma aj) Hbs Eaj Ecj)
      as [bj [Ebj _]].
    assert (HinstA : ty_inst alphas (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    pose proof (Hbr j aj bj Eaj Ebj) as Hbr_j.
    rewrite HinstA in Hu, Hbr_j |- *.
    assert (HwSub : wf_fm (aj :: G) (FmSub aj aj (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Huu : muIPV_nd G Delta (fm_subst0 u (FmSub aj aj (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Haj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta aj u _ _ Haj HDel Hu HwSub Hbr_j Huu) as Hinst.
    unfold fm_subst0 in Hinst; cbn [fm_subst] in Hinst; rewrite tm_subst_ListLen in Hinst;
      change (tm_subst (scons u TmVar) (TmFst bj)) with (TmFst (tm_subst0 u bj)) in Hinst;
      change (tm_subst (scons u TmVar) (TmSnd bj)) with (TmSnd (tm_subst0 u bj)) in Hinst;
      change (tm_subst (scons u TmVar) (TmNorm (TmVar 0))) with (TmNorm u) in Hinst;
      change (tm_subst (scons u TmVar) (TmVar 0)) with u in Hinst.
    pose proof (psubs_map_var_eq_nd sigma alphas alphas G Delta j aj aj bj u bs
                  Hs Halp Halp eq_refl HDel Hbs Eaj Eaj Ebj Hu) as Hd5.
    apply ND_AndI.
    + eapply ipv_eq_trans; [apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hd5 | exact (ND_AndE1 _ _ _ _ _ _ Hinst)].
    + eapply ipv_sub_eq_l;
        [ apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | apply ipv_snd_cong_nd with (sigma := aj); exact Hd5]
        | exact (ND_AndE2 _ _ _ _ _ _ Hinst) ].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_psubs_map (TySum K1 K2) sigma alphas G u bs Hs Halp Hwf Hu Hbs) as Hpm.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (cs := map (pair_sub_ty sigma) alphas).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu, Hpm |- *.
    set (Goal :=
      FmAnd (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)) u)
            (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs))) (TmNorm u))).
    assert (HwGoal : wf_fm G Goal)
      by (apply WF_And; [apply WF_Eq; [eapply T_Fst; exact Hpm | exact Hu] | apply WF_Sub; [apply has_type_ListLen; eapply T_Snd; exact Hpm | eapply T_Norm; exact Hu]]).
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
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
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren]; rewrite tm_ren_ListLen;
        change (tm_ren S (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        change (tm_ren S (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs' (tm_shift u); change (tm_ren S (TmNorm u)) with (TmNorm (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map (TySum K1 K2) sigma alphas _ _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInl sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInl sA1 sA2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumL_eq_nd K1 K2 sigma alphas alphas G1 D1 (TmVar 0) bs'
                    Hs Halp Halp eq_refl Hwf1 Hwf2 HD1 Hbs' Hv1) as HstepL; fold sA1 sA2 in HstepL.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p1 := psubs_map sigma alphas K1 (TmVar 0) bs' in
           let w1 := TmInl sA1 sA2 (TmFst p1) in
           TmPair w1 (prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepL]).
      assert (HIH1 : muIPV_nd G1 D1
        (FmAnd (FmEq sA1 (TmFst (psubs_map sigma alphas K1 (TmVar 0) bs')) (TmVar 0))
               (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas K1 (TmVar 0) bs'))) (TmNorm (TmVar 0))))).
      { apply (IH1 sigma G1 D1 alphas bs' (TmVar 0) Hs Hwf1 Halp HD1 Hbs' Hv1).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_fst_len_shift_ctx G Delta D1 sA1 aj sigma (TySum sA1 sA2) sA1 u (TmVar 0) bj0
                 Hs HsA1 (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv1 Hsub_v1 (Hbr j aj bj0 Eaj Ebj0)). }
      set (p1 := psubs_map sigma alphas K1 (TmVar 0) bs').
      assert (Hp1_t : has_type G1 p1 (pair_sub_ty sigma sA1))
        by (apply (has_type_psubs_map K1 sigma alphas G1 (TmVar 0) bs' Hs Halp Hwf1 Hv1 Hbs')).
      set (w1 := TmInl sA1 sA2 (TmFst p1)).
      assert (Hw1_t : has_type G1 w1 (TySum sA1 sA2)) by (apply T_Inl; [exact HsA2 | eapply T_Fst; exact Hp1_t]).
      set (pr1 := prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)).
      assert (Hpr1_t : has_type G1 pr1 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw1_t | eapply T_Snd; exact Hp1_t]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w1)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr1)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hf_inl : has_type (sA1 :: G1) (TmInl sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA1 (TySum sA1 sA2) _ _ _ Hf_inl (ND_AndE1 _ _ _ _ _ _ HIH1)) as Hw1_v1;
        unfold tm_subst0 in Hw1_v1; simpl in Hw1_v1.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact Hw1_v1 | apply ipv_eq_sym; exact Heq_u]].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | exact Hsnd_eq] |].
        pose proof (prepend_self_len_le_nd G1 D1 (TySum sA1 sA2) sigma w1 (TmSnd p1) Hs HD1 Hw1_t (T_Snd _ _ _ _ Hp1_t)) as Hpl;
          fold pr1 in Hpl.
        eapply ipv_sub_trans; [exact Hpl |].
        assert (Hf_nS : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
        assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInl sA1 sA2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inl Intuitionistic G1 sA1 sA2 (TmVar 0) HsA2 Hv1)]).
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2] |].
        apply ipv_succ_mono; exact (ND_AndE2 _ _ _ _ _ _ HIH1).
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
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift; cbn [fm_ren]; rewrite tm_ren_ListLen;
        change (tm_ren S (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        change (tm_ren S (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs' (tm_shift u); change (tm_ren S (TmNorm u)) with (TmNorm (tm_shift u)).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map (TySum K1 K2) sigma alphas _ _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInr sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInr sA1 sA2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumR_eq_nd K1 K2 sigma alphas alphas G1 D1 (TmVar 0) bs'
                    Hs Halp Halp eq_refl Hwf1 Hwf2 HD1 Hbs' Hv2) as HstepR; fold sA1 sA2 in HstepR.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p2 := psubs_map sigma alphas K2 (TmVar 0) bs' in
           let w2 := TmInr sA1 sA2 (TmFst p2) in
           TmPair w2 (prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepR]).
      assert (HIH2 : muIPV_nd G1 D1
        (FmAnd (FmEq sA2 (TmFst (psubs_map sigma alphas K2 (TmVar 0) bs')) (TmVar 0))
               (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas K2 (TmVar 0) bs'))) (TmNorm (TmVar 0))))).
      { apply (IH2 sigma G1 D1 alphas bs' (TmVar 0) Hs Hwf2 Halp HD1 Hbs' Hv2).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_fst_len_shift_ctx G Delta D1 sA2 aj sigma (TySum sA1 sA2) sA2 u (TmVar 0) bj0
                 Hs HsA2 (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv2 Hsub_v2 (Hbr j aj bj0 Eaj Ebj0)). }
      set (p2 := psubs_map sigma alphas K2 (TmVar 0) bs').
      assert (Hp2_t : has_type G1 p2 (pair_sub_ty sigma sA2))
        by (apply (has_type_psubs_map K2 sigma alphas G1 (TmVar 0) bs' Hs Halp Hwf2 Hv2 Hbs')).
      set (w2 := TmInr sA1 sA2 (TmFst p2)).
      assert (Hw2_t : has_type G1 w2 (TySum sA1 sA2)) by (apply T_Inr; [exact HsA1 | eapply T_Fst; exact Hp2_t]).
      set (pr2 := prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)).
      assert (Hpr2_t : has_type G1 pr2 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw2_t | eapply T_Snd; exact Hp2_t]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w2)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr2)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hf_inr : has_type (sA2 :: G1) (TmInr sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA2 (TySum sA1 sA2) _ _ _ Hf_inr (ND_AndE1 _ _ _ _ _ _ HIH2)) as Hw2_v2;
        unfold tm_subst0 in Hw2_v2; simpl in Hw2_v2.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact Hw2_v2 | apply ipv_eq_sym; exact Heq_u]].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | exact Hsnd_eq] |].
        pose proof (prepend_self_len_le_nd G1 D1 (TySum sA1 sA2) sigma w2 (TmSnd p2) Hs HD1 Hw2_t (T_Snd _ _ _ _ Hp2_t)) as Hpl;
          fold pr2 in Hpl.
        eapply ipv_sub_trans; [exact Hpl |].
        assert (Hf_nS : has_type (TySum sA1 sA2 :: G1) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS Heq_u) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
        assert (Hnu2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmInr sA1 sA2 (TmVar 0))) (TmSucc (TmNorm (TmVar 0)))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inr Intuitionistic G1 sA1 sA2 (TmVar 0) HsA1 Hv2)]).
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2] |].
        apply ipv_succ_mono; exact (ND_AndE2 _ _ _ _ _ _ HIH2).
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu |- *.
    assert (Hu1 : has_type G (TmFst u) sA1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sA2) by (eapply T_Snd; exact Hu).
    pose proof (psubs_map_prod_eq_nd K1 K2 sigma alphas alphas G Delta u bs
                  Hs Halp Halp eq_refl Hwf1 Hwf2 HDel Hbs Hu) as Hpm_eq; fold sA1 sA2 in Hpm_eq.
    assert (HIH1 : muIPV_nd G Delta
      (FmAnd (FmEq sA1 (TmFst (psubs_map sigma alphas K1 (TmFst u) bs)) (TmFst u))
             (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas K1 (TmFst u) bs))) (TmNorm (TmFst u))))).
    { apply (IH1 sigma G Delta alphas bs (TmFst u) Hs Hwf1 Halp HDel Hbs Hu1).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_fst_len_hyp G Delta Delta aj sigma (TyProd sA1 sA2) sA1 u (TmFst u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu1 (fst_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    assert (HIH2 : muIPV_nd G Delta
      (FmAnd (FmEq sA2 (TmFst (psubs_map sigma alphas K2 (TmSnd u) bs)) (TmSnd u))
             (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma alphas K2 (TmSnd u) bs))) (TmNorm (TmSnd u))))).
    { apply (IH2 sigma G Delta alphas bs (TmSnd u) Hs Hwf2 Halp HDel Hbs Hu2).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_fst_len_hyp G Delta Delta aj sigma (TyProd sA1 sA2) sA2 u (TmSnd u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu2 (snd_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    set (p1 := psubs_map sigma alphas K1 (TmFst u) bs).
    set (p2 := psubs_map sigma alphas K2 (TmSnd u) bs).
    assert (Hp1_t : has_type G p1 (pair_sub_ty sigma sA1))
      by (apply (has_type_psubs_map K1 sigma alphas G (TmFst u) bs Hs Halp Hwf1 Hu1 Hbs)).
    assert (Hp2_t : has_type G p2 (pair_sub_ty sigma sA2))
      by (apply (has_type_psubs_map K2 sigma alphas G (TmSnd u) bs Hs Halp Hwf2 Hu2 Hbs)).
    set (v := TmPair (TmFst p1) (TmFst p2)).
    assert (Hv_t : has_type G v (TyProd sA1 sA2)) by (apply T_Pair; [eapply T_Fst; exact Hp1_t | eapply T_Fst; exact Hp2_t]).
    set (app_l := TmApp sigma (TmSnd p1) (TmSnd p2)).
    assert (Happ_t : has_type G app_l (TyList sigma))
      by (apply has_type_App; [exact Hs | eapply T_Snd; exact Hp1_t | eapply T_Snd; exact Hp2_t]).
    set (pr := prepend_self (TyProd sA1 sA2) sigma v app_l).
    assert (Hpr_t : has_type G pr (TyList sigma)) by (apply has_type_prepend_self; auto).
    assert (Hfst_eq : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) (TmFst (psubs_map sigma alphas (TyProd K1 K2) u bs)) v)).
    { eapply ipv_eq_trans;
        [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Hsnd_eq : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TyProd K1 K2) u bs)) pr)).
    { eapply ipv_eq_trans;
        [ apply ipv_snd_cong_nd with (sigma := TyProd sA1 sA2); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Hfst_eq |].
      eapply ipv_eq_trans;
        [ apply ipv_pair_cong_nd; [exact (ND_AndE1 _ _ _ _ _ _ HIH1) | exact (ND_AndE1 _ _ _ _ _ _ HIH2)]
        | apply ipv_eq_sym; exact Heta ].
    + eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | exact Hsnd_eq] |].
      pose proof (prepend_self_len_le_nd G Delta (TyProd sA1 sA2) sigma v app_l Hs HDel Hv_t Happ_t) as Hpl; fold pr in Hpl.
      eapply ipv_sub_trans; [exact Hpl |].
      pose proof (list_len_app_nd sigma G Delta (TmSnd p1) (TmSnd p2) Hs HDel (T_Snd _ _ _ _ Hp1_t) (T_Snd _ _ _ _ Hp2_t)) as Hla;
        fold app_l in Hla.
      assert (Hf_nS : has_type (TyProd sA1 sA2 :: G) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G Delta _ TyN1 _ _ _ Hf_nS Heta) as Hnu1; unfold tm_subst0 in Hnu1; simpl in Hnu1.
      assert (Hnu2 : muIPV_nd G Delta
        (FmEq TyN1 (TmNorm (TmPair (TmFst u) (TmSnd u))) (TmSucc (TmAdd (TmNorm (TmFst u)) (TmNorm (TmSnd u))))))
        by (apply ND_Ax; [exact HDel | exact (Ax_N2_Pair Intuitionistic G sA1 sA2 _ _ Hu1 Hu2)]).
      eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_succ_cong_nd; exact Hla |].
      eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnu1 | exact Hnu2] |].
      apply ipv_succ_mono, ipv_add_le_mono_nd;
        [ exact (ND_AndE2 _ _ _ _ _ _ HIH1) | exact (ND_AndE2 _ _ _ _ _ _ HIH2) ].
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    set (cs := map (pair_sub_ty sigma) alphas).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (muA := TyMu F_A).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    change (ty_inst alphas (TyMu H)) with muA in Hu |- *.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muA :: G) alphas cs bs1) by (apply has_type_branches_weaken; auto).
    set (pm0 := psubs_map sigma alphas (TyMu H) (TmVar 0) bs1).
    set (phi :=
      FmAnd (FmEq muA (TmFst pm0) (TmVar 0))
            (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd pm0)) (TmNorm (TmVar 0)))).
    assert (Hpm0_t : has_type (muA :: G) pm0 (pair_sub_ty sigma muA))
      by (apply (has_type_psubs_map (TyMu H) sigma alphas (muA :: G) (TmVar 0) bs1
                   Hs Halp Hwf (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs1)).
    assert (HwPhi : wf_fm (muA :: G) phi)
      by (apply WF_And; [apply WF_Eq; [eapply T_Fst; exact Hpm0_t | apply T_Var; [solve_ctx | reflexivity]] | apply WF_Sub; [apply has_type_ListLen; eapply T_Snd; exact Hpm0_t | eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]]]).
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | exact (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi (D0_And _ _ (D0_Eq _ _ _) (D0_Sub _ _ _ _)))]).
    assert (Hall : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hw : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hw).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|x] a Hx; exact Hx]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub muA muA (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | exact (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hw)]).
      set (b0 := psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      assert (Hb0_t : has_type (muA :: G1) b0 (pair_sub_ty sigma muA))
        by (apply (has_type_psubs_map (TyMu H) sigma alphas _ _ _ Hs Halp Hwf
                     (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 muA alphas cs bs1 ltac:(solve_ctx) HcMuA Halp Hbs1))).
      pose proof (ipv_eq_cong G1 D1 muA (pair_sub_ty sigma muA) b0 _ _ Hb0_t (ipv_eq_sym _ _ _ _ _ Heta)) as Hc_eta.
      unfold b0 in Hc_eta; unfold tm_subst0 in Hc_eta at 1 2;
        rewrite !(psubs_map_subst (TyMu H) sigma alphas (TmVar 0) _ _ Hs Halp Hwf) in Hc_eta.
      assert (Hbs1_sub : forall t, map (tm_subst (up_tm (scons t TmVar))) (map (tm_ren (up_ren S)) bs1) = bs1).
      { intro t; rewrite map_map; transitivity (map (fun x => x) bs1); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|x]; reflexivity. }
      rewrite !Hbs1_sub in Hc_eta;
        change (tm_subst (scons (TmVar 0) TmVar) (TmVar 0)) with (TmVar 0) in Hc_eta;
        change (tm_subst (scons (TmIn F_A (TmOut (TmVar 0))) TmVar) (TmVar 0)) with (TmIn F_A (TmOut (TmVar 0))) in Hc_eta.
      pose proof (psubs_map_mu_eq_nd H sigma alphas G1 D1 bs1 (TmOut (TmVar 0))
                    Hs Halp Hwf HD1 Hbs1 Hout) as Hstep_eq; fold F_A muA b0 in Hstep_eq.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma muA) pm0
          (let P := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1) in
           let v := TmIn F_A (TmFst P) in
           TmPair v (prepend_self muA sigma v (TmSnd P)))))
        by (eapply ipv_eq_trans; [exact Hc_eta | exact Hstep_eq]).
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      assert (Hbs_ext : has_type_branches G1 (muA :: alphas) (map (pair_sub_ty sigma) (muA :: alphas)) (b0 :: bs1))
        by (apply TB_Cons; [exact Hb0_t | exact Hbs1]).
      assert (HIH_H : muIPV_nd G1 D1
        (FmAnd (FmEq (ty_inst (muA :: alphas) H) (TmFst (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1))) (TmOut (TmVar 0)))
               (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)))) (TmNorm (TmOut (TmVar 0)))))).
      { apply (IHH sigma G1 D1 (muA :: alphas) (b0 :: bs1) (TmOut (TmVar 0))
                 Hs ltac:(simpl; exact Hwf) ltac:(simpl; rewrite HcMuA, Halp; reflexivity) HD1 Hbs_ext Hout').
        intros [|j] aj bj Eaj Ebj; simpl in *.
        - inversion Eaj; inversion Ebj; subst aj bj; rewrite <- HunfA.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
              | apply Forall_map_fm_shift; [exact HcMuA | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        (T_Var G2 0 muA ltac:(solve_ctx) eq_refl)
                        (has_type_weaken _ _ _ _ HcMuA Hout) HIH_w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          assert (Heq_p : fm_ren (up_ren S) phi =
            FmAnd (FmEq muA (TmFst b0) (TmVar 0))
                  (FmSub TyN1 TyN1 (TmListLen sigma (TmSnd b0)) (TmNorm (TmVar 0)))).
          { unfold phi, pm0, b0, bs1; cbn [fm_ren]; rewrite tm_ren_ListLen.
            assert (Hpm_r : tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)) =
                            psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs)))
              by (rewrite (psubs_map_ren (TyMu H) sigma alphas (TmVar 0) _ (up_ren S) Hs Halp Hwf), map_up_up_S_eq; reflexivity).
            change (tm_ren (up_ren S) (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))
              with (TmFst (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))).
            change (tm_ren (up_ren S) (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))
              with (TmSnd (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))).
            rewrite !Hpm_r; reflexivity. }
          rewrite Heq_p in Hinst; exact Hinst.
        - unfold bs1 in Ebj; rewrite nth_error_map in Ebj.
          destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj; [inversion Ebj; subst bj | discriminate].
          rewrite <- HunfA.
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hw] | exact Hw_sub_u]).
          exact (lift_branch_fst_len_shift_ctx G Delta D1 muA aj sigma muA (unfold_mu F_A) u (TmOut (TmVar 0)) bj0
                   Hs HcMuA (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                   (fun p Hp => or_intror (or_intror Hp))
                   Hu Hout Hout_sub_u (Hbr j aj bj0 Eaj Ebj0)). }
      set (PH := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)).
      assert (HPH_t : has_type G1 PH (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
        by (apply (has_type_psubs_map H sigma (muA :: alphas) G1 (TmOut (TmVar 0)) (b0 :: bs1)
                     Hs ltac:(simpl; rewrite HcMuA, Halp; reflexivity) ltac:(simpl; exact Hwf) Hout' Hbs_ext)).
      set (vH := TmIn F_A (TmFst PH)).
      assert (HvH_t : has_type G1 vH muA) by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPH_t]).
      set (prH := prepend_self muA sigma vH (TmSnd PH)).
      assert (HprH_t : has_type G1 prH (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact HvH_t | eapply T_Snd; exact HPH_t]).
      assert (Hfst_eq : muIPV_nd G1 D1 (FmEq muA (TmFst pm0) vH)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1 (FmEq (TyList sigma) (TmSnd pm0) prH)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := muA); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      pose proof (ND_AndE1 _ _ _ _ _ _ HIH_H) as Hfst_PH; rewrite <- HunfA in Hfst_PH.
      assert (Hf_in : has_type (unfold_mu F_A :: G1) (TmIn F_A (TmVar 0)) muA)
        by (apply T_In; [exact HcMuA | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuA | solve_ctx] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_A) muA _ _ _ Hf_in Hfst_PH) as HvH_eq;
        unfold tm_subst0 in HvH_eq; simpl in HvH_eq.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact HvH_eq | exact Heta]].
      * eapply ipv_sub_eq_l; [apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | exact Hsnd_eq] |].
        pose proof (prepend_self_len_le_nd G1 D1 muA sigma vH (TmSnd PH) Hs HD1 HvH_t (T_Snd _ _ _ _ HPH_t)) as Hpl;
          fold prH in Hpl.
        eapply ipv_sub_trans; [exact Hpl |].
        assert (Hf_nS : has_type (muA :: G1) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G1 D1 _ TyN1 _ _ _ Hf_nS (ipv_eq_sym _ _ _ _ _ Heta)) as Hnw1;
          unfold tm_subst0 in Hnw1; simpl in Hnw1.
        assert (Hnw2 : muIPV_nd G1 D1 (FmEq TyN1 (TmNorm (TmIn F_A (TmOut (TmVar 0)))) (TmSucc (TmNorm (TmOut (TmVar 0))))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_N2_In Intuitionistic G1 F_A (TmOut (TmVar 0)) HcMuA Hout)]).
        eapply ipv_sub_eq_r; [apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hnw1 | exact Hnw2] |].
        apply ipv_succ_mono; exact (ND_AndE2 _ _ _ _ _ _ HIH_H). }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    unfold phi, pm0, fm_subst0 in Hres; cbn [fm_subst] in Hres; rewrite tm_subst_ListLen in Hres.
    assert (Hbs1_u : map (tm_subst (up_tm (scons u TmVar))) bs1 = bs).
    { unfold bs1; rewrite map_map; transitivity (map (fun x => x) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
        apply tm_subst_ext; intros [|x]; reflexivity. }
    assert (Hpm_u : tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1) =
                    psubs_map sigma alphas (TyMu H) u bs)
      by (rewrite (psubs_map_subst (TyMu H) sigma alphas (TmVar 0) bs1 (scons u TmVar) Hs Halp Hwf), Hbs1_u; reflexivity).
    change (tm_subst (scons u TmVar) (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))
      with (TmFst (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))) in Hres.
    change (tm_subst (scons u TmVar) (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))
      with (TmSnd (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))) in Hres.
    change (tm_subst (scons u TmVar) (TmNorm (TmVar 0))) with (TmNorm u) in Hres.
    change (tm_subst (scons u TmVar) (TmVar 0)) with u in Hres.
    rewrite !Hpm_u in Hres; exact Hres.
Qed.

(** *** Exact Membership Characterization of [\mathsf{psubs\_map}] *)

Lemma lift_branch_mem_hyp : forall G Delta D1 aj sigma s_u s_v x u v1 bj,
  is_closed aj = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm G) D1 ->
  (forall p, In p Delta -> In p D1) ->
  has_type G u s_u ->
  has_type G v1 s_v ->
  muIPV_nd G D1 (FmSub s_v s_u v1 u) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd bj)) TmTrue)
                  (FmSub sigma aj (tm_shift x) (TmVar 0)))) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd bj)) TmTrue)
                  (FmSub sigma aj (tm_shift x) (TmVar 0)))).
Proof.
  intros G Delta D1 aj sigma s_u s_v x u v1 bj Haj HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  set (G1 := aj :: G).
  set (D2 := FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) aj)
    by (apply T_Var; [apply wf_ctx_cons; [exact Haj | eapply has_type_wf_ctx; exact Hu] | reflexivity]).
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  assert (Hv1_u : muIPV_nd G1 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift u))).
  { pose proof (ND_Weak _ _ G D1 aj _ Haj Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G1 D2 (FmSub aj s_u (TmVar 0) (tm_shift u))).
  { eapply ipv_sub_trans;
      [ apply ND_Hyp; [apply wf_ctx_cons; [exact Haj | eapply has_type_wf_ctx; exact Hu] | exact HD2 | left; reflexivity]
      | exact Hv1_u ]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr);
    [ constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact HD2]
    | intros p [-> | Hp]; [left; reflexivity | right; right; apply in_map_iff in Hp as [q [<- Hq]]; apply in_map, Hinc; exact Hq] ].
Qed.

Lemma lift_branch_mem_shift_ctx : forall G Delta D1 rho aj sigma s_u s_v x u v1 bj,
  is_closed sigma = true ->
  is_closed rho = true ->
  is_closed aj = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) D1 ->
  (forall p, In p (map fm_shift Delta) -> In p D1) ->
  has_type G u s_u ->
  has_type (rho :: G) v1 s_v ->
  muIPV_nd (rho :: G) D1 (FmSub s_v s_u v1 (tm_shift u)) ->
  muIPV_nd (aj :: G)
    (FmSub aj s_u (TmVar 0) (tm_shift u) :: map fm_shift Delta)
    (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
           (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd bj)) TmTrue)
                  (FmSub sigma aj (tm_shift x) (TmVar 0)))) ->
  muIPV_nd (aj :: rho :: G)
    (FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1)
    (FmAnd (FmEq aj (TmFst (tm_ren (up_ren S) bj)) (TmVar 0))
           (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift (tm_shift x)) (TmSnd (tm_ren (up_ren S) bj))) TmTrue)
                  (FmSub sigma aj (tm_shift (tm_shift x)) (TmVar 0)))).
Proof.
  intros G Delta D1 rho aj sigma s_u s_v x u v1 bj Hs Hrho Haj HDel HD1 Hinc Hu Hv1 Hsub Hbr.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := rho :: G); set (G2 := aj :: G1).
  set (D2 := FmSub aj s_v (TmVar 0) (tm_shift v1) :: map fm_shift D1).
  assert (Hx0 : has_type G2 (TmVar 0) aj) by (apply T_Var; [solve_ctx | reflexivity]).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
  pose proof (nd_ren Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)
                (aj :: G) G2 (up_ren S) _ _ Hbr ltac:(solve_ctx)
                (fun k a Hk => match k return nth_error (aj :: G) k = Some a -> nth_error G2 (up_ren S k) = Some a with
                               | 0 => fun E => E | S k' => fun E => E end Hk)) as Hbr_r.
  cbn [map] in Hbr_r.
  assert (Hx_sh : tm_ren (up_ren S) (tm_shift x) = tm_shift (tm_shift x))
    by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity).
  assert (Hren_goal :
    fm_ren (up_ren S)
      (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
             (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd bj)) TmTrue)
                    (FmSub sigma aj (tm_shift x) (TmVar 0)))) =
    FmAnd (FmEq aj (TmFst (tm_ren (up_ren S) bj)) (TmVar 0))
          (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift (tm_shift x)) (TmSnd (tm_ren (up_ren S) bj))) TmTrue)
                 (FmSub sigma aj (tm_shift (tm_shift x)) (TmVar 0)))).
  { unfold FmIff; cbn [fm_ren]; rewrite !(tm_ren_MemList sigma _ _ _ Hs), !Hx_sh; reflexivity. }
  rewrite Hren_goal in Hbr_r.
  assert (Hren_sub :
    fm_ren (up_ren S) (FmSub aj s_u (TmVar 0) (tm_shift u)) =
    FmSub aj s_u (TmVar 0) (tm_shift (tm_shift u))).
  { cbn [fm_ren tm_ren up_ren]; f_equal; unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
  rewrite Hren_sub in Hbr_r.
  assert (Hv1_u : muIPV_nd G2 D2 (FmSub s_v s_u (tm_shift v1) (tm_shift (tm_shift u)))).
  { pose proof (ND_Weak _ _ G1 D1 aj _ Haj Hsub) as Hw.
    apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic));
      [apply WF_Sub; [exact Hx0 | apply has_type_weaken; auto] | exact Hw]. }
  assert (Hx_u : muIPV_nd G2 D2 (FmSub aj s_u (TmVar 0) (tm_shift (tm_shift u)))).
  { eapply ipv_sub_trans; [apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity] | exact Hv1_u]. }
  eapply (nd_cut _ _ (muPV_axiom_wf Intuitionistic)); [exact Hx_u |].
  eapply (nd_weaken_hyps _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hbr_r).
  - constructor; [apply WF_Sub; [exact Hx0 | repeat (apply has_type_weaken; auto)] | exact HD2].
  - intros p [-> | Hp]; [left; reflexivity |].
    right; right; apply in_map_iff in Hp as [q [<- Hq]].
    apply in_map_iff in Hq as [q0 [<- Hq0]].
    assert (Heq_sh : fm_ren (up_ren S) (fm_shift q0) = fm_shift (fm_shift q0))
      by (unfold fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro k; reflexivity).
    rewrite Heq_sh; apply in_map, Hinc, in_map; exact Hq0.
Qed.

(** Short propositional equivalence combinators in [\mu\mathsf{IPV}] *)
Lemma ipv_iff_refl_nd : forall G Delta A,
  wf_ctx G = true -> Forall (wf_fm G) Delta -> wf_fm G A ->
  muIPV_nd G Delta (FmIff A A).
Proof.
  intros G Delta A Hctx HDel HwA; apply ND_AndI;
    (apply ND_ImpI; [exact HwA | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]).
Qed.

Lemma ipv_iff_sym_nd : forall G Delta A B,
  muIPV_nd G Delta (FmIff A B) -> muIPV_nd G Delta (FmIff B A).
Proof.
  intros G Delta A B H; apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ H) | exact (ND_AndE1 _ _ _ _ _ _ H)].
Qed.

Lemma wf_fm_iff_inv : forall G A B,
  wf_fm G (FmIff A B) -> wf_fm G A /\ wf_fm G B.
Proof.
  intros G A B H; inversion_clear H.
  match goal with H1 : wf_fm G (FmImp A B) |- _ => inversion_clear H1; split; assumption end.
Qed.

Lemma ipv_iff_trans_nd : forall G Delta A B C,
  muIPV_nd G Delta (FmIff A B) -> muIPV_nd G Delta (FmIff B C) -> muIPV_nd G Delta (FmIff A C).
Proof.
  intros G Delta A B C H1 H2.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H1) as [Hctx [HDel Hw1]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H2) as [_ [_ Hw2]].
  destruct (wf_fm_iff_inv _ _ _ Hw1) as [HwA _].
  destruct (wf_fm_iff_inv _ _ _ Hw2) as [_ HwC].
  apply ND_AndI.
  - apply ND_ImpI; [exact HwA |].
    eapply (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwA H2)).
    eapply (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwA H1)).
    apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
  - apply ND_ImpI; [exact HwC |].
    eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwC H1)).
    eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwC H2)).
    apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
Qed.

Lemma ipv_or_iff_cong_nd : forall G Delta A1 A2 B1 B2,
  muIPV_nd G Delta (FmIff A1 A2) ->
  muIPV_nd G Delta (FmIff B1 B2) ->
  muIPV_nd G Delta (FmIff (FmOr A1 B1) (FmOr A2 B2)).
Proof.
  intros G Delta A1 A2 B1 B2 HA HB.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HA) as [Hctx [HDel HwA]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) HB) as [_ [_ HwB]].
  destruct (wf_fm_iff_inv _ _ _ HwA) as [HwA1 HwA2].
  destruct (wf_fm_iff_inv _ _ _ HwB) as [HwB1 HwB2].
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Or; auto |].
    set (D1 := FmOr A1 B1 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + apply ND_OrI1; [exact HwB2 |].
      eapply (nd_iff_l _ _ _ _ _ _);
        [ apply ipv_weaken1; [exact HwA1 | apply ipv_weaken1; [apply WF_Or; auto | exact HA]]
        | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
    + apply ND_OrI2; [exact HwA2 |].
      eapply (nd_iff_l _ _ _ _ _ _);
        [ apply ipv_weaken1; [exact HwB1 | apply ipv_weaken1; [apply WF_Or; auto | exact HB]]
        | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
  - apply ND_ImpI; [apply WF_Or; auto |].
    set (D1 := FmOr A2 B2 :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + apply ND_OrI1; [exact HwB1 |].
      eapply (nd_iff_r _ _ _ _ _ _);
        [ apply ipv_weaken1; [exact HwA2 | apply ipv_weaken1; [apply WF_Or; auto | exact HA]]
        | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
    + apply ND_OrI2; [exact HwA1 |].
      eapply (nd_iff_r _ _ _ _ _ _);
        [ apply ipv_weaken1; [exact HwB2 | apply ipv_weaken1; [apply WF_Or; auto | exact HB]]
        | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
Qed.

Lemma ipv_or_assoc_iff_nd : forall G Delta A B C,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  wf_fm G A -> wf_fm G B -> wf_fm G C ->
  muIPV_nd G Delta (FmIff (FmOr A (FmOr B C)) (FmOr (FmOr A B) C)).
Proof.
  intros G Delta A B C Hctx HDel HwA HwB HwC.
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Or; [exact HwA | apply WF_Or; auto] |].
    set (D1 := FmOr A (FmOr B C) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; [exact HwA | apply WF_Or; auto] | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + apply ND_OrI1; [exact HwC | apply ND_OrI1; [exact HwB | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]].
    + set (D2 := FmOr B C :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Or; auto | exact HD1]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] | |].
      * apply ND_OrI1; [exact HwC | apply ND_OrI2; [exact HwA | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]].
      * apply ND_OrI2; [apply WF_Or; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
  - apply ND_ImpI; [apply WF_Or; [apply WF_Or; auto | exact HwC] |].
    set (D1 := FmOr (FmOr A B) C :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; [apply WF_Or; auto | exact HwC] | exact HDel]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
    + set (D2 := FmOr A B :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Or; auto | exact HD1]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] | |].
      * apply ND_OrI1; [apply WF_Or; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
      * apply ND_OrI2; [exact HwA | apply ND_OrI1; [exact HwC | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]].
    + apply ND_OrI2; [exact HwA | apply ND_OrI2; [exact HwB | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]].
Qed.

Lemma ipv_memList_cong_iff_nd : forall sigma G Delta x l1 l2,
  is_closed sigma = true ->
  has_type G x sigma ->
  muIPV_nd G Delta (FmEq (TyList sigma) l1 l2) ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList sigma x l1) TmTrue)
           (FmEq TyTwo (TmMemList sigma x l2) TmTrue)).
Proof.
  intros sigma G Delta x l1 l2 Hs Hx Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hl1 : has_type G l1 (TyList sigma)) by assumption.
  assert (Hl2 : has_type G l2 (TyList sigma)) by assumption.
  assert (Hf : has_type (TyList sigma :: G) (TmMemList sigma (tm_shift x) (TmVar 0)) TyTwo)
    by (apply has_type_MemList; [exact Hs | apply has_type_weaken; [apply is_closed_TyList; exact Hs | exact Hx] | apply T_Var; [apply wf_ctx_cons; [apply is_closed_TyList; exact Hs | exact Hctx] | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyList sigma) TyTwo _ _ _ Hf Heq) as Hmc.
  unfold tm_subst0 in Hmc; rewrite !(tm_subst_MemList sigma _ _ _ Hs) in Hmc;
    repeat rewrite tm_subst_scons_shift in Hmc; cbn [tm_subst scons] in Hmc.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hw1 : wf_fm G (FmEq TyTwo (TmMemList sigma x l1) TmTrue)) by (apply WF_Eq; [apply has_type_MemList; auto | exact Htt]).
  assert (Hw2 : wf_fm G (FmEq TyTwo (TmMemList sigma x l2) TmTrue)) by (apply WF_Eq; [apply has_type_MemList; auto | exact Htt]).
  apply ND_AndI.
  - apply ND_ImpI; [exact Hw1 |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, ipv_weaken1; [exact Hw1 | exact Hmc]
      | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
  - apply ND_ImpI; [exact Hw2 |].
    eapply ipv_eq_trans;
      [ apply ipv_weaken1; [exact Hw2 | exact Hmc]
      | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
Qed.

Lemma ipv_sub_eq_r_iff_nd : forall G Delta sigma tau x u1 u2,
  has_type G x sigma ->
  muIPV_nd G Delta (FmEq tau u1 u2) ->
  muIPV_nd G Delta (FmIff (FmSub sigma tau x u1) (FmSub sigma tau x u2)).
Proof.
  intros G Delta sigma tau x u1 u2 Hx Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  assert (Hu1 : has_type G u1 tau) by assumption; assert (Hu2 : has_type G u2 tau) by assumption.
  assert (Hw1 : wf_fm G (FmSub sigma tau x u1)) by (apply WF_Sub; auto).
  assert (Hw2 : wf_fm G (FmSub sigma tau x u2)) by (apply WF_Sub; auto).
  apply ND_AndI.
  - apply ND_ImpI; [exact Hw1 |].
    eapply ipv_sub_eq_r;
      [ apply ipv_weaken1; [exact Hw1 | exact Heq]
      | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
  - apply ND_ImpI; [exact Hw2 |].
    eapply ipv_sub_eq_r;
      [ apply ipv_eq_sym, ipv_weaken1; [exact Hw2 | exact Heq]
      | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] ].
Qed.

Lemma ipv_guard_eq_r_iff_nd : forall G Delta sigma rho x v1 v2,
  has_type G x sigma ->
  muIPV_nd G Delta (FmEq rho v1 v2) ->
  muIPV_nd G Delta
    (FmIff (FmGuardEq sigma rho (FmEq sigma x v1))
           (FmGuardEq sigma rho (FmEq sigma x v2))).
Proof.
  intros G Delta sigma rho x v1 v2 Hx Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [Hctx [HDel Hw]].
  inversion Hw; subst.
  unfold FmGuardEq; destruct (ty_eqb sigma rho) eqn:E.
  - apply ty_eqb_eq in E; subst rho.
    assert (Hv1 : has_type G v1 sigma) by assumption; assert (Hv2 : has_type G v2 sigma) by assumption.
    assert (Hw1 : wf_fm G (FmEq sigma x v1)) by (apply WF_Eq; auto).
    assert (Hw2 : wf_fm G (FmEq sigma x v2)) by (apply WF_Eq; auto).
    apply ND_AndI.
    + apply ND_ImpI; [exact Hw1 |].
      eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] | apply ipv_weaken1; [exact Hw1 | exact Heq]].
    + apply ND_ImpI; [exact Hw2 |].
      eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] | apply ipv_eq_sym, ipv_weaken1; [exact Hw2 | exact Heq]].
  - apply ipv_iff_refl_nd; [exact Hctx | exact HDel | apply WF_Bot; exact Hctx].
Qed.

Lemma psubs_map_mem_iff_nd : forall K sigma G Delta alphas bs x u,
  is_closed sigma = true ->
  wf_ty (length alphas) K = true ->
  forallb is_closed alphas = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G alphas (map (pair_sub_ty sigma) alphas) bs ->
  has_type G x sigma ->
  has_type G u (ty_inst alphas K) ->
  (forall j aj bj,
     nth_error alphas j = Some aj ->
     nth_error bs j = Some bj ->
     muIPV_nd (aj :: G)
       (FmSub aj (ty_inst alphas K) (TmVar 0) (tm_shift u) :: map fm_shift Delta)
       (FmAnd (FmEq aj (TmFst bj) (TmVar 0))
              (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd bj)) TmTrue)
                     (FmSub sigma aj (tm_shift x) (TmVar 0))))) ->
  muIPV_nd G Delta
    (FmAnd (FmEq (ty_inst alphas K) (TmFst (psubs_map sigma alphas K u bs)) u)
           (FmIff (FmEq TyTwo (TmMemList sigma x (TmSnd (psubs_map sigma alphas K u bs))) TmTrue)
                  (FmSub sigma (ty_inst alphas K) x u))).
Proof.
  induction K as [| | j | K1 IH1 K2 IH2 | K1 IH1 K2 IH2 | H IHH];
    intros sigma G Delta alphas bs x u Hs Hwf Halp HDel Hbs Hx Hu Hbr.
  - (* TyZero *)
    pose proof (has_type_psubs_map TyZero sigma alphas G u bs Hs Halp Hwf Hu Hbs) as Hpm.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyZero) with TyZero in Hu, Hpm |- *.
    apply ND_BotE;
      [ apply WF_And;
          [ apply WF_Eq; [eapply T_Fst; exact Hpm | exact Hu]
          | apply wf_fm_Iff; [apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | eapply T_Snd; exact Hpm] | apply has_type_True; exact Hctx] | apply WF_Sub; auto] ]
      | apply ND_Ax; [exact HDel | exact (Ax_D1_Zero Intuitionistic G u Hu)] ].
  - (* TyOne *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    change (ty_inst alphas TyOne) with TyOne in Hu |- *.
    unfold psubs_map; simpl psubs_pair.
    assert (Heq_p :
      tm_subst0 (TmMap TyOne u bs) (TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma))) =
      TmPair TmUnit (prepend_self TyOne sigma TmUnit (TmNil sigma)))
      by (unfold tm_subst0, prepend_self; destruct (ty_eq_dec TyOne sigma); reflexivity).
    rewrite Heq_p.
    set (pr := prepend_self TyOne sigma TmUnit (TmNil sigma)).
    assert (Hpr : has_type G pr (TyList sigma))
      by (apply has_type_prepend_self; [exact Hs | apply T_Unit; exact Hctx | apply has_type_Nil; auto]).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyOne u TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D1_One Intuitionistic G u Hu)]).
    assert (Hfst : muIPV_nd G Delta (FmEq TyOne (TmFst (TmPair TmUnit pr)) TmUnit))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    assert (Hsnd : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (TmPair TmUnit pr)) pr))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G TyOne (TyList sigma) TmUnit pr (T_Unit G Hctx) Hpr)]).
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Hfst | apply ipv_eq_sym; exact Hu1].
    + eapply ipv_iff_trans_nd; [exact (ipv_memList_cong_iff_nd sigma G Delta x _ _ Hs Hx Hsnd) |].
      eapply ipv_iff_trans_nd;
        [ exact (prepend_self_mem_iff_nd G Delta TyOne sigma x TmUnit (TmNil sigma) Hs HDel Hx (T_Unit G Hctx) (has_type_Nil G sigma Hs Hctx)) |].
      (* MemList x [] = tt <-> Bot *)
      assert (Hnil_bot : muIPV_nd G Delta
        (FmIff (FmEq TyTwo (TmMemList sigma x (TmNil sigma)) TmTrue) FmBot)).
      { apply ND_AndI.
        - apply ND_ImpI; [apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx] |].
          set (D1 := FmEq TyTwo (TmMemList sigma x (TmNil sigma)) TmTrue :: Delta).
          assert (HD1 : Forall (wf_fm G) D1)
            by (constructor; [apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx] | exact HDel]).
          pose proof (memList_nil_nd sigma G D1 x Hs HD1 Hx) as Hmn.
          eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD1] |].
          eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmn | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
        - apply ND_ImpI; [apply WF_Bot; exact Hctx |].
          apply ND_BotE; [apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx] |].
          apply ND_Hyp; [exact Hctx | constructor; [apply WF_Bot; exact Hctx | exact HDel] | left; reflexivity]. }
      assert (HwG : wf_fm G (FmGuardEq sigma TyOne (FmEq sigma x TmUnit)))
        by (apply wf_fm_GuardEq; [exact Hctx | intro E; rewrite E; apply WF_Eq; [rewrite <- E; exact Hx | apply T_Unit; exact Hctx]]).
      assert (Hor_bot : muIPV_nd G Delta
        (FmIff (FmOr (FmGuardEq sigma TyOne (FmEq sigma x TmUnit)) FmBot)
               (FmGuardEq sigma TyOne (FmEq sigma x TmUnit)))).
      { apply ND_AndI.
        - apply ND_ImpI; [apply WF_Or; [exact HwG | apply WF_Bot; exact Hctx] |].
          set (D1 := FmOr (FmGuardEq sigma TyOne (FmEq sigma x TmUnit)) FmBot :: Delta).
          assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; [exact HwG | apply WF_Bot; exact Hctx] | exact HDel]).
          eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
          + apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
          + apply ND_BotE; [exact HwG | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Bot; exact Hctx | exact HD1] | left; reflexivity]].
        - apply ND_ImpI; [exact HwG | apply ND_OrI1; [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]]. }
      eapply ipv_iff_trans_nd;
        [ apply ipv_or_iff_cong_nd; [apply ipv_iff_refl_nd; [exact Hctx | exact HDel | exact HwG] | exact Hnil_bot] |].
      eapply ipv_iff_trans_nd; [exact Hor_bot |].
      assert (HS1 : muIPV_nd G Delta
        (FmIff (FmSub sigma TyOne x TmUnit) (FmGuardEq sigma TyOne (FmEq sigma x TmUnit))))
        by (apply ND_Ax; [exact HDel | exact (Ax_S1 Intuitionistic G sigma x Hx)]).
      eapply ipv_iff_trans_nd; [apply ipv_iff_sym_nd; exact HS1 |].
      exact (ipv_sub_eq_r_iff_nd G Delta sigma TyOne x TmUnit u Hx (ipv_eq_sym _ _ _ _ _ Hu1)).
  - (* TyVar j *)
    simpl in Hwf; apply Nat.ltb_lt in Hwf.
    destruct (nth_error alphas j) as [aj|] eqn:Eaj; [| apply nth_error_None in Eaj; lia].
    assert (Ecj : nth_error (map (pair_sub_ty sigma) alphas) j = Some (pair_sub_ty sigma aj))
      by (rewrite nth_error_map, Eaj; reflexivity).
    destruct (has_type_branches_nth G alphas (map (pair_sub_ty sigma) alphas) bs j aj (pair_sub_ty sigma aj) Hbs Eaj Ecj)
      as [bj [Ebj _]].
    assert (HinstA : ty_inst alphas (TyVar j) = aj) by (unfold ty_inst, list_ty_subst; simpl; rewrite Eaj; reflexivity).
    assert (Haj : is_closed aj = true) by (exact (forallb_closed_nth _ _ _ Halp Eaj)).
    pose proof (Hbr j aj bj Eaj Ebj) as Hbr_j.
    rewrite HinstA in Hu, Hbr_j |- *.
    assert (HwSub : wf_fm (aj :: G) (FmSub aj aj (TmVar 0) (tm_shift u)))
      by (apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]).
    assert (Huu : muIPV_nd G Delta (fm_subst0 u (FmSub aj aj (TmVar 0) (tm_shift u)))).
    { unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply sub_refl_nd; [exact Haj | exact HDel | exact Hu]. }
    pose proof (ipv_subst0_nd G Delta aj u _ _ Haj HDel Hu HwSub Hbr_j Huu) as Hinst.
    unfold fm_subst0, FmIff in Hinst; cbn [fm_subst] in Hinst;
      rewrite !(tm_subst_MemList sigma _ _ _ Hs) in Hinst;
      repeat rewrite tm_subst_scons_shift in Hinst;
      change (tm_subst (scons u TmVar) (TmFst bj)) with (TmFst (tm_subst0 u bj)) in Hinst;
      change (tm_subst (scons u TmVar) (TmSnd bj)) with (TmSnd (tm_subst0 u bj)) in Hinst;
      change (tm_subst (scons u TmVar) TmTrue) with TmTrue in Hinst;
      change (tm_subst (scons u TmVar) (TmVar 0)) with u in Hinst.
    pose proof (psubs_map_var_eq_nd sigma alphas alphas G Delta j aj aj bj u bs
                  Hs Halp Halp eq_refl HDel Hbs Eaj Eaj Ebj Hu) as Hd5.
    apply ND_AndI.
    + eapply ipv_eq_trans; [apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hd5 | exact (ND_AndE1 _ _ _ _ _ _ Hinst)].
    + eapply ipv_iff_trans_nd;
        [ eapply (ipv_memList_cong_iff_nd sigma G Delta x _ _ Hs Hx); apply ipv_snd_cong_nd with (sigma := aj); exact Hd5
        | exact (ND_AndE2 _ _ _ _ _ _ Hinst) ].
  - (* TySum K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (has_type_psubs_map (TySum K1 K2) sigma alphas G u bs Hs Halp Hwf Hu Hbs) as Hpm.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (cs := map (pair_sub_ty sigma) alphas).
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TySum K1 K2)) with (TySum sA1 sA2) in Hu, Hpm |- *.
    set (Goal :=
      FmAnd (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)) u)
            (FmIff (FmEq TyTwo (TmMemList sigma x (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs))) TmTrue)
                   (FmSub sigma (TySum sA1 sA2) x u))).
    assert (HwGoal : wf_fm G Goal).
    { apply WF_And; [apply WF_Eq; [eapply T_Fst; exact Hpm | exact Hu] |].
      apply wf_fm_Iff;
        [ apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | eapply T_Snd; exact Hpm] | apply has_type_True; exact Hctx]
        | apply WF_Sub; auto ]. }
    assert (Hexh : muIPV_nd G Delta
                     (FmOr (FmBExistsSub sA1 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
                           (FmBExistsSub sA2 (TySum sA1 sA2) u
                             (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Intuitionistic G sA1 sA2 u Hu)]).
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
      assert (Hx1 : has_type G1 (tm_shift x) sigma) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv1 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; auto] |].
        apply Forall_map_fm_shift; [exact HsA1 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift, FmIff; cbn [fm_ren]; rewrite !(tm_ren_MemList sigma _ _ _ Hs);
        change (tm_ren S (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        change (tm_ren S (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs' (tm_shift x) (tm_shift u); change (tm_ren S TmTrue) with TmTrue;
        fold (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs'))) TmTrue)
                    (FmSub sigma (TySum sA1 sA2) (tm_shift x) (tm_shift u))).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInl sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v1 : muIPV_nd G1 D1 (FmSub sA1 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map (TySum K1 K2) sigma alphas _ _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInl sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInl sA1 sA2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumL_eq_nd K1 K2 sigma alphas alphas G1 D1 (TmVar 0) bs'
                    Hs Halp Halp eq_refl Hwf1 Hwf2 HD1 Hbs' Hv1) as HstepL; fold sA1 sA2 in HstepL.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p1 := psubs_map sigma alphas K1 (TmVar 0) bs' in
           let w1 := TmInl sA1 sA2 (TmFst p1) in
           TmPair w1 (prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepL]).
      assert (HIH1 : muIPV_nd G1 D1
        (FmAnd (FmEq sA1 (TmFst (psubs_map sigma alphas K1 (TmVar 0) bs')) (TmVar 0))
               (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd (psubs_map sigma alphas K1 (TmVar 0) bs'))) TmTrue)
                      (FmSub sigma sA1 (tm_shift x) (TmVar 0))))).
      { apply (IH1 sigma G1 D1 alphas bs' (tm_shift x) (TmVar 0) Hs Hwf1 Halp HD1 Hbs' Hx1 Hv1).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_mem_shift_ctx G Delta D1 sA1 aj sigma (TySum sA1 sA2) sA1 x u (TmVar 0) bj0
                 Hs HsA1 (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv1 Hsub_v1 (Hbr j aj bj0 Eaj Ebj0)). }
      set (p1 := psubs_map sigma alphas K1 (TmVar 0) bs').
      assert (Hp1_t : has_type G1 p1 (pair_sub_ty sigma sA1))
        by (apply (has_type_psubs_map K1 sigma alphas G1 (TmVar 0) bs' Hs Halp Hwf1 Hv1 Hbs')).
      set (w1 := TmInl sA1 sA2 (TmFst p1)).
      assert (Hw1_t : has_type G1 w1 (TySum sA1 sA2)) by (apply T_Inl; [exact HsA2 | eapply T_Fst; exact Hp1_t]).
      set (pr1 := prepend_self (TySum sA1 sA2) sigma w1 (TmSnd p1)).
      assert (Hpr1_t : has_type G1 pr1 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw1_t | eapply T_Snd; exact Hp1_t]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w1)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr1)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w1 pr1 Hw1_t Hpr1_t)] ]. }
      assert (Hf_inl : has_type (sA1 :: G1) (TmInl sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inl; [exact HsA2 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA1 (TySum sA1 sA2) _ _ _ Hf_inl (ND_AndE1 _ _ _ _ _ _ HIH1)) as Hw1_v1;
        unfold tm_subst0 in Hw1_v1; simpl in Hw1_v1.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact Hw1_v1 | apply ipv_eq_sym; exact Heq_u]].
      * eapply ipv_iff_trans_nd; [exact (ipv_memList_cong_iff_nd sigma G1 D1 (tm_shift x) _ _ Hs Hx1 Hsnd_eq) |].
        eapply ipv_iff_trans_nd; [exact (prepend_self_mem_iff_nd G1 D1 (TySum sA1 sA2) sigma (tm_shift x) w1 (TmSnd p1) Hs HD1 Hx1 Hw1_t (T_Snd _ _ _ _ Hp1_t)) |].
        eapply ipv_iff_trans_nd;
          [ apply ipv_or_iff_cong_nd;
              [ exact (ipv_guard_eq_r_iff_nd G1 D1 sigma (TySum sA1 sA2) (tm_shift x) w1 (TmInl sA1 sA2 (TmVar 0)) Hx1 Hw1_v1)
              | exact (ND_AndE2 _ _ _ _ _ _ HIH1) ] |].
        assert (HS3 : muIPV_nd G1 D1
          (FmIff (FmSub sigma (TySum sA1 sA2) (tm_shift x) (TmInl sA1 sA2 (TmVar 0)))
                 (FmOr (FmGuardEq sigma (TySum sA1 sA2) (FmEq sigma (tm_shift x) (TmInl sA1 sA2 (TmVar 0))))
                       (FmSub sigma sA1 (tm_shift x) (TmVar 0)))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_S3_L Intuitionistic G1 sigma sA1 sA2 (tm_shift x) (TmVar 0) HsA2 Hx1 Hv1)]).
        eapply ipv_iff_trans_nd; [apply ipv_iff_sym_nd; exact HS3 |].
        exact (ipv_sub_eq_r_iff_nd G1 D1 sigma (TySum sA1 sA2) (tm_shift x) _ _ Hx1 (ipv_eq_sym _ _ _ _ _ Heq_u)).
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
      assert (Hx1 : has_type G1 (tm_shift x) sigma) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; [exact Hv2 | apply has_type_weaken; auto] |].
        constructor; [apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; auto] |].
        apply Forall_map_fm_shift; [exact HsA2 | constructor; auto]. }
      set (bs' := map (tm_ren (up_ren S)) bs).
      assert (Hbs' : has_type_branches G1 alphas cs bs') by (apply has_type_branches_weaken; auto).
      unfold Goal, fm_shift, FmIff; cbn [fm_ren]; rewrite !(tm_ren_MemList sigma _ _ _ Hs);
        change (tm_ren S (TmFst (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmFst (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        change (tm_ren S (TmSnd (psubs_map sigma alphas (TySum K1 K2) u bs)))
          with (TmSnd (tm_ren S (psubs_map sigma alphas (TySum K1 K2) u bs)));
        rewrite !(psubs_map_ren (TySum K1 K2) sigma alphas u bs S Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity));
        fold bs' (tm_shift x) (tm_shift u); change (tm_ren S TmTrue) with TmTrue;
        fold (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs'))) TmTrue)
                    (FmSub sigma (TySum sA1 sA2) (tm_shift x) (tm_shift u))).
      assert (Heq_u : muIPV_nd G1 D1 (FmEq (TySum sA1 sA2) (tm_shift u) (TmInr sA1 sA2 (TmVar 0))))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Hsub_v2 : muIPV_nd G1 D1 (FmSub sA2 (TySum sA1 sA2) (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | left; reflexivity]).
      assert (Hf_pm : has_type (TySum sA1 sA2 :: G1)
                        (psubs_map sigma alphas (TySum K1 K2) (TmVar 0) (map (tm_ren (up_ren S)) bs'))
                        (pair_sub_ty sigma (TySum sA1 sA2)))
        by (apply (has_type_psubs_map (TySum K1 K2) sigma alphas _ _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)
                     (T_Var (TySum sA1 sA2 :: G1) 0 (TySum sA1 sA2) ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 (TySum sA1 sA2) alphas cs bs' ltac:(solve_ctx) ltac:(solve_closed) Halp Hbs'))).
      pose proof (ipv_eq_cong G1 D1 (TySum sA1 sA2) (pair_sub_ty sigma (TySum sA1 sA2)) _ _ _ Hf_pm Heq_u) as Hc_pm.
      unfold tm_subst0 in Hc_pm at 1 2;
        rewrite !(psubs_map_subst (TySum K1 K2) sigma alphas (TmVar 0) _ _ Hs Halp ltac:(simpl; rewrite Hwf1, Hwf2; reflexivity)) in Hc_pm.
      assert (Hbs_sub : forall w, map (tm_subst (up_tm (scons w TmVar))) (map (tm_ren (up_ren S)) bs') = bs').
      { intro w; rewrite map_map; transitivity (map (fun x => x) bs'); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hbs_sub in Hc_pm;
        change (tm_subst (scons (tm_shift u) TmVar) (TmVar 0)) with (tm_shift u) in Hc_pm;
        change (tm_subst (scons (TmInr sA1 sA2 (TmVar 0)) TmVar) (TmVar 0)) with (TmInr sA1 sA2 (TmVar 0)) in Hc_pm.
      pose proof (psubs_map_sumR_eq_nd K1 K2 sigma alphas alphas G1 D1 (TmVar 0) bs'
                    Hs Halp Halp eq_refl Hwf1 Hwf2 HD1 Hbs' Hv2) as HstepR; fold sA1 sA2 in HstepR.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma (TySum sA1 sA2))
          (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')
          (let p2 := psubs_map sigma alphas K2 (TmVar 0) bs' in
           let w2 := TmInr sA1 sA2 (TmFst p2) in
           TmPair w2 (prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)))))
        by (eapply ipv_eq_trans; [exact Hc_pm | exact HstepR]).
      assert (HIH2 : muIPV_nd G1 D1
        (FmAnd (FmEq sA2 (TmFst (psubs_map sigma alphas K2 (TmVar 0) bs')) (TmVar 0))
               (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd (psubs_map sigma alphas K2 (TmVar 0) bs'))) TmTrue)
                      (FmSub sigma sA2 (tm_shift x) (TmVar 0))))).
      { apply (IH2 sigma G1 D1 alphas bs' (tm_shift x) (TmVar 0) Hs Hwf2 Halp HD1 Hbs' Hx1 Hv2).
        intros j aj bj' Eaj Ebj'.
        unfold bs' in Ebj'; rewrite nth_error_map in Ebj'.
        destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj'; [inversion Ebj'; subst bj' | discriminate].
        exact (lift_branch_mem_shift_ctx G Delta D1 sA2 aj sigma (TySum sA1 sA2) sA2 x u (TmVar 0) bj0
                 Hs HsA2 (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                 (fun p Hp => or_intror (or_intror (or_intror Hp)))
                 Hu Hv2 Hsub_v2 (Hbr j aj bj0 Eaj Ebj0)). }
      set (p2 := psubs_map sigma alphas K2 (TmVar 0) bs').
      assert (Hp2_t : has_type G1 p2 (pair_sub_ty sigma sA2))
        by (apply (has_type_psubs_map K2 sigma alphas G1 (TmVar 0) bs' Hs Halp Hwf2 Hv2 Hbs')).
      set (w2 := TmInr sA1 sA2 (TmFst p2)).
      assert (Hw2_t : has_type G1 w2 (TySum sA1 sA2)) by (apply T_Inr; [exact HsA1 | eapply T_Fst; exact Hp2_t]).
      set (pr2 := prepend_self (TySum sA1 sA2) sigma w2 (TmSnd p2)).
      assert (Hpr2_t : has_type G1 pr2 (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact Hw2_t | eapply T_Snd; exact Hp2_t]).
      assert (Hfst_eq : muIPV_nd G1 D1
        (FmEq (TySum sA1 sA2) (TmFst (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) w2)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1
        (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TySum K1 K2) (tm_shift u) bs')) pr2)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := TySum sA1 sA2); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 (TySum sA1 sA2) (TyList sigma) w2 pr2 Hw2_t Hpr2_t)] ]. }
      assert (Hf_inr : has_type (sA2 :: G1) (TmInr sA1 sA2 (TmVar 0)) (TySum sA1 sA2))
        by (apply T_Inr; [exact HsA1 | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 sA2 (TySum sA1 sA2) _ _ _ Hf_inr (ND_AndE1 _ _ _ _ _ _ HIH2)) as Hw2_v2;
        unfold tm_subst0 in Hw2_v2; simpl in Hw2_v2.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact Hw2_v2 | apply ipv_eq_sym; exact Heq_u]].
      * eapply ipv_iff_trans_nd; [exact (ipv_memList_cong_iff_nd sigma G1 D1 (tm_shift x) _ _ Hs Hx1 Hsnd_eq) |].
        eapply ipv_iff_trans_nd; [exact (prepend_self_mem_iff_nd G1 D1 (TySum sA1 sA2) sigma (tm_shift x) w2 (TmSnd p2) Hs HD1 Hx1 Hw2_t (T_Snd _ _ _ _ Hp2_t)) |].
        eapply ipv_iff_trans_nd;
          [ apply ipv_or_iff_cong_nd;
              [ exact (ipv_guard_eq_r_iff_nd G1 D1 sigma (TySum sA1 sA2) (tm_shift x) w2 (TmInr sA1 sA2 (TmVar 0)) Hx1 Hw2_v2)
              | exact (ND_AndE2 _ _ _ _ _ _ HIH2) ] |].
        assert (HS3 : muIPV_nd G1 D1
          (FmIff (FmSub sigma (TySum sA1 sA2) (tm_shift x) (TmInr sA1 sA2 (TmVar 0)))
                 (FmOr (FmGuardEq sigma (TySum sA1 sA2) (FmEq sigma (tm_shift x) (TmInr sA1 sA2 (TmVar 0))))
                       (FmSub sigma sA2 (tm_shift x) (TmVar 0)))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_S3_R Intuitionistic G1 sigma sA1 sA2 (tm_shift x) (TmVar 0) HsA1 Hx1 Hv2)]).
        eapply ipv_iff_trans_nd; [apply ipv_iff_sym_nd; exact HS3 |].
        exact (ipv_sub_eq_r_iff_nd G1 D1 sigma (TySum sA1 sA2) (tm_shift x) _ _ Hx1 (ipv_eq_sym _ _ _ _ _ Heq_u)).
  - (* TyProd K1 K2 *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf; apply andb_true_iff in Hwf as [Hwf1 Hwf2].
    set (sA1 := ty_inst alphas K1); set (sA2 := ty_inst alphas K2).
    assert (HsA1 : is_closed sA1 = true) by (apply is_closed_inst; auto).
    assert (HsA2 : is_closed sA2 = true) by (apply is_closed_inst; auto).
    change (ty_inst alphas (TyProd K1 K2)) with (TyProd sA1 sA2) in Hu |- *.
    assert (Hu1 : has_type G (TmFst u) sA1) by (eapply T_Fst; exact Hu).
    assert (Hu2 : has_type G (TmSnd u) sA2) by (eapply T_Snd; exact Hu).
    pose proof (psubs_map_prod_eq_nd K1 K2 sigma alphas alphas G Delta u bs
                  Hs Halp Halp eq_refl Hwf1 Hwf2 HDel Hbs Hu) as Hpm_eq; fold sA1 sA2 in Hpm_eq.
    assert (HIH1 : muIPV_nd G Delta
      (FmAnd (FmEq sA1 (TmFst (psubs_map sigma alphas K1 (TmFst u) bs)) (TmFst u))
             (FmIff (FmEq TyTwo (TmMemList sigma x (TmSnd (psubs_map sigma alphas K1 (TmFst u) bs))) TmTrue)
                    (FmSub sigma sA1 x (TmFst u))))).
    { apply (IH1 sigma G Delta alphas bs x (TmFst u) Hs Hwf1 Halp HDel Hbs Hx Hu1).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_mem_hyp G Delta Delta aj sigma (TyProd sA1 sA2) sA1 x u (TmFst u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu1 (fst_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    assert (HIH2 : muIPV_nd G Delta
      (FmAnd (FmEq sA2 (TmFst (psubs_map sigma alphas K2 (TmSnd u) bs)) (TmSnd u))
             (FmIff (FmEq TyTwo (TmMemList sigma x (TmSnd (psubs_map sigma alphas K2 (TmSnd u) bs))) TmTrue)
                    (FmSub sigma sA2 x (TmSnd u))))).
    { apply (IH2 sigma G Delta alphas bs x (TmSnd u) Hs Hwf2 Halp HDel Hbs Hx Hu2).
      intros j aj bj Eaj Ebj.
      exact (lift_branch_mem_hyp G Delta Delta aj sigma (TyProd sA1 sA2) sA2 x u (TmSnd u) bj
               (forallb_closed_nth _ _ _ Halp Eaj) HDel HDel (fun p Hp => Hp)
               Hu Hu2 (snd_sub_nd _ _ _ _ _ HDel Hu) (Hbr j aj bj Eaj Ebj)). }
    set (p1 := psubs_map sigma alphas K1 (TmFst u) bs).
    set (p2 := psubs_map sigma alphas K2 (TmSnd u) bs).
    assert (Hp1_t : has_type G p1 (pair_sub_ty sigma sA1))
      by (apply (has_type_psubs_map K1 sigma alphas G (TmFst u) bs Hs Halp Hwf1 Hu1 Hbs)).
    assert (Hp2_t : has_type G p2 (pair_sub_ty sigma sA2))
      by (apply (has_type_psubs_map K2 sigma alphas G (TmSnd u) bs Hs Halp Hwf2 Hu2 Hbs)).
    set (v := TmPair (TmFst p1) (TmFst p2)).
    assert (Hv_t : has_type G v (TyProd sA1 sA2)) by (apply T_Pair; [eapply T_Fst; exact Hp1_t | eapply T_Fst; exact Hp2_t]).
    set (app_l := TmApp sigma (TmSnd p1) (TmSnd p2)).
    assert (Happ_t : has_type G app_l (TyList sigma))
      by (apply has_type_App; [exact Hs | eapply T_Snd; exact Hp1_t | eapply T_Snd; exact Hp2_t]).
    set (pr := prepend_self (TyProd sA1 sA2) sigma v app_l).
    assert (Hpr_t : has_type G pr (TyList sigma)) by (apply has_type_prepend_self; auto).
    assert (Hfst_eq : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) (TmFst (psubs_map sigma alphas (TyProd K1 K2) u bs)) v)).
    { eapply ipv_eq_trans;
        [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Fst Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Hsnd_eq : muIPV_nd G Delta (FmEq (TyList sigma) (TmSnd (psubs_map sigma alphas (TyProd K1 K2) u bs)) pr)).
    { eapply ipv_eq_trans;
        [ apply ipv_snd_cong_nd with (sigma := TyProd sA1 sA2); exact Hpm_eq
        | apply ND_Ax; [exact HDel | exact (Ax_D2_Snd Intuitionistic G (TyProd sA1 sA2) (TyList sigma) v pr Hv_t Hpr_t)] ]. }
    assert (Heta : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) u (TmPair (TmFst u) (TmSnd u))))
      by (apply ND_Ax; [exact HDel | exact (Ax_D2_Eta Intuitionistic G sA1 sA2 u Hu)]).
    assert (Hv_pair : muIPV_nd G Delta (FmEq (TyProd sA1 sA2) v (TmPair (TmFst u) (TmSnd u))))
      by (apply ipv_pair_cong_nd; [exact (ND_AndE1 _ _ _ _ _ _ HIH1) | exact (ND_AndE1 _ _ _ _ _ _ HIH2)]).
    apply ND_AndI.
    + eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact Hv_pair | apply ipv_eq_sym; exact Heta]].
    + eapply ipv_iff_trans_nd; [exact (ipv_memList_cong_iff_nd sigma G Delta x _ _ Hs Hx Hsnd_eq) |].
      eapply ipv_iff_trans_nd; [exact (prepend_self_mem_iff_nd G Delta (TyProd sA1 sA2) sigma x v app_l Hs HDel Hx Hv_t Happ_t) |].
      pose proof (memList_app_iff_nd sigma G Delta x (TmSnd p1) (TmSnd p2) Hs HDel Hx (T_Snd _ _ _ _ Hp1_t) (T_Snd _ _ _ _ Hp2_t)) as Happ_iff;
        fold app_l in Happ_iff.
      eapply ipv_iff_trans_nd;
        [ apply ipv_or_iff_cong_nd;
            [ exact (ipv_guard_eq_r_iff_nd G Delta sigma (TyProd sA1 sA2) x v (TmPair (TmFst u) (TmSnd u)) Hx Hv_pair)
            | eapply ipv_iff_trans_nd;
                [ exact Happ_iff
                | apply ipv_or_iff_cong_nd; [exact (ND_AndE2 _ _ _ _ _ _ HIH1) | exact (ND_AndE2 _ _ _ _ _ _ HIH2)] ] ] |].
      assert (HwG : wf_fm G (FmGuardEq sigma (TyProd sA1 sA2) (FmEq sigma x (TmPair (TmFst u) (TmSnd u)))))
        by (apply wf_fm_GuardEq; [exact Hctx | intro E; rewrite E; apply WF_Eq; [rewrite <- E; exact Hx | apply T_Pair; auto]]).
      eapply ipv_iff_trans_nd;
        [ exact (ipv_or_assoc_iff_nd G Delta _ _ _ Hctx HDel HwG (WF_Sub _ _ _ _ _ Hx Hu1) (WF_Sub _ _ _ _ _ Hx Hu2)) |].
      assert (HS2 : muIPV_nd G Delta
        (FmIff (FmSub sigma (TyProd sA1 sA2) x (TmPair (TmFst u) (TmSnd u)))
               (FmOr (FmOr (FmGuardEq sigma (TyProd sA1 sA2) (FmEq sigma x (TmPair (TmFst u) (TmSnd u))))
                           (FmSub sigma sA1 x (TmFst u)))
                     (FmSub sigma sA2 x (TmSnd u)))))
        by (apply ND_Ax; [exact HDel | exact (Ax_S2 Intuitionistic G sigma sA1 sA2 x (TmFst u) (TmSnd u) Hx Hu1 Hu2)]).
      eapply ipv_iff_trans_nd; [apply ipv_iff_sym_nd; exact HS2 |].
      exact (ipv_sub_eq_r_iff_nd G Delta sigma (TyProd sA1 sA2) x _ _ Hx (ipv_eq_sym _ _ _ _ _ Heta)).
  - (* TyMu H *)
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    simpl in Hwf.
    set (cs := map (pair_sub_ty sigma) alphas).
    set (F_A := ty_subst (up_ty (list_ty_subst alphas)) H).
    set (muA := TyMu F_A).
    assert (HcMuA : is_closed muA = true)
      by (change muA with (ty_inst alphas (TyMu H)); apply is_closed_inst; [simpl; exact Hwf | exact Halp]).
    change (ty_inst alphas (TyMu H)) with muA in Hu |- *.
    set (bs1 := map (tm_ren (up_ren S)) bs).
    assert (Hbs1 : has_type_branches (muA :: G) alphas cs bs1) by (apply has_type_branches_weaken; auto).
    set (pm0 := psubs_map sigma alphas (TyMu H) (TmVar 0) bs1).
    set (phi :=
      FmAnd (FmEq muA (TmFst pm0) (TmVar 0))
            (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd pm0)) TmTrue)
                   (FmSub sigma muA (tm_shift x) (TmVar 0)))).
    assert (Hpm0_t : has_type (muA :: G) pm0 (pair_sub_ty sigma muA))
      by (apply (has_type_psubs_map (TyMu H) sigma alphas (muA :: G) (TmVar 0) bs1
                   Hs Halp Hwf (T_Var (muA :: G) 0 muA ltac:(solve_ctx) eq_refl) Hbs1)).
    assert (HwPhi : wf_fm (muA :: G) phi).
    { apply WF_And; [apply WF_Eq; [eapply T_Fst; exact Hpm0_t | apply T_Var; [solve_ctx | reflexivity]] |].
      apply wf_fm_Iff;
        [ apply WF_Eq; [apply has_type_MemList; [exact Hs | apply has_type_weaken; auto | eapply T_Snd; exact Hpm0_t] | apply has_type_True; solve_ctx]
        | apply WF_Sub; [apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]] ]. }
    assert (Hd0Phi : is_Delta0 phi)
      by (apply D0_And; [apply D0_Eq | apply is_Delta0_Iff; [apply D0_Eq | apply D0_Sub]]).
    assert (Hax_ind : muIPV_nd G Delta (SubInd_fm Intuitionistic muA muA u phi))
      by (apply ND_Ax; [exact HDel | exact (Ax_SubInd Intuitionistic G muA muA u phi HcMuA Hu HwPhi Hd0Phi)]).
    assert (Hall : muIPV_nd G Delta (FmBForallSub muA muA u phi)).
    { eapply ND_ImpE; [exact Hax_ind |].
      apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcMuA | exact Hu | exact HDel |].
      set (G1 := muA :: G).
      assert (Hw : has_type G1 (TmVar 0) muA) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hx1 : has_type G1 (tm_shift x) sigma) by (apply has_type_weaken; auto).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F_A)) by (apply T_Out; exact Hw).
      set (IH_ante := ind_hyp_ante Intuitionistic muA phi).
      assert (HwIH : wf_fm G1 IH_ante).
      { simpl; eapply wf_fm_BForallSub; [exact HcMuA | exact Hout |].
        apply (wf_fm_ren G1 (muA :: G1) (up_ren S) phi HwPhi);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      set (D1 := IH_ante :: FmSub muA muA (TmVar 0) (tm_shift u) :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [exact HwIH |].
        constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] |].
        apply Forall_map_fm_shift; [exact HcMuA | exact HDel]. }
      assert (Hw_sub_u : muIPV_nd G1 D1 (FmSub muA muA (TmVar 0) (tm_shift u)))
        by (apply ND_Hyp; [solve_ctx | exact HD1 | right; left; reflexivity]).
      assert (Heta : muIPV_nd G1 D1 (FmEq muA (TmIn F_A (TmOut (TmVar 0))) (TmVar 0)))
        by (apply ND_Ax; [exact HD1 | exact (Ax_D4_Eta Intuitionistic G1 F_A (TmVar 0) Hw)]).
      set (b0 := psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs1)).
      assert (Hb0_t : has_type (muA :: G1) b0 (pair_sub_ty sigma muA))
        by (apply (has_type_psubs_map (TyMu H) sigma alphas _ _ _ Hs Halp Hwf
                     (T_Var (muA :: G1) 0 muA ltac:(solve_ctx) eq_refl)
                     (has_type_branches_weaken G1 muA alphas cs bs1 ltac:(solve_ctx) HcMuA Halp Hbs1))).
      pose proof (ipv_eq_cong G1 D1 muA (pair_sub_ty sigma muA) b0 _ _ Hb0_t (ipv_eq_sym _ _ _ _ _ Heta)) as Hc_eta.
      unfold b0 in Hc_eta; unfold tm_subst0 in Hc_eta at 1 2;
        rewrite !(psubs_map_subst (TyMu H) sigma alphas (TmVar 0) _ _ Hs Halp Hwf) in Hc_eta.
      assert (Hbs1_sub : forall t, map (tm_subst (up_tm (scons t TmVar))) (map (tm_ren (up_ren S)) bs1) = bs1).
      { intro t; rewrite map_map; transitivity (map (fun z => z) bs1); [| apply map_id].
        apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
          apply tm_subst_ext; intros [|k]; reflexivity. }
      rewrite !Hbs1_sub in Hc_eta;
        change (tm_subst (scons (TmVar 0) TmVar) (TmVar 0)) with (TmVar 0) in Hc_eta;
        change (tm_subst (scons (TmIn F_A (TmOut (TmVar 0))) TmVar) (TmVar 0)) with (TmIn F_A (TmOut (TmVar 0))) in Hc_eta.
      pose proof (psubs_map_mu_eq_nd H sigma alphas G1 D1 bs1 (TmOut (TmVar 0))
                    Hs Halp Hwf HD1 Hbs1 Hout) as Hstep_eq; fold F_A muA b0 in Hstep_eq.
      assert (Hpm_eq : muIPV_nd G1 D1
        (FmEq (pair_sub_ty sigma muA) pm0
          (let P := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1) in
           let v := TmIn F_A (TmFst P) in
           TmPair v (prepend_self muA sigma v (TmSnd P)))))
        by (eapply ipv_eq_trans; [exact Hc_eta | exact Hstep_eq]).
      pose proof (unfold_mu_cons_ty_inst alphas H Hwf Halp) as HunfA;
        change (ty_inst alphas (TyMu H)) with muA in HunfA; fold F_A in HunfA.
      assert (Hout' : has_type G1 (TmOut (TmVar 0)) (ty_inst (muA :: alphas) H))
        by (rewrite <- HunfA; exact Hout).
      assert (Hbs_ext : has_type_branches G1 (muA :: alphas) (map (pair_sub_ty sigma) (muA :: alphas)) (b0 :: bs1))
        by (apply TB_Cons; [exact Hb0_t | exact Hbs1]).
      assert (HIH_H : muIPV_nd G1 D1
        (FmAnd (FmEq (ty_inst (muA :: alphas) H) (TmFst (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1))) (TmOut (TmVar 0)))
               (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmSnd (psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)))) TmTrue)
                      (FmSub sigma (ty_inst (muA :: alphas) H) (tm_shift x) (TmOut (TmVar 0)))))).
      { apply (IHH sigma G1 D1 (muA :: alphas) (b0 :: bs1) (tm_shift x) (TmOut (TmVar 0))
                 Hs ltac:(simpl; exact Hwf) ltac:(simpl; rewrite HcMuA, Halp; reflexivity) HD1 Hbs_ext Hx1 Hout').
        intros [|j] aj bj Eaj Ebj; simpl in *.
        - inversion Eaj; inversion Ebj; subst aj bj; rewrite <- HunfA.
          set (G2 := muA :: G1).
          set (D2 := FmSub muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0))) :: map fm_shift D1).
          assert (HD2 : Forall (wf_fm G2) D2).
          { unfold D2; constructor;
              [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto]
              | apply Forall_map_fm_shift; [exact HcMuA | exact HD1] ]. }
          assert (HIH_w : muIPV_nd G2 D2 (fm_shift IH_ante))
            by (apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity]).
          unfold IH_ante in HIH_w; simpl in HIH_w.
          change (muIPV_nd G2 D2
                    (FmBForallSub muA (unfold_mu F_A) (tm_shift (TmOut (TmVar 0)))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi)))) in HIH_w.
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G2 D2 muA (unfold_mu F_A) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                        (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                        (T_Var G2 0 muA ltac:(solve_ctx) eq_refl)
                        (has_type_weaken _ _ _ _ HcMuA Hout) HIH_w
                        (ND_Hyp _ _ G2 D2 _ ltac:(solve_ctx) HD2 (or_introl eq_refl))) as Hinst.
          rewrite fm_subst0_Var0_up_ren_S in Hinst.
          assert (Heq_p : fm_ren (up_ren S) phi =
            FmAnd (FmEq muA (TmFst b0) (TmVar 0))
                  (FmIff (FmEq TyTwo (TmMemList sigma (tm_shift (tm_shift x)) (TmSnd b0)) TmTrue)
                         (FmSub sigma muA (tm_shift (tm_shift x)) (TmVar 0)))).
          { unfold phi, pm0, b0, bs1, FmIff; cbn [fm_ren]; rewrite !(tm_ren_MemList sigma _ _ _ Hs).
            assert (Hpm_r : tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)) =
                            psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) (map (tm_ren (up_ren S)) bs)))
              by (rewrite (psubs_map_ren (TyMu H) sigma alphas (TmVar 0) _ (up_ren S) Hs Halp Hwf), map_up_up_S_eq; reflexivity).
            assert (Hx_sh : tm_ren (up_ren S) (tm_shift x) = tm_shift (tm_shift x))
              by (unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity).
            change (tm_ren (up_ren S) (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))
              with (TmFst (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))).
            change (tm_ren (up_ren S) (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs))))
              with (TmSnd (tm_ren (up_ren S) (psubs_map sigma alphas (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs)))).
            rewrite !Hpm_r, !Hx_sh; reflexivity. }
          rewrite Heq_p in Hinst; exact Hinst.
        - unfold bs1 in Ebj; rewrite nth_error_map in Ebj.
          destruct (nth_error bs j) as [bj0|] eqn:Ebj0; simpl in Ebj; [inversion Ebj; subst bj | discriminate].
          rewrite <- HunfA.
          assert (Hout_sub_u : muIPV_nd G1 D1 (FmSub (unfold_mu F_A) muA (TmOut (TmVar 0)) (tm_shift u)))
            by (eapply ipv_sub_trans; [apply out_sub_nd; [exact HD1 | exact Hw] | exact Hw_sub_u]).
          exact (lift_branch_mem_shift_ctx G Delta D1 muA aj sigma muA (unfold_mu F_A) x u (TmOut (TmVar 0)) bj0
                   Hs HcMuA (forallb_closed_nth _ _ _ Halp Eaj) HDel HD1
                   (fun p Hp => or_intror (or_intror Hp))
                   Hu Hout Hout_sub_u (Hbr j aj bj0 Eaj Ebj0)). }
      set (PH := psubs_map sigma (muA :: alphas) H (TmOut (TmVar 0)) (b0 :: bs1)).
      assert (HPH_t : has_type G1 PH (pair_sub_ty sigma (ty_inst (muA :: alphas) H)))
        by (apply (has_type_psubs_map H sigma (muA :: alphas) G1 (TmOut (TmVar 0)) (b0 :: bs1)
                     Hs ltac:(simpl; rewrite HcMuA, Halp; reflexivity) ltac:(simpl; exact Hwf) Hout' Hbs_ext)).
      set (vH := TmIn F_A (TmFst PH)).
      assert (HvH_t : has_type G1 vH muA) by (apply T_In; [exact HcMuA | rewrite HunfA; eapply T_Fst; exact HPH_t]).
      set (prH := prepend_self muA sigma vH (TmSnd PH)).
      assert (HprH_t : has_type G1 prH (TyList sigma))
        by (apply has_type_prepend_self; [exact Hs | exact HvH_t | eapply T_Snd; exact HPH_t]).
      assert (Hfst_eq : muIPV_nd G1 D1 (FmEq muA (TmFst pm0) vH)).
      { eapply ipv_eq_trans;
          [ apply ipv_fst_cong_nd with (tau := TyList sigma); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Fst Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      assert (Hsnd_eq : muIPV_nd G1 D1 (FmEq (TyList sigma) (TmSnd pm0) prH)).
      { eapply ipv_eq_trans;
          [ apply ipv_snd_cong_nd with (sigma := muA); exact Hpm_eq
          | apply ND_Ax; [exact HD1 | exact (Ax_D2_Snd Intuitionistic G1 muA (TyList sigma) vH prH HvH_t HprH_t)] ]. }
      pose proof (ND_AndE1 _ _ _ _ _ _ HIH_H) as Hfst_PH; rewrite <- HunfA in Hfst_PH.
      assert (Hf_in : has_type (unfold_mu F_A :: G1) (TmIn F_A (TmVar 0)) muA)
        by (apply T_In; [exact HcMuA | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcMuA | solve_ctx] | reflexivity]]).
      pose proof (ipv_eq_cong G1 D1 (unfold_mu F_A) muA _ _ _ Hf_in Hfst_PH) as HvH_eq;
        unfold tm_subst0 in HvH_eq; simpl in HvH_eq.
      apply ND_AndI.
      * eapply ipv_eq_trans; [exact Hfst_eq | eapply ipv_eq_trans; [exact HvH_eq | exact Heta]].
      * pose proof (ND_AndE2 _ _ _ _ _ _ HIH_H) as Hmem_PH; rewrite <- HunfA in Hmem_PH.
        eapply ipv_iff_trans_nd; [exact (ipv_memList_cong_iff_nd sigma G1 D1 (tm_shift x) _ _ Hs Hx1 Hsnd_eq) |].
        eapply ipv_iff_trans_nd; [exact (prepend_self_mem_iff_nd G1 D1 muA sigma (tm_shift x) vH (TmSnd PH) Hs HD1 Hx1 HvH_t (T_Snd _ _ _ _ HPH_t)) |].
        eapply ipv_iff_trans_nd;
          [ apply ipv_or_iff_cong_nd;
              [ exact (ipv_guard_eq_r_iff_nd G1 D1 sigma muA (tm_shift x) vH (TmIn F_A (TmOut (TmVar 0))) Hx1 HvH_eq)
              | exact Hmem_PH ] |].
        assert (HS4 : muIPV_nd G1 D1
          (FmIff (FmSub sigma muA (tm_shift x) (TmIn F_A (TmOut (TmVar 0))))
                 (FmOr (FmGuardEq sigma muA (FmEq sigma (tm_shift x) (TmIn F_A (TmOut (TmVar 0)))))
                       (FmSub sigma (unfold_mu F_A) (tm_shift x) (TmOut (TmVar 0))))))
          by (apply ND_Ax; [exact HD1 | exact (Ax_S4 Intuitionistic G1 sigma F_A (tm_shift x) (TmOut (TmVar 0)) HcMuA Hx1 Hout)]).
        eapply ipv_iff_trans_nd; [apply ipv_iff_sym_nd; exact HS4 |].
        exact (ipv_sub_eq_r_iff_nd G1 D1 sigma muA (tm_shift x) _ _ Hx1 Heta). }
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta muA muA u u phi Hu Hu Hall
                  (sub_refl_nd muA G Delta u HcMuA HDel Hu)) as Hres.
    unfold phi, pm0, fm_subst0, FmIff in Hres; cbn [fm_subst] in Hres;
      rewrite !(tm_subst_MemList sigma _ _ _ Hs) in Hres;
      repeat rewrite tm_subst_scons_shift in Hres.
    assert (Hbs1_u : map (tm_subst (up_tm (scons u TmVar))) bs1 = bs).
    { unfold bs1; rewrite map_map; transitivity (map (fun z => z) bs); [| apply map_id].
      apply map_ext; intro b; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id];
        apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hpm_u : tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1) =
                    psubs_map sigma alphas (TyMu H) u bs)
      by (rewrite (psubs_map_subst (TyMu H) sigma alphas (TmVar 0) bs1 (scons u TmVar) Hs Halp Hwf), Hbs1_u; reflexivity).
    change (tm_subst (scons u TmVar) (TmFst (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))
      with (TmFst (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))) in Hres.
    change (tm_subst (scons u TmVar) (TmSnd (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1)))
      with (TmSnd (tm_subst (scons u TmVar) (psubs_map sigma alphas (TyMu H) (TmVar 0) bs1))) in Hres.
    change (tm_subst (scons u TmVar) TmTrue) with TmTrue in Hres.
    change (tm_subst (scons u TmVar) (TmVar 0)) with u in Hres.
    rewrite !Hpm_u in Hres; exact Hres.
Qed.

(** *** Closed Substructure List Enumerator [\mathsf{subs\_list}_{\sigma,\tau} : \tau \to \mathsf{List}(\sigma)] *)

Definition subs_list_tm (sigma tau : ty) : tm :=
  TmSnd (psubs_pair sigma tau []).

Definition subs_list_ap (sigma tau : ty) (u : tm) : tm :=
  tm_subst0 u (subs_list_tm sigma tau).

Lemma has_type_subs_list_tm : forall sigma tau,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type [tau] (subs_list_tm sigma tau) (TyList sigma).
Proof.
  intros sigma tau Hs Ht; unfold subs_list_tm.
  pose proof (has_type_psubs_pair tau sigma [] Hs eq_refl Ht) as Hp.
  unfold ty_inst in Hp; simpl map in Hp; rewrite !(ty_subst_closed tau _ Ht) in Hp.
  eapply T_Snd; exact Hp.
Qed.

Lemma has_type_subs_list_ap : forall sigma tau G u,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G u tau ->
  has_type G (subs_list_ap sigma tau u) (TyList sigma).
Proof.
  intros sigma tau G u Hs Ht Hu; unfold subs_list_ap.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  eapply has_type_subst0_tm;
    [ apply closed1_weaken_ctx; [exact Ht | exact Hctx | apply has_type_subs_list_tm; auto]
    | exact Hu ].
Qed.

Lemma tm_ren_subs_list_ap : forall sigma tau xi u,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_ren xi (subs_list_ap sigma tau u) = subs_list_ap sigma tau (tm_ren xi u).
Proof.
  intros sigma tau xi u Hs Ht; unfold subs_list_ap.
  exact (closed1_subst0_ren _ _ (subs_list_tm sigma tau) u xi (has_type_subs_list_tm sigma tau Hs Ht)).
Qed.

Lemma tm_subst_subs_list_ap : forall sigma tau sub u,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_subst sub (subs_list_ap sigma tau u) = subs_list_ap sigma tau (tm_subst sub u).
Proof.
  intros sigma tau sub u Hs Ht; unfold subs_list_ap.
  exact (closed1_subst0_subst _ _ (subs_list_tm sigma tau) u sub (has_type_subs_list_tm sigma tau Hs Ht)).
Qed.

Lemma subs_list_ap_eq_psubs_map_nd : forall sigma tau G Delta u,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  muIPV_nd G Delta
    (FmEq (TyList sigma)
      (subs_list_ap sigma tau u)
      (TmSnd (psubs_map sigma [] tau u []))).
Proof.
  intros sigma tau G Delta u Hs Ht HDel Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (map_closed_id_nd tau G Delta [] [] [] u Ht eq_refl eq_refl eq_refl HDel (TB_Nil G) Hu) as Hmid.
  assert (Hf : has_type (tau :: G) (subs_list_ap sigma tau (TmVar 0)) (TyList sigma))
    by (apply has_type_subs_list_ap; [exact Hs | exact Ht | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta tau (TyList sigma) _ _ _ Hf (ipv_eq_sym _ _ _ _ _ Hmid)) as Hc.
  unfold tm_subst0 in Hc at 1 2; rewrite !(tm_subst_subs_list_ap sigma tau _ _ Hs Ht) in Hc;
    cbn [tm_subst scons] in Hc.
  exact Hc.
Qed.

Theorem subs_list_len_le_nd : forall sigma tau G Delta u,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  muIPV_nd G Delta
    (FmSub TyN1 TyN1 (TmListLen sigma (subs_list_ap sigma tau u)) (TmNorm u)).
Proof.
  intros sigma tau G Delta u Hs Ht HDel Hu.
  assert (Hinst : ty_inst [] tau = tau) by (apply ty_subst_closed; exact Ht).
  assert (Hu' : has_type G u (ty_inst [] tau)) by (rewrite Hinst; exact Hu).
  pose proof (psubs_map_fst_len_nd tau sigma G Delta [] [] u Hs Ht eq_refl HDel (TB_Nil G) Hu'
                (fun j aj _ Eaj _ => ltac:(destruct j; discriminate Eaj))) as Hfl.
  pose proof (subs_list_ap_eq_psubs_map_nd sigma tau G Delta u Hs Ht HDel Hu) as Heq.
  eapply ipv_sub_eq_l;
    [ apply ipv_eq_sym, ipv_list_len_cong_nd; [exact Hs | exact Heq]
    | exact (ND_AndE2 _ _ _ _ _ _ Hfl) ].
Qed.

Theorem subs_list_len_le_prv : forall sigma tau,
  is_closed sigma = true ->
  is_closed tau = true ->
  muIPV_prv [tau]
    (FmSub TyN1 TyN1 (TmListLen sigma (subs_list_ap sigma tau (TmVar 0))) (TmNorm (TmVar 0))).
Proof.
  intros sigma tau Hs Ht; apply ipv_to_prv.
  apply subs_list_len_le_nd; [exact Hs | exact Ht | constructor | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]].
Qed.

Theorem subs_list_mem_iff_nd : forall sigma tau G Delta x u,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G u tau ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (TmMemList sigma x (subs_list_ap sigma tau u)) TmTrue)
           (FmSub sigma tau x u)).
Proof.
  intros sigma tau G Delta x u Hs Ht HDel Hx Hu.
  assert (Hinst : ty_inst [] tau = tau) by (apply ty_subst_closed; exact Ht).
  assert (Hu' : has_type G u (ty_inst [] tau)) by (rewrite Hinst; exact Hu).
  pose proof (psubs_map_mem_iff_nd tau sigma G Delta [] [] x u Hs Ht eq_refl HDel (TB_Nil G) Hx Hu'
                (fun j aj _ Eaj _ => ltac:(destruct j; discriminate Eaj))) as Hmem.
  pose proof (ND_AndE2 _ _ _ _ _ _ Hmem) as Hiff; rewrite Hinst in Hiff.
  pose proof (subs_list_ap_eq_psubs_map_nd sigma tau G Delta u Hs Ht HDel Hu) as Heq.
  eapply ipv_iff_trans_nd;
    [ exact (ipv_memList_cong_iff_nd sigma G Delta x _ _ Hs Hx Heq)
    | exact Hiff ].
Qed.

Theorem subs_list_mem_iff_prv : forall sigma tau,
  is_closed sigma = true ->
  is_closed tau = true ->
  muIPV_prv [tau; sigma]
    (FmIff (FmEq TyTwo (TmMemList sigma (TmVar 1) (subs_list_ap sigma tau (TmVar 0))) TmTrue)
           (FmSub sigma tau (TmVar 1) (TmVar 0))).
Proof.
  intros sigma tau Hs Ht; apply ipv_to_prv.
  assert (Hctx : wf_ctx [tau; sigma] = true) by (repeat (apply wf_ctx_cons; auto); reflexivity).
  apply subs_list_mem_iff_nd;
    [exact Hs | exact Ht | constructor | apply T_Var; [exact Hctx | reflexivity] | apply T_Var; [exact Hctx | reflexivity]].
Qed.

Local Opaque subs_list_tm.
Arguments subs_list_tm : simpl never.
Arguments subs_list_ap : simpl never.

(** *** Boolean Substructure Test [\mathsf{sub}_{\sigma,\tau}(x, u) : \mathbf{2}] (Lemma 5.1(b), Substructure Clause) *)

Definition sub_tm (sigma tau : ty) (x u : tm) : tm :=
  TmMemList sigma x (subs_list_ap sigma tau u).

Lemma has_type_sub_tm : forall sigma tau G x u,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G x sigma ->
  has_type G u tau ->
  has_type G (sub_tm sigma tau x u) TyTwo.
Proof.
  intros sigma tau G x u Hs Ht Hx Hu; unfold sub_tm.
  apply has_type_MemList; [exact Hs | exact Hx | apply has_type_subs_list_ap; auto].
Qed.

Lemma tm_ren_sub_tm : forall sigma tau xi x u,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_ren xi (sub_tm sigma tau x u) = sub_tm sigma tau (tm_ren xi x) (tm_ren xi u).
Proof.
  intros sigma tau xi x u Hs Ht; unfold sub_tm.
  rewrite (tm_ren_MemList sigma _ _ _ Hs), (tm_ren_subs_list_ap sigma tau xi u Hs Ht); reflexivity.
Qed.

Lemma tm_subst_sub_tm : forall sigma tau sub x u,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_subst sub (sub_tm sigma tau x u) = sub_tm sigma tau (tm_subst sub x) (tm_subst sub u).
Proof.
  intros sigma tau sub x u Hs Ht; unfold sub_tm.
  rewrite (tm_subst_MemList sigma _ _ _ Hs), (tm_subst_subs_list_ap sigma tau sub u Hs Ht); reflexivity.
Qed.

Theorem lemma_5_1_b_sub_iff_nd : forall sigma tau G Delta x u,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G u tau ->
  muIPV_nd G Delta
    (FmIff (FmEq TyTwo (sub_tm sigma tau x u) TmTrue)
           (FmSub sigma tau x u)).
Proof.
  intros sigma tau G Delta x u Hs Ht HDel Hx Hu; unfold sub_tm.
  exact (subs_list_mem_iff_nd sigma tau G Delta x u Hs Ht HDel Hx Hu).
Qed.

Theorem lemma_5_1_b_sub_iff_prv : forall sigma tau,
  is_closed sigma = true ->
  is_closed tau = true ->
  muIPV_prv [tau; sigma]
    (FmIff (FmEq TyTwo (sub_tm sigma tau (TmVar 1) (TmVar 0)) TmTrue)
           (FmSub sigma tau (TmVar 1) (TmVar 0))).
Proof.
  intros sigma tau Hs Ht; apply ipv_to_prv.
  assert (Hctx : wf_ctx [tau; sigma] = true) by (repeat (apply wf_ctx_cons; auto); reflexivity).
  apply lemma_5_1_b_sub_iff_nd;
    [exact Hs | exact Ht | constructor | apply T_Var; [exact Hctx | reflexivity] | apply T_Var; [exact Hctx | reflexivity]].
Qed.

Local Opaque sub_tm.
Arguments sub_tm : simpl never.
(** *** Bounded Witness Search [\mathsf{find}_{\sigma,\tau}(u;\,x.\,p(x)) : \mathbf{1} + \sigma] (Lemma 5.1(b)) *)

Definition find_step (sigma : ty) (p : tm) : tm :=
  TmIfB (tm_subst (scons (TmFst (TmVar 0)) (fun i => TmVar (S i))) p)
        (TmInr TyOne sigma (TmFst (TmVar 0)))
        (TmSnd (TmVar 0)).

Definition find_in_list_b (sigma : ty) (ell p B : tm) : tm :=
  TmListCata sigma (TySum TyOne sigma) ell
    (TmInl TyOne sigma TmUnit)
    (find_step sigma p)
    B.

Definition find_in_list (sigma : ty) (ell p : tm) : tm :=
  find_in_list_b sigma ell p (TmNorm ell).

Definition find_tm (sigma tau : ty) (u p : tm) : tm :=
  find_in_list sigma (subs_list_ap sigma tau u) p.

Lemma has_type_find_step : forall sigma G p,
  is_closed sigma = true ->
  has_type (sigma :: G) p TyTwo ->
  has_type (TyProd sigma (TySum TyOne sigma) :: G) (find_step sigma p) (TySum TyOne sigma).
Proof.
  intros sigma G p Hs Hp.
  pose proof (has_type_wf_ctx _ _ _ Hp) as Hctx1.
  assert (HctxG : wf_ctx G = true) by (simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ H]; exact H).
  set (P := TyProd sigma (TySum TyOne sigma)).
  assert (HcP : is_closed P = true)
    by (apply is_closed_Prod; [exact Hs | apply is_closed_Sum; [reflexivity | exact Hs]]).
  assert (HctxP : wf_ctx (P :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hv0 : has_type (P :: G) (TmVar 0) P) by (apply T_Var; [exact HctxP | reflexivity]).
  unfold find_step; apply has_type_IfB.
  - eapply has_type_subst; [exact Hp | exact HctxP |].
    intros [|i] a Ha; simpl in *.
    + inversion Ha; subst; eapply T_Fst; exact Hv0.
    + apply T_Var; [exact HctxP | exact Ha].
  - apply T_Inr; [reflexivity | eapply T_Fst; exact Hv0].
  - eapply T_Snd; exact Hv0.
Qed.

Lemma has_type_find_in_list_b : forall sigma G ell p B,
  is_closed sigma = true ->
  has_type G ell (TyList sigma) ->
  has_type (sigma :: G) p TyTwo ->
  has_type G B TyN1 ->
  has_type G (find_in_list_b sigma ell p B) (TySum TyOne sigma).
Proof.
  intros sigma G ell p B Hs Hell Hp HB; unfold find_in_list_b.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  eapply has_type_ListCata;
    [ exact Hs
    | apply is_closed_Sum; [reflexivity | exact Hs]
    | exact Hell
    | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]
    | apply has_type_find_step; [exact Hs | exact Hp]
    | exact HB ].
Qed.

Lemma has_type_find_in_list : forall sigma G ell p,
  is_closed sigma = true ->
  has_type G ell (TyList sigma) ->
  has_type (sigma :: G) p TyTwo ->
  has_type G (find_in_list sigma ell p) (TySum TyOne sigma).
Proof.
  intros sigma G ell p Hs Hell Hp; unfold find_in_list.
  apply has_type_find_in_list_b; [exact Hs | exact Hell | exact Hp | eapply T_Norm; exact Hell].
Qed.

Lemma has_type_find_tm : forall sigma tau G u p,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G u tau ->
  has_type (sigma :: G) p TyTwo ->
  has_type G (find_tm sigma tau u p) (TySum TyOne sigma).
Proof.
  intros sigma tau G u p Hs Ht Hu Hp; unfold find_tm.
  apply has_type_find_in_list; [exact Hs | apply has_type_subs_list_ap; auto | exact Hp].
Qed.

Lemma tm_ren_find_step : forall xi sigma p,
  tm_ren (up_ren xi) (find_step sigma p) = find_step sigma (tm_ren (up_ren xi) p).
Proof.
  intros xi sigma p; unfold find_step; rewrite tm_ren_IfB; cbn [tm_ren up_ren]; f_equal.
  rewrite tm_ren_subst, tm_subst_ren; apply tm_subst_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_subst_find_step : forall sub sigma p,
  tm_subst (up_tm sub) (find_step sigma p) = find_step sigma (tm_subst (up_tm sub) p).
Proof.
  intros sub sigma p; unfold find_step; rewrite tm_subst_IfB; cbn [tm_subst up_tm]; f_equal.
  rewrite !tm_subst_comp; apply tm_subst_ext; intros [|i]; simpl; [reflexivity |].
  unfold tm_shift; rewrite tm_subst_ren, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity.
Qed.

Lemma tm_ren_find_in_list_b : forall xi sigma ell p B,
  tm_ren xi (find_in_list_b sigma ell p B) =
  find_in_list_b sigma (tm_ren xi ell) (tm_ren (up_ren xi) p) (tm_ren xi B).
Proof.
  intros xi sigma ell p B; unfold find_in_list_b; rewrite tm_ren_ListCata, tm_ren_find_step; reflexivity.
Qed.

Lemma tm_subst_find_in_list_b : forall sub sigma ell p B,
  tm_subst sub (find_in_list_b sigma ell p B) =
  find_in_list_b sigma (tm_subst sub ell) (tm_subst (up_tm sub) p) (tm_subst sub B).
Proof.
  intros sub sigma ell p B; unfold find_in_list_b; rewrite tm_subst_ListCata, tm_subst_find_step; reflexivity.
Qed.

Lemma tm_ren_find_in_list : forall xi sigma ell p,
  tm_ren xi (find_in_list sigma ell p) =
  find_in_list sigma (tm_ren xi ell) (tm_ren (up_ren xi) p).
Proof.
  intros; unfold find_in_list; rewrite tm_ren_find_in_list_b; reflexivity.
Qed.

Lemma tm_subst_find_in_list : forall sub sigma ell p,
  tm_subst sub (find_in_list sigma ell p) =
  find_in_list sigma (tm_subst sub ell) (tm_subst (up_tm sub) p).
Proof.
  intros; unfold find_in_list; rewrite tm_subst_find_in_list_b; reflexivity.
Qed.

Lemma tm_ren_find_tm : forall sigma tau xi u p,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_ren xi (find_tm sigma tau u p) =
  find_tm sigma tau (tm_ren xi u) (tm_ren (up_ren xi) p).
Proof.
  intros sigma tau xi u p Hs Ht; unfold find_tm.
  rewrite tm_ren_find_in_list, (tm_ren_subs_list_ap sigma tau xi u Hs Ht); reflexivity.
Qed.

Lemma tm_subst_find_tm : forall sigma tau sub u p,
  is_closed sigma = true ->
  is_closed tau = true ->
  tm_subst sub (find_tm sigma tau u p) =
  find_tm sigma tau (tm_subst sub u) (tm_subst (up_tm sub) p).
Proof.
  intros sigma tau sub u p Hs Ht; unfold find_tm.
  rewrite tm_subst_find_in_list, (tm_subst_subs_list_ap sigma tau sub u Hs Ht); reflexivity.
Qed.

(** Core specification of [\mathsf{find\_in\_list}] proved by a single [\Delta^{\sqsubset}_0] list induction *)
Lemma find_in_list_spec_nd : forall sigma G Delta ell p x,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G ell (TyList sigma) ->
  has_type (sigma :: G) p TyTwo ->
  has_type G x sigma ->
  muIPV_nd G Delta
    (FmAnd
      (FmImp (FmEq (TySum TyOne sigma) (find_in_list sigma ell p) (TmInl TyOne sigma TmUnit))
             (FmImp (FmEq TyTwo (TmMemList sigma x ell) TmTrue)
                    (FmEq TyTwo (tm_subst0 x p) TmFalse)))
      (FmImp (FmEq (TySum TyOne sigma) (find_in_list sigma ell p) (TmInr TyOne sigma x))
             (FmAnd (FmEq TyTwo (TmMemList sigma x ell) TmTrue)
                    (FmEq TyTwo (tm_subst0 x p) TmTrue)))).
Proof.
  intros sigma G Delta ell p x Hs HDel Hell Hp Hx.
  pose proof (has_type_wf_ctx _ _ _ Hell) as Hctx.
  pose proof (is_closed_TyList sigma Hs) as HcL.
  assert (HcRes : is_closed (TySum TyOne sigma) = true) by (apply is_closed_Sum; [reflexivity | exact Hs]).
  set (B := TmNorm ell).
  assert (HB : has_type G B TyN1) by (eapply T_Norm; exact Hell).
  assert (Hpx : has_type G (tm_subst0 x p) TyTwo) by (eapply has_type_subst0_tm; [exact Hp | exact Hx]).
  set (p1 := tm_ren (up_ren S) p).
  assert (Hp1 : has_type (sigma :: TyList sigma :: G) p1 TyTwo).
  { apply (has_type_ren (sigma :: G) (sigma :: TyList sigma :: G) (up_ren S) p TyTwo Hp);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (fb1 := find_in_list_b sigma (TmVar 0) p1 (tm_shift B)).
  set (Psi :=
    FmImp (FmSub (TyList sigma) (TyList sigma) (TmVar 0) (tm_shift ell))
      (FmAnd
        (FmSub TyN1 TyN1 (TmNorm fb1) (tm_shift B))
        (FmAnd
          (FmImp (FmEq (TySum TyOne sigma) fb1 (TmInl TyOne sigma TmUnit))
                 (FmImp (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmVar 0)) TmTrue)
                        (FmEq TyTwo (tm_shift (tm_subst0 x p)) TmFalse)))
          (FmImp (FmEq (TySum TyOne sigma) fb1 (TmInr TyOne sigma (tm_shift x)))
                 (FmAnd (FmEq TyTwo (TmMemList sigma (tm_shift x) (TmVar 0)) TmTrue)
                        (FmEq TyTwo (tm_shift (tm_subst0 x p)) TmTrue)))))).
  assert (Hfb1_t : has_type (TyList sigma :: G) fb1 (TySum TyOne sigma))
    by (apply has_type_find_in_list_b; [exact Hs | apply T_Var; [solve_ctx | reflexivity] | exact Hp1 | apply has_type_weaken; auto]).
  assert (HwPsi : wf_fm (TyList sigma :: G) Psi).
  { apply WF_Imp; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_weaken; auto] |].
    apply WF_And; [apply WF_Sub; [eapply T_Norm; exact Hfb1_t | apply has_type_weaken; auto] |].
    apply WF_And.
    - apply WF_Imp; [apply WF_Eq; [exact Hfb1_t | apply T_Inl; [exact Hs | apply T_Unit; solve_ctx]] |].
      apply WF_Imp;
        [ apply WF_Eq; [apply has_type_MemList; [exact Hs | apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx]
        | apply WF_Eq; [apply has_type_weaken; auto | apply has_type_False; solve_ctx] ].
    - apply WF_Imp; [apply WF_Eq; [exact Hfb1_t | apply T_Inr; [reflexivity | apply has_type_weaken; auto]] |].
      apply WF_And;
        [ apply WF_Eq; [apply has_type_MemList; [exact Hs | apply has_type_weaken; auto | apply T_Var; [solve_ctx | reflexivity]] | apply has_type_True; solve_ctx]
        | apply WF_Eq; [apply has_type_weaken; auto | apply has_type_True; solve_ctx] ]. }
  assert (Hd0Psi : is_Delta0 Psi)
    by (apply D0_Imp; [apply D0_Sub | apply D0_And; [apply D0_Sub | apply D0_And; [apply D0_Imp; [apply D0_Eq | apply D0_Imp; apply D0_Eq] | apply D0_Imp; [apply D0_Eq | apply D0_And; apply D0_Eq]]]]).
  assert (Hp1_nil : tm_subst (up_tm (scons (TmNil sigma) TmVar)) p1 = p).
  { unfold p1; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
  assert (Hind : muIPV_nd G Delta (fm_subst0 ell Psi)).
  { apply (ipv_list_ind_nd G Delta sigma ell Psi Hs HDel Hell HwPsi Hd0Psi).
    - (* Base case w = [] *)
      unfold Psi, fb1, fm_subst0; cbn [fm_subst];
        rewrite !tm_subst_Norm, !tm_subst_find_in_list_b, !(tm_subst_MemList sigma _ _ _ Hs), !Hp1_nil;
        cbn [tm_subst scons]; repeat rewrite tm_subst_scons_shift.
      assert (HwSub0 : wf_fm G (FmSub (TyList sigma) (TyList sigma) (TmNil sigma) ell))
        by (apply WF_Sub; [apply has_type_Nil; auto | exact Hell]).
      apply ND_ImpI; [exact HwSub0 |].
      set (D0 := FmSub (TyList sigma) (TyList sigma) (TmNil sigma) ell :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; [exact HwSub0 | exact HDel]).
      (* ||inl ()|| = 2 <= 3 = ||[]|| <= ||ell|| = B <= ||B|| *)
      assert (Hu_n : muIPV_nd G D0 (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1)))
        by (apply ND_Ax; [exact HD0 | exact (Ax_N2_Unit Intuitionistic G Hctx)]).
      assert (Hinl_n : muIPV_nd G D0 (FmEq TyN1 (TmNorm (TmInl TyOne sigma TmUnit)) (TmSucc (TmNorm TmUnit))))
        by (apply ND_Ax; [exact HD0 | exact (Ax_N2_Inl Intuitionistic G TyOne sigma TmUnit Hs (T_Unit G Hctx))]).
      Transparent nat_tally.
      assert (Hinl_2 : muIPV_nd G D0 (FmEq TyN1 (TmNorm (TmInl TyOne sigma TmUnit)) (nat_tally 2)))
        by (eapply ipv_eq_trans; [exact Hinl_n | apply ipv_succ_cong_nd; exact Hu_n]).
      pose proof (norm_Nil_eq_3_nd G D0 sigma Hs Hctx HD0) as Hnil_3.
      assert (Hnil_le_B : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (TmNil sigma)) B))
        by (exact (ipv_norm_mono G D0 _ _ _ _ (ND_Hyp _ _ _ _ _ Hctx HD0 (or_introl eq_refl)))).
      assert (Hinl_le_B : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (TmInl TyOne sigma TmUnit)) B)).
      { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hinl_2 |].
        eapply ipv_sub_trans; [exact (n_sub_succ_n_nd G D0 (nat_tally 2) HD0 (has_type_nat_tally 2 G Hctx)) |].
        eapply ipv_sub_eq_l; [exact Hnil_3 | exact Hnil_le_B]. }
      Local Opaque nat_tally.
      assert (Hinl_le_nB : muIPV_nd G D0 (FmSub TyN1 TyN1 (TmNorm (TmInl TyOne sigma TmUnit)) (TmNorm B)))
        by (eapply ipv_sub_trans; [exact Hinl_le_B | apply tally_le_own_norm_nd; [exact HD0 | exact HB]]).
      pose proof (list_cata_beta_nil_nd G D0 sigma (TySum TyOne sigma) TyN1
                    (TmInl TyOne sigma TmUnit) (find_step sigma p) B
                    Hs HcRes HD0 (T_Inl G TyOne sigma TmUnit Hs (T_Unit G Hctx))
                    (has_type_find_step sigma G p Hs Hp) HB Hinl_le_nB) as Hbeta0;
        fold (find_in_list_b sigma (TmNil sigma) p B) in Hbeta0.
      assert (Hf_nR : has_type (TySum TyOne sigma :: G) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
      pose proof (ipv_eq_cong G D0 _ TyN1 _ _ _ Hf_nR Hbeta0) as Hn_fb0; unfold tm_subst0 in Hn_fb0; simpl in Hn_fb0.
      apply ND_AndI.
      + eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_fb0 | exact Hinl_le_B].
      + apply ND_AndI.
        * assert (HwE0 : wf_fm G (FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmNil sigma) p B) (TmInl TyOne sigma TmUnit)))
            by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Nil; auto | exact Hp | exact HB] | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]]).
          assert (HwM0 : wf_fm G (FmEq TyTwo (TmMemList sigma x (TmNil sigma)) TmTrue))
            by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx]).
          apply ND_ImpI; [exact HwE0 | apply ND_ImpI; [exact HwM0 |]].
          set (D0' := FmEq TyTwo (TmMemList sigma x (TmNil sigma)) TmTrue :: FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmNil sigma) p B) (TmInl TyOne sigma TmUnit) :: D0).
          assert (HD0' : Forall (wf_fm G) D0') by (constructor; [exact HwM0 | constructor; [exact HwE0 | exact HD0]]).
          apply ND_BotE; [apply WF_Eq; [exact Hpx | apply has_type_False; exact Hctx] |].
          pose proof (memList_nil_nd sigma G D0' x Hs HD0' Hx) as Hmn.
          eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD0'] |].
          eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmn | apply ND_Hyp; [exact Hctx | exact HD0' | left; reflexivity]].
        * assert (HwEr : wf_fm G (FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmNil sigma) p B) (TmInr TyOne sigma x)))
            by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Nil; auto | exact Hp | exact HB] | apply T_Inr; [reflexivity | exact Hx]]).
          apply ND_ImpI; [exact HwEr |].
          set (D0' := FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmNil sigma) p B) (TmInr TyOne sigma x) :: D0).
          assert (HD0' : Forall (wf_fm G) D0') by (constructor; [exact HwEr | exact HD0]).
          apply ND_BotE;
            [ apply WF_And;
                [ apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx | apply has_type_Nil; auto] | apply has_type_True; exact Hctx]
                | apply WF_Eq; [exact Hpx | apply has_type_True; exact Hctx] ] |].
          assert (Hbad : muIPV_nd G D0' (FmEq (TySum TyOne sigma) (TmInl TyOne sigma TmUnit) (TmInr TyOne sigma x))).
          { eapply ipv_eq_trans;
              [ apply ipv_eq_sym, ipv_weaken1; [exact HwEr | exact Hbeta0]
              | apply ND_Hyp; [exact Hctx | exact HD0' | left; reflexivity] ]. }
          exact (inl_neq_inr_nd G D0' TyOne sigma TmUnit x Hbad).
    - (* Cons case w = a :: w' in G2 := TyList sigma :: sigma :: G *)
      set (G2 := TyList sigma :: sigma :: G).
      assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (r2 := fun i => S (S i)).
      assert (Hsh2 : forall t, tm_ren (up_ren S) (tm_shift t) = tm_shift (tm_shift t))
        by exact tm_ren_up_S_shift.
      assert (Hsub2 : forall t, tm_subst (scons (TmCons sigma (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift t) = tm_shift (tm_shift t))
        by (intro t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_comp, tm_ren_to_subst; apply tm_subst_ext; intro k; reflexivity).
      assert (Hp_ren2 : tm_ren (up_ren (up_ren S)) p1 = tm_ren (up_ren r2) p)
        by (unfold p1, r2; rewrite tm_ren_comp; apply tm_ren_ext; intros [|k]; reflexivity).
      assert (Hp_sub2 : tm_subst (up_tm (scons (TmCons sigma (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i))))) p1 = tm_ren (up_ren r2) p)
        by (unfold p1, r2; rewrite tm_subst_ren, tm_ren_to_subst; apply tm_subst_ext; intros [|k]; reflexivity).
      unfold Psi, fb1; cbn [fm_ren fm_subst];
        rewrite !tm_ren_Norm, !tm_ren_find_in_list_b, !(tm_ren_MemList sigma _ _ _ Hs);
        rewrite !tm_subst_Norm, !tm_subst_find_in_list_b, !(tm_subst_MemList sigma _ _ _ Hs);
        rewrite !Hp_ren2, !Hp_sub2;
        cbn [tm_ren tm_subst up_ren scons];
        rewrite !Hsh2, !Hsub2.
      set (p2 := tm_ren (up_ren r2) p).
      set (ell2 := tm_shift (tm_shift ell)).
      set (B2 := tm_shift (tm_shift B)).
      set (x2 := tm_shift (tm_shift x)).
      set (px2 := tm_shift (tm_shift (tm_subst0 x p))).
      assert (Hw' : has_type G2 (TmVar 0) (TyList sigma)) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Ha : has_type G2 (TmVar 1) sigma) by (apply T_Var; [solve_ctx | reflexivity]).
      assert (Hell2 : has_type G2 ell2 (TyList sigma)) by (repeat (apply has_type_weaken; auto)).
      assert (HB2 : has_type G2 B2 TyN1) by (repeat (apply has_type_weaken; auto)).
      assert (Hx2 : has_type G2 x2 sigma) by (repeat (apply has_type_weaken; auto)).
      assert (Hpx2 : has_type G2 px2 TyTwo) by (repeat (apply has_type_weaken; auto)).
      assert (Hp2 : has_type (sigma :: G2) p2 TyTwo).
      { apply (has_type_ren (sigma :: G) (sigma :: G2) (up_ren r2) p TyTwo Hp);
          [solve_ctx | intros [|k] a0 Hk; exact Hk]. }
      assert (Hpx2_eq : tm_subst0 x2 p2 = px2).
      { unfold x2, p2, px2, tm_subst0, tm_shift, r2.
        rewrite tm_subst_ren, !tm_ren_comp, tm_ren_subst; apply tm_subst_ext; intros [|k]; reflexivity. }
      set (r_tail := find_in_list_b sigma (TmVar 0) p2 B2).
      assert (Hr_tail_t : has_type G2 r_tail (TySum TyOne sigma))
        by (apply has_type_find_in_list_b; auto).
      set (IH_body :=
        FmAnd (FmSub TyN1 TyN1 (TmNorm r_tail) B2)
          (FmAnd
            (FmImp (FmEq (TySum TyOne sigma) r_tail (TmInl TyOne sigma TmUnit))
                   (FmImp (FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue)
                          (FmEq TyTwo px2 TmFalse)))
            (FmImp (FmEq (TySum TyOne sigma) r_tail (TmInr TyOne sigma x2))
                   (FmAnd (FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue)
                          (FmEq TyTwo px2 TmTrue))))).
      set (IHf := FmImp (FmSub (TyList sigma) (TyList sigma) (TmVar 0) ell2) IH_body).
      assert (HwIHf : wf_fm G2 IHf).
      { apply WF_Imp; [apply WF_Sub; auto |].
        apply WF_And; [apply WF_Sub; [eapply T_Norm; exact Hr_tail_t | exact HB2] |].
        apply WF_And.
        - apply WF_Imp; [apply WF_Eq; [exact Hr_tail_t | apply T_Inl; [exact Hs | apply T_Unit; solve_ctx]] |].
          apply WF_Imp; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [exact Hpx2 | apply has_type_False; solve_ctx]].
        - apply WF_Imp; [apply WF_Eq; [exact Hr_tail_t | apply T_Inr; [reflexivity | exact Hx2]] |].
          apply WF_And; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; solve_ctx] | apply WF_Eq; [exact Hpx2 | apply has_type_True; solve_ctx]]. }
      set (SubC := FmSub (TyList sigma) (TyList sigma) (TmCons sigma (TmVar 1) (TmVar 0)) ell2).
      assert (HwSubC : wf_fm G2 SubC) by (apply WF_Sub; [apply has_type_Cons; auto | exact Hell2]).
      apply ND_ImpI; [exact HwSubC |].
      set (D2 := SubC :: IHf :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [exact HwSubC | constructor; [exact HwIHf |]].
        apply Forall_map_fm_shift; [exact HcL | apply Forall_map_fm_shift; [exact Hs | exact HDel]]. }
      assert (Hsub_c : muIPV_nd G2 D2 SubC) by (apply ND_Hyp; [solve_ctx | exact HD2 | left; reflexivity]).
      assert (Hw'_sub : muIPV_nd G2 D2 (FmSub (TyList sigma) (TyList sigma) (TmVar 0) ell2))
        by (eapply ipv_sub_trans; [apply tl_sub_cons_nd; [exact HD2 | exact Ha | exact Hw'] | exact Hsub_c]).
      assert (HIH_all : muIPV_nd G2 D2 IH_body)
        by (eapply ND_ImpE; [apply ND_Hyp; [solve_ctx | exact HD2 | right; left; reflexivity] | exact Hw'_sub]).
      pose proof (ND_AndE1 _ _ _ _ _ _ HIH_all) as HIH_norm.
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH_all)) as HIH_none.
      pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ HIH_all)) as HIH_some.
      (* Evaluate find_step on (a, r_tail): TmIfB (tm_subst0 a p2) (inr a) r_tail *)
      set (pa := tm_subst0 (TmVar 1) p2).
      assert (Hpa_t : has_type G2 pa TyTwo) by (eapply has_type_subst0_tm; [exact Hp2 | exact Ha]).
      assert (Hstep_eval : muIPV_nd G2 D2
        (FmEq (TySum TyOne sigma)
          (tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2))
          (TmIfB pa (TmInr TyOne sigma (TmVar 1)) r_tail))).
      { assert (Hsub_fs :
          tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2) =
          TmIfB (tm_subst0 (TmFst (TmPair (TmVar 1) r_tail)) p2)
                (TmInr TyOne sigma (TmFst (TmPair (TmVar 1) r_tail)))
                (TmSnd (TmPair (TmVar 1) r_tail))).
        { unfold find_step, tm_subst0 at 1; rewrite tm_subst_IfB; cbn [tm_subst]; f_equal.
          unfold tm_subst0; rewrite !tm_subst_comp; apply tm_subst_ext; intros [|k]; reflexivity. }
        rewrite Hsub_fs.
        assert (Hfst_p : muIPV_nd G2 D2 (FmEq sigma (TmFst (TmPair (TmVar 1) r_tail)) (TmVar 1)))
          by (apply ND_Ax; [exact HD2 | exact (Ax_D2_Fst Intuitionistic G2 sigma (TySum TyOne sigma) (TmVar 1) r_tail Ha Hr_tail_t)]).
        assert (Hsnd_p : muIPV_nd G2 D2 (FmEq (TySum TyOne sigma) (TmSnd (TmPair (TmVar 1) r_tail)) r_tail))
          by (apply ND_Ax; [exact HD2 | exact (Ax_D2_Snd Intuitionistic G2 sigma (TySum TyOne sigma) (TmVar 1) r_tail Ha Hr_tail_t)]).
        pose proof (ipv_eq_cong G2 D2 sigma TyTwo p2 _ _ Hp2 Hfst_p) as Hc_pa.
        assert (Hf_inr : has_type (sigma :: G2) (TmInr TyOne sigma (TmVar 0)) (TySum TyOne sigma))
          by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
        pose proof (ipv_eq_cong G2 D2 sigma (TySum TyOne sigma) _ _ _ Hf_inr Hfst_p) as Hc_inr;
          unfold tm_subst0 in Hc_inr; simpl in Hc_inr.
        apply ipv_ifB_cong_nd;
          [ eapply has_type_subst0_tm; [exact Hp2 | eapply T_Fst; apply T_Pair; [exact Ha | exact Hr_tail_t]]
          | exact Hpa_t
          | apply T_Inr; [reflexivity | eapply T_Fst; apply T_Pair; [exact Ha | exact Hr_tail_t]]
          | apply T_Inr; [reflexivity | exact Ha]
          | eapply T_Snd; apply T_Pair; [exact Ha | exact Hr_tail_t]
          | exact Hr_tail_t
          | exact Hc_pa | exact Hc_inr | exact Hsnd_p ]. }
      (* Split on pa = ff \/ pa = tt *)
      eapply ND_OrE; [exact (two_exhaust_nd G2 D2 pa HD2 Hpa_t) | |].
      + (* Subcase pa = TmFalse *)
        set (Ef := FmEq TyTwo pa TmFalse); assert (HwEf : wf_fm G2 Ef) by (apply WF_Eq; [exact Hpa_t | apply has_type_False; solve_ctx]).
        set (D3 := Ef :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [exact HwEf | exact HD2]).
        assert (Hpaf : muIPV_nd G2 D3 Ef) by (apply ND_Hyp; [solve_ctx | exact HD3 | left; reflexivity]).
        assert (Hif_f : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (TmIfB pa (TmInr TyOne sigma (TmVar 1)) r_tail) r_tail)).
        { eapply ipv_eq_trans.
          - apply ipv_ifB_cong_nd;
              [ exact Hpa_t
              | apply has_type_False; solve_ctx
              | apply T_Inr; [reflexivity | exact Ha]
              | apply T_Inr; [reflexivity | exact Ha]
              | exact Hr_tail_t
              | exact Hr_tail_t
              | exact Hpaf
              | apply ND_EqI; [exact HD3 | apply T_Inr; [reflexivity | exact Ha]]
              | apply ND_EqI; [exact HD3 | exact Hr_tail_t] ].
          - apply ifB_false_nd; [exact HD3 | apply T_Inr; [reflexivity | exact Ha] | exact Hr_tail_t]. }
        assert (Hstep_r : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2)) r_tail))
          by (eapply ipv_eq_trans; [apply ipv_weaken1; [exact HwEf | exact Hstep_eval] | exact Hif_f]).
        assert (Hf_nR : has_type (TySum TyOne sigma :: G2) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G2 D3 _ TyN1 _ _ _ Hf_nR Hstep_r) as Hn_sr; unfold tm_subst0 in Hn_sr; simpl in Hn_sr.
        assert (Hstep_le_B2 : muIPV_nd G2 D3
          (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2))) (TmNorm B2))).
        { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_sr |].
          eapply ipv_sub_trans; [apply ipv_weaken1; [exact HwEf | exact HIH_norm] | apply tally_le_own_norm_nd; [exact HD3 | exact HB2]]. }
        pose proof (list_cata_beta_cons_nd G2 D3 sigma (TySum TyOne sigma) TyN1
                      (TmInl TyOne sigma TmUnit) (find_step sigma p2) B2 (TmVar 1) (TmVar 0)
                      Hs HcRes HD3 (T_Inl G2 TyOne sigma TmUnit Hs (T_Unit G2 ltac:(solve_ctx)))
                      (has_type_find_step sigma G2 p2 Hs Hp2) HB2 Ha Hw' Hstep_le_B2) as Hbeta_c;
          fold r_tail (find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2) in Hbeta_c.
        assert (Hfb_eq_r : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2) r_tail))
          by (eapply ipv_eq_trans; [exact Hbeta_c | exact Hstep_r]).
        pose proof (ipv_eq_cong G2 D3 _ TyN1 _ _ _ Hf_nR Hfb_eq_r) as Hn_fbr; unfold tm_subst0 in Hn_fbr; simpl in Hn_fbr.
        apply ND_AndI.
        * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_fbr | apply ipv_weaken1; [exact HwEf | exact HIH_norm]].
        * apply ND_AndI.
          -- (* None clause *)
             set (fb_c := find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2).
             assert (HwEc : wf_fm G2 (FmEq (TySum TyOne sigma) fb_c (TmInl TyOne sigma TmUnit)))
               by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Cons; auto | exact Hp2 | exact HB2] | apply T_Inl; [exact Hs | apply T_Unit; solve_ctx]]).
             assert (HwMc : wf_fm G2 (FmEq TyTwo (TmMemList sigma x2 (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue))
               by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx2 | apply has_type_Cons; auto] | apply has_type_True; solve_ctx]).
             apply ND_ImpI; [exact HwEc | apply ND_ImpI; [exact HwMc |]].
             set (D4 := FmEq TyTwo (TmMemList sigma x2 (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue ::
                        FmEq (TySum TyOne sigma) fb_c (TmInl TyOne sigma TmUnit) :: D3).
             assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [exact HwMc | constructor; [exact HwEc | exact HD3]]).
             assert (Hr_inl : muIPV_nd G2 D4 (FmEq (TySum TyOne sigma) r_tail (TmInl TyOne sigma TmUnit))).
             { eapply ipv_eq_trans;
                 [ apply ipv_eq_sym; apply ipv_weaken1; [exact HwMc | apply ipv_weaken1; [exact HwEc | exact Hfb_eq_r]]
                 | apply ND_Hyp; [solve_ctx | exact HD4 | right; left; reflexivity] ]. }
             pose proof (memList_cons_nd sigma G2 D4 x2 (TmVar 1) (TmVar 0) Hs HD4 Hx2 Ha Hw') as Hmc.
             pose proof (orB_true_iff_nd G2 D4 (eq_tm sigma x2 (TmVar 1)) (TmMemList sigma x2 (TmVar 0)) HD4
                           (has_type_eq_tm sigma G2 x2 (TmVar 1) Hs Hx2 Ha)
                           (has_type_MemList sigma G2 x2 (TmVar 0) Hs Hx2 Hw')) as Hor.
             assert (Hor_d4 : muIPV_nd G2 D4
               (FmOr (FmEq TyTwo (eq_tm sigma x2 (TmVar 1)) TmTrue)
                     (FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue))).
             { eapply (nd_iff_l _ _ _ _ _ _ Hor).
               eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hmc | apply ND_Hyp; [solve_ctx | exact HD4 | left; reflexivity]]. }
             eapply ND_OrE; [exact Hor_d4 | |].
             ++ (* eq_tm x2 a = tt -> x2 = a -> px2 = pa = ff *)
                set (Eeq := FmEq TyTwo (eq_tm sigma x2 (TmVar 1)) TmTrue).
                assert (HwEeq : wf_fm G2 Eeq) by (apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; solve_ctx]).
                set (D5 := Eeq :: D4); assert (HD5 : Forall (wf_fm G2) D5) by (constructor; auto).
                pose proof (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G2 D5 x2 (TmVar 1) Hs HD5 Hx2 Ha)
                              (ND_Hyp _ _ _ _ _ Hctx2 HD5 (or_introl eq_refl))) as Hxa.
                pose proof (ipv_eq_cong G2 D5 sigma TyTwo p2 _ _ Hp2 Hxa) as Hpx_pa.
                rewrite Hpx2_eq in Hpx_pa; fold pa in Hpx_pa.
                eapply ipv_eq_trans; [exact Hpx_pa | apply ND_Hyp; [exact Hctx2 | exact HD5 | right; right; right; left; reflexivity]].
             ++ (* MemList x2 w' = tt -> by IH_none, px2 = ff *)
                set (Emw := FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue).
                assert (HwEmw : wf_fm G2 Emw) by (apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; solve_ctx]).
                set (D5 := Emw :: D4); assert (HD5 : Forall (wf_fm G2) D5) by (constructor; auto).
                assert (HIH_n5 : muIPV_nd G2 D5
                  (FmImp (FmEq (TySum TyOne sigma) r_tail (TmInl TyOne sigma TmUnit))
                         (FmImp (FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue)
                                (FmEq TyTwo px2 TmFalse)))).
                { eapply (nd_weaken_hyps _ _ G2 D2 _ (muPV_axiom_wf Intuitionistic) HIH_none D5 HD5).
                  intros q Hq; right; right; right; right; exact Hq. }
                eapply ND_ImpE;
                  [ eapply ND_ImpE; [exact HIH_n5 | apply ipv_weaken1; [exact HwEmw | exact Hr_inl]]
                  | apply ND_Hyp; [exact Hctx2 | exact HD5 | left; reflexivity] ].
          -- (* Some clause *)
             set (fb_c := find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2).
             assert (HwEr : wf_fm G2 (FmEq (TySum TyOne sigma) fb_c (TmInr TyOne sigma x2)))
               by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Cons; auto | exact Hp2 | exact HB2] | apply T_Inr; [reflexivity | exact Hx2]]).
             apply ND_ImpI; [exact HwEr |].
             set (D4 := FmEq (TySum TyOne sigma) fb_c (TmInr TyOne sigma x2) :: D3).
             assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [exact HwEr | exact HD3]).
             assert (Hr_inr : muIPV_nd G2 D4 (FmEq (TySum TyOne sigma) r_tail (TmInr TyOne sigma x2))).
             { eapply ipv_eq_trans;
                 [ apply ipv_eq_sym; apply ipv_weaken1; [exact HwEr | exact Hfb_eq_r]
                 | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity] ]. }
             assert (HIH_s4 : muIPV_nd G2 D4
               (FmImp (FmEq (TySum TyOne sigma) r_tail (TmInr TyOne sigma x2))
                      (FmAnd (FmEq TyTwo (TmMemList sigma x2 (TmVar 0)) TmTrue)
                             (FmEq TyTwo px2 TmTrue)))).
             { eapply (nd_weaken_hyps _ _ G2 D2 _ (muPV_axiom_wf Intuitionistic) HIH_some D4 HD4).
               intros q Hq; right; right; exact Hq. }
             pose proof (ND_ImpE _ _ _ _ _ _ HIH_s4 Hr_inr) as Hres_s.
             apply ND_AndI; [| exact (ND_AndE2 _ _ _ _ _ _ Hres_s)].
             pose proof (memList_cons_nd sigma G2 D4 x2 (TmVar 1) (TmVar 0) Hs HD4 Hx2 Ha Hw') as Hmc.
             pose proof (orB_true_iff_nd G2 D4 (eq_tm sigma x2 (TmVar 1)) (TmMemList sigma x2 (TmVar 0)) HD4
                           (has_type_eq_tm sigma G2 x2 (TmVar 1) Hs Hx2 Ha)
                           (has_type_MemList sigma G2 x2 (TmVar 0) Hs Hx2 Hw')) as Hor.
             eapply ipv_eq_trans; [exact Hmc |].
             eapply (nd_iff_r _ _ _ _ _ _ Hor).
             apply ND_OrI2; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; solve_ctx] | exact (ND_AndE1 _ _ _ _ _ _ Hres_s)].
      + (* Subcase pa = TmTrue *)
        set (Et := FmEq TyTwo pa TmTrue); assert (HwEt : wf_fm G2 Et) by (apply WF_Eq; [exact Hpa_t | apply has_type_True; solve_ctx]).
        set (D3 := Et :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [exact HwEt | exact HD2]).
        assert (Hpat : muIPV_nd G2 D3 Et) by (apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]).
        assert (Hif_t : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (TmIfB pa (TmInr TyOne sigma (TmVar 1)) r_tail) (TmInr TyOne sigma (TmVar 1)))).
        { eapply ipv_eq_trans.
          - apply ipv_ifB_cong_nd;
              [ exact Hpa_t
              | apply has_type_True; solve_ctx
              | apply T_Inr; [reflexivity | exact Ha]
              | apply T_Inr; [reflexivity | exact Ha]
              | exact Hr_tail_t
              | exact Hr_tail_t
              | exact Hpat
              | apply ND_EqI; [exact HD3 | apply T_Inr; [reflexivity | exact Ha]]
              | apply ND_EqI; [exact HD3 | exact Hr_tail_t] ].
          - apply ifB_true_nd; [exact HD3 | apply T_Inr; [reflexivity | exact Ha] | exact Hr_tail_t]. }
        assert (Hstep_inra : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2)) (TmInr TyOne sigma (TmVar 1))))
          by (eapply ipv_eq_trans; [apply ipv_weaken1; [exact HwEt | exact Hstep_eval] | exact Hif_t]).
        (* ||inr a|| = S ||a|| <= S^3(||a|| + ||w'||) = ||a :: w'|| <= ||ell2|| = B2 *)
        assert (Hinra_n : muIPV_nd G2 D3 (FmEq TyN1 (TmNorm (TmInr TyOne sigma (TmVar 1))) (TmSucc (TmNorm (TmVar 1)))))
          by (apply ND_Ax; [exact HD3 | exact (Ax_N2_Inr Intuitionistic G2 TyOne sigma (TmVar 1) eq_refl Ha)]).
        pose proof (norm_Cons_eq_nd G2 D3 sigma (TmVar 1) (TmVar 0) HD3 Ha Hw') as Hnc_eq.
        assert (Hinra_le_B2 : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmNorm (TmInr TyOne sigma (TmVar 1))) B2)).
        { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hinra_n |].
          assert (Hs1 : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 1))) (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))
            by (apply ipv_succ_mono, ipv_le_add_r_nd; [exact HD3 | eapply T_Norm; exact Ha | eapply T_Norm; exact Hw']).
          assert (Hs2 : muIPV_nd G2 D3 (FmSub TyN1 TyN1 (TmSucc (TmNorm (TmVar 1)))
                          (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmVar 1)) (TmNorm (TmVar 0))))))))
            by (eapply ipv_sub_trans; [exact Hs1 | eapply ipv_sub_trans;
                  [ apply n_sub_succ_n_nd; [exact HD3 | apply has_type_Succ, T_Add; eapply T_Norm; eauto]
                  | apply n_sub_succ_n_nd; [exact HD3 | repeat apply has_type_Succ; apply T_Add; eapply T_Norm; eauto] ]]).
          eapply ipv_sub_trans; [eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnc_eq | exact Hs2] |].
          unfold B2, B; change (tm_shift (tm_shift (TmNorm ell))) with (TmNorm ell2).
          exact (ipv_norm_mono G2 D3 _ _ _ _ (ipv_weaken1 _ _ _ _ HwEt Hsub_c)). }
        assert (Hf_nR : has_type (TySum TyOne sigma :: G2) (TmNorm (TmVar 0)) TyN1)
          by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
        pose proof (ipv_eq_cong G2 D3 _ TyN1 _ _ _ Hf_nR Hstep_inra) as Hn_si; unfold tm_subst0 in Hn_si; simpl in Hn_si.
        assert (Hstep_le_nB2 : muIPV_nd G2 D3
          (FmSub TyN1 TyN1 (TmNorm (tm_subst0 (TmPair (TmVar 1) r_tail) (find_step sigma p2))) (TmNorm B2))).
        { eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_si |].
          eapply ipv_sub_trans; [exact Hinra_le_B2 | apply tally_le_own_norm_nd; [exact HD3 | exact HB2]]. }
        pose proof (list_cata_beta_cons_nd G2 D3 sigma (TySum TyOne sigma) TyN1
                      (TmInl TyOne sigma TmUnit) (find_step sigma p2) B2 (TmVar 1) (TmVar 0)
                      Hs HcRes HD3 (T_Inl G2 TyOne sigma TmUnit Hs (T_Unit G2 Hctx2))
                      (has_type_find_step sigma G2 p2 Hs Hp2) HB2 Ha Hw' Hstep_le_nB2) as Hbeta_c;
          fold r_tail (find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2) in Hbeta_c.
        assert (Hfb_eq_inra : muIPV_nd G2 D3
          (FmEq (TySum TyOne sigma) (find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2) (TmInr TyOne sigma (TmVar 1))))
          by (eapply ipv_eq_trans; [exact Hbeta_c | exact Hstep_inra]).
        pose proof (ipv_eq_cong G2 D3 _ TyN1 _ _ _ Hf_nR Hfb_eq_inra) as Hn_fbi; unfold tm_subst0 in Hn_fbi; simpl in Hn_fbi.
        apply ND_AndI.
        * eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hn_fbi | exact Hinra_le_B2].
        * apply ND_AndI.
          -- (* None clause: inr a = inl () -> Bot *)
             set (fb_c := find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2).
             assert (HwEc : wf_fm G2 (FmEq (TySum TyOne sigma) fb_c (TmInl TyOne sigma TmUnit)))
               by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Cons; auto | exact Hp2 | exact HB2] | apply T_Inl; [exact Hs | apply T_Unit; solve_ctx]]).
             assert (HwMc : wf_fm G2 (FmEq TyTwo (TmMemList sigma x2 (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue))
               by (apply WF_Eq; [apply has_type_MemList; [exact Hs | exact Hx2 | apply has_type_Cons; auto] | apply has_type_True; solve_ctx]).
             apply ND_ImpI; [exact HwEc | apply ND_ImpI; [exact HwMc |]].
             set (D4 := FmEq TyTwo (TmMemList sigma x2 (TmCons sigma (TmVar 1) (TmVar 0))) TmTrue ::
                        FmEq (TySum TyOne sigma) fb_c (TmInl TyOne sigma TmUnit) :: D3).
             assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [exact HwMc | constructor; [exact HwEc | exact HD3]]).
             apply ND_BotE; [apply WF_Eq; [exact Hpx2 | apply has_type_False; solve_ctx] |].
             assert (Hbad : muIPV_nd G2 D4 (FmEq (TySum TyOne sigma) (TmInl TyOne sigma TmUnit) (TmInr TyOne sigma (TmVar 1)))).
             { eapply ipv_eq_trans;
                 [ apply ipv_eq_sym; apply ND_Hyp; [exact Hctx2 | exact HD4 | right; left; reflexivity]
                 | apply ipv_weaken1; [exact HwMc | apply ipv_weaken1; [exact HwEc | exact Hfb_eq_inra]] ]. }
             exact (inl_neq_inr_nd G2 D4 TyOne sigma TmUnit (TmVar 1) Hbad).
          -- (* Some clause: inr a = inr x2 -> a = x2 *)
             set (fb_c := find_in_list_b sigma (TmCons sigma (TmVar 1) (TmVar 0)) p2 B2).
             assert (HwEr : wf_fm G2 (FmEq (TySum TyOne sigma) fb_c (TmInr TyOne sigma x2)))
               by (apply WF_Eq; [apply has_type_find_in_list_b; [exact Hs | apply has_type_Cons; auto | exact Hp2 | exact HB2] | apply T_Inr; [reflexivity | exact Hx2]]).
             apply ND_ImpI; [exact HwEr |].
             set (D4 := FmEq (TySum TyOne sigma) fb_c (TmInr TyOne sigma x2) :: D3).
             assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [exact HwEr | exact HD3]).
             assert (Hinr_eq : muIPV_nd G2 D4 (FmEq (TySum TyOne sigma) (TmInr TyOne sigma (TmVar 1)) (TmInr TyOne sigma x2))).
             { eapply ipv_eq_trans;
                 [ apply ipv_eq_sym, ipv_weaken1; [exact HwEr | exact Hfb_eq_inra]
                 | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity] ]. }
             pose proof (inr_inj_nd G2 D4 TyOne sigma (TmVar 1) x2 Hinr_eq) as Ha_eq_x2.
             apply ND_AndI.
             ++ pose proof (memList_cons_nd sigma G2 D4 x2 (TmVar 1) (TmVar 0) Hs HD4 Hx2 Ha Hw') as Hmc.
                pose proof (orB_true_iff_nd G2 D4 (eq_tm sigma x2 (TmVar 1)) (TmMemList sigma x2 (TmVar 0)) HD4
                              (has_type_eq_tm sigma G2 x2 (TmVar 1) Hs Hx2 Ha)
                              (has_type_MemList sigma G2 x2 (TmVar 0) Hs Hx2 Hw')) as Hor.
                eapply ipv_eq_trans; [exact Hmc |].
                eapply (nd_iff_r _ _ _ _ _ _ Hor).
                apply ND_OrI1; [apply WF_Eq; [apply has_type_MemList; auto | apply has_type_True; solve_ctx] |].
                eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G2 D4 x2 (TmVar 1) Hs HD4 Hx2 Ha)).
                apply ipv_eq_sym; exact Ha_eq_x2.
             ++ pose proof (ipv_eq_cong G2 D4 sigma TyTwo p2 _ _ Hp2 (ipv_eq_sym _ _ _ _ _ Ha_eq_x2)) as Hpx_pa.
                rewrite Hpx2_eq in Hpx_pa; fold pa in Hpx_pa.
                eapply ipv_eq_trans; [exact Hpx_pa | apply ND_Hyp; [exact Hctx2 | exact HD4 | right; left; reflexivity]]. }
  (* Instantiate w := ell *)
  assert (Hp1_ell : tm_subst (up_tm (scons ell TmVar)) p1 = p)
    by (unfold p1; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  unfold Psi, fb1, fm_subst0 in Hind; cbn [fm_subst] in Hind;
    rewrite !tm_subst_Norm, !tm_subst_find_in_list_b, !(tm_subst_MemList sigma _ _ _ Hs), !Hp1_ell in Hind;
    cbn [tm_subst scons] in Hind; repeat rewrite tm_subst_scons_shift in Hind.
  pose proof (ND_ImpE _ _ _ _ _ _ Hind (sub_refl_nd (TyList sigma) G Delta ell HcL HDel Hell)) as H.
  exact (ND_AndE2 _ _ _ _ _ _ H).
Qed.

(** Lemma 5.1(b), Failure Clause:
    [\mathsf{find}_{\sigma,\tau}(u;\,x.\,p(x)) = \mathsf{inl}(\bullet) \longrightarrow \forall x^\sigma \sqsubseteq_{\sigma,\tau} u,\; p(x) =_{\mathbf{2}} \mathsf{ff}] *)
Theorem lemma_5_1_b_find_none_nd : forall sigma tau G Delta u p,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  has_type (sigma :: G) p TyTwo ->
  muIPV_nd G Delta
    (FmImp (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInl TyOne sigma TmUnit))
           (FmBForallSub sigma tau u (FmEq TyTwo p TmFalse))).
Proof.
  intros sigma tau G Delta u p Hs Ht HDel Hu Hp.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HwE : wf_fm G (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInl TyOne sigma TmUnit)))
    by (apply WF_Eq; [apply has_type_find_tm; auto | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]]).
  apply ND_ImpI; [exact HwE |].
  set (D1 := FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInl TyOne sigma TmUnit) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwE | exact HDel]).
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact Hs | exact Hu | exact HD1 |].
  set (G1 := sigma :: G).
  assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
  set (D2 := FmSub sigma tau (TmVar 0) (tm_shift u) :: map fm_shift D1).
  assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hu1 : has_type G1 (tm_shift u) tau) by (apply has_type_weaken; auto).
  assert (Hp1 : has_type (sigma :: G1) (tm_ren (up_ren S) p) TyTwo).
  { apply (has_type_ren (sigma :: G) (sigma :: G1) (up_ren S) p TyTwo Hp);
      [solve_ctx | intros [|k] a Hk; exact Hk]. }
  assert (HD2 : Forall (wf_fm G1) D2)
    by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
  assert (Hfn : muIPV_nd G1 D2 (fm_shift (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInl TyOne sigma TmUnit))))
    by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
  unfold fm_shift in Hfn; cbn [fm_ren] in Hfn; rewrite (tm_ren_find_tm sigma tau S u p Hs Ht) in Hfn;
    cbn [tm_ren] in Hfn.
  pose proof (find_in_list_spec_nd sigma G1 D2 (subs_list_ap sigma tau (tm_shift u)) (tm_ren (up_ren S) p) (TmVar 0)
                Hs HD2 (has_type_subs_list_ap sigma tau G1 (tm_shift u) Hs Ht Hu1) Hp1 Hx0) as Hspec.
  pose proof (ND_AndE1 _ _ _ _ _ _ Hspec) as Hnone; fold (find_tm sigma tau (tm_shift u) (tm_ren (up_ren S) p)) in Hnone.
  pose proof (nd_iff_r _ _ _ _ _ _
                (subs_list_mem_iff_nd sigma tau G1 D2 (TmVar 0) (tm_shift u) Hs Ht HD2 Hx0 Hu1)
                (ND_Hyp _ _ _ _ _ Hctx1 HD2 (or_introl eq_refl))) as Hmem.
  pose proof (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hnone Hfn) Hmem) as Hres.
  assert (Hp_sub : tm_subst0 (TmVar 0) (tm_ren (up_ren S) p) = p)
    by (unfold tm_subst0; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
  rewrite Hp_sub in Hres; exact Hres.
Qed.

Theorem lemma_5_1_b_find_none_prv : forall sigma tau G u p,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G u tau ->
  has_type (sigma :: G) p TyTwo ->
  muIPV_prv G
    (FmImp (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInl TyOne sigma TmUnit))
           (FmBForallSub sigma tau u (FmEq TyTwo p TmFalse))).
Proof.
  intros; apply ipv_to_prv, lemma_5_1_b_find_none_nd; auto.
Qed.

(** Lemma 5.1(b), Witness Clause:
    [\mathsf{find}_{\sigma,\tau}(u;\,x.\,p(x)) = \mathsf{inr}(w) \longrightarrow w \sqsubseteq_{\sigma,\tau} u \land p(w) =_{\mathbf{2}} \mathsf{tt}] *)
Theorem lemma_5_1_b_find_some_nd : forall sigma tau G Delta u p w,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  has_type (sigma :: G) p TyTwo ->
  has_type G w sigma ->
  muIPV_nd G Delta
    (FmImp (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInr TyOne sigma w))
           (FmAnd (FmSub sigma tau w u)
                  (FmEq TyTwo (tm_subst0 w p) TmTrue))).
Proof.
  intros sigma tau G Delta u p w Hs Ht HDel Hu Hp Hw.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HwE : wf_fm G (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInr TyOne sigma w)))
    by (apply WF_Eq; [apply has_type_find_tm; auto | apply T_Inr; [reflexivity | exact Hw]]).
  apply ND_ImpI; [exact HwE |].
  set (D1 := FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInr TyOne sigma w) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwE | exact HDel]).
  pose proof (find_in_list_spec_nd sigma G D1 (subs_list_ap sigma tau u) p w
                Hs HD1 (has_type_subs_list_ap sigma tau G u Hs Ht Hu) Hp Hw) as Hspec.
  pose proof (ND_AndE2 _ _ _ _ _ _ Hspec) as Hsome; fold (find_tm sigma tau u p) in Hsome.
  pose proof (ND_ImpE _ _ _ _ _ _ Hsome (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hmp.
  apply ND_AndI; [| exact (ND_AndE2 _ _ _ _ _ _ Hmp)].
  exact (nd_iff_l _ _ _ _ _ _
           (subs_list_mem_iff_nd sigma tau G D1 w u Hs Ht HD1 Hw Hu)
           (ND_AndE1 _ _ _ _ _ _ Hmp)).
Qed.

Theorem lemma_5_1_b_find_some_prv : forall sigma tau G u p w,
  is_closed sigma = true ->
  is_closed tau = true ->
  has_type G u tau ->
  has_type (sigma :: G) p TyTwo ->
  has_type G w sigma ->
  muIPV_prv G
    (FmImp (FmEq (TySum TyOne sigma) (find_tm sigma tau u p) (TmInr TyOne sigma w))
           (FmAnd (FmSub sigma tau w u)
                  (FmEq TyTwo (tm_subst0 w p) TmTrue))).
Proof.
  intros; apply ipv_to_prv, lemma_5_1_b_find_some_nd; auto.
Qed.

Local Opaque find_in_list_b find_in_list find_tm.
Arguments find_in_list_b : simpl never.
Arguments find_in_list : simpl never.
Arguments find_tm : simpl never.

(* ========================================================================= *)
(** ** Part 3: Boolean Characteristic Terms and Theorem 5.2                  *)
(* ========================================================================= *)

(** *** Unshifting and Typing Inversion for Shifted Terms *)

Lemma unshift_tm_shift_at : forall t d,
  unshift_tm d (tm_ren (shift_at d) t) = t.
Proof.
  intro t; pattern t; apply tm_ind_full.
  - intros x d; unfold shift_at; simpl.
    destruct (Nat.ltb x d) eqn:El.
    + rewrite El; reflexivity.
    + apply Nat.ltb_ge in El.
      assert (Enlt : Nat.ltb (S x) d = false) by (apply Nat.ltb_ge; lia).
      rewrite Enlt; reflexivity.
  - intros s r IHr d; simpl; rewrite IHr; reflexivity.
  - intros d; reflexivity.
  - intros s1 t1 IHs IHt d; simpl; rewrite IHs, IHt; reflexivity.
  - intros r IHr d; simpl; rewrite IHr; reflexivity.
  - intros r IHr d; simpl; rewrite IHr; reflexivity.
  - intros a b r IHr d; simpl; rewrite IHr; reflexivity.
  - intros a b r IHr d; simpl; rewrite IHr; reflexivity.
  - intros r u v IHr IHu IHv d; simpl.
    rewrite IHr, !(tm_ren_ext _ _ _ (up_ren_shift_at d)), IHu, IHv; reflexivity.
  - intros F r IHr d; simpl; rewrite IHr; reflexivity.
  - intros r IHr d; simpl; rewrite IHr; reflexivity.
  - intros Gf v bs IHv IHbs d; simpl.
    rewrite IHv; f_equal.
    induction IHbs as [| b bs' Hb Hbs' IH]; simpl; [reflexivity |].
    rewrite (tm_ren_ext _ _ _ (up_ren_shift_at d)), Hb, IH; reflexivity.
  - intros r IHr d; simpl; rewrite IHr; reflexivity.
  - intros m n IHm IHn d; simpl; rewrite IHm, IHn; reflexivity.
  - intros m n IHm IHn d; simpl; rewrite IHm, IHn; reflexivity.
  - intros F sig u t0 b IHu IHt IHb d; simpl.
    rewrite IHu, IHb, (tm_ren_ext _ _ _ (up_ren_shift_at d)), IHt; reflexivity.
Qed.

Lemma unshift0_tm_shift : forall t,
  unshift_tm 0 (tm_shift t) = t.
Proof.
  intro t; unfold tm_shift; change S with (shift_at 0); apply unshift_tm_shift_at.
Qed.

Lemma wf_ctx_remove_mid : forall G1 rho G2,
  wf_ctx (G1 ++ rho :: G2) = true ->
  wf_ctx (G1 ++ G2) = true.
Proof.
  unfold wf_ctx; induction G1 as [| a G1 IH]; intros rho G2 H; simpl in *.
  - apply andb_true_iff in H as [_ H2]; exact H2.
  - apply andb_true_iff in H as [Ha Hrest].
    rewrite Ha; simpl; eapply IH; exact Hrest.
Qed.

Lemma nth_error_shift_at_mid : forall (G1 G2 : ctx) (rho : ty) (x : nat),
  nth_error (G1 ++ rho :: G2) (shift_at (length G1) x) =
  nth_error (G1 ++ G2) x.
Proof.
  intros G1 G2 rho x; unfold shift_at.
  destruct (Nat.ltb x (length G1)) eqn:El.
  - apply Nat.ltb_lt in El.
    rewrite !nth_error_app1 by exact El; reflexivity.
  - apply Nat.ltb_ge in El.
    rewrite nth_error_app2 by lia.
    rewrite nth_error_app2 by exact El.
    replace (S x - length G1) with (S (x - length G1)) by lia; reflexivity.
Qed.

Lemma has_type_branches_shift_at_inv : forall bs G1 rho G2 alphas betas,
  Forall (fun b => forall G1 rho G2 s,
    has_type (G1 ++ rho :: G2) (tm_ren (shift_at (length G1)) b) s ->
    has_type (G1 ++ G2) b s) bs ->
  has_type_branches (G1 ++ rho :: G2) alphas betas
    (map (tm_ren (up_ren (shift_at (length G1)))) bs) ->
  has_type_branches (G1 ++ G2) alphas betas bs.
Proof.
  intros bs G1 rho G2 alphas betas Hbs.
  revert alphas betas; induction Hbs as [| b bs' Hb Hbs' IH];
    intros alphas betas Hbr; simpl in Hbr; inversion Hbr; subst; [apply TB_Nil |].
  apply TB_Cons; [| apply IH; assumption].
  eapply (Hb (_ :: G1) rho G2 _); simpl;
    rewrite <- (tm_ren_ext _ _ _ (up_ren_shift_at (length G1))); eassumption.
Qed.

Lemma has_type_shift_at_inv : forall t G1 rho G2 s,
  has_type (G1 ++ rho :: G2) (tm_ren (shift_at (length G1)) t) s ->
  has_type (G1 ++ G2) t s.
Proof.
  intro t; pattern t; apply tm_ind_full.
  - intros x G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst; clear Ht.
    apply T_Var; [eapply wf_ctx_remove_mid; eauto | rewrite <- (nth_error_shift_at_mid G1 G2 rho x); assumption].
  - intros s0 r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Absurd; [ assumption | eapply IHr; eauto ].
  - intros G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Unit; eapply wf_ctx_remove_mid; eauto.
  - intros s1 t1 IHs IHt G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Pair; [eapply IHs; eauto | eapply IHt; eauto].
  - intros r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    eapply T_Fst; eapply IHr; eauto.
  - intros r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    eapply T_Snd; eapply IHr; eauto.
  - intros a b r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Inl; [assumption | eapply IHr; eauto].
  - intros a b r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Inr; [assumption | eapply IHr; eauto].
  - intros r u v IHr IHu IHv G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst; clear Ht.
    eapply T_Case; [eapply IHr; eauto | |].
    + eapply (IHu (_ :: G1) rho G2 s); simpl;
        rewrite <- (tm_ren_ext _ _ _ (up_ren_shift_at (length G1))); eassumption.
    + eapply (IHv (_ :: G1) rho G2 s); simpl;
        rewrite <- (tm_ren_ext _ _ _ (up_ren_shift_at (length G1))); eassumption.
  - intros F r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_In; [assumption | eapply IHr; eauto].
  - intros r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Out; eapply IHr; eauto.
  - intros Gf v bs IHv IHbs G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst; clear Ht.
    eapply T_Map;
      [ eapply wf_ctx_remove_mid; eauto
      | eassumption | eassumption | eassumption | eassumption
      | eapply IHv; eauto
      | eapply has_type_branches_shift_at_inv; eauto ].
  - intros r IHr G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    eapply T_Norm; eapply IHr; eauto.
  - intros m n IHm IHn G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Add; [eapply IHm; eauto | eapply IHn; eauto].
  - intros m n IHm IHn G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst.
    apply T_Mul; [eapply IHm; eauto | eapply IHn; eauto].
  - intros F sig u t0 b IHu IHt IHb G1 rho G2 s Ht; simpl in Ht; inversion Ht; subst; clear Ht.
    eapply T_Iter; [assumption | eapply IHu; eauto | | eapply IHb; eauto].
    eapply (IHt (ty_subst0 s F :: G1) rho G2 s); simpl;
      rewrite <- (tm_ren_ext _ _ _ (up_ren_shift_at (length G1))); eassumption.
Qed.

Lemma has_type_tm_shift_inv : forall G rho t s,
  has_type (rho :: G) (tm_shift t) s ->
  has_type G t s.
Proof.
  intros G rho t s Ht.
  unfold tm_shift in Ht; change S with (shift_at (length (@nil ty))) in Ht.
  exact (has_type_shift_at_inv t [] rho G s Ht).
Qed.

Lemma wf_fm_eq_inv : forall G sigma s t,
  wf_fm G (FmEq sigma s t) -> has_type G s sigma /\ has_type G t sigma.
Proof.
  intros G sigma s t H; inversion H; subst; auto.
Qed.

Lemma wf_fm_sub_inv : forall G sigma tau s t,
  wf_fm G (FmSub sigma tau s t) -> has_type G s sigma /\ has_type G t tau.
Proof.
  intros G sigma tau s t H; inversion H; subst; auto.
Qed.

Lemma wf_fm_forall_inv : forall G sigma phi,
  wf_fm G (FmForall sigma phi) -> is_closed sigma = true /\ wf_fm (sigma :: G) phi.
Proof.
  intros G sigma phi H; inversion H; subst; auto.
Qed.

Lemma wf_fm_BForallSub_inv : forall G sigma tau t psi,
  wf_fm G (FmBForallSub sigma tau t psi) ->
  is_closed sigma = true /\ is_closed tau = true /\
  has_type G t tau /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma tau t psi Hw.
  destruct (wf_fm_forall_inv _ _ _ Hw) as [Hs Himp].
  destruct (wf_fm_imp_inv _ _ _ Himp) as [Hsub Hpsi].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Ht_sh].
  pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht.
  repeat split; auto; eapply has_type_closed; exact Ht.
Qed.

Lemma wf_fm_BExistsSub_inv : forall G sigma tau t psi,
  wf_fm G (FmBExistsSub sigma tau t psi) ->
  is_closed sigma = true /\ is_closed tau = true /\
  has_type G t tau /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma tau t psi Hw.
  destruct (wf_fm_exists_inv _ _ _ Hw) as [Hs Hand].
  destruct (wf_fm_and_inv _ _ _ Hand) as [Hsub Hpsi].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Ht_sh].
  pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht.
  repeat split; auto; eapply has_type_closed; exact Ht.
Qed.

Lemma wf_fm_BForallStrictSub_same_inv : forall G sigma t psi,
  wf_fm G (FmBForallStrictSub sigma sigma t psi) ->
  is_closed sigma = true /\ has_type G t sigma /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma t psi Hw.
  unfold FmBForallStrictSub, FmStrictSub in Hw; rewrite ty_eqb_refl in Hw.
  destruct (wf_fm_forall_inv _ _ _ Hw) as [Hs Himp].
  destruct (wf_fm_imp_inv _ _ _ Himp) as [Hand Hpsi].
  destruct (wf_fm_and_inv _ _ _ Hand) as [Hsub _].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Ht_sh].
  pose proof (has_type_tm_shift_inv G sigma t sigma Ht_sh) as Ht.
  repeat split; auto.
Qed.

Lemma wf_fm_BExistsStrictSub_same_inv : forall G sigma t psi,
  wf_fm G (FmBExistsStrictSub sigma sigma t psi) ->
  is_closed sigma = true /\ has_type G t sigma /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma t psi Hw.
  unfold FmBExistsStrictSub, FmStrictSub in Hw; rewrite ty_eqb_refl in Hw.
  destruct (wf_fm_exists_inv _ _ _ Hw) as [Hs Hand1].
  destruct (wf_fm_and_inv _ _ _ Hand1) as [Hand2 Hpsi].
  destruct (wf_fm_and_inv _ _ _ Hand2) as [Hsub _].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Ht_sh].
  pose proof (has_type_tm_shift_inv G sigma t sigma Ht_sh) as Ht.
  repeat split; auto.
Qed.

(** *** Boolean Characteristic Term [\chi_\varphi] for [\varphi \in \Delta^{\sqsubset}_0] *)

Fixpoint chi_Delta0 (phi : fm) : tm :=
  match phi with
  | FmBot => TmFalse
  | FmTop => TmTrue
  | FmEq sigma s t => eq_tm sigma s t
  | FmSub sigma tau s t => sub_tm sigma tau s t
  | FmAnd a b => TmAndB (chi_Delta0 a) (chi_Delta0 b)
  | FmOr a b => TmOrB (chi_Delta0 a) (chi_Delta0 b)
  | FmImp a b => TmImpB (chi_Delta0 a) (chi_Delta0 b)
  | FmForall sigma body =>
      match body with
      | FmImp (FmSub _ tau (TmVar 0) u) psi =>
          TmCase (find_tm sigma tau (unshift_tm 0 u) (TmNotB (chi_Delta0 psi)))
                 TmTrue TmFalse
      | FmImp (FmAnd (FmSub _ tau (TmVar 0) u)
                     (FmImp (FmEq _ (TmVar 0) _) FmBot)) psi =>
          TmCase (find_tm sigma tau (unshift_tm 0 u)
                    (TmNotB (TmImpB (TmNotB (eq_tm sigma (TmVar 0) u))
                                    (chi_Delta0 psi))))
                 TmTrue TmFalse
      | _ => TmFalse
      end
  | FmExists sigma body =>
      match body with
      | FmAnd (FmSub _ tau (TmVar 0) u) psi =>
          TmCase (find_tm sigma tau (unshift_tm 0 u) (chi_Delta0 psi))
                 TmFalse TmTrue
      | FmAnd (FmAnd (FmSub _ tau (TmVar 0) u)
                     (FmImp (FmEq _ (TmVar 0) _) FmBot)) psi =>
          TmCase (find_tm sigma tau (unshift_tm 0 u)
                    (TmAndB (TmNotB (eq_tm sigma (TmVar 0) u))
                            (chi_Delta0 psi)))
                 TmFalse TmTrue
      | _ => TmFalse
      end
  end.

Lemma chi_Delta0_BForallSub : forall sigma tau t psi,
  chi_Delta0 (FmBForallSub sigma tau t psi) =
  TmCase (find_tm sigma tau t (TmNotB (chi_Delta0 psi))) TmTrue TmFalse.
Proof.
  intros; unfold FmBForallSub; simpl; rewrite unshift0_tm_shift; reflexivity.
Qed.

Lemma chi_Delta0_BExistsSub : forall sigma tau t psi,
  chi_Delta0 (FmBExistsSub sigma tau t psi) =
  TmCase (find_tm sigma tau t (chi_Delta0 psi)) TmFalse TmTrue.
Proof.
  intros; unfold FmBExistsSub; simpl; rewrite unshift0_tm_shift; reflexivity.
Qed.

Lemma chi_Delta0_BForallStrictSub_same : forall sigma t psi,
  chi_Delta0 (FmBForallStrictSub sigma sigma t psi) =
  TmCase (find_tm sigma sigma t
            (TmNotB (TmImpB (TmNotB (eq_tm sigma (TmVar 0) (tm_shift t)))
                            (chi_Delta0 psi))))
         TmTrue TmFalse.
Proof.
  intros; unfold FmBForallStrictSub, FmStrictSub; rewrite ty_eqb_refl; simpl;
    rewrite unshift0_tm_shift; reflexivity.
Qed.

Lemma chi_Delta0_BExistsStrictSub_same : forall sigma t psi,
  chi_Delta0 (FmBExistsStrictSub sigma sigma t psi) =
  TmCase (find_tm sigma sigma t
            (TmAndB (TmNotB (eq_tm sigma (TmVar 0) (tm_shift t)))
                    (chi_Delta0 psi)))
         TmFalse TmTrue.
Proof.
  intros; unfold FmBExistsStrictSub, FmStrictSub; rewrite ty_eqb_refl; simpl;
    rewrite unshift0_tm_shift; reflexivity.
Qed.

Lemma FmBForallStrictSub_diff : forall sigma tau t psi,
  ty_eqb sigma tau = false ->
  FmBForallStrictSub sigma tau t psi = FmBForallSub sigma tau t psi.
Proof.
  intros sigma tau t psi Est; unfold FmBForallStrictSub, FmBForallSub, FmStrictSub;
    rewrite Est; reflexivity.
Qed.

Lemma FmBExistsStrictSub_diff : forall sigma tau t psi,
  ty_eqb sigma tau = false ->
  FmBExistsStrictSub sigma tau t psi = FmBExistsSub sigma tau t psi.
Proof.
  intros sigma tau t psi Est; unfold FmBExistsStrictSub, FmBExistsSub, FmStrictSub;
    rewrite Est; reflexivity.
Qed.

Lemma has_type_chi_Delta0 : forall phi G,
  is_Delta0 phi ->
  wf_fm G phi ->
  has_type G (chi_Delta0 phi) TyTwo.
Proof.
  intros phi G HD0; revert G; induction HD0; intros G Hwf.
  - inversion Hwf; subst; apply has_type_False; assumption.
  - inversion Hwf; subst; apply has_type_True; assumption.
  - inversion Hwf; subst.
    apply has_type_eq_tm; [eapply has_type_closed; eauto | assumption | assumption].
  - inversion Hwf; subst.
    apply has_type_sub_tm;
      [eapply has_type_closed; eauto | eapply has_type_closed; eauto | assumption | assumption].
  - inversion Hwf; subst; simpl; apply has_type_AndB; auto.
  - inversion Hwf; subst; simpl; apply has_type_OrB; auto.
  - inversion Hwf; subst; simpl; apply has_type_ImpB; auto.
  - destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    rewrite chi_Delta0_BForallSub.
    eapply T_Case;
      [ apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply has_type_NotB, IHHD0; exact Hpsi]
      | apply has_type_True; solve_ctx
      | apply has_type_False; solve_ctx ].
  - destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    rewrite chi_Delta0_BExistsSub.
    eapply T_Case;
      [ apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply IHHD0; exact Hpsi]
      | apply has_type_False; solve_ctx
      | apply has_type_True; solve_ctx ].
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ Hwf) as [Hs [Hu Hpsi]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BForallStrictSub_same.
      eapply T_Case;
        [ apply has_type_find_tm;
            [ exact Hs | exact Hs | exact Hu
            | apply has_type_NotB, has_type_ImpB;
                [ apply has_type_NotB, has_type_eq_tm;
                    [ exact Hs
                    | apply T_Var; [solve_ctx | reflexivity]
                    | apply has_type_weaken; auto ]
                | apply IHHD0; exact Hpsi ] ]
        | apply has_type_True; solve_ctx
        | apply has_type_False; solve_ctx ].
    + rewrite (FmBForallStrictSub_diff _ _ _ _ Est) in Hwf |- *.
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BForallSub.
      eapply T_Case;
        [ apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply has_type_NotB, IHHD0; exact Hpsi]
        | apply has_type_True; solve_ctx
        | apply has_type_False; solve_ctx ].
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ Hwf) as [Hs [Hu Hpsi]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BExistsStrictSub_same.
      eapply T_Case;
        [ apply has_type_find_tm;
            [ exact Hs | exact Hs | exact Hu
            | apply has_type_AndB;
                [ apply has_type_NotB, has_type_eq_tm;
                    [ exact Hs
                    | apply T_Var; [solve_ctx | reflexivity]
                    | apply has_type_weaken; auto ]
                | apply IHHD0; exact Hpsi ] ]
        | apply has_type_False; solve_ctx
        | apply has_type_True; solve_ctx ].
    + rewrite (FmBExistsStrictSub_diff _ _ _ _ Est) in Hwf |- *.
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BExistsSub.
      eapply T_Case;
        [ apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply IHHD0; exact Hpsi]
        | apply has_type_False; solve_ctx
        | apply has_type_True; solve_ctx ].
Qed.

Lemma tm_ren_chi_Delta0 : forall phi G xi,
  is_Delta0 phi ->
  wf_fm G phi ->
  tm_ren xi (chi_Delta0 phi) = chi_Delta0 (fm_ren xi phi).
Proof.
  intros phi G xi HD0; revert G xi; induction HD0; intros G xi Hwf.
  - reflexivity.
  - reflexivity.
  - destruct (wf_fm_eq_inv _ _ _ _ Hwf) as [Hs_t _]; cbn [chi_Delta0 fm_ren];
      apply tm_ren_eq_tm; eapply has_type_closed; exact Hs_t.
  - destruct (wf_fm_sub_inv _ _ _ _ _ Hwf) as [Hs_t Ht_t]; cbn [chi_Delta0 fm_ren];
      apply tm_ren_sub_tm; eapply has_type_closed; eauto.
  - destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_ren];
      rewrite tm_ren_AndB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_ren];
      rewrite tm_ren_OrB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_ren];
      rewrite tm_ren_ImpB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
    rewrite fm_ren_BForallSub, !chi_Delta0_BForallSub; cbn [tm_ren].
    rewrite (tm_ren_find_tm sigma tau xi t _ Hs Ht), tm_ren_NotB, (IHHD0 (sigma :: G) _ Hpsi);
      reflexivity.
  - destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
    rewrite fm_ren_BExistsSub, !chi_Delta0_BExistsSub; cbn [tm_ren].
    rewrite (tm_ren_find_tm sigma tau xi t _ Hs Ht), (IHHD0 (sigma :: G) _ Hpsi);
      reflexivity.
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ Hwf) as [Hs [_ Hpsi]].
      rewrite fm_ren_BForallStrictSub, !chi_Delta0_BForallStrictSub_same; cbn [tm_ren].
      rewrite (tm_ren_find_tm sigma sigma xi t _ Hs Hs), !tm_ren_NotB, tm_ren_ImpB,
              !tm_ren_NotB, (tm_ren_eq_tm sigma _ _ _ Hs), (IHHD0 (sigma :: G) _ Hpsi).
      cbn [tm_ren up_ren]; unfold tm_shift; rewrite !tm_ren_comp.
      replace (tm_ren (fun x => up_ren xi (S x)) t) with (tm_ren (fun x => S (xi x)) t)
        by (apply tm_ren_ext; intro k; reflexivity); reflexivity.
    + rewrite fm_ren_BForallStrictSub;
      rewrite (FmBForallStrictSub_diff sigma tau _ _ Est) in Hwf;
      repeat rewrite (FmBForallStrictSub_diff sigma tau _ _ Est).
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
      rewrite !chi_Delta0_BForallSub; cbn [tm_ren].
      rewrite (tm_ren_find_tm sigma tau xi t _ Hs Ht), tm_ren_NotB, (IHHD0 (sigma :: G) _ Hpsi);
        reflexivity.
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ Hwf) as [Hs [_ Hpsi]].
      rewrite fm_ren_BExistsStrictSub, !chi_Delta0_BExistsStrictSub_same; cbn [tm_ren].
      rewrite (tm_ren_find_tm sigma sigma xi t _ Hs Hs), tm_ren_AndB, tm_ren_NotB,
              (tm_ren_eq_tm sigma _ _ _ Hs), (IHHD0 (sigma :: G) _ Hpsi).
      cbn [tm_ren up_ren]; unfold tm_shift; rewrite !tm_ren_comp.
      replace (tm_ren (fun x => up_ren xi (S x)) t) with (tm_ren (fun x => S (xi x)) t)
        by (apply tm_ren_ext; intro k; reflexivity); reflexivity.
    + rewrite fm_ren_BExistsStrictSub;
      rewrite (FmBExistsStrictSub_diff sigma tau _ _ Est) in Hwf;
      repeat rewrite (FmBExistsStrictSub_diff sigma tau _ _ Est).
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
      rewrite !chi_Delta0_BExistsSub; cbn [tm_ren].
      rewrite (tm_ren_find_tm sigma tau xi t _ Hs Ht), (IHHD0 (sigma :: G) _ Hpsi);
        reflexivity.
Qed.

Lemma tm_subst_chi_Delta0 : forall phi G sub,
  is_Delta0 phi ->
  wf_fm G phi ->
  tm_subst sub (chi_Delta0 phi) = chi_Delta0 (fm_subst sub phi).
Proof.
  intros phi G sub HD0; revert G sub; induction HD0; intros G sub Hwf.
  - reflexivity.
  - reflexivity.
  - destruct (wf_fm_eq_inv _ _ _ _ Hwf) as [Hs_t _]; cbn [chi_Delta0 fm_subst];
      apply tm_subst_eq_tm; eapply has_type_closed; exact Hs_t.
  - destruct (wf_fm_sub_inv _ _ _ _ _ Hwf) as [Hs_t Ht_t]; cbn [chi_Delta0 fm_subst];
      apply tm_subst_sub_tm; eapply has_type_closed; eauto.
  - destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_subst];
      rewrite tm_subst_AndB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_subst];
      rewrite tm_subst_OrB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0 fm_subst];
      rewrite tm_subst_ImpB, (IHHD0_1 G), (IHHD0_2 G); auto.
  - destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
    rewrite fm_subst_BForallSub, !chi_Delta0_BForallSub; cbn [tm_subst].
    rewrite (tm_subst_find_tm sigma tau sub t _ Hs Ht), tm_subst_NotB, (IHHD0 (sigma :: G) _ Hpsi);
      reflexivity.
  - destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
    rewrite fm_subst_BExistsSub, !chi_Delta0_BExistsSub; cbn [tm_subst].
    rewrite (tm_subst_find_tm sigma tau sub t _ Hs Ht), (IHHD0 (sigma :: G) _ Hpsi);
      reflexivity.
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ Hwf) as [Hs [_ Hpsi]].
      rewrite fm_subst_BForallStrictSub, !chi_Delta0_BForallStrictSub_same; cbn [tm_subst].
      rewrite (tm_subst_find_tm sigma sigma sub t _ Hs Hs), !tm_subst_NotB, tm_subst_ImpB,
              !tm_subst_NotB, (tm_subst_eq_tm sigma _ _ _ Hs), (IHHD0 (sigma :: G) _ Hpsi).
      cbn [tm_subst scons]; unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst.
      replace (tm_subst (fun x => up_tm sub (S x)) t) with (tm_subst (fun x => tm_ren S (sub x)) t)
        by (apply tm_subst_ext; intro k; reflexivity); reflexivity.
    + rewrite fm_subst_BForallStrictSub;
      rewrite (FmBForallStrictSub_diff sigma tau _ _ Est) in Hwf;
      repeat rewrite (FmBForallStrictSub_diff sigma tau _ _ Est).
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
      rewrite !chi_Delta0_BForallSub; cbn [tm_subst].
      rewrite (tm_subst_find_tm sigma tau sub t _ Hs Ht), tm_subst_NotB, (IHHD0 (sigma :: G) _ Hpsi);
        reflexivity.
  - destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ Hwf) as [Hs [_ Hpsi]].
      rewrite fm_subst_BExistsStrictSub, !chi_Delta0_BExistsStrictSub_same; cbn [tm_subst].
      rewrite (tm_subst_find_tm sigma sigma sub t _ Hs Hs), tm_subst_AndB, tm_subst_NotB,
              (tm_subst_eq_tm sigma _ _ _ Hs), (IHHD0 (sigma :: G) _ Hpsi).
      cbn [tm_subst scons]; unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst.
      replace (tm_subst (fun x => up_tm sub (S x)) t) with (tm_subst (fun x => tm_ren S (sub x)) t)
        by (apply tm_subst_ext; intro k; reflexivity); reflexivity.
    + rewrite fm_subst_BExistsStrictSub;
      rewrite (FmBExistsStrictSub_diff sigma tau _ _ Est) in Hwf;
      repeat rewrite (FmBExistsStrictSub_diff sigma tau _ _ Est).
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [_ Hpsi]]].
      rewrite !chi_Delta0_BExistsSub; cbn [tm_subst].
      rewrite (tm_subst_find_tm sigma tau sub t _ Hs Ht), (IHHD0 (sigma :: G) _ Hpsi);
        reflexivity.
Qed.

(** *** Helper Equivalence Lemmas for Theorem 5.2 *)

Lemma notB_false_iff_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muIPV_nd G Delta (FmIff (FmEq TyTwo (TmNotB b) TmFalse) (FmEq TyTwo b TmTrue)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hnb : has_type G (TmNotB b) TyTwo) by (apply has_type_NotB; exact Hb).
  eapply ND_OrE; [exact (two_exhaust_nd G Delta b HDel Hb) | |].
  - set (Ef := FmEq TyTwo b TmFalse); assert (HwEf : wf_fm G Ef) by (apply WF_Eq; [exact Hb | apply has_type_False; auto]).
    set (D1 := Ef :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    pose proof (nd_iff_r _ _ _ _ _ _ (notB_true_iff_nd G D1 b HD1 Hb)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnbt.
    apply ipv_iff_intro;
      [ apply WF_Eq; [exact Hnb | apply has_type_False; auto]
      | apply WF_Eq; [exact Hb | apply has_type_True; auto] | |].
    + set (D2 := FmEq TyTwo (TmNotB b) TmFalse :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hnb | apply has_type_False; auto] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [exact Hb | apply has_type_True; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
        | apply ipv_weaken1; [apply WF_Eq; [exact Hnb | apply has_type_False; auto] | exact Hnbt] ].
    + set (D2 := FmEq TyTwo b TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hb | apply has_type_True; auto] | exact HD1]).
      apply ND_BotE; [apply WF_Eq; [exact Hnb | apply has_type_False; auto] |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
  - set (Et := FmEq TyTwo b TmTrue); assert (HwEt : wf_fm G Et) by (apply WF_Eq; [exact Hb | apply has_type_True; auto]).
    set (D1 := Et :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    assert (Hf : has_type (TyTwo :: G) (TmNotB (TmVar 0)) TyTwo)
      by (apply has_type_NotB, T_Var; [solve_ctx | reflexivity]).
    pose proof (ipv_eq_cong G D1 TyTwo TyTwo (TmNotB (TmVar 0)) b TmTrue Hf
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    pose proof (case_true_nd G D1 TyTwo TmTrue TmFalse HD1
                  (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx))
                  (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx))) as Hct;
      unfold tm_subst0 in Hct; simpl in Hct.
    assert (Hnbf : muIPV_nd G D1 (FmEq TyTwo (TmNotB b) TmFalse))
      by (eapply ipv_eq_trans; [exact Hc | exact Hct]).
    apply ipv_iff_intro;
      [ apply WF_Eq; [exact Hnb | apply has_type_False; auto]
      | apply WF_Eq; [exact Hb | apply has_type_True; auto]
      | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Eq; [exact Hnb | apply has_type_False; auto] | exact HD1] | right; left; reflexivity]
      | apply ipv_weaken1; [exact HwEt | exact Hnbf] ].
Qed.

Lemma opt_exhaust_nd : forall sigma G Delta r,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G r (TySum TyOne sigma) ->
  muIPV_nd G Delta
    (FmOr (FmEq (TySum TyOne sigma) r (TmInl TyOne sigma TmUnit))
          (FmExists sigma (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))))).
Proof.
  intros sigma G Delta r Hs HDel Hr.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  assert (Hexh : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne (TySum TyOne sigma) r
            (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0))))
          (FmBExistsSub sigma (TySum TyOne sigma) r
            (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Intuitionistic G TyOne sigma r Hr)]).
  set (Goal := FmOr (FmEq (TySum TyOne sigma) r (TmInl TyOne sigma TmUnit))
                    (FmExists sigma (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))))).
  assert (HwGoal : wf_fm G Goal).
  { apply WF_Or.
    - apply WF_Eq; [exact Hr | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]].
    - apply WF_Exists; [exact Hs | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]. }
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne (TySum TyOne sigma) r
                  (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact Hs | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne (TySum TyOne sigma) r
              (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0))) Goal);
      [exact HwGoal | exact Hr | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne (TySum TyOne sigma) (TmVar 0) (tm_shift r)
               :: FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hr1 | apply T_Inl; [exact Hs | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 (TmVar 0) Hu0)]).
    assert (Hf : has_type (TyOne :: G1) (TmInl TyOne sigma (TmVar 0)) (TySum TyOne sigma))
      by (apply T_Inl; [exact Hs | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne (TySum TyOne sigma) _ _ _ Hf Hu) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    unfold Goal, fm_shift; cbn [fm_ren tm_ren up_ren]; fold (tm_shift r).
    apply ND_OrI1.
    + apply WF_Exists; [exact Hs | apply WF_Eq; [unfold tm_shift; rewrite tm_ren_comp; replace (tm_ren (fun x => up_ren S (S x)) r) with (tm_shift (tm_shift r)) by (unfold tm_shift; rewrite tm_ren_comp; apply tm_ren_ext; intro k; reflexivity); repeat (apply has_type_weaken; auto) | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]].
    + eapply ipv_eq_trans; [apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  - set (ExR := FmBExistsSub sigma (TySum TyOne sigma) r
                  (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [exact Hs | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) sigma (TySum TyOne sigma) r
              (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))) Goal);
      [exact HwGoal | exact Hr | apply nd_hyp0; auto |].
    set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub sigma (TySum TyOne sigma) (TmVar 0) (tm_shift r)
               :: FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hw0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hw0]] | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]]).
    assert (HshG : fm_shift Goal =
                   FmOr (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma TmUnit))
                        (FmExists sigma (FmEq (TySum TyOne sigma) (tm_shift (tm_shift r)) (TmInr TyOne sigma (TmVar 0))))).
    { unfold Goal, fm_shift; cbn [fm_ren tm_ren up_ren]; f_equal; f_equal; f_equal.
      unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
    rewrite HshG.
    apply ND_OrI2; [apply WF_Eq; [exact Hr1 | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx1]] |].
    apply (ND_ExistsI _ _ G1 D1 sigma (FmEq (TySum TyOne sigma) (tm_shift (tm_shift r)) (TmInr TyOne sigma (TmVar 0))) (TmVar 0)).
    + apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]].
    + exact Hw0.
    + unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
      apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity].
Qed.

Lemma bforall_sub_find_iff_nd : forall sigma tau G Delta u psi c,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  wf_fm (sigma :: G) psi ->
  has_type (sigma :: G) c TyTwo ->
  (forall D', Forall (wf_fm (sigma :: G)) D' ->
     muIPV_nd (sigma :: G) D' (FmIff psi (FmEq TyTwo c TmTrue))) ->
  muIPV_nd G Delta
    (FmIff (FmBForallSub sigma tau u psi)
           (FmEq TyTwo (TmCase (find_tm sigma tau u (TmNotB c)) TmTrue TmFalse) TmTrue)).
Proof.
  intros sigma tau G Delta u psi c Hs Ht HDel Hu Hpsi Hc HIH.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (r := find_tm sigma tau u (TmNotB c)).
  assert (Hr : has_type G r (TySum TyOne sigma))
    by (apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply has_type_NotB; exact Hc]).
  set (ch := TmCase r TmTrue TmFalse).
  assert (Hch : has_type G ch TyTwo)
    by (eapply T_Case; [exact Hr | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
  assert (HwL : wf_fm G (FmBForallSub sigma tau u psi)) by (eapply wf_fm_BForallSub; eauto).
  assert (HwR : wf_fm G (FmEq TyTwo ch TmTrue)) by (apply WF_Eq; [exact Hch | apply has_type_True; exact Hctx]).
  eapply ND_OrE; [exact (opt_exhaust_nd sigma G Delta r Hs HDel Hr) | |].
  - (* Case r = inl () : both sides hold *)
    set (El := FmEq (TySum TyOne sigma) r (TmInl TyOne sigma TmUnit)).
    assert (HwEl : wf_fm G El) by (apply WF_Eq; [exact Hr | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]]).
    set (D1 := El :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    assert (Hf_case : has_type (TySum TyOne sigma :: G) (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
      by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
    pose proof (ipv_eq_cong G D1 (TySum TyOne sigma) TyTwo _ _ _ Hf_case
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1;
      unfold tm_subst0, TmTrue, TmFalse in Hc1; cbn [tm_subst scons] in Hc1; fold TmTrue TmFalse ch in Hc1.
    assert (HbL : muIPV_nd G D1 (FmEq TyTwo (TmCase (TmInl TyOne sigma TmUnit) TmTrue TmFalse) TmTrue))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_BetaL Intuitionistic G TyOne sigma TyTwo TmUnit TmTrue TmFalse Hs (T_Unit G Hctx) (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_False _ (wf_ctx_cons sigma G Hs Hctx)))]).
    assert (HR_true : muIPV_nd G D1 (FmEq TyTwo ch TmTrue))
      by (eapply ipv_eq_trans; [exact Hc1 | exact HbL]).
    pose proof (ND_ImpE _ _ _ _ _ _
                  (lemma_5_1_b_find_none_nd sigma tau G D1 u (TmNotB c) Hs Ht HD1 Hu (has_type_NotB _ _ Hc))
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnone.
    assert (HL_true : muIPV_nd G D1 (FmBForallSub sigma tau u psi)).
    { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact Hs | exact Hu | exact HD1 |].
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (D2 := FmSub sigma tau (TmVar 0) (tm_shift u) :: map fm_shift D1).
      assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) tau) by (apply has_type_weaken; auto).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
      assert (Hnone1 : muIPV_nd G1 D2 (fm_shift (FmBForallSub sigma tau u (FmEq TyTwo (TmNotB c) TmFalse))))
        by (eapply (nd_weaken_hyps _ _ G1 (map fm_shift D1) _ (muPV_axiom_wf Intuitionistic)
                      (ND_Weak _ _ G D1 sigma _ Hs Hnone)
                      D2 HD2); intros q Hq; right; exact Hq).
      unfold fm_shift in Hnone1; rewrite fm_ren_BForallSub in Hnone1.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G1 D2 sigma tau (TmVar 0) (tm_shift u) _ Hx0 Hu1 Hnone1
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl))) as Hnbf.
      assert (Hsub0_eq : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmEq TyTwo (TmNotB c) TmFalse)) =
                         FmEq TyTwo (TmNotB c) TmFalse).
      { unfold fm_subst0; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id];
          apply fm_subst_ext; intros [|k]; reflexivity. }
      rewrite Hsub0_eq in Hnbf.
      pose proof (nd_iff_l _ _ _ _ _ _ (notB_false_iff_nd G1 D2 c HD2 Hc) Hnbf) as Hct.
      exact (nd_iff_r _ _ _ _ _ _ (HIH D2 HD2) Hct). }
    apply ipv_iff_intro; [exact HwL | exact HwR | apply ipv_weaken1; [exact HwL | exact HR_true] | apply ipv_weaken1; [exact HwR | exact HL_true]].
  - (* Case exists w, r = inr w : both sides refute *)
    set (ExR := FmExists sigma (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (apply WF_Exists; [exact Hs | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (ND_ExistsE _ _ G (ExR :: Delta) sigma
              (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))
              (FmIff (FmBForallSub sigma tau u psi) (FmEq TyTwo ch TmTrue))).
    + apply wf_fm_Iff; auto.
    + apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
    + set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (Er := FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))).
      assert (Hw0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
      assert (HwEr : wf_fm G1 Er) by (apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hw0]]).
      set (D1 := Er :: map fm_shift (ExR :: Delta)).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact HwEr | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]).
      assert (HwL1 : wf_fm G1 (fm_shift (FmBForallSub sigma tau u psi))) by (apply wf_fm_weaken; auto).
      assert (HwR1 : wf_fm G1 (fm_shift (FmEq TyTwo ch TmTrue))) by (apply wf_fm_weaken; auto).
      (* Refute fm_shift (ch = TmTrue) *)
      assert (Hf_case : has_type (TySum TyOne sigma :: G1) (TmCase (TmVar 0) TmTrue TmFalse) TyTwo)
        by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx]).
      pose proof (ipv_eq_cong G1 D1 (TySum TyOne sigma) TyTwo _ _ _ Hf_case
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD1 (or_introl eq_refl))) as Hc1;
        unfold tm_subst0, TmTrue, TmFalse in Hc1; cbn [tm_subst scons] in Hc1; fold TmTrue TmFalse in Hc1.
      assert (HbR : muIPV_nd G1 D1 (FmEq TyTwo (TmCase (TmInr TyOne sigma (TmVar 0)) TmTrue TmFalse) TmFalse))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D3_BetaR Intuitionistic G1 TyOne sigma TyTwo (TmVar 0) TmTrue TmFalse eq_refl Hw0 (has_type_True _ (wf_ctx_cons TyOne G1 eq_refl Hctx1)) (has_type_False _ (wf_ctx_cons sigma G1 Hs Hctx1)))]).
      assert (Hch1_f : muIPV_nd G1 D1 (FmEq TyTwo (tm_shift ch) TmFalse))
        by (unfold ch; cbn [tm_shift tm_ren]; eapply ipv_eq_trans; [exact Hc1 | exact HbR]).
      (* Refute fm_shift (FmBForallSub sigma tau u psi) *)
      assert (Hr1_eq : tm_shift r = find_tm sigma tau (tm_shift u) (TmNotB (tm_ren (up_ren S) c)))
        by (unfold r, tm_shift; rewrite (tm_ren_find_tm sigma tau S u _ Hs Ht), tm_ren_NotB; reflexivity).
      assert (Hc_up : has_type (sigma :: G1) (tm_ren (up_ren S) c) TyTwo).
      { apply (has_type_ren (sigma :: G) (sigma :: G1) (up_ren S) c TyTwo Hc);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      assert (Her_find : muIPV_nd G1 D1
        (FmEq (TySum TyOne sigma) (find_tm sigma tau (tm_shift u) (TmNotB (tm_ren (up_ren S) c)))
                                  (TmInr TyOne sigma (TmVar 0))))
        by (rewrite <- Hr1_eq; apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _
                    (lemma_5_1_b_find_some_nd sigma tau G1 D1 (tm_shift u) (TmNotB (tm_ren (up_ren S) c)) (TmVar 0)
                       Hs Ht HD1 (has_type_weaken _ _ _ _ Hs Hu) (has_type_NotB _ _ Hc_up) Hw0)
                    Her_find) as Hsome.
      assert (Hsub0_c : tm_subst0 (TmVar 0) (TmNotB (tm_ren (up_ren S) c)) = TmNotB c).
      { unfold tm_subst0; rewrite tm_subst_NotB, tm_subst_ren; f_equal;
          etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity. }
      pose proof (ND_AndE1 _ _ _ _ _ _ Hsome) as Hw0_sub.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hsome) as Hnbt; rewrite Hsub0_c in Hnbt.
      pose proof (nd_iff_l _ _ _ _ _ _ (notB_true_iff_nd G1 D1 c HD1 Hc) Hnbt) as Hcf.
      change (fm_shift (FmIff (FmBForallSub sigma tau u psi) (FmEq TyTwo ch TmTrue)))
        with (FmIff (fm_shift (FmBForallSub sigma tau u psi)) (fm_shift (FmEq TyTwo ch TmTrue))).
      apply ipv_iff_intro; [exact HwL1 | exact HwR1 | |].
      * set (D2 := fm_shift (FmBForallSub sigma tau u psi) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; auto).
        apply ND_BotE; [exact HwR1 |].
        assert (Hall : muIPV_nd G1 D2 (FmBForallSub sigma tau (tm_shift u) (fm_ren (up_ren S) psi))).
        { unfold tm_shift; rewrite <- fm_ren_BForallSub; apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity]. }
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G1 D2 sigma tau (TmVar 0) (tm_shift u) (fm_ren (up_ren S) psi)
                      Hw0 (has_type_weaken _ _ _ _ Hs Hu) Hall
                      (ipv_weaken1 _ _ _ _ HwL1 Hw0_sub)) as Hpsi0.
        assert (Hpsi0_eq : fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi) = psi).
        { unfold fm_subst0; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id];
            apply fm_subst_ext; intros [|k]; reflexivity. }
        rewrite Hpsi0_eq in Hpsi0.
        pose proof (nd_iff_l _ _ _ _ _ _ (HIH D2 HD2) Hpsi0) as Hct.
        eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx1 | exact HD2] |].
        eapply ipv_eq_trans; [apply ipv_eq_sym, ipv_weaken1; [exact HwL1 | exact Hcf] | exact Hct].
      * set (D2 := fm_shift (FmEq TyTwo ch TmTrue) :: D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; auto).
        apply ND_BotE; [exact HwL1 |].
        eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx1 | exact HD2] |].
        eapply ipv_eq_trans;
          [ apply ipv_eq_sym, ipv_weaken1; [exact HwR1 | exact Hch1_f]
          | apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity] ].
Qed.

Lemma bexists_sub_find_iff_nd : forall sigma tau G Delta u psi c,
  is_closed sigma = true ->
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G u tau ->
  wf_fm (sigma :: G) psi ->
  has_type (sigma :: G) c TyTwo ->
  (forall D', Forall (wf_fm (sigma :: G)) D' ->
     muIPV_nd (sigma :: G) D' (FmIff psi (FmEq TyTwo c TmTrue))) ->
  muIPV_nd G Delta
    (FmIff (FmBExistsSub sigma tau u psi)
           (FmEq TyTwo (TmCase (find_tm sigma tau u c) TmFalse TmTrue) TmTrue)).
Proof.
  intros sigma tau G Delta u psi c Hs Ht HDel Hu Hpsi Hc HIH.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (r := find_tm sigma tau u c).
  assert (Hr : has_type G r (TySum TyOne sigma))
    by (apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | exact Hc]).
  set (ch := TmCase r TmFalse TmTrue).
  assert (Hch : has_type G ch TyTwo)
    by (eapply T_Case; [exact Hr | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx]).
  assert (HwL : wf_fm G (FmBExistsSub sigma tau u psi)) by (eapply wf_fm_BExistsSub; eauto).
  assert (HwR : wf_fm G (FmEq TyTwo ch TmTrue)) by (apply WF_Eq; [exact Hch | apply has_type_True; exact Hctx]).
  eapply ND_OrE; [exact (opt_exhaust_nd sigma G Delta r Hs HDel Hr) | |].
  - (* Case r = inl () : both sides refute *)
    set (El := FmEq (TySum TyOne sigma) r (TmInl TyOne sigma TmUnit)).
    assert (HwEl : wf_fm G El) by (apply WF_Eq; [exact Hr | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]]).
    set (D1 := El :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    assert (Hf_case : has_type (TySum TyOne sigma :: G) (TmCase (TmVar 0) TmFalse TmTrue) TyTwo)
      by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx]).
    pose proof (ipv_eq_cong G D1 (TySum TyOne sigma) TyTwo _ _ _ Hf_case
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1;
      unfold tm_subst0, TmTrue, TmFalse in Hc1; cbn [tm_subst scons] in Hc1; fold TmTrue TmFalse ch in Hc1.
    assert (HbL : muIPV_nd G D1 (FmEq TyTwo (TmCase (TmInl TyOne sigma TmUnit) TmFalse TmTrue) TmFalse))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_BetaL Intuitionistic G TyOne sigma TyTwo TmUnit TmFalse TmTrue Hs (T_Unit G Hctx) (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_True _ (wf_ctx_cons sigma G Hs Hctx)))]).
    assert (Hch_f : muIPV_nd G D1 (FmEq TyTwo ch TmFalse))
      by (eapply ipv_eq_trans; [exact Hc1 | exact HbL]).
    pose proof (ND_ImpE _ _ _ _ _ _
                  (lemma_5_1_b_find_none_nd sigma tau G D1 u c Hs Ht HD1 Hu Hc)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnone.
    apply ipv_iff_intro; [exact HwL | exact HwR | |].
    + set (D2 := FmBExistsSub sigma tau u psi :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G D2 sigma tau u psi (FmEq TyTwo ch TmTrue));
        [exact HwR | exact Hu | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] |].
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (D3 := FmSub sigma tau (TmVar 0) (tm_shift u) :: psi :: map fm_shift D2).
      assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift u) tau) by (apply has_type_weaken; auto).
      assert (HD3 : Forall (wf_fm G1) D3)
        by (constructor; [apply WF_Sub; auto | constructor; [exact Hpsi | apply Forall_map_fm_shift; auto]]).
      apply ND_BotE; [apply wf_fm_weaken; auto |].
      assert (Hnone1 : muIPV_nd G1 D3 (fm_shift (FmBForallSub sigma tau u (FmEq TyTwo c TmFalse)))).
      { eapply (nd_weaken_hyps _ _ G1 (map fm_shift D1) _ (muPV_axiom_wf Intuitionistic)
                  (ND_Weak _ _ G D1 sigma _ Hs Hnone)
                  D3 HD3).
        intros q Hq; right; right; right; exact Hq. }
      unfold fm_shift in Hnone1; rewrite fm_ren_BForallSub in Hnone1.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G1 D3 sigma tau (TmVar 0) (tm_shift u) _ Hx0 Hu1 Hnone1
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl))) as Hcf.
      assert (Hcf_eq : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmEq TyTwo c TmFalse)) = FmEq TyTwo c TmFalse).
      { unfold fm_subst0; rewrite fm_subst_ren; etransitivity; [| apply fm_subst_id];
          apply fm_subst_ext; intros [|k]; reflexivity. }
      rewrite Hcf_eq in Hcf.
      pose proof (nd_iff_l _ _ _ _ _ _ (HIH D3 HD3)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_intror (or_introl eq_refl)))) as Hct.
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx1 | exact HD3] |].
      eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hcf | exact Hct].
    + set (D2 := FmEq TyTwo ch TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      apply ND_BotE; [exact HwL |].
      eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
      eapply ipv_eq_trans;
        [ apply ipv_eq_sym, ipv_weaken1; [exact HwR | exact Hch_f]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
  - (* Case exists w, r = inr w : both sides hold *)
    set (ExR := FmExists sigma (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (apply WF_Exists; [exact Hs | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (ND_ExistsE _ _ G (ExR :: Delta) sigma
              (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))
              (FmIff (FmBExistsSub sigma tau u psi) (FmEq TyTwo ch TmTrue))).
    + apply wf_fm_Iff; auto.
    + apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
    + set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (Er := FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))).
      assert (Hw0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
      assert (HwEr : wf_fm G1 Er) by (apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hw0]]).
      set (D1 := Er :: map fm_shift (ExR :: Delta)).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [exact HwEr | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]).
      assert (HwL1 : wf_fm G1 (fm_shift (FmBExistsSub sigma tau u psi))) by (apply wf_fm_weaken; auto).
      assert (HwR1 : wf_fm G1 (fm_shift (FmEq TyTwo ch TmTrue))) by (apply wf_fm_weaken; auto).
      (* Prove fm_shift (ch = TmTrue) *)
      assert (Hf_case : has_type (TySum TyOne sigma :: G1) (TmCase (TmVar 0) TmFalse TmTrue) TyTwo)
        by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx]).
      pose proof (ipv_eq_cong G1 D1 (TySum TyOne sigma) TyTwo _ _ _ Hf_case
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD1 (or_introl eq_refl))) as Hc1;
        unfold tm_subst0, TmTrue, TmFalse in Hc1; cbn [tm_subst scons] in Hc1; fold TmTrue TmFalse in Hc1.
      assert (HbR : muIPV_nd G1 D1 (FmEq TyTwo (TmCase (TmInr TyOne sigma (TmVar 0)) TmFalse TmTrue) TmTrue))
        by (apply ND_Ax; [exact HD1 | apply (Ax_D3_BetaR Intuitionistic G1 TyOne sigma TyTwo (TmVar 0) TmFalse TmTrue eq_refl Hw0 (has_type_False _ (wf_ctx_cons TyOne G1 eq_refl Hctx1)) (has_type_True _ (wf_ctx_cons sigma G1 Hs Hctx1)))]).
      assert (HR_true : muIPV_nd G1 D1 (fm_shift (FmEq TyTwo ch TmTrue)))
        by (unfold fm_shift, ch; cbn [fm_ren tm_ren]; eapply ipv_eq_trans; [exact Hc1 | exact HbR]).
      (* Prove fm_shift (FmBExistsSub sigma tau u psi) *)
      assert (Hr1_eq : tm_shift r = find_tm sigma tau (tm_shift u) (tm_ren (up_ren S) c))
        by (unfold r, tm_shift; rewrite (tm_ren_find_tm sigma tau S u c Hs Ht); reflexivity).
      assert (Hc_up : has_type (sigma :: G1) (tm_ren (up_ren S) c) TyTwo).
      { apply (has_type_ren (sigma :: G) (sigma :: G1) (up_ren S) c TyTwo Hc);
          [solve_ctx | intros [|k] a Hk; exact Hk]. }
      assert (Her_find : muIPV_nd G1 D1
        (FmEq (TySum TyOne sigma) (find_tm sigma tau (tm_shift u) (tm_ren (up_ren S) c))
                                  (TmInr TyOne sigma (TmVar 0))))
        by (rewrite <- Hr1_eq; apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
      pose proof (ND_ImpE _ _ _ _ _ _
                    (lemma_5_1_b_find_some_nd sigma tau G1 D1 (tm_shift u) (tm_ren (up_ren S) c) (TmVar 0)
                       Hs Ht HD1 (has_type_weaken _ _ _ _ Hs Hu) Hc_up Hw0)
                    Her_find) as Hsome.
      assert (Hsub0_c : tm_subst0 (TmVar 0) (tm_ren (up_ren S) c) = c)
        by (unfold tm_subst0; rewrite tm_subst_ren; etransitivity; [| apply tm_subst_id]; apply tm_subst_ext; intros [|k]; reflexivity).
      pose proof (ND_AndE1 _ _ _ _ _ _ Hsome) as Hw0_sub.
      pose proof (ND_AndE2 _ _ _ _ _ _ Hsome) as Hct; rewrite Hsub0_c in Hct.
      pose proof (nd_iff_r _ _ _ _ _ _ (HIH D1 HD1) Hct) as Hpsi0.
      assert (HL_true : muIPV_nd G1 D1 (fm_shift (FmBExistsSub sigma tau u psi))).
      { unfold fm_shift; rewrite fm_ren_BExistsSub; unfold FmBExistsSub.
        apply (ND_ExistsI _ _ G1 D1 sigma
                 (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift (tm_shift u))) (fm_ren (up_ren S) psi))
                 (TmVar 0)).
        - apply WF_And;
            [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)]
            | apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) psi Hpsi); [solve_ctx | intros [|k] a Hk; exact Hk] ].
        - exact Hw0.
        - unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
          replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) psi)) with psi
            by (rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
          apply ND_AndI; [exact Hw0_sub | exact Hpsi0]. }
      change (fm_shift (FmIff (FmBExistsSub sigma tau u psi) (FmEq TyTwo ch TmTrue)))
        with (FmIff (fm_shift (FmBExistsSub sigma tau u psi)) (fm_shift (FmEq TyTwo ch TmTrue))).
      apply ipv_iff_intro;
        [exact HwL1 | exact HwR1 | apply ipv_weaken1; [exact HwL1 | exact HR_true] | apply ipv_weaken1; [exact HwR1 | exact HL_true]].
Qed.

(** *** Theorem 5.2: Collapse and Constructive Decidability of [\Delta^{\sqsubset}_0] in [\mu\mathsf{IPV}] *)

Theorem thm_5_2_char_iff_nd : forall phi G Delta,
  is_Delta0 phi ->
  wf_fm G phi ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmIff phi (FmEq TyTwo (chi_Delta0 phi) TmTrue)).
Proof.
  intros phi G Delta HD0; revert G Delta; induction HD0; intros G Delta Hwf HDel.
  - (* FmBot *)
    inversion Hwf; subst; simpl.
    apply ipv_iff_intro;
      [ exact Hwf
      | apply WF_Eq; [apply has_type_False; auto | apply has_type_True; auto]
      | apply ND_BotE;
          [ apply WF_Eq; [apply has_type_False; auto | apply has_type_True; auto]
          | apply ND_Hyp; [assumption | constructor; auto | left; reflexivity] ]
      | eapply nd_not_elim;
          [ apply false_neq_true_nd; [assumption | constructor; [apply WF_Eq; [apply has_type_False; auto | apply has_type_True; auto] | exact HDel]]
          | apply ND_Hyp; [assumption | constructor; [apply WF_Eq; [apply has_type_False; auto | apply has_type_True; auto] | exact HDel] | left; reflexivity] ] ].
  - (* FmTop *)
    inversion Hwf; subst; simpl.
    apply ipv_iff_intro;
      [ exact Hwf
      | apply WF_Eq; [apply has_type_True; auto | apply has_type_True; auto]
      | apply ND_EqI; [constructor; auto | apply has_type_True; auto]
      | apply ND_TopI; [assumption | constructor; [apply WF_Eq; [apply has_type_True; auto | apply has_type_True; auto] | exact HDel]] ].
  - (* FmEq *)
    destruct (wf_fm_eq_inv _ _ _ _ Hwf) as [Hs_t Ht_t]; cbn [chi_Delta0].
    assert (Hs : is_closed sigma = true) by (eapply has_type_closed; exact Hs_t).
    pose proof (lemma_5_1_a_eq_iff_nd sigma G Delta s t Hs HDel Hs_t Ht_t) as Hiff.
    apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ Hiff) | exact (ND_AndE1 _ _ _ _ _ _ Hiff)].
  - (* FmSub *)
    destruct (wf_fm_sub_inv _ _ _ _ _ Hwf) as [Hs_t Ht_t]; cbn [chi_Delta0].
    assert (Hs : is_closed sigma = true) by (eapply has_type_closed; exact Hs_t).
    assert (Ht : is_closed tau = true) by (eapply has_type_closed; exact Ht_t).
    pose proof (lemma_5_1_b_sub_iff_nd sigma tau G Delta s t Hs Ht HDel Hs_t Ht_t) as Hiff.
    apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ Hiff) | exact (ND_AndE1 _ _ _ _ _ _ Hiff)].
  - (* FmAnd *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0].
    pose proof (has_type_chi_Delta0 phi G HD0_1 Hw1) as Hc1.
    pose proof (has_type_chi_Delta0 psi G HD0_2 Hw2) as Hc2.
    apply ipv_iff_intro;
      [ exact Hwf
      | apply WF_Eq; [apply has_type_AndB; auto | apply has_type_True; exact Hctx] | |].
    + set (D1 := FmAnd phi psi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl)) as Hh.
      eapply (nd_iff_r _ _ _ _ _ _ (andB_true_iff_nd G D1 _ _ HD1 Hc1 Hc2)).
      apply ND_AndI;
        [ exact (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D1 Hw1 HD1) (ND_AndE1 _ _ _ _ _ _ Hh))
        | exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D1 Hw2 HD1) (ND_AndE2 _ _ _ _ _ _ Hh)) ].
    + set (D1 := FmEq TyTwo (TmAndB (chi_Delta0 phi) (chi_Delta0 psi)) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1)
        by (constructor; [apply WF_Eq; [apply has_type_AndB; auto | apply has_type_True; exact Hctx] | exact HDel]).
      pose proof (nd_iff_l _ _ _ _ _ _ (andB_true_iff_nd G D1 _ _ HD1 Hc1 Hc2)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hab.
      apply ND_AndI;
        [ exact (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D1 Hw1 HD1) (ND_AndE1 _ _ _ _ _ _ Hab))
        | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D1 Hw2 HD1) (ND_AndE2 _ _ _ _ _ _ Hab)) ].
  - (* FmOr *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0].
    pose proof (has_type_chi_Delta0 phi G HD0_1 Hw1) as Hc1.
    pose proof (has_type_chi_Delta0 psi G HD0_2 Hw2) as Hc2.
    assert (HwR : wf_fm G (FmEq TyTwo (TmOrB (chi_Delta0 phi) (chi_Delta0 psi)) TmTrue))
      by (apply WF_Eq; [apply has_type_OrB; auto | apply has_type_True; exact Hctx]).
    apply ipv_iff_intro; [exact Hwf | exact HwR | |].
    + set (D1 := FmOr phi psi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
      * set (D2 := phi :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
        eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G D2 _ _ HD2 Hc1 Hc2)).
        apply ND_OrI1; [apply WF_Eq; [exact Hc2 | apply has_type_True; exact Hctx] |].
        exact (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))).
      * set (D2 := psi :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
        eapply (nd_iff_r _ _ _ _ _ _ (orB_true_iff_nd G D2 _ _ HD2 Hc1 Hc2)).
        apply ND_OrI2; [apply WF_Eq; [exact Hc1 | apply has_type_True; exact Hctx] |].
        exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))).
    + set (D1 := FmEq TyTwo (TmOrB (chi_Delta0 phi) (chi_Delta0 psi)) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      pose proof (nd_iff_l _ _ _ _ _ _ (orB_true_iff_nd G D1 _ _ HD1 Hc1 Hc2)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hor.
      eapply ND_OrE; [exact Hor | |].
      * set (D2 := FmEq TyTwo (chi_Delta0 phi) TmTrue :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hc1 | apply has_type_True; exact Hctx] | exact HD1]).
        apply ND_OrI1; [exact Hw2 | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl)))].
      * set (D2 := FmEq TyTwo (chi_Delta0 psi) TmTrue :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hc2 | apply has_type_True; exact Hctx] | exact HD1]).
        apply ND_OrI2; [exact Hw1 | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl)))].
  - (* FmImp *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; cbn [chi_Delta0].
    pose proof (has_type_chi_Delta0 phi G HD0_1 Hw1) as Hc1.
    pose proof (has_type_chi_Delta0 psi G HD0_2 Hw2) as Hc2.
    assert (HwR : wf_fm G (FmEq TyTwo (TmImpB (chi_Delta0 phi) (chi_Delta0 psi)) TmTrue))
      by (apply WF_Eq; [apply has_type_ImpB; auto | apply has_type_True; exact Hctx]).
    apply ipv_iff_intro; [exact Hwf | exact HwR | |].
    + set (D1 := FmImp phi psi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      eapply (nd_iff_r _ _ _ _ _ _ (impB_true_iff_nd G D1 _ _ HD1 Hc1 Hc2)).
      apply ND_ImpI; [apply WF_Eq; [exact Hc1 | apply has_type_True; exact Hctx] |].
      set (D2 := FmEq TyTwo (chi_Delta0 phi) TmTrue :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hc1 | apply has_type_True; exact Hctx] | exact HD1]).
      pose proof (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hphi.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_intror (or_introl eq_refl))) Hphi) as Hpsi.
      exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) Hpsi).
    + set (D1 := FmEq TyTwo (TmImpB (chi_Delta0 phi) (chi_Delta0 psi)) TmTrue :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      pose proof (nd_iff_l _ _ _ _ _ _ (impB_true_iff_nd G D1 _ _ HD1 Hc1 Hc2)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Himp.
      apply ND_ImpI; [exact Hw1 |].
      set (D2 := phi :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      pose proof (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hc1_t.
      pose proof (ND_ImpE _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw1 Himp) Hc1_t) as Hc2_t.
      exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) Hc2_t).
  - (* FmBForallSub *)
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
    rewrite chi_Delta0_BForallSub.
    apply bforall_sub_find_iff_nd;
      [ exact Hs | exact Ht | exact HDel | exact Hu | exact Hpsi
      | apply has_type_chi_Delta0; auto
      | intros D' HD'; apply IHHD0; auto ].
  - (* FmBExistsSub *)
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
    rewrite chi_Delta0_BExistsSub.
    apply bexists_sub_find_iff_nd;
      [ exact Hs | exact Ht | exact HDel | exact Hu | exact Hpsi
      | apply has_type_chi_Delta0; auto
      | intros D' HD'; apply IHHD0; auto ].
  - (* FmBForallStrictSub *)
    destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ Hwf) as [Hs [Hu Hpsi]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BForallStrictSub_same.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (neq := FmNot (FmEq sigma (TmVar 0) (tm_shift t))).
      set (psi' := FmImp neq phi).
      set (c_neq := TmNotB (eq_tm sigma (TmVar 0) (tm_shift t))).
      set (c' := TmImpB c_neq (chi_Delta0 phi)).
      assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift t) sigma) by (apply has_type_weaken; auto).
      assert (Hw_neq : wf_fm G1 neq) by (apply wf_fm_Not, WF_Eq; auto).
      assert (Hw_psi' : wf_fm G1 psi') by (apply WF_Imp; auto).
      assert (Hc_phi : has_type G1 (chi_Delta0 phi) TyTwo) by (apply has_type_chi_Delta0; auto).
      assert (Hc_neq : has_type G1 c_neq TyTwo) by (apply has_type_NotB, has_type_eq_tm; auto).
      assert (Hc' : has_type G1 c' TyTwo) by (apply has_type_ImpB; auto).
      assert (Hcur : muIPV_nd G Delta (FmIff (FmBForallStrictSub sigma sigma t phi) (FmBForallSub sigma sigma t psi'))).
      { apply ipv_iff_intro;
          [ exact Hwf | eapply wf_fm_BForallSub; [exact Hs | exact Hu | exact Hw_psi'] | |].
        - apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [exact Hs | exact Hu | constructor; [exact Hwf | exact HDel] |].
          apply ND_ImpI; [exact Hw_neq |].
          set (D2 := neq :: FmSub sigma sigma (TmVar 0) (tm_shift t) :: map fm_shift (FmBForallStrictSub sigma sigma t phi :: Delta)).
          assert (HD2 : Forall (wf_fm G1) D2)
            by (constructor; [exact Hw_neq | constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]]).
          assert (Hall : muIPV_nd G1 D2 (FmBForallStrictSub sigma sigma (tm_shift t) (fm_ren (up_ren S) phi))).
          { unfold tm_shift; rewrite <- fm_ren_BForallStrictSub; apply ND_Hyp; [exact Hctx1 | exact HD2 | right; right; left; reflexivity]. }
          assert (Hst : muIPV_nd G1 D2 (FmStrictSub sigma sigma (TmVar 0) (tm_shift t))).
          { unfold FmStrictSub; rewrite ty_eqb_refl; apply ND_AndI;
              [ apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]
              | apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity] ]. }
          pose proof (nd_bforall_strict_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G1 D2 sigma sigma (TmVar 0) (tm_shift t) (fm_ren (up_ren S) phi)
                        Hx0 Hu1 Hall Hst) as Hres.
          replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hres
            by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
          exact Hres.
        - apply (nd_bforall_strict_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [exact Hs | exact Hu | constructor; [eapply wf_fm_BForallSub; eauto | exact HDel] |].
          set (D2 := FmStrictSub sigma sigma (TmVar 0) (tm_shift t) :: map fm_shift (FmBForallSub sigma sigma t psi' :: Delta)).
          assert (HD2 : Forall (wf_fm G1) D2)
            by (constructor; [apply wf_fm_StrictSub; auto | apply Forall_map_fm_shift; [exact Hs | constructor; [eapply wf_fm_BForallSub; eauto | exact HDel]]]).
          assert (Hst : muIPV_nd G1 D2 (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) neq)).
          { assert (Heq_st : FmStrictSub sigma sigma (TmVar 0) (tm_shift t) =
                             FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) neq)
              by (unfold FmStrictSub, neq; rewrite ty_eqb_refl; reflexivity).
            rewrite <- Heq_st; apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity]. }
          assert (Hall : muIPV_nd G1 D2 (FmBForallSub sigma sigma (tm_shift t) (fm_ren (up_ren S) psi'))).
          { unfold tm_shift; rewrite <- fm_ren_BForallSub; apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]. }
          pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                        G1 D2 sigma sigma (TmVar 0) (tm_shift t) (fm_ren (up_ren S) psi')
                        Hx0 Hu1 Hall (ND_AndE1 _ _ _ _ _ _ Hst)) as Hres.
          replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi')) with psi' in Hres
            by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
          exact (ND_ImpE _ _ _ _ _ _ Hres (ND_AndE2 _ _ _ _ _ _ Hst)). }
      assert (Hbf : muIPV_nd G Delta
        (FmIff (FmBForallSub sigma sigma t psi')
               (FmEq TyTwo (TmCase (find_tm sigma sigma t (TmNotB c')) TmTrue TmFalse) TmTrue))).
      { apply bforall_sub_find_iff_nd; [exact Hs | exact Hs | exact HDel | exact Hu | exact Hw_psi' | exact Hc' |].
        intros D' HD'.
        assert (Hneq_iff : muIPV_nd G1 D' (FmIff neq (FmEq TyTwo c_neq TmTrue))).
        { pose proof (lemma_5_1_a_eq_iff_nd sigma G1 D' (TmVar 0) (tm_shift t) Hs HD' Hx0 Hu1) as Heq.
          pose proof (not_true_iff_false_nd G1 D' (eq_tm sigma (TmVar 0) (tm_shift t)) HD' (has_type_eq_tm sigma G1 _ _ Hs Hx0 Hu1)) as Hntf.
          pose proof (notB_true_iff_nd G1 D' (eq_tm sigma (TmVar 0) (tm_shift t)) HD' (has_type_eq_tm sigma G1 _ _ Hs Hx0 Hu1)) as Hnbt.
          apply ipv_iff_intro; [exact Hw_neq | apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1] | |].
          - set (Da := neq :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
            eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq Hnbt)).
            eapply (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq Hntf)).
            apply nd_not_intro; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx1] |].
            set (Db := FmEq TyTwo (eq_tm sigma (TmVar 0) (tm_shift t)) TmTrue :: Da).
            assert (HDb : Forall (wf_fm G1) Db) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx1] | exact HDa]).
            eapply nd_not_elim;
              [ apply ND_Hyp; [exact Hctx1 | exact HDb | right; left; reflexivity]
              | eapply (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G1 Db _ _ Hs HDb Hx0 Hu1));
                  apply ND_Hyp; [exact Hctx1 | exact HDb | left; reflexivity] ].
          - set (Ew := FmEq TyTwo c_neq TmTrue); assert (HwEw : wf_fm G1 Ew) by (apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1]).
            set (Da := Ew :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
            pose proof (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hntf)
                          (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hnbt)
                            (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDa (or_introl eq_refl)))) as Hne.
            apply nd_not_intro; [apply WF_Eq; auto |].
            set (Db := FmEq sigma (TmVar 0) (tm_shift t) :: Da).
            assert (HDb : Forall (wf_fm G1) Db) by (constructor; [apply WF_Eq; auto | exact HDa]).
            eapply nd_not_elim;
              [ apply ipv_weaken1; [apply WF_Eq; auto | exact Hne]
              | eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G1 Db _ _ Hs HDb Hx0 Hu1));
                  apply ND_Hyp; [exact Hctx1 | exact HDb | left; reflexivity] ]. }
        pose proof (IHHD0 G1 D' Hpsi HD') as Hphi_iff.
        pose proof (impB_true_iff_nd G1 D' c_neq (chi_Delta0 phi) HD' Hc_neq Hc_phi) as HimpB.
        apply ipv_iff_intro; [exact Hw_psi' | apply WF_Eq; [exact Hc' | apply has_type_True; exact Hctx1] | |].
        - set (Da := psi' :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
          eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_psi' HimpB)).
          apply ND_ImpI; [apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1] |].
          set (Ew := FmEq TyTwo c_neq TmTrue); assert (HwEw : wf_fm G1 Ew) by (apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1]).
          set (Db := Ew :: Da); assert (HDb : Forall (wf_fm G1) Db) by (constructor; auto).
          pose proof (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw (ipv_weaken1 _ _ _ _ Hw_psi' Hneq_iff))
                        (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDb (or_introl eq_refl))) as Hn.
          pose proof (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDb (or_intror (or_introl eq_refl))) Hn) as Hp.
          exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 Db Hpsi HDb) Hp).
        - set (Ew := FmEq TyTwo c' TmTrue); assert (HwEw : wf_fm G1 Ew) by (apply WF_Eq; [exact Hc' | apply has_type_True; exact Hctx1]).
          set (Da := Ew :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
          pose proof (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw HimpB)
                        (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDa (or_introl eq_refl))) as Himp.
          apply ND_ImpI; [exact Hw_neq |].
          set (Db := neq :: Da); assert (HDb : Forall (wf_fm G1) Db) by (constructor; auto).
          pose proof (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq (ipv_weaken1 _ _ _ _ HwEw Hneq_iff))
                        (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDb (or_introl eq_refl))) as Hcn_t.
          pose proof (ND_ImpE _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq Himp) Hcn_t) as Hcp_t.
          exact (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 Db Hpsi HDb) Hcp_t). }
      apply ipv_iff_intro;
        [ exact Hwf
        | apply WF_Eq; [eapply T_Case; [apply has_type_find_tm; [exact Hs | exact Hs | exact Hu | apply has_type_NotB; exact Hc'] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx] | apply has_type_True; exact Hctx]
        | set (Da := FmBForallStrictSub sigma sigma t phi :: Delta);
          assert (HDa : Forall (wf_fm G) Da) by (constructor; auto);
          exact (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hwf Hbf)
                   (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hwf Hcur)
                     (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HDa (or_introl eq_refl))))
        | set (Ew := FmEq TyTwo (TmCase (find_tm sigma sigma t (TmNotB c')) TmTrue TmFalse) TmTrue);
          assert (HwEw : wf_fm G Ew)
            by (apply WF_Eq; [eapply T_Case; [apply has_type_find_tm; [exact Hs | exact Hs | exact Hu | apply has_type_NotB; exact Hc'] | apply has_type_True; solve_ctx | apply has_type_False; solve_ctx] | apply has_type_True; exact Hctx]);
          set (Da := Ew :: Delta); assert (HDa : Forall (wf_fm G) Da) by (constructor; auto);
          exact (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hcur)
                   (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hbf)
                     (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HDa (or_introl eq_refl)))) ].
    + rewrite (FmBForallStrictSub_diff _ _ _ _ Est) in Hwf |- *.
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
      rewrite chi_Delta0_BForallSub.
      apply bforall_sub_find_iff_nd;
        [ exact Hs | exact Ht | exact HDel | exact Hu | exact Hpsi
        | apply has_type_chi_Delta0; auto
        | intros D' HD'; apply IHHD0; auto ].
  - (* FmBExistsStrictSub *)
    destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ Hwf) as [Hs [Hu Hpsi]].
      pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
      rewrite chi_Delta0_BExistsStrictSub_same.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (neq := FmNot (FmEq sigma (TmVar 0) (tm_shift t))).
      set (psi' := FmAnd neq phi).
      set (c_neq := TmNotB (eq_tm sigma (TmVar 0) (tm_shift t))).
      set (c' := TmAndB c_neq (chi_Delta0 phi)).
      assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hu1 : has_type G1 (tm_shift t) sigma) by (apply has_type_weaken; auto).
      assert (Hw_neq : wf_fm G1 neq) by (apply wf_fm_Not, WF_Eq; auto).
      assert (Hw_psi' : wf_fm G1 psi') by (apply WF_And; auto).
      assert (Hc_phi : has_type G1 (chi_Delta0 phi) TyTwo) by (apply has_type_chi_Delta0; auto).
      assert (Hc_neq : has_type G1 c_neq TyTwo) by (apply has_type_NotB, has_type_eq_tm; auto).
      assert (Hc' : has_type G1 c' TyTwo) by (apply has_type_AndB; auto).
      assert (Hassoc : muIPV_nd G Delta (FmIff (FmBExistsStrictSub sigma sigma t phi) (FmBExistsSub sigma sigma t psi'))).
      { unfold FmBExistsStrictSub, FmStrictSub; rewrite ty_eqb_refl.
        apply ipv_iff_intro;
          [ unfold FmBExistsStrictSub, FmStrictSub in Hwf; rewrite ty_eqb_refl in Hwf; exact Hwf
          | eapply wf_fm_BExistsSub; [exact Hs | exact Hu | exact Hw_psi'] | |].
        - set (L := FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) neq) phi)).
          assert (HwL : wf_fm G L) by (unfold FmBExistsStrictSub, FmStrictSub in Hwf; rewrite ty_eqb_refl in Hwf; exact Hwf).
          eapply (ND_ExistsE _ _ G (L :: Delta) sigma _ (FmBExistsSub sigma sigma t psi'));
            [ eapply wf_fm_BExistsSub; [exact Hs | exact Hu | exact Hw_psi']
            | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
          set (BodyL := FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) neq) phi).
          assert (HwBL : wf_fm G1 BodyL) by (apply WF_And; [apply WF_And; [apply WF_Sub; auto | exact Hw_neq] | exact Hpsi]).
          set (D2 := BodyL :: map fm_shift (L :: Delta)).
          assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwBL | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]).
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl)) as Hb.
          unfold fm_shift; rewrite fm_ren_BExistsSub; unfold FmBExistsSub.
          apply (ND_ExistsI _ _ G1 D2 sigma
                   (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift (tm_shift t))) (fm_ren (up_ren S) psi'))
                   (TmVar 0)).
          + apply WF_And; [apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)] | apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) psi' Hw_psi'); [solve_ctx | intros [|k] a Hk; exact Hk]].
          + exact Hx0.
          + unfold fm_subst0; cbn [fm_subst tm_subst scons]; rewrite tm_subst_scons_shift.
            replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) psi')) with psi'
              by (rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
            apply ND_AndI;
              [ exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hb))
              | apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hb)) | exact (ND_AndE2 _ _ _ _ _ _ Hb)] ].
        - set (R := FmBExistsSub sigma sigma t psi').
          assert (HwR : wf_fm G R) by (eapply wf_fm_BExistsSub; eauto).
          set (L := FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) neq) phi)).
          assert (HwL : wf_fm G L) by (unfold FmBExistsStrictSub, FmStrictSub in Hwf; rewrite ty_eqb_refl in Hwf; exact Hwf).
          eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic) G (R :: Delta) sigma sigma t psi' L);
            [exact HwL | exact Hu | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
          set (D2 := FmSub sigma sigma (TmVar 0) (tm_shift t) :: psi' :: map fm_shift (R :: Delta)).
          assert (HD2 : Forall (wf_fm G1) D2)
            by (constructor; [apply WF_Sub; auto | constructor; [exact Hw_psi' | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]]).
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl)) as Hsub0.
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_intror (or_introl eq_refl))) as Hp'.
          assert (HshL : fm_shift L =
            FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift (tm_shift t)))
                                         (FmNot (FmEq sigma (TmVar 0) (tm_shift (tm_shift t)))))
                                  (fm_ren (up_ren S) phi))).
          { unfold L, neq, FmNot, fm_shift; cbn [fm_ren tm_ren up_ren];
            rewrite !tm_ren_up_S_shift; reflexivity. }
          rewrite HshL.
          apply (ND_ExistsI _ _ G1 D2 sigma _ (TmVar 0)).
          + apply WF_And;
              [ apply WF_And;
                  [ apply WF_Sub; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)]
                  | apply wf_fm_Not, WF_Eq; [apply T_Var; [solve_ctx | reflexivity] | repeat (apply has_type_weaken; auto)] ]
              | apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) phi Hpsi); [solve_ctx | intros [|k] a Hk; exact Hk] ].
          + exact Hx0.
          + unfold fm_subst0, FmNot; cbn [fm_subst tm_subst scons]; rewrite !tm_subst_scons_shift.
            replace (fm_subst (scons (TmVar 0) TmVar) (fm_ren (up_ren S) phi)) with phi
              by (rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
            apply ND_AndI; [apply ND_AndI; [exact Hsub0 | exact (ND_AndE1 _ _ _ _ _ _ Hp')] | exact (ND_AndE2 _ _ _ _ _ _ Hp')]. }
      assert (Hbf : muIPV_nd G Delta
        (FmIff (FmBExistsSub sigma sigma t psi')
               (FmEq TyTwo (TmCase (find_tm sigma sigma t c') TmFalse TmTrue) TmTrue))).
      { apply bexists_sub_find_iff_nd; [exact Hs | exact Hs | exact HDel | exact Hu | exact Hw_psi' | exact Hc' |].
        intros D' HD'.
        assert (Hneq_iff : muIPV_nd G1 D' (FmIff neq (FmEq TyTwo c_neq TmTrue))).
        { pose proof (not_true_iff_false_nd G1 D' (eq_tm sigma (TmVar 0) (tm_shift t)) HD' (has_type_eq_tm sigma G1 _ _ Hs Hx0 Hu1)) as Hntf.
          pose proof (notB_true_iff_nd G1 D' (eq_tm sigma (TmVar 0) (tm_shift t)) HD' (has_type_eq_tm sigma G1 _ _ Hs Hx0 Hu1)) as Hnbt.
          apply ipv_iff_intro; [exact Hw_neq | apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1] | |].
          - set (Da := neq :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
            eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq Hnbt)).
            eapply (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_neq Hntf)).
            apply nd_not_intro; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx1] |].
            set (Db := FmEq TyTwo (eq_tm sigma (TmVar 0) (tm_shift t)) TmTrue :: Da).
            assert (HDb : Forall (wf_fm G1) Db) by (constructor; [apply WF_Eq; [apply has_type_eq_tm; auto | apply has_type_True; exact Hctx1] | exact HDa]).
            eapply nd_not_elim;
              [ apply ND_Hyp; [exact Hctx1 | exact HDb | right; left; reflexivity]
              | eapply (nd_iff_l _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G1 Db _ _ Hs HDb Hx0 Hu1));
                  apply ND_Hyp; [exact Hctx1 | exact HDb | left; reflexivity] ].
          - set (Ew := FmEq TyTwo c_neq TmTrue); assert (HwEw : wf_fm G1 Ew) by (apply WF_Eq; [exact Hc_neq | apply has_type_True; exact Hctx1]).
            set (Da := Ew :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
            pose proof (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hntf)
                          (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hnbt)
                            (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDa (or_introl eq_refl)))) as Hne.
            apply nd_not_intro; [apply WF_Eq; auto |].
            set (Db := FmEq sigma (TmVar 0) (tm_shift t) :: Da).
            assert (HDb : Forall (wf_fm G1) Db) by (constructor; [apply WF_Eq; auto | exact HDa]).
            eapply nd_not_elim;
              [ apply ipv_weaken1; [apply WF_Eq; auto | exact Hne]
              | eapply (nd_iff_r _ _ _ _ _ _ (lemma_5_1_a_eq_iff_nd sigma G1 Db _ _ Hs HDb Hx0 Hu1));
                  apply ND_Hyp; [exact Hctx1 | exact HDb | left; reflexivity] ]. }
        pose proof (andB_true_iff_nd G1 D' c_neq (chi_Delta0 phi) HD' Hc_neq Hc_phi) as HandB.
        apply ipv_iff_intro; [exact Hw_psi' | apply WF_Eq; [exact Hc' | apply has_type_True; exact Hctx1] | |].
        - set (Da := psi' :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
          pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDa (or_introl eq_refl)) as Hp'.
          eapply (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_psi' HandB)).
          apply ND_AndI;
            [ exact (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hw_psi' Hneq_iff) (ND_AndE1 _ _ _ _ _ _ Hp'))
            | exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 Da Hpsi HDa) (ND_AndE2 _ _ _ _ _ _ Hp')) ].
        - set (Ew := FmEq TyTwo c' TmTrue); assert (HwEw : wf_fm G1 Ew) by (apply WF_Eq; [exact Hc' | apply has_type_True; exact Hctx1]).
          set (Da := Ew :: D'); assert (HDa : Forall (wf_fm G1) Da) by (constructor; auto).
          pose proof (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw HandB)
                        (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HDa (or_introl eq_refl))) as Hab.
          apply ND_AndI;
            [ exact (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hneq_iff) (ND_AndE1 _ _ _ _ _ _ Hab))
            | exact (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 Da Hpsi HDa) (ND_AndE2 _ _ _ _ _ _ Hab)) ]. }
      apply ipv_iff_intro;
        [ exact Hwf
        | apply WF_Eq; [eapply T_Case; [apply has_type_find_tm; [exact Hs | exact Hs | exact Hu | exact Hc'] | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx] | apply has_type_True; exact Hctx]
        | set (Da := FmBExistsStrictSub sigma sigma t phi :: Delta);
          assert (HDa : Forall (wf_fm G) Da) by (constructor; auto);
          exact (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hwf Hbf)
                   (nd_iff_l _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ Hwf Hassoc)
                     (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HDa (or_introl eq_refl))))
        | set (Ew := FmEq TyTwo (TmCase (find_tm sigma sigma t c') TmFalse TmTrue) TmTrue);
          assert (HwEw : wf_fm G Ew)
            by (apply WF_Eq; [eapply T_Case; [apply has_type_find_tm; [exact Hs | exact Hs | exact Hu | exact Hc'] | apply has_type_False; solve_ctx | apply has_type_True; solve_ctx] | apply has_type_True; exact Hctx]);
          set (Da := Ew :: Delta); assert (HDa : Forall (wf_fm G) Da) by (constructor; auto);
          exact (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hassoc)
                   (nd_iff_r _ _ _ _ _ _ (ipv_weaken1 _ _ _ _ HwEw Hbf)
                     (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HDa (or_introl eq_refl)))) ].
    + rewrite (FmBExistsStrictSub_diff _ _ _ _ Est) in Hwf |- *.
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Ht [Hu Hpsi]]].
      rewrite chi_Delta0_BExistsSub.
      apply bexists_sub_find_iff_nd;
        [ exact Hs | exact Ht | exact HDel | exact Hu | exact Hpsi
        | apply has_type_chi_Delta0; auto
        | intros D' HD'; apply IHHD0; auto ].
Qed.

Theorem thm_5_2_char_iff : forall phi G,
  is_Delta0 phi ->
  wf_fm G phi ->
  muIPV_prv G (FmIff phi (FmEq TyTwo (chi_Delta0 phi) TmTrue)).
Proof.
  intros phi G HD0 Hwf; apply ipv_to_prv, thm_5_2_char_iff_nd; [exact HD0 | exact Hwf | constructor].
Qed.

Theorem thm_5_2_lem_Delta0_nd : forall phi G Delta,
  is_Delta0 phi ->
  wf_fm G phi ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmOr phi (FmNot phi)).
Proof.
  intros phi G Delta HD0 Hwf HDel.
  pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
  pose proof (has_type_chi_Delta0 phi G HD0 Hwf) as Hchi.
  pose proof (thm_5_2_char_iff_nd phi G Delta HD0 Hwf HDel) as Hiff.
  eapply ND_OrE; [exact (two_exhaust_nd G Delta (chi_Delta0 phi) HDel Hchi) | |].
  - set (Ef := FmEq TyTwo (chi_Delta0 phi) TmFalse).
    assert (HwEf : wf_fm G Ef) by (apply WF_Eq; [exact Hchi | apply has_type_False; exact Hctx]).
    set (D1 := Ef :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply ND_OrI2; [exact Hwf |].
    apply nd_not_intro; [exact Hwf |].
    set (D2 := phi :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
    pose proof (nd_iff_l _ _ _ _ _ _ (thm_5_2_char_iff_nd phi G D2 HD0 Hwf HD2)
                  (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hct.
    eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD2] |].
    eapply ipv_eq_trans;
      [ apply ipv_eq_sym, ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
      | exact Hct ].
  - set (Et := FmEq TyTwo (chi_Delta0 phi) TmTrue).
    assert (HwEt : wf_fm G Et) by (apply WF_Eq; [exact Hchi | apply has_type_True; exact Hctx]).
    set (D1 := Et :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply ND_OrI1; [apply wf_fm_Not; exact Hwf |].
    exact (nd_iff_r _ _ _ _ _ _ (thm_5_2_char_iff_nd phi G D1 HD0 Hwf HD1)
             (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))).
Qed.

Theorem thm_5_2_lem_Delta0 : forall phi G,
  is_Delta0 phi ->
  wf_fm G phi ->
  muIPV_prv G (FmOr phi (FmNot phi)).
Proof.
  intros phi G HD0 Hwf; apply ipv_to_prv, thm_5_2_lem_Delta0_nd; [exact HD0 | exact Hwf | constructor].
Qed.

Theorem thm_5_2_dne_Delta0_nd : forall phi G Delta,
  is_Delta0 phi ->
  wf_fm G phi ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmImp (FmNot (FmNot phi)) phi).
Proof.
  intros phi G Delta HD0 Hwf HDel.
  pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
  assert (HwNN : wf_fm G (FmNot (FmNot phi))) by (apply wf_fm_Not, wf_fm_Not; exact Hwf).
  apply ND_ImpI; [exact HwNN |].
  set (D1 := FmNot (FmNot phi) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
  eapply ND_OrE; [exact (thm_5_2_lem_Delta0_nd phi G D1 HD0 Hwf HD1) | |].
  - apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
  - set (D2 := FmNot phi :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; exact Hwf | exact HD1]).
    apply ND_BotE; [exact Hwf |].
    eapply nd_not_elim;
      [ apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
Qed.

Theorem thm_5_2_dne_Delta0 : forall phi G,
  is_Delta0 phi ->
  wf_fm G phi ->
  muIPV_prv G (FmImp (FmNot (FmNot phi)) phi).
Proof.
  intros phi G HD0 Hwf; apply ipv_to_prv, thm_5_2_dne_Delta0_nd; [exact HD0 | exact Hwf | constructor].
Qed.

(* ========================================================================= *)
(** *** Part 3b: Gödel–Gentzen Negative Translation and [\mu\mathsf{PV} \leftrightarrow \mu\mathsf{IPV}] on [\Delta^{\sqsubset}_0] *)
(* ========================================================================= *)

Lemma hilbert_ax_admissible : forall m1 m2 (Ax1 Ax2 : ctx -> fm -> Prop) G phi,
  (m1 = Intuitionistic \/ m1 = m2) ->
  (forall G0 psi, Ax1 G0 psi -> hilbert_prv m2 Ax2 G0 psi) ->
  hilbert_prv m1 Ax1 G phi ->
  hilbert_prv m2 Ax2 G phi.
Proof.
  intros m1 m2 Ax1 Ax2 G phi Hm Hax Hprv.
  induction Hprv.
  - apply Hax; exact H.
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
  - destruct Hm as [Hi | Heq]; [congruence | subst m2; apply H_LEM; auto].
  - apply H_ForallElim; auto.
  - apply H_ExistsIntro with (t := t); auto.
  - apply H_EqRefl; exact H.
  - apply H_EqRepl; auto.
  - apply H_Weak; auto.
  - apply H_MP with (phi := phi); auto.
  - apply H_ForallGen; auto.
  - apply H_ExistsElim; auto.
Qed.

(** Gödel–Gentzen double-negation translation [(-)^N] *)
Fixpoint gg_neg (phi : fm) : fm :=
  match phi with
  | FmBot => FmBot
  | FmTop => FmTop
  | FmEq sigma s t => FmNot (FmNot (FmEq sigma s t))
  | FmSub sigma tau s t => FmNot (FmNot (FmSub sigma tau s t))
  | FmAnd a b => FmAnd (gg_neg a) (gg_neg b)
  | FmOr a b => FmNot (FmAnd (FmNot (gg_neg a)) (FmNot (gg_neg b)))
  | FmImp a b => FmImp (gg_neg a) (gg_neg b)
  | FmForall sigma a => FmForall sigma (gg_neg a)
  | FmExists sigma a => FmNot (FmForall sigma (FmNot (gg_neg a)))
  end.

Lemma wf_fm_gg_neg : forall G phi,
  wf_fm G phi -> wf_fm G (gg_neg phi).
Proof.
  intros G phi Hwf; induction Hwf; simpl.
  - apply WF_Bot; assumption.
  - apply WF_Top; assumption.
  - apply wf_fm_Not, wf_fm_Not, WF_Eq; assumption.
  - apply wf_fm_Not, wf_fm_Not, WF_Sub; assumption.
  - apply WF_And; assumption.
  - apply wf_fm_Not, WF_And; apply wf_fm_Not; assumption.
  - apply WF_Imp; assumption.
  - apply WF_Forall; assumption.
  - apply wf_fm_Not, WF_Forall; [assumption | apply wf_fm_Not; assumption].
Qed.

Lemma gg_neg_ren : forall phi xi,
  fm_ren xi (gg_neg phi) = gg_neg (fm_ren xi phi).
Proof.
  induction phi; intro xi; unfold FmNot; simpl;
    try reflexivity;
    try (rewrite IHphi1, IHphi2; reflexivity);
    try (rewrite IHphi; reflexivity).
Qed.

Lemma gg_neg_shift : forall phi,
  fm_shift (gg_neg phi) = gg_neg (fm_shift phi).
Proof.
  intro phi; apply gg_neg_ren.
Qed.

Lemma gg_neg_subst : forall phi sub,
  fm_subst sub (gg_neg phi) = gg_neg (fm_subst sub phi).
Proof.
  induction phi; intro sub; unfold FmNot; simpl;
    try reflexivity;
    try (rewrite IHphi1, IHphi2; reflexivity);
    try (rewrite IHphi; reflexivity).
Qed.

Lemma gg_neg_subst0 : forall arg phi,
  fm_subst0 arg (gg_neg phi) = gg_neg (fm_subst0 arg phi).
Proof.
  intros arg phi; apply gg_neg_subst.
Qed.

Lemma triple_neg_nd : forall (AxI : ctx -> fm -> Prop) G Delta A,
  wf_fm G A ->
  Forall (wf_fm G) Delta ->
  nd_prv Intuitionistic AxI G Delta (FmImp (FmNot (FmNot (FmNot A))) (FmNot A)).
Proof.
  intros AxI G Delta A HwA HDel.
  pose proof (wf_fm_wf_ctx _ _ HwA) as Hctx.
  assert (Hw1 : wf_fm G (FmNot A)) by (apply wf_fm_Not; exact HwA).
  assert (Hw2 : wf_fm G (FmNot (FmNot A))) by (apply wf_fm_Not; exact Hw1).
  assert (Hw3 : wf_fm G (FmNot (FmNot (FmNot A)))) by (apply wf_fm_Not; exact Hw2).
  apply ND_ImpI; [exact Hw3 |].
  apply ND_ImpI; [exact HwA |].
  set (D2 := A :: FmNot (FmNot (FmNot A)) :: Delta).
  assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact HwA | constructor; [exact Hw3 | exact HDel]]).
  eapply ND_ImpE;
    [ apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
  apply ND_ImpI; [exact Hw1 |].
  set (D3 := FmNot A :: D2).
  assert (HD3 : Forall (wf_fm G) D3) by (constructor; [exact Hw1 | exact HD2]).
  eapply ND_ImpE;
    [ apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity]
    | apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity] ].
Qed.

Lemma gg_neg_stable_nd : forall (AxI : ctx -> fm -> Prop) G phi Delta,
  wf_fm G phi ->
  Forall (wf_fm G) Delta ->
  nd_prv Intuitionistic AxI G Delta (FmImp (FmNot (FmNot (gg_neg phi))) (gg_neg phi)).
Proof.
  intros AxI G phi Delta Hwf; revert Delta; induction Hwf; intro Delta; intro HDel; simpl.
  - (* FmBot *)
    assert (Hw2 : wf_fm G (FmNot (FmNot FmBot))) by (repeat apply wf_fm_Not; apply WF_Bot; exact H).
    apply ND_ImpI; [exact Hw2 |].
    set (D1 := FmNot (FmNot FmBot) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    eapply ND_ImpE; [apply ND_Hyp; [exact H | exact HD1 | left; reflexivity] |].
    apply ND_ImpI; [apply WF_Bot; exact H | apply ND_Hyp; [exact H | constructor; [apply WF_Bot; exact H | exact HD1] | left; reflexivity]].
  - (* FmTop *)
    assert (Hw2 : wf_fm G (FmNot (FmNot FmTop))) by (repeat apply wf_fm_Not; apply WF_Top; exact H).
    apply ND_ImpI; [exact Hw2 | apply ND_TopI; [exact H | constructor; auto]].
  - (* FmEq *)
    apply triple_neg_nd; [apply wf_fm_Not, WF_Eq; auto | exact HDel].
  - (* FmSub *)
    apply triple_neg_nd; [apply wf_fm_Not, WF_Sub; auto | exact HDel].
  - (* FmAnd *)
    pose proof (wf_fm_wf_ctx _ _ Hwf1) as Hctx.
    pose proof (wf_fm_gg_neg _ _ Hwf1) as Hwg1.
    pose proof (wf_fm_gg_neg _ _ Hwf2) as Hwg2.
    assert (HwNN : wf_fm G (FmNot (FmNot (FmAnd (gg_neg phi) (gg_neg psi)))))
      by (repeat apply wf_fm_Not; apply WF_And; auto).
    apply ND_ImpI; [exact HwNN |].
    set (D1 := FmNot (FmNot (FmAnd (gg_neg phi) (gg_neg psi))) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply ND_AndI.
    + eapply ND_ImpE; [apply IHHwf1; exact HD1 |].
      apply ND_ImpI; [apply wf_fm_Not; exact Hwg1 |].
      set (D2 := FmNot (gg_neg phi) :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      apply ND_ImpI; [apply WF_And; auto |].
      set (D3 := FmAnd (gg_neg phi) (gg_neg psi) :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_And; auto | exact HD2]).
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
        | eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity] ].
    + eapply ND_ImpE; [apply IHHwf2; exact HD1 |].
      apply ND_ImpI; [apply wf_fm_Not; exact Hwg2 |].
      set (D2 := FmNot (gg_neg psi) :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      apply ND_ImpI; [apply WF_And; auto |].
      set (D3 := FmAnd (gg_neg phi) (gg_neg psi) :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply WF_And; auto | exact HD2]).
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
        | eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HD3 | left; reflexivity] ].
  - (* FmOr *)
    apply triple_neg_nd;
      [apply WF_And; apply wf_fm_Not, wf_fm_gg_neg; assumption | exact HDel].
  - (* FmImp *)
    pose proof (wf_fm_wf_ctx _ _ Hwf1) as Hctx.
    pose proof (wf_fm_gg_neg _ _ Hwf1) as Hwg1.
    pose proof (wf_fm_gg_neg _ _ Hwf2) as Hwg2.
    assert (HwNN : wf_fm G (FmNot (FmNot (FmImp (gg_neg phi) (gg_neg psi)))))
      by (repeat apply wf_fm_Not; apply WF_Imp; auto).
    apply ND_ImpI; [exact HwNN | apply ND_ImpI; [exact Hwg1 |]].
    set (D2 := gg_neg phi :: FmNot (FmNot (FmImp (gg_neg phi) (gg_neg psi))) :: Delta).
    assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwg1 | constructor; auto]).
    eapply ND_ImpE; [apply IHHwf2; exact HD2 |].
    apply ND_ImpI; [apply wf_fm_Not; exact Hwg2 |].
    set (D3 := FmNot (gg_neg psi) :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply wf_fm_Not; auto | exact HD2]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD3 | right; right; left; reflexivity] |].
    apply ND_ImpI; [apply WF_Imp; auto |].
    set (D4 := FmImp (gg_neg phi) (gg_neg psi) :: D3); assert (HD4 : Forall (wf_fm G) D4) by (constructor; [apply WF_Imp; auto | exact HD3]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD4 | right; left; reflexivity] |].
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx | exact HD4 | left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD4 | right; right; left; reflexivity] ].
  - (* FmForall *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx1; unfold wf_ctx in Hctx1; simpl in Hctx1;
      apply andb_true_iff in Hctx1 as [_ Hctx].
    pose proof (wf_fm_gg_neg _ _ Hwf) as Hwg.
    assert (HwFA : wf_fm G (FmForall sigma (gg_neg phi))) by (apply WF_Forall; auto).
    assert (HwNN : wf_fm G (FmNot (FmNot (FmForall sigma (gg_neg phi))))) by (repeat apply wf_fm_Not; exact HwFA).
    apply ND_ImpI; [exact HwNN |].
    set (D1 := FmNot (FmNot (FmForall sigma (gg_neg phi))) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply ND_ForallI; [exact H | exact Hctx | exact HD1 |].
    set (G1 := sigma :: G); assert (Hctx_s : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (HD1s : Forall (wf_fm G1) (map fm_shift D1)) by (apply Forall_map_fm_shift; auto).
    eapply ND_ImpE; [apply IHHwf; exact HD1s |].
    apply ND_ImpI; [apply wf_fm_Not; exact Hwg |].
    set (D2 := FmNot (gg_neg phi) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [apply wf_fm_Not; exact Hwg | exact HD1s]).
    assert (Hnn_sh : nd_prv Intuitionistic AxI G1 D2 (fm_shift (FmNot (FmNot (FmForall sigma (gg_neg phi))))))
      by (apply ND_Hyp; [exact Hctx_s | exact HD2 | right; left; reflexivity]).
    unfold fm_shift in Hnn_sh; cbn [fm_ren] in Hnn_sh.
    eapply ND_ImpE; [exact Hnn_sh |].
    apply ND_ImpI; [apply WF_Forall; [exact H | apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) _ Hwg); [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]] |].
    set (FA_sh := FmForall sigma (fm_ren (up_ren S) (gg_neg phi))).
    assert (HwFAs : wf_fm G1 FA_sh)
      by (apply WF_Forall; [exact H | apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) _ Hwg); [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]]).
    set (D3 := FA_sh :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; auto).
    assert (Hx0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx_s | reflexivity]).
    pose proof (ND_ForallE Intuitionistic AxI G1 D3 sigma _ (TmVar 0) Hx0
                  (ND_Hyp Intuitionistic AxI _ _ _ Hctx_s HD3 (or_introl eq_refl))) as Hinst.
    replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (gg_neg phi))) with (gg_neg phi) in Hinst
      by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx_s | exact HD3 | right; left; reflexivity]
      | exact Hinst ].
  - (* FmExists *)
    apply triple_neg_nd;
      [apply WF_Forall; [exact H | apply wf_fm_Not, wf_fm_gg_neg; exact Hwf] | exact HDel].
Qed.

Theorem hilbert_gg_neg_gen : forall (AxC AxI : ctx -> fm -> Prop),
  (forall G0 psi, AxC G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, AxI G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, AxC G0 psi -> hilbert_prv Intuitionistic AxI G0 (gg_neg psi)) ->
  forall G phi,
    hilbert_prv Classical AxC G phi ->
    hilbert_prv Intuitionistic AxI G (gg_neg phi).
Proof.
  intros AxC AxI HwfC HwfI Hax G phi Hprv.
  remember Classical as m eqn:Em.
  induction Hprv; subst.
  - apply Hax; exact H.
  - simpl; apply H_Top; exact H.
  - simpl; apply H_BotE, wf_fm_gg_neg; exact H.
  - simpl; apply H_K; apply wf_fm_gg_neg; assumption.
  - simpl; apply H_S; apply wf_fm_gg_neg; assumption.
  - simpl; apply H_AndI; apply wf_fm_gg_neg; assumption.
  - simpl; apply H_AndE1; apply wf_fm_gg_neg; assumption.
  - simpl; apply H_AndE2; apply wf_fm_gg_neg; assumption.
  - (* H_OrI1 *)
    simpl; apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
    pose proof (wf_fm_gg_neg _ _ H) as H1.
    pose proof (wf_fm_gg_neg _ _ H0) as H2.
    apply ND_ImpI; [exact H1 |].
    apply ND_ImpI; [apply WF_And; apply wf_fm_Not; auto |].
    set (D := [FmAnd (FmNot (gg_neg phi)) (FmNot (gg_neg psi)); gg_neg phi]).
    assert (HD : Forall (wf_fm G) D) by (repeat constructor; try apply wf_fm_Not; auto).
    eapply ND_ImpE;
      [ eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity] ].
  - (* H_OrI2 *)
    simpl; apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
    pose proof (wf_fm_gg_neg _ _ H) as H1.
    pose proof (wf_fm_gg_neg _ _ H0) as H2.
    apply ND_ImpI; [exact H2 |].
    apply ND_ImpI; [apply WF_And; apply wf_fm_Not; auto |].
    set (D := [FmAnd (FmNot (gg_neg phi)) (FmNot (gg_neg psi)); gg_neg psi]).
    assert (HD : Forall (wf_fm G) D) by (repeat constructor; try apply wf_fm_Not; auto).
    eapply ND_ImpE;
      [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity] ].
  - (* H_OrE *)
    simpl; apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
    set (A := gg_neg phi); set (B := gg_neg psi); set (C := gg_neg chi).
    assert (HwA : wf_fm G A) by (apply wf_fm_gg_neg; exact H).
    assert (HwB : wf_fm G B) by (apply wf_fm_gg_neg; exact H0).
    assert (HwC : wf_fm G C) by (apply wf_fm_gg_neg; exact H1).
    assert (HwOr : wf_fm G (FmNot (FmAnd (FmNot A) (FmNot B))))
      by (apply wf_fm_Not, WF_And; apply wf_fm_Not; assumption).
    apply ND_ImpI; [apply WF_Imp; [exact HwA | exact HwC] |].
    apply ND_ImpI; [apply WF_Imp; [exact HwB | exact HwC] |].
    apply ND_ImpI; [exact HwOr |].
    set (D := [FmNot (FmAnd (FmNot A) (FmNot B)); FmImp B C; FmImp A C]).
    assert (HD : Forall (wf_fm G) D) by (repeat constructor; try apply WF_Imp; auto).
    eapply ND_ImpE; [apply (gg_neg_stable_nd AxI G chi D H1 HD) |].
    apply ND_ImpI; [apply wf_fm_Not; exact HwC |].
    set (D1 := FmNot C :: D); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwC | exact HD]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity] |].
    apply ND_AndI.
    + apply ND_ImpI; [exact HwA |].
      set (D2 := A :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | exact HD2 | right; right; right; right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
    + apply ND_ImpI; [exact HwB |].
      set (D2 := B :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | exact HD2 | right; right; right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
  - (* H_LEM *)
    simpl; apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (wf_fm_wf_ctx _ _ H0) as Hctx.
    pose proof (wf_fm_gg_neg _ _ H0) as HA.
    set (F := FmAnd (FmNot (gg_neg phi)) (FmNot (FmImp (gg_neg phi) FmBot))).
    assert (HwF : wf_fm G F) by (apply WF_And; repeat apply wf_fm_Not; exact HA).
    apply ND_ImpI; [exact HwF |].
    set (D := [F]); assert (HD : Forall (wf_fm G) D) by (constructor; [exact HwF | constructor]).
    eapply ND_ImpE;
      [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity]
      | eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity] ].
  - (* H_ForallElim *)
    simpl; rewrite <- gg_neg_subst0.
    apply H_ForallElim; [apply wf_fm_gg_neg; exact H | exact H0].
  - (* H_ExistsIntro *)
    simpl; rewrite <- gg_neg_subst0.
    apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
    pose proof (has_type_closed _ _ _ H0) as Hs.
    pose proof (wf_fm_gg_neg _ _ H) as HA.
    assert (HwAt : wf_fm G (fm_subst0 t (gg_neg phi))) by (eapply wf_fm_subst0; eauto).
    assert (HwFA : wf_fm G (FmForall sigma (FmNot (gg_neg phi))))
      by (apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HA]).
    apply ND_ImpI; [exact HwAt | apply ND_ImpI; [exact HwFA |]].
    set (D := [FmForall sigma (FmNot (gg_neg phi)); fm_subst0 t (gg_neg phi)]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact HwFA | constructor; [exact HwAt | constructor]]).
    pose proof (ND_ForallE Intuitionistic AxI G D sigma (FmNot (gg_neg phi)) t H0
                  (ND_Hyp Intuitionistic AxI _ _ _ Hctx HD (or_introl eq_refl))) as Hinst.
    unfold FmNot, fm_subst0 in Hinst; simpl in Hinst.
    eapply ND_ImpE; [exact Hinst | apply ND_Hyp; [exact Hctx | exact HD | right; left; reflexivity]].
  - (* H_EqRefl *)
    simpl; apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    assert (HwE : wf_fm G (FmNot (FmEq sigma t t))) by (apply wf_fm_Not, WF_Eq; auto).
    apply ND_ImpI; [exact HwE |].
    set (D := [FmNot (FmEq sigma t t)]); assert (HD : Forall (wf_fm G) D) by (constructor; [exact HwE | constructor]).
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx | exact HD | left; reflexivity]
      | apply ND_EqI; [exact HD | exact H] ].
  - (* H_EqRepl *)
    simpl; rewrite <- !gg_neg_subst0.
    apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    pose proof (wf_fm_gg_neg _ _ H1) as HA.
    assert (HwNNe : wf_fm G (FmNot (FmNot (FmEq sigma s t)))) by (repeat apply wf_fm_Not; apply WF_Eq; auto).
    assert (HwAs : wf_fm G (fm_subst0 s (gg_neg phi))) by (eapply wf_fm_subst0; eauto).
    assert (HwAt : wf_fm G (fm_subst0 t (gg_neg phi))) by (eapply wf_fm_subst0; eauto).
    assert (HwPhi_t : wf_fm G (fm_subst0 t phi)) by (eapply wf_fm_subst0; eauto).
    apply ND_ImpI; [exact HwNNe | apply ND_ImpI; [exact HwAs |]].
    set (D := [fm_subst0 s (gg_neg phi); FmNot (FmNot (FmEq sigma s t))]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact HwAs | constructor; [exact HwNNe | constructor]]).
    rewrite gg_neg_subst0.
    eapply ND_ImpE; [apply (gg_neg_stable_nd AxI G (fm_subst0 t phi) D HwPhi_t HD) |].
    rewrite <- gg_neg_subst0.
    apply ND_ImpI; [apply wf_fm_Not; exact HwAt |].
    set (D1 := FmNot (fm_subst0 t (gg_neg phi)) :: D).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwAt | exact HD]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; right; left; reflexivity] |].
    apply ND_ImpI; [apply WF_Eq; auto |].
    set (D2 := FmEq sigma s t :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; auto | exact HD1]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
    eapply (ND_EqE _ _ G D2 sigma s t (gg_neg phi) HA);
      [ apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
      | apply ND_Hyp; [exact Hctx | exact HD2 | right; right; left; reflexivity] ].
  - (* H_Weak *)
    rewrite <- gg_neg_shift; apply H_Weak; [exact H | exact IHHprv].
  - (* H_MP *)
    simpl in IHHprv2; eapply H_MP; [exact IHHprv1 | exact IHHprv2].
  - (* H_ForallGen *)
    simpl in IHHprv |- *; rewrite <- gg_neg_shift in IHHprv.
    apply H_ForallGen; [exact H | apply wf_fm_gg_neg; exact H0 | exact IHHprv].
  - (* H_ExistsElim *)
    simpl in IHHprv |- *; rewrite <- gg_neg_shift in IHHprv.
    pose proof IHHprv as Hbody_h.
    pose proof (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI (sigma :: G) _) Hbody_h) as Hbody.
    apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic AxI HwfI G _)).
    pose proof (wf_fm_wf_ctx _ _ H0) as Hctx.
    pose proof (hilbert_wf Intuitionistic AxI _ _ HwfI Hbody_h) as HwImp.
    destruct (wf_fm_imp_inv _ _ _ HwImp) as [HwA _].
    pose proof (wf_fm_gg_neg _ _ H0) as HwB.
    assert (HwNFA : wf_fm G (FmNot (FmForall sigma (FmNot (gg_neg phi)))))
      by (apply wf_fm_Not, WF_Forall; [exact H | apply wf_fm_Not; exact HwA]).
    apply ND_ImpI; [exact HwNFA |].
    set (D := [FmNot (FmForall sigma (FmNot (gg_neg phi)))]).
    assert (HD : Forall (wf_fm G) D) by (constructor; [exact HwNFA | constructor]).
    eapply ND_ImpE; [apply (gg_neg_stable_nd AxI G psi D H0 HD) |].
    apply ND_ImpI; [apply wf_fm_Not; exact HwB |].
    set (D1 := FmNot (gg_neg psi) :: D); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwB | exact HD]).
    eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity] |].
    apply ND_ForallI; [exact H | exact Hctx | exact HD1 |].
    set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    apply ND_ImpI; [exact HwA |].
    set (D2 := gg_neg phi :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [exact HwA | apply Forall_map_fm_shift; auto]).
    assert (Hb2 : nd_prv Intuitionistic AxI G1 D2 (FmImp (gg_neg phi) (fm_shift (gg_neg psi))))
      by (exact (ND_WeakHyp Intuitionistic AxI G1 [] D2 _ HD2 (fun q (Hq : In q []) => False_ind _ Hq) Hbody)).
    assert (HnB : nd_prv Intuitionistic AxI G1 D2 (fm_shift (FmNot (gg_neg psi))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
    unfold fm_shift, FmNot in HnB; simpl in HnB.
    eapply ND_ImpE;
      [ exact HnB
      | eapply ND_ImpE; [exact Hb2 | apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity]] ].
Qed.

(** Equivalence [\varphi \leftrightarrow \varphi^N] in [\mu\mathsf{IPV}] for all [\varphi \in \Delta^{\sqsubset}_0] *)
Lemma Delta0_iff_gg_neg_nd : forall phi G Delta,
  is_Delta0 phi ->
  wf_fm G phi ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmIff phi (gg_neg phi)).
Proof.
  intros phi G Delta HD0; revert G Delta; induction HD0; intros G Delta Hwf HDel.
  - (* FmBot *)
    simpl; apply ipv_iff_intro;
      [ exact Hwf | exact Hwf
      | apply ND_Hyp; [inversion Hwf; auto | constructor; auto | left; reflexivity]
      | apply ND_Hyp; [inversion Hwf; auto | constructor; auto | left; reflexivity] ].
  - (* FmTop *)
    simpl; apply ipv_iff_intro;
      [ exact Hwf | exact Hwf
      | apply ND_Hyp; [inversion Hwf; auto | constructor; auto | left; reflexivity]
      | apply ND_Hyp; [inversion Hwf; auto | constructor; auto | left; reflexivity] ].
  - (* FmEq *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx; simpl.
    apply ND_AndI.
    + apply ND_ImpI; [exact Hwf | apply nd_not_intro; [apply wf_fm_Not; exact Hwf |]].
      set (D2 := FmNot (FmEq sigma s t) :: FmEq sigma s t :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | constructor; auto]).
      eapply nd_not_elim;
        [ apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] ].
    + exact (thm_5_2_dne_Delta0_nd _ G Delta (D0_Eq _ _ _) Hwf HDel).
  - (* FmSub *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx; simpl.
    apply ND_AndI.
    + apply ND_ImpI; [exact Hwf | apply nd_not_intro; [apply wf_fm_Not; exact Hwf |]].
      set (D2 := FmNot (FmSub sigma tau s t) :: FmSub sigma tau s t :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | constructor; auto]).
      eapply nd_not_elim;
        [ apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] ].
    + exact (thm_5_2_dne_Delta0_nd _ G Delta (D0_Sub _ _ _ _) Hwf HDel).
  - (* FmAnd *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    apply ipv_iff_intro; [exact Hwf | apply WF_And; apply wf_fm_gg_neg; auto | |].
    + set (D1 := FmAnd phi psi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl)) as Hh.
      apply ND_AndI;
        [ exact (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D1 Hw1 HD1) (ND_AndE1 _ _ _ _ _ _ Hh))
        | exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D1 Hw2 HD1) (ND_AndE2 _ _ _ _ _ _ Hh)) ].
    + set (D1 := FmAnd (gg_neg phi) (gg_neg psi) :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; apply wf_fm_gg_neg; auto | exact HDel]).
      pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl)) as Hh.
      apply ND_AndI;
        [ exact (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D1 Hw1 HD1) (ND_AndE1 _ _ _ _ _ _ Hh))
        | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D1 Hw2 HD1) (ND_AndE2 _ _ _ _ _ _ Hh)) ].
  - (* FmOr *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    set (R := FmNot (FmAnd (FmNot (gg_neg phi)) (FmNot (gg_neg psi)))).
    assert (HwR : wf_fm G R) by (apply wf_fm_Not, WF_And; apply wf_fm_Not, wf_fm_gg_neg; auto).
    apply ipv_iff_intro; [exact Hwf | exact HwR | |].
    + set (D1 := FmOr phi psi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      apply nd_not_intro; [apply WF_And; apply wf_fm_Not, wf_fm_gg_neg; auto |].
      set (D2 := FmAnd (FmNot (gg_neg phi)) (FmNot (gg_neg psi)) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_And; apply wf_fm_Not, wf_fm_gg_neg; auto | exact HD1]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] | |].
      * set (D3 := phi :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
        eapply nd_not_elim;
          [ eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
          | exact (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D3 Hw1 HD3) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD3 (or_introl eq_refl))) ].
      * set (D3 := psi :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
        eapply nd_not_elim;
          [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
          | exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D3 Hw2 HD3) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD3 (or_introl eq_refl))) ].
    + set (D1 := R :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      eapply ND_ImpE; [exact (thm_5_2_dne_Delta0_nd _ G D1 (D0_Or _ _ HD0_1 HD0_2) Hwf HD1) |].
      apply nd_not_intro; [apply wf_fm_Not; exact Hwf |].
      set (D2 := FmNot (FmOr phi psi) :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
      eapply nd_not_elim; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      apply ND_AndI.
      * apply nd_not_intro; [apply wf_fm_gg_neg; exact Hw1 |].
        set (D3 := gg_neg phi :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply wf_fm_gg_neg; auto | exact HD2]).
        eapply nd_not_elim;
          [ apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
          | apply ND_OrI1; [exact Hw2 | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D3 Hw1 HD3) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD3 (or_introl eq_refl)))] ].
      * apply nd_not_intro; [apply wf_fm_gg_neg; exact Hw2 |].
        set (D3 := gg_neg psi :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; [apply wf_fm_gg_neg; auto | exact HD2]).
        eapply nd_not_elim;
          [ apply ND_Hyp; [exact Hctx | exact HD3 | right; left; reflexivity]
          | apply ND_OrI2; [exact Hw1 | exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D3 Hw2 HD3) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD3 (or_introl eq_refl)))] ].
  - (* FmImp *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    apply ipv_iff_intro; [exact Hwf | apply WF_Imp; apply wf_fm_gg_neg; auto | |].
    + apply ND_ImpI; [apply wf_fm_gg_neg; exact Hw1 |].
      set (D2 := gg_neg phi :: FmImp phi psi :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_gg_neg; auto | constructor; auto]).
      pose proof (nd_iff_r _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hp.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_intror (or_introl eq_refl))) Hp) as Hq.
      exact (nd_iff_l _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) Hq).
    + apply ND_ImpI; [exact Hw1 |].
      set (D2 := phi :: FmImp (gg_neg phi) (gg_neg psi) :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hw1 | constructor; [apply WF_Imp; apply wf_fm_gg_neg; auto | exact HDel]]).
      pose proof (nd_iff_l _ _ _ _ _ _ (IHHD0_1 G D2 Hw1 HD2) (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hgp.
      pose proof (ND_ImpE _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD2 (or_intror (or_introl eq_refl))) Hgp) as Hgq.
      exact (nd_iff_r _ _ _ _ _ _ (IHHD0_2 G D2 Hw2 HD2) Hgq).
  - (* FmBForallSub *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_forall_inv _ _ _ Hwf) as [Hs HwBody].
    destruct (wf_fm_imp_inv _ _ _ HwBody) as [HwSub HwPhi].
    unfold FmBForallSub; simpl.
    set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (gSub := FmNot (FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)))).
    assert (HwgSub : wf_fm G1 gSub) by (repeat apply wf_fm_Not; exact HwSub).
    assert (HwgPhi : wf_fm G1 (gg_neg phi)) by (apply wf_fm_gg_neg; exact HwPhi).
    assert (HwR : wf_fm G (FmForall sigma (FmImp gSub (gg_neg phi))))
      by (apply WF_Forall; [exact Hs | apply WF_Imp; auto]).
    apply ipv_iff_intro; [exact Hwf | exact HwR | |].
    + set (D1 := FmBForallSub sigma tau t phi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
      apply ND_ImpI; [exact HwgSub |].
      set (D2 := gSub :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwgSub | apply Forall_map_fm_shift; auto]).
      pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D2 (D0_Sub _ _ _ _) HwSub HD2)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl))) as Hsub0.
      assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi))))
        by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
      pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
      replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)))
        with (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi) in Hinst
        by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
      exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst Hsub0)).
    + set (D1 := FmForall sigma (FmImp gSub (gg_neg phi)) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
      apply ND_ImpI; [exact HwSub |].
      set (D2 := FmSub sigma tau (TmVar 0) (tm_shift t) :: map fm_shift D1).
      assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
      assert (Hgsub0 : muIPV_nd G1 D2 gSub).
      { apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
        set (D3 := FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)) :: D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply wf_fm_Not; auto | exact HD2]).
        eapply nd_not_elim;
          [ apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity]
          | apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity] ]. }
      assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp gSub (gg_neg phi)))))
        by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
      pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
      replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp gSub (gg_neg phi))))
        with (FmImp gSub (gg_neg phi)) in Hinst
        by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
      exact (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst Hgsub0)).
  - (* FmBExistsSub *)
    pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
    destruct (wf_fm_exists_inv _ _ _ Hwf) as [Hs HwBody].
    destruct (wf_fm_and_inv _ _ _ HwBody) as [HwSub HwPhi].
    unfold FmBExistsSub; simpl.
    set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (gSub := FmNot (FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)))).
    set (gBody := FmAnd gSub (gg_neg phi)).
    assert (HwgBody : wf_fm G1 gBody) by (apply WF_And; [repeat apply wf_fm_Not; exact HwSub | apply wf_fm_gg_neg; exact HwPhi]).
    set (R := FmNot (FmForall sigma (FmNot gBody))).
    assert (HwR : wf_fm G R) by (apply wf_fm_Not, WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody]).
    apply ipv_iff_intro; [exact Hwf | exact HwR | |].
    + set (D1 := FmBExistsSub sigma tau t phi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      apply nd_not_intro; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] |].
      set (D2 := FmForall sigma (FmNot gBody) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] | exact HD1]).
      eapply (ND_ExistsE _ _ G D2 sigma (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi) FmBot);
        [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      set (D3 := FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwBody | apply Forall_map_fm_shift; auto]).
      pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hh.
      assert (Hfa : muIPV_nd G1 D3 (FmForall sigma (fm_ren (up_ren S) (FmNot gBody))))
        by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
      pose proof (ND_ForallE _ _ G1 D3 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
      replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmNot gBody))) with (FmNot gBody) in Hinst
        by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
      eapply nd_not_elim; [exact Hinst |].
      apply ND_AndI.
      * apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
        set (D4 := FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)) :: D3).
        assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; auto | exact HD3]).
        eapply nd_not_elim;
          [ apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
          | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD4 (or_intror (or_introl eq_refl)))) ].
      * exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hh)).
    + set (D1 := R :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      eapply ND_ImpE; [exact (thm_5_2_dne_Delta0_nd _ G D1 (D0_BExistsSub _ _ _ _ HD0) Hwf HD1) |].
      apply nd_not_intro; [apply wf_fm_Not; exact Hwf |].
      set (D2 := FmNot (FmBExistsSub sigma tau t phi) :: D1).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
      eapply nd_not_elim; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
      apply ND_ForallI; [exact Hs | exact Hctx | exact HD2 |].
      apply nd_not_intro; [exact HwgBody |].
      set (D3 := gBody :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwgBody | apply Forall_map_fm_shift; auto]).
      pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hgb.
      pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D3 (D0_Sub _ _ _ _) HwSub HD3) (ND_AndE1 _ _ _ _ _ _ Hgb)) as Hsub0.
      pose proof (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hgb)) as Hphi0.
      assert (HnEx : muIPV_nd G1 D3 (fm_shift (FmNot (FmBExistsSub sigma tau t phi))))
        by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
      unfold fm_shift, FmNot in HnEx; cbn [fm_ren] in HnEx.
      eapply ND_ImpE; [exact HnEx |].
      apply (ND_ExistsI _ _ G1 D3 sigma (fm_ren (up_ren S) (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)) (TmVar 0)).
      * apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) _ HwBody); [solve_ctx | intros [|k] a Hk; exact Hk].
      * apply T_Var; [exact Hctx1 | reflexivity].
      * replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)))
          with (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        apply ND_AndI; [exact Hsub0 | exact Hphi0].
  - (* FmBForallStrictSub *)
    destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
      unfold FmBForallStrictSub, FmStrictSub in Hwf |- *; rewrite ty_eqb_refl in Hwf |- *.
      destruct (wf_fm_forall_inv _ _ _ Hwf) as [Hs HwBody].
      destruct (wf_fm_imp_inv _ _ _ HwBody) as [HwSt HwPhi].
      destruct (wf_fm_and_inv _ _ _ HwSt) as [HwSub HwNeq].
      simpl gg_neg.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (gSub := FmNot (FmNot (FmSub sigma sigma (TmVar 0) (tm_shift t)))).
      set (gEq := FmNot (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))).
      set (gSt := FmAnd gSub (FmImp gEq FmBot)).
      assert (HwgSt : wf_fm G1 gSt)
        by (apply WF_And; [repeat apply wf_fm_Not; exact HwSub | apply wf_fm_Not; repeat apply wf_fm_Not; inversion HwNeq; assumption]).
      assert (HwgPhi : wf_fm G1 (gg_neg phi)) by (apply wf_fm_gg_neg; exact HwPhi).
      assert (HwR : wf_fm G (FmForall sigma (FmImp gSt (gg_neg phi))))
        by (apply WF_Forall; [exact Hs | apply WF_Imp; auto]).
      apply ipv_iff_intro; [exact Hwf | exact HwR | |].
      * set (D1 := FmForall sigma (FmImp (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi) :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
        apply ND_ImpI; [exact HwgSt |].
        set (D2 := gSt :: map fm_shift D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwgSt | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl)) as Hgs.
        pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D2 (D0_Sub _ _ _ _) HwSub HD2) (ND_AndE1 _ _ _ _ _ _ Hgs)) as Hsub0.
        assert (Hneq0 : muIPV_nd G1 D2 (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))).
        { destruct (wf_fm_imp_inv _ _ _ HwNeq) as [HwEq _].
          apply nd_not_intro; [exact HwEq |].
          set (D3 := FmEq sigma (TmVar 0) (tm_shift t) :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; auto).
          eapply ND_ImpE;
            [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]
            | apply nd_not_intro; [apply wf_fm_Not; exact HwEq |];
              set (D4 := FmNot (FmEq sigma (TmVar 0) (tm_shift t)) :: D3);
              assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; auto | exact HD3]);
              eapply nd_not_elim;
                [ apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
                | apply ND_Hyp; [exact Hctx1 | exact HD4 | right; left; reflexivity] ] ]. }
        assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)))
          with (FmImp (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst (ND_AndI _ _ _ _ _ _ Hsub0 Hneq0))).
      * set (D1 := FmForall sigma (FmImp gSt (gg_neg phi)) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
        apply ND_ImpI; [exact HwSt |].
        set (D2 := FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t))) :: map fm_shift D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwSt | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl)) as Hst.
        destruct (wf_fm_imp_inv _ _ _ HwNeq) as [HwEq _].
        assert (Hgst0 : muIPV_nd G1 D2 gSt).
        { apply ND_AndI.
          - apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
            set (D3 := FmNot (FmSub sigma sigma (TmVar 0) (tm_shift t)) :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply wf_fm_Not; auto | exact HD2]).
            eapply nd_not_elim;
              [ apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity]
              | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_intror (or_introl eq_refl)))) ].
          - apply ND_ImpI; [repeat apply wf_fm_Not; exact HwEq |].
            set (D3 := gEq :: D2); assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [repeat apply wf_fm_Not; exact HwEq | exact HD2]).
            eapply ND_ImpE;
              [ apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity]
              | exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_intror (or_introl eq_refl)))) ]. }
        assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp gSt (gg_neg phi)))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp gSt (gg_neg phi))))
          with (FmImp gSt (gg_neg phi)) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        exact (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst Hgst0)).
    + rewrite (FmBForallStrictSub_diff sigma tau t phi Est) in Hwf |- *.
      pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
      destruct (wf_fm_forall_inv _ _ _ Hwf) as [Hs HwBody].
      destruct (wf_fm_imp_inv _ _ _ HwBody) as [HwSub HwPhi].
      unfold FmBForallSub; simpl.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (gSub := FmNot (FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)))).
      assert (HwgSub : wf_fm G1 gSub) by (repeat apply wf_fm_Not; exact HwSub).
      assert (HwgPhi : wf_fm G1 (gg_neg phi)) by (apply wf_fm_gg_neg; exact HwPhi).
      assert (HwR : wf_fm G (FmForall sigma (FmImp gSub (gg_neg phi))))
        by (apply WF_Forall; [exact Hs | apply WF_Imp; auto]).
      apply ipv_iff_intro; [exact Hwf | exact HwR | |].
      * set (D1 := FmBForallSub sigma tau t phi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
        apply ND_ImpI; [exact HwgSub |].
        set (D2 := gSub :: map fm_shift D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwgSub | apply Forall_map_fm_shift; auto]).
        pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D2 (D0_Sub _ _ _ _) HwSub HD2)
                      (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD2 (or_introl eq_refl))) as Hsub0.
        assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)))
          with (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst Hsub0)).
      * set (D1 := FmForall sigma (FmImp gSub (gg_neg phi)) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD1 |].
        apply ND_ImpI; [exact HwSub |].
        set (D2 := FmSub sigma tau (TmVar 0) (tm_shift t) :: map fm_shift D1).
        assert (HD2 : Forall (wf_fm G1) D2) by (constructor; [exact HwSub | apply Forall_map_fm_shift; auto]).
        assert (Hgsub0 : muIPV_nd G1 D2 gSub).
        { apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
          set (D3 := FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)) :: D2).
          assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [apply wf_fm_Not; auto | exact HD2]).
          eapply nd_not_elim;
            [ apply ND_Hyp; [exact Hctx1 | exact HD3 | left; reflexivity]
            | apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity] ]. }
        assert (Hfa : muIPV_nd G1 D2 (FmForall sigma (fm_ren (up_ren S) (FmImp gSub (gg_neg phi)))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD2 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D2 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp gSub (gg_neg phi))))
          with (FmImp gSub (gg_neg phi)) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        exact (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D2 HwPhi HD2) (ND_ImpE _ _ _ _ _ _ Hinst Hgsub0)).
  - (* FmBExistsStrictSub *)
    destruct (ty_eqb sigma tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
      assert (HD0_ex : is_Delta0 (FmBExistsStrictSub sigma sigma t phi)) by (apply D0_BExistsStrictSub; exact HD0).
      assert (Hwf_orig := Hwf).
      unfold FmBExistsStrictSub, FmStrictSub in Hwf |- *; rewrite ty_eqb_refl in Hwf |- *.
      destruct (wf_fm_exists_inv _ _ _ Hwf) as [Hs HwBody].
      destruct (wf_fm_and_inv _ _ _ HwBody) as [HwSt HwPhi].
      destruct (wf_fm_and_inv _ _ _ HwSt) as [HwSub HwNeq].
      destruct (wf_fm_imp_inv _ _ _ HwNeq) as [HwEq _].
      simpl gg_neg.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (gSub := FmNot (FmNot (FmSub sigma sigma (TmVar 0) (tm_shift t)))).
      set (gEq := FmNot (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))).
      set (gBody := FmAnd (FmAnd gSub (FmImp gEq FmBot)) (gg_neg phi)).
      assert (HwgBody : wf_fm G1 gBody)
        by (apply WF_And; [apply WF_And; [repeat apply wf_fm_Not; exact HwSub | repeat apply wf_fm_Not; exact HwEq] | apply wf_fm_gg_neg; exact HwPhi]).
      set (R := FmNot (FmForall sigma (FmNot gBody))).
      assert (HwR : wf_fm G R) by (apply wf_fm_Not, WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody]).
      apply ipv_iff_intro; [exact Hwf | exact HwR | |].
      * set (D1 := FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi) :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply nd_not_intro; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] |].
        set (D2 := FmForall sigma (FmNot gBody) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] | exact HD1]).
        eapply (ND_ExistsE _ _ G D2 sigma _ FmBot);
          [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
        set (D3 := FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi :: map fm_shift D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwBody | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hh.
        assert (Hfa : muIPV_nd G1 D3 (FmForall sigma (fm_ren (up_ren S) (FmNot gBody))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D3 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmNot gBody))) with (FmNot gBody) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        eapply nd_not_elim; [exact Hinst |].
        apply ND_AndI; [apply ND_AndI |].
        -- apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
           set (D4 := FmNot (FmSub sigma sigma (TmVar 0) (tm_shift t)) :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; auto | exact HD3]).
           eapply nd_not_elim;
             [ apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
             | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD4 (or_intror (or_introl eq_refl))))) ].
        -- apply ND_ImpI; [repeat apply wf_fm_Not; exact HwEq |].
           set (D4 := gEq :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [repeat apply wf_fm_Not; exact HwEq | exact HD3]).
           eapply ND_ImpE;
             [ apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
             | exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD4 (or_intror (or_introl eq_refl))))) ].
        -- exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hh)).
      * set (D1 := R :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        pose proof (thm_5_2_dne_Delta0_nd _ G D1 HD0_ex Hwf_orig HD1) as Hdne.
        unfold FmBExistsStrictSub, FmStrictSub in Hdne; rewrite ty_eqb_refl in Hdne.
        eapply ND_ImpE; [exact Hdne |].
        apply nd_not_intro; [apply wf_fm_Not; exact Hwf |].
        set (D2 := FmNot (FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
        eapply nd_not_elim; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD2 |].
        apply nd_not_intro; [exact HwgBody |].
        set (D3 := gBody :: map fm_shift D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwgBody | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hgb.
        pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D3 (D0_Sub _ _ _ _) HwSub HD3) (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hgb))) as Hsub0.
        assert (Hneq0 : muIPV_nd G1 D3 (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))).
        { apply nd_not_intro; [exact HwEq |].
          set (D4 := FmEq sigma (TmVar 0) (tm_shift t) :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; auto).
          eapply ND_ImpE;
            [ exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD4 (or_intror (or_introl eq_refl)))))
            | apply nd_not_intro; [apply wf_fm_Not; exact HwEq |];
              set (D5 := FmNot (FmEq sigma (TmVar 0) (tm_shift t)) :: D4);
              assert (HD5 : Forall (wf_fm G1) D5) by (constructor; [apply wf_fm_Not; auto | exact HD4]);
              eapply nd_not_elim;
                [ apply ND_Hyp; [exact Hctx1 | exact HD5 | left; reflexivity]
                | apply ND_Hyp; [exact Hctx1 | exact HD5 | right; left; reflexivity] ] ]. }
        pose proof (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hgb)) as Hphi0.
        assert (HnEx : muIPV_nd G1 D3 (fm_shift (FmNot (FmExists sigma (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
        unfold fm_shift, FmNot in HnEx; cbn [fm_ren] in HnEx.
        eapply ND_ImpE; [exact HnEx |].
        apply (ND_ExistsI _ _ G1 D3 sigma (fm_ren (up_ren S) (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)) (TmVar 0)).
        -- apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) _ HwBody); [solve_ctx | intros [|k] a Hk; exact Hk].
        -- apply T_Var; [exact Hctx1 | reflexivity].
        -- replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)))
             with (FmAnd (FmAnd (FmSub sigma sigma (TmVar 0) (tm_shift t)) (FmNot (FmEq sigma (TmVar 0) (tm_shift t)))) phi)
             by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
           apply ND_AndI; [apply ND_AndI; [exact Hsub0 | exact Hneq0] | exact Hphi0].
    + rewrite (FmBExistsStrictSub_diff sigma tau t phi Est) in Hwf |- *.
      pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx.
      destruct (wf_fm_exists_inv _ _ _ Hwf) as [Hs HwBody].
      destruct (wf_fm_and_inv _ _ _ HwBody) as [HwSub HwPhi].
      unfold FmBExistsSub; simpl.
      set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
      set (gSub := FmNot (FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)))).
      set (gBody := FmAnd gSub (gg_neg phi)).
      assert (HwgBody : wf_fm G1 gBody) by (apply WF_And; [repeat apply wf_fm_Not; exact HwSub | apply wf_fm_gg_neg; exact HwPhi]).
      set (R := FmNot (FmForall sigma (FmNot gBody))).
      assert (HwR : wf_fm G R) by (apply wf_fm_Not, WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody]).
      apply ipv_iff_intro; [exact Hwf | exact HwR | |].
      * set (D1 := FmBExistsSub sigma tau t phi :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        apply nd_not_intro; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] |].
        set (D2 := FmForall sigma (FmNot gBody) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Forall; [exact Hs | apply wf_fm_Not; exact HwgBody] | exact HD1]).
        eapply (ND_ExistsE _ _ G D2 sigma (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi) FmBot);
          [apply WF_Bot; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
        set (D3 := FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi :: map fm_shift D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwBody | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hh.
        assert (Hfa : muIPV_nd G1 D3 (FmForall sigma (fm_ren (up_ren S) (FmNot gBody))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
        pose proof (ND_ForallE _ _ G1 D3 sigma _ (TmVar 0) (T_Var G1 0 sigma Hctx1 eq_refl) Hfa) as Hinst.
        replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmNot gBody))) with (FmNot gBody) in Hinst
          by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
        eapply nd_not_elim; [exact Hinst |].
        apply ND_AndI.
        -- apply nd_not_intro; [apply wf_fm_Not; exact HwSub |].
           set (D4 := FmNot (FmSub sigma tau (TmVar 0) (tm_shift t)) :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; auto | exact HD3]).
           eapply nd_not_elim;
             [ apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity]
             | exact (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD4 (or_intror (or_introl eq_refl)))) ].
        -- exact (nd_iff_l _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hh)).
      * set (D1 := R :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
        eapply ND_ImpE; [exact (thm_5_2_dne_Delta0_nd _ G D1 (D0_BExistsSub _ _ _ _ HD0) Hwf HD1) |].
        apply nd_not_intro; [apply wf_fm_Not; exact Hwf |].
        set (D2 := FmNot (FmBExistsSub sigma tau t phi) :: D1).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
        eapply nd_not_elim; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
        apply ND_ForallI; [exact Hs | exact Hctx | exact HD2 |].
        apply nd_not_intro; [exact HwgBody |].
        set (D3 := gBody :: map fm_shift D2).
        assert (HD3 : Forall (wf_fm G1) D3) by (constructor; [exact HwgBody | apply Forall_map_fm_shift; auto]).
        pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx1 HD3 (or_introl eq_refl)) as Hgb.
        pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd _ G1 D3 (D0_Sub _ _ _ _) HwSub HD3) (ND_AndE1 _ _ _ _ _ _ Hgb)) as Hsub0.
        pose proof (nd_iff_r _ _ _ _ _ _ (IHHD0 G1 D3 HwPhi HD3) (ND_AndE2 _ _ _ _ _ _ Hgb)) as Hphi0.
        assert (HnEx : muIPV_nd G1 D3 (fm_shift (FmNot (FmBExistsSub sigma tau t phi))))
          by (apply ND_Hyp; [exact Hctx1 | exact HD3 | right; left; reflexivity]).
        unfold fm_shift, FmNot in HnEx; cbn [fm_ren] in HnEx.
        eapply ND_ImpE; [exact HnEx |].
        apply (ND_ExistsI _ _ G1 D3 sigma (fm_ren (up_ren S) (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)) (TmVar 0)).
        -- apply (wf_fm_ren (sigma :: G) (sigma :: G1) (up_ren S) _ HwBody); [solve_ctx | intros [|k] a Hk; exact Hk].
        -- apply T_Var; [exact Hctx1 | reflexivity].
        -- replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)))
             with (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi)
             by (unfold fm_subst0; rewrite fm_subst_ren; symmetry; etransitivity; [| apply fm_subst_id]; apply fm_subst_ext; intros [|k]; reflexivity).
           apply ND_AndI; [exact Hsub0 | exact Hphi0].
Qed.

Lemma muPV_classical_ax_in_muIPV : forall G psi,
  muPV_axiom Classical G psi ->
  muIPV_prv G psi.
Proof.
  intros G psi Hax; destruct Hax.
  - apply H_Ax; eapply Ax_D1_Zero; eassumption.
  - apply H_Ax; eapply Ax_D1_One; eassumption.
  - apply H_Ax; eapply Ax_D2_Fst; eassumption.
  - apply H_Ax; eapply Ax_D2_Snd; eassumption.
  - apply H_Ax; eapply Ax_D2_Eta; eassumption.
  - apply H_Ax; eapply Ax_D3_BetaL; eassumption.
  - apply H_Ax; eapply Ax_D3_BetaR; eassumption.
  - apply H_Ax; eapply Ax_D3_Disj; eassumption.
  - apply H_Ax; eapply Ax_D3_Exhaust; eassumption.
  - apply H_Ax; eapply Ax_D4_Beta; eassumption.
  - apply H_Ax; eapply Ax_D4_Eta; eassumption.
  - apply H_Ax; apply Ax_D5_Var with (alphas := alphas) (betas := betas) (alpha_i := alpha_i) (s_i := s_i); assumption.
  - apply H_Ax; apply Ax_D5_One with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_Prod with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_SumL with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_SumR with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_Mu with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; eapply Ax_S1; eassumption.
  - apply H_Ax; eapply Ax_S2; eassumption.
  - apply H_Ax; eapply Ax_S3_L; eassumption.
  - apply H_Ax; eapply Ax_S3_R; eassumption.
  - apply H_Ax; eapply Ax_S4; eassumption.
  - apply H_Ax; eapply Ax_S5_Trans; eassumption.
  - apply H_Ax; eapply Ax_S5_NormMono; eassumption.
  - apply H_Ax; eapply Ax_N1_AddZero; eassumption.
  - apply H_Ax; eapply Ax_N1_AddSucc; eassumption.
  - apply H_Ax; eapply Ax_N1_MulZero; eassumption.
  - apply H_Ax; eapply Ax_N1_MulSucc; eassumption.
  - apply H_Ax; eapply Ax_N2_Unit; eassumption.
  - apply H_Ax; eapply Ax_N2_Pair; eassumption.
  - apply H_Ax; eapply Ax_N2_Inl; eassumption.
  - apply H_Ax; eapply Ax_N2_Inr; eassumption.
  - apply H_Ax; eapply Ax_N2_In; eassumption.
  - apply H_Ax; apply Ax_I1 with (tau := tau); assumption.
  - apply subind_classical_in_muIPV; assumption.
Qed.

Theorem thm_5_2_muPV_to_muIPV_Delta0 : forall G phi,
  is_Delta0 phi ->
  muPV_prv G phi ->
  muIPV_prv G phi.
Proof.
  intros G phi HD0 Hcl.
  pose proof (hilbert_wf Classical (muPV_axiom Classical) G phi (muPV_axiom_wf Classical) Hcl) as Hwf.
  assert (Hgg : muIPV_prv G (gg_neg phi)).
  { apply (hilbert_gg_neg_gen (muPV_axiom Classical) (muPV_axiom Intuitionistic)
             (muPV_axiom_wf Classical) (muPV_axiom_wf Intuitionistic)); [| exact Hcl].
    intros G0 psi Hax.
    pose proof (muPV_axiom_wf Classical G0 psi Hax) as Hw0.
    pose proof (muPV_axiom_Delta0 Classical G0 psi Hax) as Hd0.
    pose proof (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic _ (muPV_axiom_wf Intuitionistic) G0 psi)
                  (muPV_classical_ax_in_muIPV G0 psi Hax)) as Hpsi_nd.
    apply ipv_to_prv.
    exact (nd_iff_l _ _ _ _ _ _ (Delta0_iff_gg_neg_nd psi G0 [] Hd0 Hw0 (Forall_nil _)) Hpsi_nd). }
  apply ipv_to_prv.
  pose proof (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic _ (muPV_axiom_wf Intuitionistic) G (gg_neg phi)) Hgg) as Hgg_nd.
  exact (nd_iff_r _ _ _ _ _ _ (Delta0_iff_gg_neg_nd phi G [] HD0 Hwf (Forall_nil _)) Hgg_nd).
Qed.

(* ========================================================================= *)
(** *** Part 3c: Inclusion [\mu\mathsf{IPV} \subseteq \mu\mathsf{PV}] and Full Theorem 5.2 *)
(* ========================================================================= *)

Local Fixpoint ty_sz_d0 (t : ty) : nat :=
  match t with
  | TyZero | TyOne | TyVar _ => 1
  | TySum a b | TyProd a b => 1 + ty_sz_d0 a + ty_sz_d0 b
  | TyMu a => 1 + ty_sz_d0 a
  end.

Local Lemma ty_eqb_sum_one_r_false : forall sigma,
  ty_eqb sigma (TySum TyOne sigma) = false.
Proof.
  intro sigma; destruct (ty_eqb sigma (TySum TyOne sigma)) eqn:E; [| reflexivity].
  apply ty_eqb_eq in E; apply (f_equal ty_sz_d0) in E; simpl in E; lia.
Qed.

Local Lemma cl_to_prv : forall G phi,
  muPV_nd G [] phi -> muPV_prv G phi.
Proof.
  intros G phi; apply (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G phi)).
Qed.

Local Lemma cl_sub_refl_nd : forall sigma G Delta z,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G z sigma ->
  muPV_nd G Delta (FmSub sigma sigma z z).
Proof.
  intros sigma G Delta z Hs HDel Hz.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  set (r := TmInr TyOne sigma z).
  assert (Hr : has_type G r (TySum TyOne sigma)) by (apply T_Inr; [reflexivity | exact Hz]).
  assert (Hexh : muPV_nd G Delta
    (FmOr (FmBExistsSub TyOne (TySum TyOne sigma) r
            (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0))))
          (FmBExistsSub sigma (TySum TyOne sigma) r
            (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Classical G TyOne sigma r Hr)]).
  assert (HwG : wf_fm G (FmSub sigma sigma z z)) by (apply WF_Sub; auto).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne (TySum TyOne sigma) r
                  (FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact Hs | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
              G (ExL :: Delta) TyOne (TySum TyOne sigma) r _ (FmSub sigma sigma z z));
      [exact HwG | exact Hr | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne (TySum TyOne sigma) (TmVar 0) (tm_shift r)
               :: FmEq (TySum TyOne sigma) (tm_shift r) (TmInl TyOne sigma (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hz1 : has_type G1 (tm_shift z) sigma) by (apply has_type_weaken; auto).
    assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hr1 | apply T_Inl; [exact Hs | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    apply ND_BotE; [apply wf_fm_weaken; auto |].
    assert (Hdisj : muPV_nd G1 D1 (FmNot (FmEq (TySum TyOne sigma) (TmInl TyOne sigma (TmVar 0)) (TmInr TyOne sigma (tm_shift z)))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_D3_Disj Classical G1 TyOne sigma (TmVar 0) (tm_shift z) Hu0 Hz1)]).
    assert (Heq : muPV_nd G1 D1 (FmEq (TySum TyOne sigma) (TmInr TyOne sigma (tm_shift z)) (TmInl TyOne sigma (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    eapply ND_ImpE; [exact Hdisj |].
    eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical));
      [exact Hr1 | apply T_Inl; [exact Hs | exact Hu0] | exact Heq].
  - set (ExR := FmBExistsSub sigma (TySum TyOne sigma) r
                  (FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [exact Hs | exact Hr | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
              G (ExR :: Delta) sigma (TySum TyOne sigma) r _ (FmSub sigma sigma z z));
      [exact HwG | exact Hr | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := sigma :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub sigma (TySum TyOne sigma) (TmVar 0) (tm_shift r)
               :: FmEq (TySum TyOne sigma) (tm_shift r) (TmInr TyOne sigma (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hw0 : has_type G1 (TmVar 0) sigma) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hz1 : has_type G1 (tm_shift z) sigma) by (apply has_type_weaken; auto).
    assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne sigma)) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hw0]] | apply Forall_map_fm_shift; [exact Hs | constructor; auto]]]).
    assert (Hf_prj : has_type (TySum TyOne sigma :: G1) (TmCase (TmVar 0) (TmVar 2) (TmVar 0)) sigma)
      by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical)
                  G1 D1 (TySum TyOne sigma) sigma _ (tm_shift r) (TmInr TyOne sigma (TmVar 0))
                  Hf_prj Hr1 (T_Inr G1 TyOne sigma (TmVar 0) eq_refl Hw0)
                  (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl)))) as Hc;
      unfold tm_subst0 in Hc; cbn [tm_subst up_tm scons tm_ren] in Hc.
    assert (Hb1 : muPV_nd G1 D1 (FmEq sigma (TmCase (tm_shift r) (TmVar 1) (TmVar 0)) (tm_shift z))).
    { unfold r; cbn [tm_shift tm_ren]; fold (tm_shift z).
      exact (ND_Ax _ _ _ _ _ HD1 (Ax_D3_BetaR Classical G1 TyOne sigma sigma (tm_shift z) (TmVar 1) (TmVar 0) eq_refl Hz1 (T_Var (TyOne :: G1) 1 sigma (wf_ctx_cons TyOne G1 eq_refl Hctx1) eq_refl) (T_Var (sigma :: G1) 0 sigma (wf_ctx_cons sigma G1 Hs Hctx1) eq_refl))). }
    assert (Hb2 : muPV_nd G1 D1 (FmEq sigma (TmCase (TmInr TyOne sigma (TmVar 0)) (TmVar 1) (TmVar 0)) (TmVar 0)))
      by (exact (ND_Ax _ _ _ _ _ HD1 (Ax_D3_BetaR Classical G1 TyOne sigma sigma (TmVar 0) (TmVar 1) (TmVar 0) eq_refl Hw0 (T_Var (TyOne :: G1) 1 sigma (wf_ctx_cons TyOne G1 eq_refl Hctx1) eq_refl) (T_Var (sigma :: G1) 0 sigma (wf_ctx_cons sigma G1 Hs Hctx1) eq_refl)))).
    assert (Htc_r : has_type G1 (TmCase (tm_shift r) (TmVar 1) (TmVar 0)) sigma)
      by (eapply T_Case; [exact Hr1 | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
    assert (Htc_w : has_type G1 (TmCase (TmInr TyOne sigma (TmVar 0)) (TmVar 1) (TmVar 0)) sigma)
      by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hw0) | apply T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
    assert (Hw0_eq_z1 : muPV_nd G1 D1 (FmEq sigma (TmVar 0) (tm_shift z))).
    { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
        [ exact Hw0 | exact Htc_w | exact Hz1
        | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Htc_w | exact Hw0 | exact Hb2]
        | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
            [ exact Htc_w | exact Htc_r | exact Hz1
            | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Htc_r | exact Htc_w | exact Hc]
            | exact Hb1 ] ]. }
    assert (Hz1_sub_r1 : muPV_nd G1 D1 (FmSub sigma (TySum TyOne sigma) (tm_shift z) (TmInr TyOne sigma (tm_shift z)))).
    { change (TmInr TyOne sigma (tm_shift z)) with (tm_shift r).
      eapply (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical));
        [exact Hw0 | exact Hz1 | exact Hr1 | exact Hw0_eq_z1 | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]]. }
    assert (HS3 : muPV_nd G1 D1
      (FmIff (FmSub sigma (TySum TyOne sigma) (tm_shift z) (TmInr TyOne sigma (tm_shift z)))
             (FmOr (FmGuardEq sigma (TySum TyOne sigma) (FmEq sigma (tm_shift z) (TmInr TyOne sigma (tm_shift z))))
                   (FmSub sigma sigma (tm_shift z) (tm_shift z)))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_S3_R Classical G1 sigma TyOne sigma (tm_shift z) (tm_shift z) eq_refl Hz1 Hz1)]).
    unfold FmGuardEq in HS3; rewrite (ty_eqb_sum_one_r_false sigma) in HS3.
    pose proof (nd_iff_l _ _ _ _ _ _ HS3 Hz1_sub_r1) as Hor.
    change (fm_shift (FmSub sigma sigma z z)) with (FmSub sigma sigma (tm_shift z) (tm_shift z)).
    eapply ND_OrE; [exact Hor | |].
    + apply ND_BotE; [apply WF_Sub; auto | apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_Bot; exact Hctx1 | exact HD1] | left; reflexivity]].
    + apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_Sub; auto | exact HD1] | left; reflexivity].
Qed.

Local Lemma cl_two_exhaust_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muPV_nd G Delta (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Hexh : muPV_nd G Delta
                   (FmOr (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))))
                         (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D3_Exhaust Classical G TyOne TyOne b Hb)]).
  assert (HwGoal : wf_fm G (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
    by (apply WF_Or; apply WF_Eq; [exact Hb | apply has_type_False; auto | exact Hb | apply has_type_True; auto]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
              G (ExL :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | exact (Ax_D1_One Classical G1 (TmVar 0) Hu0)]).
    assert (Hf : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G1 D1 TyOne TyTwo _ _ _ Hf Hu0 (T_Unit G1 Hctx1) Hu) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFalse) (FmEq TyTwo (tm_shift b) TmTrue)).
    apply ND_OrI1; [apply WF_Eq; [exact Hb1 | apply has_type_True; exact Hctx1] |].
    eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0] | apply has_type_False; exact Hctx1 | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
              G (ExR :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)));
      [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
    set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
               :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
    assert (Hu : muPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | exact (Ax_D1_One Classical G1 (TmVar 0) Hu0)]).
    assert (Hf : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G1 D1 TyOne TyTwo _ _ _ Hf Hu0 (T_Unit G1 Hctx1) Hu) as Hc;
      unfold tm_subst0 in Hc; simpl in Hc.
    change (fm_shift (FmOr (FmEq TyTwo b TmFalse) (FmEq TyTwo b TmTrue)))
      with (FmOr (FmEq TyTwo (tm_shift b) TmFalse) (FmEq TyTwo (tm_shift b) TmTrue)).
    apply ND_OrI2; [apply WF_Eq; [exact Hb1 | apply has_type_False; exact Hctx1] |].
    eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0] | apply has_type_True; exact Hctx1 | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
Qed.

Local Lemma cl_norm_two_le_true_nd : forall G Delta b,
  Forall (wf_fm G) Delta ->
  has_type G b TyTwo ->
  muPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm TmTrue)).
Proof.
  intros G Delta b HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  assert (Hff : has_type G TmFalse TyTwo) by (apply has_type_False; exact Hctx).
  assert (Hf_n : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1)
    by (eapply T_Norm; apply T_Var; [solve_ctx | reflexivity]).
  eapply ND_OrE; [exact (cl_two_exhaust_nd G Delta b HDel Hb) | |].
  - set (D1 := FmEq TyTwo b TmFalse :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G D1 TyTwo TyN1 _ b TmFalse Hf_n Hb Hff
                  (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnb_nf;
      unfold tm_subst0 in Hnb_nf; simpl in Hnb_nf.
    assert (Hnf : muPV_nd G D1 (FmEq TyN1 (TmNorm TmFalse) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inl Classical G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    assert (Hnt : muPV_nd G D1 (FmEq TyN1 (TmNorm TmTrue) (TmSucc (TmNorm TmUnit))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_N2_Inr Classical G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
    assert (Hnb_nt : muPV_nd G D1 (FmEq TyN1 (TmNorm b) (TmNorm TmTrue))).
    { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
        [ eapply T_Norm; exact Hb | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx | eapply T_Norm; exact Htt
        | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
            [ eapply T_Norm; exact Hb | eapply T_Norm; exact Hff | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx
            | exact Hnb_nf | exact Hnf ]
        | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical));
            [ eapply T_Norm; exact Htt | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx | exact Hnt ] ]. }
    eapply (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical));
      [ eapply T_Norm; exact Htt | eapply T_Norm; exact Hb | eapply T_Norm; exact Htt
      | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [eapply T_Norm; exact Hb | eapply T_Norm; exact Htt | exact Hnb_nt]
      | apply cl_sub_refl_nd; [reflexivity | exact HD1 | eapply T_Norm; exact Htt] ].
  - set (D1 := FmEq TyTwo b TmTrue :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G D1 TyTwo TyN1 _ b TmTrue Hf_n Hb Htt
                  (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnb_nt;
      unfold tm_subst0 in Hnb_nt; simpl in Hnb_nt.
    eapply (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical));
      [ eapply T_Norm; exact Htt | eapply T_Norm; exact Hb | eapply T_Norm; exact Htt
      | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [eapply T_Norm; exact Hb | eapply T_Norm; exact Htt | exact Hnb_nt]
      | apply cl_sub_refl_nd; [reflexivity | exact HD1 | eapply T_Norm; exact Htt] ].
Qed.

Local Definition pstep_cl : tm :=
  TmCase (TmVar 0) TmFalse (TmNotB (TmVar 0)).

Local Definition par_cl (t : tm) : tm :=
  TmIter FN1 TyTwo t pstep_cl TmTrue.

Local Lemma has_type_pstep_cl : forall G,
  wf_ctx G = true ->
  has_type (ty_subst0 TyTwo FN1 :: G) pstep_cl TyTwo.
Proof.
  intros G Hctx; change (ty_subst0 TyTwo FN1) with (TySum TyOne TyTwo).
  unfold pstep_cl; eapply T_Case;
    [ apply T_Var; [solve_ctx | reflexivity]
    | apply has_type_False; solve_ctx
    | apply has_type_NotB, T_Var; [solve_ctx | reflexivity] ].
Qed.

Local Lemma has_type_par_cl : forall G t,
  has_type G t TyN1 ->
  has_type G (par_cl t) TyTwo.
Proof.
  intros G t Ht; pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  unfold par_cl; eapply T_Iter;
    [ reflexivity | exact Ht | apply has_type_pstep_cl; exact Hctx | apply has_type_True; exact Hctx ].
Qed.

Local Lemma cl_parity_neq_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muPV_nd G Delta (FmNot (FmEq TyN1 n (TmSucc n))).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hsn : has_type G (TmSucc n) TyN1) by (apply has_type_Succ; exact Hn).
  assert (Hpn : has_type G (par_cl n) TyTwo) by (apply has_type_par_cl; exact Hn).
  assert (Hv : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hn]).
  assert (Hst : has_type (ty_subst0 TyTwo FN1 :: G) pstep_cl TyTwo)
    by (apply has_type_pstep_cl; exact Hctx).
  assert (Htt : has_type G TmTrue TyTwo) by (apply has_type_True; exact Hctx).
  set (cand := iter_step_cand FN1 TyTwo (TmInr TyOne TyN1 n) pstep_cl TmTrue).
  assert (Hcand_t : has_type G cand TyTwo)
    by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv | exact Hst | exact Htt]).
  assert (HI1 : muPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTrue))
           (FmEq TyTwo (par_cl (TmSucc n)) cand)))
    by (apply ND_Ax; [exact HDel | exact (Ax_I1 Classical G FN1 TyTwo TyTwo (TmInr TyOne TyN1 n) pstep_cl TmTrue eq_refl eq_refl Hv Hst Htt)]).
  pose proof (ND_ImpE _ _ _ _ _ _ HI1 (cl_norm_two_le_true_nd G Delta cand HDel Hcand_t)) as Hpar_cand.
  (* Evaluate TmMap FN1 (TmInr TyOne TyN1 n) [par_cl (TmVar 0)] = TmInr TyOne TyTwo (par_cl n) *)
  assert (Hbr : has_type_branches G [TyN1] [TyTwo] [par_cl (TmVar 0)])
    by (apply TB_Cons; [apply has_type_par_cl, T_Var; [solve_ctx | reflexivity] | apply TB_Nil]).
  assert (Hmap_sum : muPV_nd G Delta
    (FmEq (TySum TyOne TyTwo)
      (TmMap (TySum TyOne (TyVar 0)) (TmInr TyOne TyN1 n) [par_cl (TmVar 0)])
      (TmInr TyOne TyTwo (TmMap (TyVar 0) n [par_cl (TmVar 0)]))))
    by (apply ND_Ax; [exact HDel | exact (Ax_D5_SumR Classical G TyOne (TyVar 0) [TyN1] [TyTwo] [par_cl (TmVar 0)] n Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hn)]).
  assert (Hmap_var : muPV_nd G Delta
    (FmEq TyTwo (TmMap (TyVar 0) n [par_cl (TmVar 0)]) (par_cl n))).
  { change (par_cl n) with (tm_subst0 n (par_cl (TmVar 0))).
    apply ND_Ax; [exact HDel | exact (Ax_D5_Var Classical G [TyN1] [TyTwo] [par_cl (TmVar 0)] 0 TyN1 TyTwo (par_cl (TmVar 0)) n Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hn)]. }
  assert (Hf_inr2 : has_type (TyTwo :: G) (TmInr TyOne TyTwo (TmVar 0)) (TySum TyOne TyTwo))
    by (apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
  assert (Hmv_t : has_type G (TmMap (TyVar 0) n [par_cl (TmVar 0)]) TyTwo)
    by (change TyTwo with (ty_inst [TyTwo] (TyVar 0)); apply (T_Map G (TyVar 0) [TyN1] [TyTwo] n [par_cl (TmVar 0)] Hctx eq_refl eq_refl eq_refl eq_refl Hn Hbr)).
  pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G Delta TyTwo (TySum TyOne TyTwo)
                _ _ _ Hf_inr2 Hmv_t Hpn Hmap_var) as Hinr_mv;
    unfold tm_subst0 in Hinr_mv; simpl in Hinr_mv.
  assert (Hms_t : has_type G (TmMap FN1 (TmInr TyOne TyN1 n) [par_cl (TmVar 0)]) (TySum TyOne TyTwo))
    by (change (TySum TyOne TyTwo) with (ty_inst [TyTwo] FN1); apply (T_Map G FN1 [TyN1] [TyTwo] (TmInr TyOne TyN1 n) [par_cl (TmVar 0)] Hctx eq_refl eq_refl eq_refl eq_refl Hv Hbr)).
  assert (Hmap_eq : muPV_nd G Delta
    (FmEq (TySum TyOne TyTwo) (TmMap FN1 (TmInr TyOne TyN1 n) [par_cl (TmVar 0)]) (TmInr TyOne TyTwo (par_cl n)))).
  { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [exact Hms_t | apply T_Inr; [reflexivity | exact Hmv_t] | apply T_Inr; [reflexivity | exact Hpn] | exact Hmap_sum | exact Hinr_mv]. }
  pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G Delta (TySum TyOne TyTwo) TyTwo
                pstep_cl _ _ Hst Hms_t (T_Inr G TyOne TyTwo (par_cl n) eq_refl Hpn) Hmap_eq) as Hcand_inr.
  change (tm_subst0 (TmMap FN1 (TmInr TyOne TyN1 n) [par_cl (TmVar 0)]) pstep_cl) with cand in Hcand_inr.
  change (tm_subst0 (TmInr TyOne TyTwo (par_cl n)) pstep_cl)
    with (TmCase (TmInr TyOne TyTwo (par_cl n)) TmFalse (TmNotB (TmVar 0))) in Hcand_inr.
  assert (HbR : muPV_nd G Delta
    (FmEq TyTwo (TmCase (TmInr TyOne TyTwo (par_cl n)) TmFalse (TmNotB (TmVar 0))) (TmNotB (par_cl n)))).
  { change (TmNotB (par_cl n)) with (tm_subst0 (par_cl n) (TmNotB (TmVar 0))).
    apply ND_Ax; [exact HDel | apply (Ax_D3_BetaR Classical G TyOne TyTwo TyTwo (par_cl n) TmFalse (TmNotB (TmVar 0)) eq_refl Hpn (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_NotB _ _ (T_Var (TyTwo :: G) 0 TyTwo (wf_ctx_cons TyTwo G eq_refl Hctx) eq_refl)))]. }
    assert (Htc_inr : has_type G (TmCase (TmInr TyOne TyTwo (par_cl n)) TmFalse (TmNotB (TmVar 0))) TyTwo)
      by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hpn) | apply has_type_False; solve_ctx | apply has_type_NotB, T_Var; [solve_ctx | reflexivity]]).
    assert (Hpar_succ : muPV_nd G Delta (FmEq TyTwo (par_cl (TmSucc n)) (TmNotB (par_cl n)))).
    { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
        [ apply has_type_par_cl; exact Hsn | exact Hcand_t | apply has_type_NotB; exact Hpn
        | exact Hpar_cand
        | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
            [ exact Hcand_t | exact Htc_inr | apply has_type_NotB; exact Hpn
            | exact Hcand_inr | exact HbR ] ]. }
  (* Refute n = TmSucc n *)
  apply ND_ImpI; [apply WF_Eq; auto |].
  set (D1 := FmEq TyN1 n (TmSucc n) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
  assert (Hf_par : has_type (TyN1 :: G) (par_cl (TmVar 0)) TyTwo)
    by (apply has_type_par_cl, T_Var; [solve_ctx | reflexivity]).
  pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G D1 TyN1 TyTwo (par_cl (TmVar 0)) n (TmSucc n) Hf_par Hn Hsn
                (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hp_eq;
    change (tm_subst0 n (par_cl (TmVar 0))) with (par_cl n) in Hp_eq;
    change (tm_subst0 (TmSucc n) (par_cl (TmVar 0))) with (par_cl (TmSucc n)) in Hp_eq.
  assert (Hp_not : muPV_nd G D1 (FmEq TyTwo (par_cl n) (TmNotB (par_cl n)))).
  { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [ exact Hpn | apply has_type_par_cl; exact Hsn | apply has_type_NotB; exact Hpn
      | exact Hp_eq | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [apply WF_Eq; auto | exact Hpar_succ] ]. }
  assert (Hf_nb : has_type (TyTwo :: G) (TmNotB (TmVar 0)) TyTwo)
    by (apply has_type_NotB, T_Var; [solve_ctx | reflexivity]).
  eapply ND_OrE; [exact (cl_two_exhaust_nd G D1 (par_cl n) HD1 Hpn) | |].
  - set (D2 := FmEq TyTwo (par_cl n) TmFalse :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hpn | apply has_type_False; exact Hctx] | exact HD1]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G D2 TyTwo TyTwo (TmNotB (TmVar 0)) (par_cl n) TmFalse Hf_nb Hpn (has_type_False G Hctx)
                  (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hn1;
      unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hb0 : muPV_nd G D2 (FmEq TyTwo (TmNotB TmFalse) TmTrue))
      by (apply ND_Ax; [exact HD2 | exact (Ax_D3_BetaL Classical G TyOne TyOne TyTwo TmUnit TmTrue TmFalse eq_refl (T_Unit G Hctx) (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx)))]).
    assert (Hdisj : muPV_nd G D2 (FmNot (FmEq TyTwo TmFalse TmTrue)))
      by (apply ND_Ax; [exact HD2 | exact (Ax_D3_Disj Classical G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))]).
    eapply ND_ImpE; [exact Hdisj |].
    eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [ apply has_type_False; exact Hctx | exact Hpn | apply has_type_True; exact Hctx
      | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Hpn | apply has_type_False; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]]
      | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ exact Hpn | apply has_type_NotB; exact Hpn | apply has_type_True; exact Hctx
          | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [apply WF_Eq; [exact Hpn | apply has_type_False; exact Hctx] | exact Hp_not]
          | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
              [ apply has_type_NotB; exact Hpn | apply has_type_NotB, has_type_False; exact Hctx | apply has_type_True; exact Hctx
              | exact Hn1 | exact Hb0 ] ] ].
  - set (D2 := FmEq TyTwo (par_cl n) TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hpn | apply has_type_True; exact Hctx] | exact HD1]).
    pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G D2 TyTwo TyTwo (TmNotB (TmVar 0)) (par_cl n) TmTrue Hf_nb Hpn (has_type_True G Hctx)
                  (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD2 (or_introl eq_refl))) as Hn1;
      unfold tm_subst0 in Hn1; simpl in Hn1.
    assert (Hb0 : muPV_nd G D2 (FmEq TyTwo (TmNotB TmTrue) TmFalse))
      by (apply ND_Ax; [exact HD2 | exact (Ax_D3_BetaR Classical G TyOne TyOne TyTwo TmUnit TmTrue TmFalse eq_refl (T_Unit G Hctx) (has_type_True _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx)))]).
    assert (Hdisj : muPV_nd G D2 (FmNot (FmEq TyTwo TmFalse TmTrue)))
      by (apply ND_Ax; [exact HD2 | exact (Ax_D3_Disj Classical G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))]).
    eapply ND_ImpE; [exact Hdisj |].
    eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [apply has_type_True; exact Hctx | apply has_type_False; exact Hctx |].
    eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
      [ apply has_type_True; exact Hctx | exact Hpn | apply has_type_False; exact Hctx
      | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Hpn | apply has_type_True; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]]
      | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ exact Hpn | apply has_type_NotB; exact Hpn | apply has_type_False; exact Hctx
          | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [apply WF_Eq; [exact Hpn | apply has_type_True; exact Hctx] | exact Hp_not]
          | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
              [ apply has_type_NotB; exact Hpn | apply has_type_NotB, has_type_True; exact Hctx | apply has_type_False; exact Hctx
              | exact Hn1 | exact Hb0 ] ] ].
Qed.

Local Lemma cl_n_sub_succ_n_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muPV_nd G Delta (FmSub TyN1 TyN1 m (TmSucc m)).
Proof.
  intros G Delta m HDel Hm.
  assert (Hinr : has_type G (TmInr TyOne TyN1 m) (unfold_mu FN1))
    by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hm]).
  assert (HS3 : muPV_nd G Delta
    (FmIff (FmSub TyN1 (TySum TyOne TyN1) m (TmInr TyOne TyN1 m))
           (FmOr FmBot (FmSub TyN1 TyN1 m m))))
    by (apply ND_Ax; [exact HDel | exact (Ax_S3_R Classical G TyN1 TyOne TyN1 m m eq_refl Hm Hm)]).
  pose proof (nd_iff_r _ _ _ _ _ _ HS3
                (ND_OrI2 _ _ _ _ _ _ (WF_Bot _ (has_type_wf_ctx _ _ _ Hm)) (cl_sub_refl_nd TyN1 G Delta m eq_refl HDel Hm))) as H1.
  assert (HS4 : muPV_nd G Delta
    (FmIff (FmSub TyN1 TyN1 m (TmSucc m))
           (FmOr (FmEq TyN1 m (TmSucc m))
                 (FmSub TyN1 (unfold_mu FN1) m (TmInr TyOne TyN1 m)))))
    by (apply ND_Ax; [exact HDel | exact (Ax_S4 Classical G TyN1 FN1 m (TmInr TyOne TyN1 m) eq_refl Hm Hinr)]).
  exact (nd_iff_r _ _ _ _ _ _ HS4 (ND_OrI2 _ _ _ _ _ _ (WF_Eq _ _ _ _ Hm (has_type_Succ _ _ Hm)) H1)).
Qed.

Local Lemma cl_succ_not_sub_self_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muPV_nd G Delta (FmNot (FmSub TyN1 TyN1 (TmSucc n) n)).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  set (phi := FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi)
    by (apply wf_fm_Not, WF_Sub; [apply has_type_Succ, T_Var; [solve_ctx | reflexivity] | apply T_Var; [solve_ctx | reflexivity]]).
  assert (HD0 : is_Delta0 phi) by (apply is_Delta0_Not, D0_Sub).
  assert (Hax : muPV_nd G Delta (SubInd_fm Classical TyN1 TyN1 n phi))
    by (apply ND_Ax; [exact HDel | exact (Ax_SubInd Classical G TyN1 TyN1 n phi eq_refl Hn Hwphi HD0)]).
  assert (Hstep : muPV_nd G Delta
    (FmBForallSub TyN1 TyN1 n (FmImp (ind_hyp_ante Classical TyN1 phi) phi))).
  { apply (nd_bforall_sub_intro Classical _ (muPV_axiom_wf Classical));
      [reflexivity | exact Hn | exact HDel |].
    set (G1 := TyN1 :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_ctx.
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hsx : has_type G1 (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hx).
    assert (Hout : has_type G1 (TmOut (TmVar 0)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx).
    assert (HwIH : wf_fm G1 (ind_hyp_ante Classical TyN1 phi)).
    { simpl; eapply wf_fm_BForallStrictSub; [reflexivity | exact Hx |].
      apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) phi Hwphi);
        [solve_ctx | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)
               :: ind_hyp_ante Classical TyN1 phi
               :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
               :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [exact HwIH | constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]]]).
    assert (Hexh : muPV_nd G1 D1
      (FmOr (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
              (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))))
            (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
              (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | exact (Ax_D3_Exhaust Classical G1 TyOne TyN1 (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - (* TmOut x = inl u -> x = 0 -> S x <= 0 -> Bot *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))).
      eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
                G1 (ExL :: D1) TyOne (TySum TyOne TyN1) (TmOut (TmVar 0)) _ FmBot);
        [ apply WF_Bot; exact Hctx1 | exact Hout
        | apply ND_Hyp; [exact Hctx1 | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]] | exact HD1] | left; reflexivity] |].
      set (G2 := TyOne :: G1); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (D2 := FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1))
                 :: FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExL :: D1)).
      assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hsx2 : has_type G2 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hx2).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx2).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]] | exact HD1]]]]).
      assert (Hu_u : muPV_nd G2 D2 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD2 | exact (Ax_D1_One Classical G2 (TmVar 0) Hu0)]).
      assert (Hf_in_inl : has_type (TyOne :: G2) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
        by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]).
      pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D2 TyOne TyN1 _ _ _ Hf_in_inl Hu0 (T_Unit G2 Hctx2) Hu_u) as H1;
        unfold tm_subst0 in H1; simpl in H1.
      assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D2 (unfold_mu FN1) TyN1 _ _ _ Hf_in Hout2 (T_Inl G2 TyOne TyN1 (TmVar 0) eq_refl Hu0)
                    (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD2 (or_intror (or_introl eq_refl)))) as H2;
        unfold tm_subst0 in H2; simpl in H2.
      assert (Heta : muPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | exact (Ax_D4_Eta Classical G2 FN1 (TmVar 1) Hx2)]).
      assert (Hx_z : muPV_nd G2 D2 (FmEq TyN1 (TmVar 1) TmZeroN1)).
      { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ exact Hx2 | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]] | apply has_type_ZeroN1; exact Hctx2
          | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
              [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]]
              | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
              | exact H2 ]
          | exact H1 ]. }
      assert (Hsx_sub_x : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
      pose proof (nd_sub_eq_r Classical _ (muPV_axiom_wf Classical) G2 D2 TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1) TmZeroN1 Hsx2 Hx2 (has_type_ZeroN1 G2 Hctx2) Hx_z Hsx_sub_x) as Hsx_z.
      assert (HS4 : muPV_nd G2 D2
        (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) TmZeroN1)
               (FmOr (FmEq TyN1 (TmSucc (TmVar 1)) TmZeroN1)
                     (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit)))))
        by (apply ND_Ax; [exact HD2 | apply (Ax_S4 Classical G2 TyN1 FN1 (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit) eq_refl Hsx2 (T_Inl G2 TyOne TyN1 TmUnit eq_refl (T_Unit G2 Hctx2)))]).
      eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS4 Hsx_z) | |].
      + set (D3 := FmEq TyN1 (TmSucc (TmVar 1)) TmZeroN1 :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hsx2 | apply has_type_ZeroN1; exact Hctx2] | exact HD2]).
        assert (Hf_out : has_type (TyN1 :: G2) (TmOut (TmVar 0)) (TySum TyOne TyN1))
          by (apply (T_Out _ FN1); apply T_Var; [solve_ctx | reflexivity]).
        pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D3 TyN1 (TySum TyOne TyN1) _ _ _ Hf_out Hsx2 (has_type_ZeroN1 G2 Hctx2)
                      (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD3 (or_introl eq_refl))) as Ho;
          unfold tm_subst0 in Ho; simpl in Ho.
        assert (Ho1 : muPV_nd G2 D3 (FmEq (unfold_mu FN1) (TmOut (TmSucc (TmVar 1))) (TmInr TyOne TyN1 (TmVar 1))))
          by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmVar 1)) eq_refl (T_Inr G2 TyOne TyN1 (TmVar 1) eq_refl Hx2))]).
        assert (Ho2 : muPV_nd G2 D3 (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
          by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Beta Classical G2 FN1 (TmInl TyOne TyN1 TmUnit) eq_refl (T_Inl G2 TyOne TyN1 TmUnit eq_refl (T_Unit G2 Hctx2)))]).
        assert (Hdisj : muPV_nd G2 D3 (FmNot (FmEq (TySum TyOne TyN1) (TmInl TyOne TyN1 TmUnit) (TmInr TyOne TyN1 (TmVar 1)))))
          by (apply ND_Ax; [exact HD3 | exact (Ax_D3_Disj Classical G2 TyOne TyN1 TmUnit (TmVar 1) (T_Unit G2 Hctx2) Hx2)]).
        eapply ND_ImpE; [exact Hdisj |].
        eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2] | apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply T_Inr; [reflexivity | exact Hx2]
          | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2] | exact Ho2]
          | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
              [ apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply (T_Out _ FN1); exact Hsx2 | apply T_Inr; [reflexivity | exact Hx2]
              | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [apply (T_Out _ FN1); exact Hsx2 | apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | exact Ho]
              | exact Ho1 ] ].
      + set (D3 := FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit) :: D2).
        assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; [exact Hsx2 | apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2]] | exact HD2]).
        assert (HS3 : muPV_nd G2 D3
          (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit))
                 (FmOr FmBot (FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit))))
          by (apply ND_Ax; [exact HD3 | exact (Ax_S3_L Classical G2 TyN1 TyOne TyN1 (TmSucc (TmVar 1)) TmUnit eq_refl Hsx2 (T_Unit G2 Hctx2))]).
        eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD3 (or_introl eq_refl))) | |].
        * apply ND_Hyp; [exact Hctx2 | constructor; [apply WF_Bot; exact Hctx2 | exact HD3] | left; reflexivity].
        * set (D4 := FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit :: D3); assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Sub; [exact Hsx2 | apply T_Unit; exact Hctx2] | exact HD3]).
          assert (HS1 : muPV_nd G2 D4 (FmIff (FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit) FmBot))
            by (apply ND_Ax; [exact HD4 | exact (Ax_S1 Classical G2 TyN1 (TmSucc (TmVar 1)) Hsx2)]).
          exact (nd_iff_l _ _ _ _ _ _ HS1 (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD4 (or_introl eq_refl))).
    - (* TmOut x = inr y with y <= TmOut x -> x = S y, y < x, IH gives ~(S y <= y) *)
      set (ExR := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
      eapply (nd_bexists_sub_elim Classical _ (muPV_axiom_wf Classical)
                G1 (ExR :: D1) TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0)) _ FmBot);
        [ apply WF_Bot; exact Hctx1 | exact Hout
        | apply ND_Hyp; [exact Hctx1 | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]] | exact HD1] | left; reflexivity] |].
      set (G2 := TyN1 :: G1); assert (Hctx2 : wf_ctx G2 = true) by solve_ctx.
      set (D2 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1))
                 :: FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExR :: D1)).
      assert (Hy : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hsy : has_type G2 (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hy).
      assert (Hssy : has_type G2 (TmSucc (TmSucc (TmVar 0))) TyN1) by (apply has_type_Succ; exact Hsy).
      assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hsx2 : has_type G2 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hx2).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx2).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]]] | exact HD1]]]]).
      assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [solve_ctx | reflexivity]]).
      pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D2 (unfold_mu FN1) TyN1 _ _ _ Hf_in Hout2 (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy)
                    (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD2 (or_intror (or_introl eq_refl)))) as Hin_eq;
        unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      assert (Heta : muPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | exact (Ax_D4_Eta Classical G2 FN1 (TmVar 1) Hx2)]).
      assert (Hx_sy : muPV_nd G2 D2 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
      { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | exact Hsy
          | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
          | exact Hin_eq ]. }
      (* y < x *)
      assert (Hy_sub_x : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
      { eapply (nd_sub_eq_r Classical _ (muPV_axiom_wf Classical));
          [exact Hy | exact Hsy | exact Hx2 | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Hx2 | exact Hsy | exact Hx_sy] | apply cl_n_sub_succ_n_nd; [exact HD2 | exact Hy]]. }
      assert (Hy_neq_x : muPV_nd G2 D2 (FmNot (FmEq TyN1 (TmVar 0) (TmVar 1)))).
      { apply ND_ImpI; [apply WF_Eq; auto |].
        set (D3 := FmEq TyN1 (TmVar 0) (TmVar 1) :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        eapply ND_ImpE; [apply (cl_parity_neq_succ_nd G2 D3 (TmVar 0) HD3 Hy) |].
        eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
          [ exact Hy | exact Hx2 | exact Hsy
          | apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]
          | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [apply WF_Eq; auto | exact Hx_sy] ]. }
      assert (Hy_strict : muPV_nd G2 D2 (FmStrictSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
        by (apply ND_AndI; [exact Hy_sub_x | exact Hy_neq_x]).
      assert (HIH2 : muPV_nd G2 D2 (fm_shift (ind_hyp_ante Classical TyN1 phi)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallStrictSub in HIH2; simpl tm_ren in HIH2.
      pose proof (nd_bforall_strict_elim Classical _ (muPV_axiom_wf Classical)
                    G2 D2 TyN1 TyN1 (TmVar 0) (TmVar 1) _ Hy Hx2 HIH2 Hy_strict) as Hnot_sy.
      change (muPV_nd G2 D2 (FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)))) in Hnot_sy.
      (* S (S y) <= S y from S x <= x and x = S y *)
      assert (Hf_succ : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
        by (apply has_type_Succ, T_Var; [solve_ctx | reflexivity]).
      pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D2 TyN1 TyN1 _ _ _ Hf_succ Hx2 Hsy Hx_sy) as Hsx_ssy;
        unfold tm_subst0 in Hsx_ssy; simpl in Hsx_ssy.
      assert (Hsx_sub_x : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
      assert (Hssy_sy : muPV_nd G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))).
      { eapply (nd_sub_eq_r Classical _ (muPV_axiom_wf Classical));
          [ exact Hssy | exact Hx2 | exact Hsy | exact Hx_sy
          | eapply (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical));
              [ exact Hsx2 | exact Hssy | exact Hx2 | exact Hsx_ssy | exact Hsx_sub_x ] ]. }
      assert (HS4 : muPV_nd G2 D2
        (FmIff (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))
               (FmOr (FmEq TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))
                     (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
        by (apply ND_Ax; [exact HD2 | apply (Ax_S4 Classical G2 TyN1 FN1 (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)) eq_refl Hssy (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy))]).
      eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS4 Hssy_sy) | |].
      + (* S (S y) = S y -> S y = y -> contradicts parity *)
        set (D3 := FmEq TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)) :: D2).
        assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
        assert (Hf_prj : has_type (TyN1 :: G2) (TmCase (TmOut (TmVar 0)) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [apply (T_Out _ FN1); apply T_Var; [solve_ctx | reflexivity] | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D3 TyN1 TyN1 _ _ _ Hf_prj Hssy Hsy
                      (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD3 (or_introl eq_refl))) as Hp0;
          change (muPV_nd G2 D3
                    (FmEq TyN1 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0))
                               (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))) in Hp0.
        assert (Hf_caseN : has_type (TySum TyOne TyN1 :: G2) (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [apply T_Var; [solve_ctx | reflexivity] | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        assert (Ho_ssy : muPV_nd G2 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmSucc (TmVar 0)))) (TmInr TyOne TyN1 (TmSucc (TmVar 0)))))
          by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmSucc (TmVar 0))) eq_refl (T_Inr G2 TyOne TyN1 (TmSucc (TmVar 0)) eq_refl Hsy))]).
        assert (Ho_sy : muPV_nd G2 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))
          by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmVar 0)) eq_refl (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy))]).
        pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D3 (TySum TyOne TyN1) TyN1 _ _ _ Hf_caseN
                      (T_Out _ FN1 _ Hssy) (T_Inr G2 TyOne TyN1 _ eq_refl Hsy) Ho_ssy) as HcL;
          change (muPV_nd G2 D3
                    (FmEq TyN1 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0))
                               (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))) in HcL.
        pose proof (nd_eq_cong Classical _ (muPV_axiom_wf Classical) G2 D3 (TySum TyOne TyN1) TyN1 _ _ _ Hf_caseN
                      (T_Out _ FN1 _ Hsy) (T_Inr G2 TyOne TyN1 _ eq_refl Hy) Ho_sy) as HcR;
          change (muPV_nd G2 D3
                    (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0))
                               (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)))) in HcR.
        assert (HbL : muPV_nd G2 D3 (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) (TmSucc (TmVar 0))))
          by (apply ND_Ax; [exact HD3 | exact (Ax_D3_BetaR Classical G2 TyOne TyN1 TyN1 (TmSucc (TmVar 0)) TmZeroN1 (TmVar 0) eq_refl Hsy (has_type_ZeroN1 (TyOne :: G2) (wf_ctx_cons TyOne G2 eq_refl Hctx2)) (T_Var (TyN1 :: G2) 0 TyN1 (wf_ctx_cons TyN1 G2 eq_refl Hctx2) eq_refl))]).
        assert (HbR : muPV_nd G2 D3 (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) (TmVar 0)))
          by (apply ND_Ax; [exact HD3 | exact (Ax_D3_BetaR Classical G2 TyOne TyN1 TyN1 (TmVar 0) TmZeroN1 (TmVar 0) eq_refl Hy (has_type_ZeroN1 (TyOne :: G2) (wf_ctx_cons TyOne G2 eq_refl Hctx2)) (T_Var (TyN1 :: G2) 0 TyN1 (wf_ctx_cons TyN1 G2 eq_refl Hctx2) eq_refl))]).
        assert (Htc_i_sy : has_type G2 (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hsy) | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        assert (Htc_i_y : has_type G2 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hy) | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        assert (Htc_o_ssy : has_type G2 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [exact (T_Out _ FN1 _ Hssy) | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        assert (Htc_o_sy : has_type G2 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) TyN1)
          by (eapply T_Case; [exact (T_Out _ FN1 _ Hsy) | apply has_type_ZeroN1; solve_ctx | apply T_Var; [solve_ctx | reflexivity]]).
        assert (Hsy_y : muPV_nd G2 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
        { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
            [ exact Hsy | exact Htc_i_sy | exact Hy
            | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Htc_i_sy | exact Hsy | exact HbL]
            | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
                [ exact Htc_i_sy | exact Htc_o_ssy | exact Hy
                | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Htc_o_ssy | exact Htc_i_sy | exact HcL]
                | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
                    [ exact Htc_o_ssy | exact Htc_o_sy | exact Hy
                    | exact Hp0
                    | eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
                        [ exact Htc_o_sy | exact Htc_i_y | exact Hy
                        | exact HcR | exact HbR ] ] ] ]. }
        eapply ND_ImpE;
          [ apply (cl_parity_neq_succ_nd G2 D3 (TmVar 0) HD3 Hy)
          | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Hsy | exact Hy | exact Hsy_y] ].
      + (* S (S y) <= inr y -> S (S y) <= y -> S y <= y -> contradicts IH *)
        set (D3 := FmSub TyN1 (unfold_mu FN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)) :: D2).
        assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; [exact Hssy | apply T_Inr; [reflexivity | exact Hy]] | exact HD2]).
        assert (HS3 : muPV_nd G2 D3
          (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))
                 (FmOr FmBot (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0)))))
          by (apply ND_Ax; [exact HD3 | exact (Ax_S3_R Classical G2 TyN1 TyOne TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0) eq_refl Hssy Hy)]).
        eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD3 (or_introl eq_refl))) | |].
        * apply ND_Hyp; [exact Hctx2 | constructor; [apply WF_Bot; exact Hctx2 | exact HD3] | left; reflexivity].
        * set (D4 := FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0) :: D3).
          assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Sub; auto | exact HD3]).
          assert (Htr : muPV_nd G2 D4
            (FmImp (FmAnd (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 0))))
                          (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0)))
                   (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))))
            by (apply ND_Ax; [exact HD4 | exact (Ax_S5_Trans Classical G2 TyN1 TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 0))) (TmVar 0) Hsy Hssy Hy)]).
          assert (Hsy_sub_y : muPV_nd G2 D4 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)))
            by (eapply ND_ImpE; [exact Htr | apply ND_AndI; [apply cl_n_sub_succ_n_nd; [exact HD4 | exact Hsy] | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity]]]).
          assert (Hnsy4 : muPV_nd G2 D4 (FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))))
            by (eapply ND_WeakHyp; [exact HD4 | intros q Hq; right; right; exact Hq | exact Hnot_sy]).
          eapply ND_ImpE; [exact Hnsy4 | exact Hsy_sub_y]. }
  pose proof (ND_ImpE _ _ _ _ _ _ Hax Hstep) as Hall.
  pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical)
                G Delta TyN1 TyN1 n n phi Hn Hn Hall (cl_sub_refl_nd TyN1 G Delta n eq_refl HDel Hn)) as Hres.
  exact Hres.
Qed.

Local Lemma cl_not_in_sub_body_nd : forall F G Delta z,
  is_closed (TyMu F) = true ->
  Forall (wf_fm G) Delta ->
  has_type G z (unfold_mu F) ->
  muPV_nd G Delta (FmNot (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)).
Proof.
  intros F G Delta z HcMu HDel Hz.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  assert (Hinz : has_type G (TmIn F z) (TyMu F)) by (apply T_In; auto).
  assert (Hnz : has_type G (TmNorm z) TyN1) by (eapply T_Norm; exact Hz).
  assert (Hninz : has_type G (TmNorm (TmIn F z)) TyN1) by (eapply T_Norm; exact Hinz).
  apply ND_ImpI; [apply WF_Sub; auto |].
  set (D1 := FmSub (TyMu F) (unfold_mu F) (TmIn F z) z :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
  assert (Hmono : muPV_nd G D1
                    (FmImp (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)
                           (FmSub TyN1 TyN1 (TmNorm (TmIn F z)) (TmNorm z))))
    by (apply ND_Ax; [exact HD1 | exact (Ax_S5_NormMono Classical G (TyMu F) (unfold_mu F) (TmIn F z) z Hinz Hz)]).
  pose proof (ND_ImpE _ _ _ _ _ _ Hmono (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hn_sub.
  assert (HN2 : muPV_nd G D1 (FmEq TyN1 (TmNorm (TmIn F z)) (TmSucc (TmNorm z))))
    by (apply ND_Ax; [exact HD1 | exact (Ax_N2_In Classical G F z HcMu Hz)]).
  pose proof (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical) G D1 TyN1 TyN1 _ _ _ Hninz (has_type_Succ _ _ Hnz) Hnz HN2 Hn_sub) as Hsn_sub.
  eapply ND_ImpE; [apply cl_succ_not_sub_self_nd; [exact HD1 | exact Hnz] | exact Hsn_sub].
Qed.

Local Lemma cl_sub_out_implies_strict_nd : forall F G Delta y x,
  is_closed (TyMu F) = true ->
  Forall (wf_fm G) Delta ->
  has_type G y (TyMu F) ->
  has_type G x (TyMu F) ->
  muPV_nd G Delta (FmSub (TyMu F) (unfold_mu F) y (TmOut x)) ->
  muPV_nd G Delta (FmStrictSub (TyMu F) (TyMu F) y x).
Proof.
  intros F G Delta y x HcMu HDel Hy Hx Hsub_out.
  pose proof (has_type_wf_ctx _ _ _ Hy) as Hctx.
  assert (Hout : has_type G (TmOut x) (unfold_mu F)) by (apply T_Out; exact Hx).
  assert (Hio : has_type G (TmIn F (TmOut x)) (TyMu F)) by (apply T_In; auto).
  assert (Heta : muPV_nd G Delta (FmEq (TyMu F) (TmIn F (TmOut x)) x))
    by (apply ND_Ax; [exact HDel | exact (Ax_D4_Eta Classical G F x Hx)]).
  assert (HS4 : muPV_nd G Delta
    (FmIff (FmSub (TyMu F) (TyMu F) y (TmIn F (TmOut x)))
           (FmOr (FmEq (TyMu F) y (TmIn F (TmOut x)))
                 (FmSub (TyMu F) (unfold_mu F) y (TmOut x))))).
  { rewrite <- (FmGuardEq_same (TyMu F) (FmEq (TyMu F) y (TmIn F (TmOut x)))).
    apply ND_Ax; [exact HDel | exact (Ax_S4 Classical G (TyMu F) F y (TmOut x) HcMu Hy Hout)]. }
  rewrite FmStrictSub_same.
  apply ND_AndI.
  - pose proof (nd_iff_r _ _ _ _ _ _ HS4 (ND_OrI2 _ _ _ _ _ _ (WF_Eq _ _ _ _ Hy Hio) Hsub_out)) as Hy_io.
    eapply (nd_sub_eq_r Classical _ (muPV_axiom_wf Classical)); [exact Hy | exact Hio | exact Hx | exact Heta | exact Hy_io].
  - apply ND_ImpI; [apply WF_Eq; auto |].
    set (D1 := FmEq (TyMu F) y x :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    assert (Hy_io : muPV_nd G D1 (FmEq (TyMu F) y (TmIn F (TmOut x)))).
    { eapply (nd_eq_trans Classical _ (muPV_axiom_wf Classical));
        [ exact Hy | exact Hx | exact Hio
        | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
        | apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [apply WF_Eq; auto | eapply (nd_eq_sym Classical _ (muPV_axiom_wf Classical)); [exact Hio | exact Hx | exact Heta]] ]. }
    pose proof (nd_sub_eq_l Classical _ (muPV_axiom_wf Classical) G D1 (TyMu F) (unfold_mu F) y (TmIn F (TmOut x)) (TmOut x) Hy Hio Hout Hy_io
                  (nd_weaken1 Classical _ (muPV_axiom_wf Classical) _ _ _ _ (WF_Eq _ _ _ _ Hy Hx) Hsub_out)) as Hio_out.
    eapply ND_ImpE; [apply cl_not_in_sub_body_nd; [exact HcMu | exact HD1 | exact Hout] | exact Hio_out].
Qed.

Theorem subind_intuitionistic_in_muPV : forall G tau rho u phi,
  is_closed tau = true ->
  has_type G u rho ->
  wf_fm (tau :: G) phi ->
  is_Delta0 phi ->
  muPV_prv G (SubInd_fm Intuitionistic tau rho u phi).
Proof.
  intros G tau rho u phi Htau Hu Hphi HD0.
  destruct tau as [| | i | s1 s2 | s1 s2 | F];
    try (apply H_Ax, (Ax_SubInd Classical G _ rho u phi Htau Hu Hphi HD0)).
  apply cl_to_prv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hax : muPV_nd G [] (SubInd_fm Classical (TyMu F) rho u phi))
    by (apply ND_Ax; [constructor | exact (Ax_SubInd Classical G (TyMu F) rho u phi Htau Hu Hphi HD0)]).
  set (Prem := FmBForallSub (TyMu F) rho u
                 (FmImp (FmBForallSub (TyMu F) (unfold_mu F) (TmOut (TmVar 0)) (fm_ren (up_ren S) phi)) phi)).
  assert (Hphi2 : wf_fm (TyMu F :: TyMu F :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyMu F :: G) (TyMu F :: TyMu F :: G) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  assert (HwPrem : wf_fm G Prem).
  { eapply wf_fm_BForallSub; [exact Htau | exact Hu |].
    apply WF_Imp; [| exact Hphi].
    eapply wf_fm_BForallSub;
      [exact Htau | apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hphi2]. }
  apply ND_ImpI; [exact HwPrem |].
  eapply ND_ImpE; [apply (nd_weaken1 Classical _ (muPV_axiom_wf Classical)); [exact HwPrem | exact Hax] |].
  apply (nd_bforall_sub_intro Classical _ (muPV_axiom_wf Classical));
    [exact Htau | exact Hu | constructor; [exact HwPrem | constructor] |].
  set (G1 := TyMu F :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hx : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F)) by (apply T_Out; exact Hx).
  assert (HwIH_st : wf_fm G1 (ind_hyp_ante Classical (TyMu F) phi))
    by (simpl; eapply wf_fm_BForallStrictSub; [exact Htau | exact Hx | exact Hphi2]).
  apply ND_ImpI; [exact HwIH_st |].
  set (D1 := ind_hyp_ante Classical (TyMu F) phi
             :: FmSub (TyMu F) rho (TmVar 0) (tm_shift u)
             :: [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (constructor; [exact HwIH_st | constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] | constructor; [apply wf_fm_weaken; auto | constructor]]]).
  assert (HPrem1 : muPV_nd G1 D1 (fm_shift Prem))
    by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]).
  unfold Prem, fm_shift in HPrem1; rewrite fm_ren_BForallSub in HPrem1.
  pose proof (nd_bforall_sub_elim Classical _ (muPV_axiom_wf Classical)
                G1 D1 (TyMu F) rho (TmVar 0) (tm_shift u) _
                Hx (has_type_weaken _ _ _ _ Htau Hu) HPrem1
                (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl)))) as Hstep_x.
  assert (Hstep_x_eq :
    fm_subst0 (TmVar 0)
      (fm_ren (up_ren S)
        (FmImp (FmBForallSub (TyMu F) (unfold_mu F) (TmOut (TmVar 0)) (fm_ren (up_ren S) phi)) phi)) =
    FmImp (FmBForallSub (TyMu F) (unfold_mu F) (TmOut (TmVar 0)) (fm_ren (up_ren S) phi)) phi).
  { unfold fm_subst0; rewrite fm_subst_ren.
    transitivity (fm_subst TmVar
      (FmImp (FmBForallSub (TyMu F) (unfold_mu F) (TmOut (TmVar 0)) (fm_ren (up_ren S) phi)) phi));
      [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
  rewrite Hstep_x_eq in Hstep_x.
  eapply ND_ImpE; [exact Hstep_x |].
  apply (nd_bforall_sub_intro Classical _ (muPV_axiom_wf Classical));
    [exact Htau | exact Hout | exact HD1 |].
  set (G2 := TyMu F :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
  assert (Hy : has_type G2 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hx2 : has_type G2 (TmVar 1) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
  set (D2 := FmSub (TyMu F) (unfold_mu F) (TmVar 0) (TmOut (TmVar 1)) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply WF_Sub; [exact Hy | apply T_Out; exact Hx2] | apply Forall_map_fm_shift; auto]).
  pose proof (cl_sub_out_implies_strict_nd F G2 D2 (TmVar 0) (TmVar 1) Htau HD2 Hy Hx2
                (ND_Hyp Classical (muPV_axiom Classical) _ _ _ Hctx2 HD2 (or_introl eq_refl))) as Hy_strict.
  assert (HIH2 : muPV_nd G2 D2 (fm_shift (ind_hyp_ante Classical (TyMu F) phi)))
    by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
  simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallStrictSub in HIH2; simpl tm_ren in HIH2.
  pose proof (nd_bforall_strict_elim Classical _ (muPV_axiom_wf Classical)
                G2 D2 (TyMu F) (TyMu F) (TmVar 0) (TmVar 1) _
                Hy Hx2 HIH2 Hy_strict) as Hres.
  unfold fm_subst0 in Hres; rewrite fm_ren_comp, fm_subst_ren in Hres.
  replace (fm_subst (fun x : nat => scons (TmVar 0) TmVar (up_ren S (up_ren S x))) phi)
    with (fm_ren (up_ren S) phi) in Hres; [exact Hres |].
  rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity.
Qed.

(** Every theorem of [\mu\mathsf{IPV}] is provable in classical [\mu\mathsf{PV}]. *)
Theorem muIPV_to_muPV : forall G phi,
  muIPV_prv G phi ->
  muPV_prv G phi.
Proof.
  intros G phi; apply hilbert_ax_admissible; [left; reflexivity |].
  intros G0 psi Hax; destruct Hax.
  - apply H_Ax; eapply Ax_D1_Zero; eassumption.
  - apply H_Ax; eapply Ax_D1_One; eassumption.
  - apply H_Ax; eapply Ax_D2_Fst; eassumption.
  - apply H_Ax; eapply Ax_D2_Snd; eassumption.
  - apply H_Ax; eapply Ax_D2_Eta; eassumption.
  - apply H_Ax; eapply Ax_D3_BetaL; eassumption.
  - apply H_Ax; eapply Ax_D3_BetaR; eassumption.
  - apply H_Ax; eapply Ax_D3_Disj; eassumption.
  - apply H_Ax; eapply Ax_D3_Exhaust; eassumption.
  - apply H_Ax; eapply Ax_D4_Beta; eassumption.
  - apply H_Ax; eapply Ax_D4_Eta; eassumption.
  - apply H_Ax; apply Ax_D5_Var with (alphas := alphas) (betas := betas) (alpha_i := alpha_i) (s_i := s_i); assumption.
  - apply H_Ax; apply Ax_D5_One with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_Prod with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_SumL with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_SumR with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; apply Ax_D5_Mu with (alphas := alphas) (betas := betas); assumption.
  - apply H_Ax; eapply Ax_S1; eassumption.
  - apply H_Ax; eapply Ax_S2; eassumption.
  - apply H_Ax; eapply Ax_S3_L; eassumption.
  - apply H_Ax; eapply Ax_S3_R; eassumption.
  - apply H_Ax; eapply Ax_S4; eassumption.
  - apply H_Ax; eapply Ax_S5_Trans; eassumption.
  - apply H_Ax; eapply Ax_S5_NormMono; eassumption.
  - apply H_Ax; eapply Ax_N1_AddZero; eassumption.
  - apply H_Ax; eapply Ax_N1_AddSucc; eassumption.
  - apply H_Ax; eapply Ax_N1_MulZero; eassumption.
  - apply H_Ax; eapply Ax_N1_MulSucc; eassumption.
  - apply H_Ax; eapply Ax_N2_Unit; eassumption.
  - apply H_Ax; eapply Ax_N2_Pair; eassumption.
  - apply H_Ax; eapply Ax_N2_Inl; eassumption.
  - apply H_Ax; eapply Ax_N2_Inr; eassumption.
  - apply H_Ax; eapply Ax_N2_In; eassumption.
  - apply H_Ax; apply Ax_I1 with (tau := tau); assumption.
  - apply subind_intuitionistic_in_muPV; assumption.
Qed.

(** Theorem 5.2 (Final Consequence):
    For every [\varphi \in \Delta^{\sqsubset}_0] (and hence every universal [\forall \Delta^{\sqsubset}_0]-formula),
    [\mu\mathsf{PV} \vdash \varphi \iff \mu\mathsf{IPV} \vdash \varphi]. *)
Theorem thm_5_2_muPV_iff_muIPV_Delta0 : forall G phi,
  is_Delta0 phi ->
  (muPV_prv G phi <-> muIPV_prv G phi).
Proof.
  intros G phi HD0; split.
  - apply thm_5_2_muPV_to_muIPV_Delta0; exact HD0.
  - apply muIPV_to_muPV.
Qed.
