(** * MuPV.BasicTheory: Object-Level Theorems Inside Intuitionistic [\mu\mathsf{IPV}]
    Mechanizes Section 3.3 and Remark 2.5 of the manuscript entirely inside
    the deep-embedded intuitionistic proof system [\mu\mathsf{IPV}] (zero Rocq axioms):
    - Reusable Natural Deduction combinators for [\mathsf{ND}^{\mathrm{i}}_\mu]
    - Proposition 3.7(a): Universal substructure reflexivity [\forall x^\sigma.\, x \sqsubseteq_{\sigma,\sigma} x]
      and tally order laws on [\mathsf{N}_1]
    - Remark 2.5: Uninhabited fixed point [E := \mu X.\,X], [u : E \vdash_{\mu\mathsf{IPV}} \bot],
      and mutual term isomorphism [0 \cong \mu X.\,X]
    - Proposition 3.7(b): Negation-free characterization of [\sqsubset] on [\mu]-types
      and derivability of classical [\Delta^{\sqsubset}_0-\mathsf{IND}] inside [\mu\mathsf{IPV}]
    - Proposition 3.7(c): Global Cobham Unfolding Principle in [\mu\mathsf{IPV}]
    - Lemma 3.8(a)-(d): Unbounded well-founded structural induction, parametric list
      induction on [\tau^*], binary tree induction on [T], and nested Rose-tree induction
    - Proposition 3.9: Sharpness of [\Delta^{\sqsubset}_0-\mathsf{IND}] — constructive totality of
      exponential-length words in [\mu\mathsf{IPV} + \Sigma_1(\Delta^{\sqsubset}_0)\text{-}\sqsubseteq\text{-}\mathsf{IND}]
      and impossibility of [\mu\mathsf{PV}]-term witnessing in [\mathfrak{M}]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems.

(** ** Basic Context and Type Unfolding Helpers *)

Lemma wf_ctx_cons : forall sigma G,
  is_closed sigma = true ->
  wf_ctx G = true ->
  wf_ctx (sigma :: G) = true.
Proof.
  intros sigma G Hsig Hctx.
  unfold wf_ctx in *; simpl; rewrite Hsig, Hctx; reflexivity.
Qed.

Lemma ty_ren_closed : forall s xi,
  is_closed s = true ->
  ty_ren xi s = s.
Proof.
  intros s xi Hc.
  transitivity (ty_ren (fun i => i) s); [| apply ty_ren_id].
  apply (ty_ren_ext_wf s 0 xi (fun i => i) Hc).
  intros i Hi; lia.
Qed.

Lemma ty_shift_closed : forall s,
  is_closed s = true ->
  ty_shift s = s.
Proof.
  intros s Hc; apply ty_ren_closed; exact Hc.
Qed.

Lemma tm_ren_as_subst : forall t xi,
  tm_ren xi t = tm_subst (fun x => TmVar (xi x)) t.
Proof.
  intros t xi.
  transitivity (tm_subst TmVar (tm_ren xi t));
    [symmetry; apply tm_subst_id | apply tm_subst_ren].
Qed.

Lemma unfold_mu_FList : forall tau,
  unfold_mu (FList tau) = TySum TyOne (TyProd tau (TyList tau)).
Proof.
  intro tau. unfold unfold_mu, ty_subst0, FList, ty_shift; simpl.
  rewrite ty_subst_ren; simpl; rewrite ty_subst_id; reflexivity.
Qed.

Definition FPureTree : ty := TySum TyOne (TyProd (TyVar 0) (TyVar 0)).

Definition TmLeaf : tm :=
  TmIn FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) TmUnit).

Definition TmNode (l r : tm) : tm :=
  TmIn FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmPair l r)).

Definition FRose (alpha : ty) : ty :=
  TyProd (ty_shift alpha) (TyList (TyVar 0)).

Definition TmRoseNode (alpha : ty) (a ell : tm) : tm :=
  TmIn (FRose alpha) (TmPair a ell).

Lemma unfold_mu_FRose : forall alpha,
  unfold_mu (FRose alpha) = TyProd alpha (TyList (TyRose alpha)).
Proof.
  intro alpha.
  unfold unfold_mu, ty_subst0, FRose, TyList, TyRose, ty_shift; simpl.
  rewrite ty_subst_ren; simpl; rewrite ty_subst_id; reflexivity.
Qed.

Lemma FmGuardEq_same : forall sigma phi,
  FmGuardEq sigma sigma phi = phi.
Proof.
  intros sigma phi; unfold FmGuardEq; rewrite ty_eqb_refl; reflexivity.
Qed.

Lemma FmGuardEq_diff : forall sigma tau phi,
  sigma <> tau ->
  FmGuardEq sigma tau phi = FmBot.
Proof.
  intros sigma tau phi Hneq; unfold FmGuardEq.
  destruct (ty_eqb sigma tau) eqn:E; [| reflexivity].
  apply ty_eqb_eq in E; exfalso; apply Hneq, E.
Qed.

Lemma FmStrictSub_same : forall sigma s t,
  FmStrictSub sigma sigma s t =
  FmAnd (FmSub sigma sigma s t) (FmNot (FmEq sigma s t)).
Proof.
  intros sigma s t; unfold FmStrictSub; rewrite ty_eqb_refl; reflexivity.
Qed.

Lemma is_closed_Prod : forall a b,
  is_closed a = true ->
  is_closed b = true ->
  is_closed (TyProd a b) = true.
Proof.
  intros a b Ha Hb; unfold is_closed in *; cbn [wf_ty]; apply andb_true_iff; auto.
Qed.

Lemma is_closed_Sum : forall a b,
  is_closed a = true ->
  is_closed b = true ->
  is_closed (TySum a b) = true.
Proof.
  intros a b Ha Hb; unfold is_closed in *; cbn [wf_ty]; apply andb_true_iff; auto.
Qed.

Lemma has_type_Nil : forall G tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  has_type G (TmNil tau) (TyList tau).
Proof.
  intros G tau Htau Hctx.
  unfold TmNil; change (TyList tau) with (TyMu (FList tau)).
  apply T_In; [apply is_closed_TyList; exact Htau |].
  rewrite unfold_mu_FList.
  apply T_Inl; [apply is_closed_Prod; [exact Htau | apply is_closed_TyList; exact Htau] |].
  apply T_Unit; exact Hctx.
Qed.

Lemma has_type_Cons : forall G tau hd tl,
  has_type G hd tau ->
  has_type G tl (TyList tau) ->
  has_type G (TmCons tau hd tl) (TyList tau).
Proof.
  intros G tau hd tl Hhd Htl.
  pose proof (has_type_closed _ _ _ Hhd) as Htau.
  unfold TmCons; change (TyList tau) with (TyMu (FList tau)) at 2.
  apply T_In; [apply is_closed_TyList; exact Htau |].
  rewrite unfold_mu_FList.
  apply T_Inr; [reflexivity | apply T_Pair; auto].
Qed.

Lemma has_type_Leaf : forall G,
  wf_ctx G = true ->
  has_type G TmLeaf TyPureTree.
Proof.
  intros G Hctx.
  unfold TmLeaf; change TyPureTree with (TyMu FPureTree) at 3.
  apply T_In; [reflexivity |].
  apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Lemma has_type_Node : forall G l r,
  has_type G l TyPureTree ->
  has_type G r TyPureTree ->
  has_type G (TmNode l r) TyPureTree.
Proof.
  intros G l r Hl Hr.
  unfold TmNode; change TyPureTree with (TyMu FPureTree) at 3.
  apply T_In; [reflexivity |].
  apply T_Inr; [reflexivity | apply T_Pair; auto].
Qed.

Lemma has_type_RoseNode : forall G alpha a ell,
  has_type G a alpha ->
  has_type G ell (TyList (TyRose alpha)) ->
  has_type G (TmRoseNode alpha a ell) (TyRose alpha).
Proof.
  intros G alpha a ell Ha Hell.
  pose proof (has_type_closed _ _ _ Ha) as Halp.
  unfold TmRoseNode; change (TyRose alpha) with (TyMu (FRose alpha)).
  apply T_In; [apply is_closed_TyRose; exact Halp |].
  rewrite unfold_mu_FRose.
  apply T_Pair; [exact Ha | exact Hell].
Qed.

(** ** Reusable Natural Deduction Combinators *)

Section NDCombinators.
  Variable m : mode.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.

  Lemma nd_hyp0 : forall G Delta phi,
    wf_ctx G = true ->
    wf_fm G phi ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax G (phi :: Delta) phi.
  Proof.
    intros G Delta phi Hctx Hphi HDel.
    apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
  Qed.

  Lemma nd_hyp1 : forall G Delta p0 phi,
    wf_ctx G = true ->
    wf_fm G p0 ->
    wf_fm G phi ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax G (p0 :: phi :: Delta) phi.
  Proof.
    intros G Delta p0 phi Hctx Hp0 Hphi HDel.
    apply ND_Hyp; [exact Hctx | constructor; [exact Hp0 | constructor; auto] | right; left; reflexivity].
  Qed.

  Lemma nd_weaken1 : forall G Delta chi phi,
    wf_fm G chi ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G (chi :: Delta) phi.
  Proof.
    intros G Delta chi phi Hchi Hprv.
    destruct (nd_wf m Ax G Delta phi HAx_wf Hprv) as [_ [HDel _]].
    eapply ND_WeakHyp; [constructor; [exact Hchi | exact HDel] | | exact Hprv].
    intros p Hp; right; exact Hp.
  Qed.

  Lemma nd_from_nil : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    nd_prv m Ax G [] phi ->
    nd_prv m Ax G Delta phi.
  Proof.
    pose proof HAx_wf as _.
    intros G Delta phi HDel Hprv.
    apply ND_WeakHyp with (Delta1 := []); [exact HDel | intros _ [] | exact Hprv].
  Qed.

  Lemma nd_cut : forall G Delta phi psi,
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G (phi :: Delta) psi ->
    nd_prv m Ax G Delta psi.
  Proof.
    intros G Delta phi psi Hphi Hpsi.
    destruct (nd_wf m Ax G Delta phi HAx_wf Hphi) as [_ [_ Hwphi]].
    eapply ND_ImpE; [apply ND_ImpI; [exact Hwphi | exact Hpsi] | exact Hphi].
  Qed.

  Lemma nd_not_intro : forall G Delta phi,
    wf_fm G phi ->
    nd_prv m Ax G (phi :: Delta) FmBot ->
    nd_prv m Ax G Delta (FmNot phi).
  Proof.
    intros G Delta phi Hphi Hbot.
    apply ND_ImpI; [exact Hphi | exact Hbot].
  Qed.

  Lemma nd_not_elim : forall G Delta phi,
    nd_prv m Ax G Delta (FmNot phi) ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G Delta FmBot.
  Proof.
    intros G Delta phi Hn Hp.
    eapply ND_ImpE; [exact Hn | exact Hp].
  Qed.

  Lemma nd_iff_l : forall G Delta phi psi,
    nd_prv m Ax G Delta (FmIff phi psi) ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G Delta psi.
  Proof.
    intros G Delta phi psi Hiff Hp.
    eapply ND_ImpE; [eapply ND_AndE1; exact Hiff | exact Hp].
  Qed.

  Lemma nd_iff_r : forall G Delta phi psi,
    nd_prv m Ax G Delta (FmIff phi psi) ->
    nd_prv m Ax G Delta psi ->
    nd_prv m Ax G Delta phi.
  Proof.
    intros G Delta phi psi Hiff Hq.
    eapply ND_ImpE; [eapply ND_AndE2; exact Hiff | exact Hq].
  Qed.

  Lemma nd_iff_intro : forall G Delta phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    nd_prv m Ax G (phi :: Delta) psi ->
    nd_prv m Ax G (psi :: Delta) phi ->
    nd_prv m Ax G Delta (FmIff phi psi).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta phi psi Hphi Hpsi H1 H2.
    apply ND_AndI; apply ND_ImpI; auto.
  Qed.

  Lemma tm_subst_scons_shift : forall arg t,
    tm_subst (scons arg TmVar) (tm_shift t) = t.
  Proof.
    exact tm_subst0_shift.
  Qed.

  Lemma nd_eq_sym : forall G Delta sigma s t,
    has_type G s sigma ->
    has_type G t sigma ->
    nd_prv m Ax G Delta (FmEq sigma s t) ->
    nd_prv m Ax G Delta (FmEq sigma t s).
  Proof.
    intros G Delta sigma s t Hs Ht Heq.
    destruct (nd_wf m Ax _ _ _ HAx_wf Heq) as [Hctx [HDel _]].
    pose proof (has_type_closed _ _ _ Hs) as Hsig.
    set (P := FmEq sigma (TmVar 0) (tm_shift s)).
    assert (HwP : wf_fm (sigma :: G) P).
    { apply WF_Eq.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
      - apply has_type_weaken; auto. }
    assert (Hsub_s : fm_subst0 s P = FmEq sigma s s)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    assert (Hsub_t : fm_subst0 t P = FmEq sigma t s)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_t.
    eapply ND_EqE; [exact HwP | exact Heq |].
    rewrite Hsub_s; apply ND_EqI; auto.
  Qed.

  Lemma nd_eq_trans : forall G Delta sigma r s t,
    has_type G r sigma ->
    has_type G s sigma ->
    has_type G t sigma ->
    nd_prv m Ax G Delta (FmEq sigma r s) ->
    nd_prv m Ax G Delta (FmEq sigma s t) ->
    nd_prv m Ax G Delta (FmEq sigma r t).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma r s t Hr Hs Ht Hrs Hst.
    pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
    pose proof (has_type_closed _ _ _ Hr) as Hsig.
    set (P := FmEq sigma (tm_shift r) (TmVar 0)).
    assert (HwP : wf_fm (sigma :: G) P).
    { apply WF_Eq.
      - apply has_type_weaken; auto.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity]. }
    assert (Hsub_s : fm_subst0 s P = FmEq sigma r s)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    assert (Hsub_t : fm_subst0 t P = FmEq sigma r t)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_t.
    eapply ND_EqE; [exact HwP | exact Hst |].
    rewrite Hsub_s; exact Hrs.
  Qed.

  Lemma nd_eq_cong : forall G Delta sigma tau f s t,
    has_type (sigma :: G) f tau ->
    has_type G s sigma ->
    has_type G t sigma ->
    nd_prv m Ax G Delta (FmEq sigma s t) ->
    nd_prv m Ax G Delta (FmEq tau (tm_subst0 s f) (tm_subst0 t f)).
  Proof.
    intros G Delta sigma tau f s t Hf Hs Ht Heq.
    destruct (nd_wf m Ax _ _ _ HAx_wf Heq) as [_ [HDel _]].
    pose proof (has_type_closed _ _ _ Hs) as Hsig.
    pose proof (has_type_subst0_tm G sigma s f tau Hf Hs) as Hfs.
    set (P := FmEq tau (tm_shift (tm_subst0 s f)) f).
    assert (HwP : wf_fm (sigma :: G) P)
      by (apply WF_Eq; [apply has_type_weaken; auto | exact Hf]).
    assert (Hsub_s : fm_subst0 s P = FmEq tau (tm_subst0 s f) (tm_subst0 s f))
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    assert (Hsub_t : fm_subst0 t P = FmEq tau (tm_subst0 s f) (tm_subst0 t f))
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_t.
    eapply ND_EqE; [exact HwP | exact Heq |].
    rewrite Hsub_s; apply ND_EqI; auto.
  Qed.

  Lemma nd_sub_eq_l : forall G Delta sigma tau s1 s2 t,
    has_type G s1 sigma ->
    has_type G s2 sigma ->
    has_type G t tau ->
    nd_prv m Ax G Delta (FmEq sigma s1 s2) ->
    nd_prv m Ax G Delta (FmSub sigma tau s1 t) ->
    nd_prv m Ax G Delta (FmSub sigma tau s2 t).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau s1 s2 t Hs1 Hs2 Ht Heq Hsub.
    pose proof (has_type_wf_ctx _ _ _ Hs1) as Hctx.
    pose proof (has_type_closed _ _ _ Hs1) as Hsig.
    set (P := FmSub sigma tau (TmVar 0) (tm_shift t)).
    assert (HwP : wf_fm (sigma :: G) P).
    { apply WF_Sub.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
      - apply has_type_weaken; auto. }
    assert (Hsub1 : fm_subst0 s1 P = FmSub sigma tau s1 t)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    assert (Hsub2 : fm_subst0 s2 P = FmSub sigma tau s2 t)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub2.
    eapply ND_EqE; [exact HwP | exact Heq |].
    rewrite Hsub1; exact Hsub.
  Qed.

  Lemma nd_sub_eq_r : forall G Delta sigma tau s t1 t2,
    has_type G s sigma ->
    has_type G t1 tau ->
    has_type G t2 tau ->
    nd_prv m Ax G Delta (FmEq tau t1 t2) ->
    nd_prv m Ax G Delta (FmSub sigma tau s t1) ->
    nd_prv m Ax G Delta (FmSub sigma tau s t2).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau s t1 t2 Hs Ht1 Ht2 Heq Hsub.
    pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
    pose proof (has_type_closed _ _ _ Ht1) as Htau.
    set (P := FmSub sigma tau (tm_shift s) (TmVar 0)).
    assert (HwP : wf_fm (tau :: G) P).
    { apply WF_Sub.
      - apply has_type_weaken; auto.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity]. }
    assert (Hsub1 : fm_subst0 t1 P = FmSub sigma tau s t1)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    assert (Hsub2 : fm_subst0 t2 P = FmSub sigma tau s t2)
      by (unfold P, fm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub2.
    eapply ND_EqE; [exact HwP | exact Heq |].
    rewrite Hsub1; exact Hsub.
  Qed.

  Lemma nd_bforall_sub_intro : forall G Delta sigma tau t phi,
    is_closed sigma = true ->
    has_type G t tau ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax (sigma :: G) (FmSub sigma tau (TmVar 0) (tm_shift t) :: map fm_shift Delta) phi ->
    nd_prv m Ax G Delta (FmBForallSub sigma tau t phi).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau t phi Hsig Ht HDel Hbody.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    apply ND_ForallI; [exact Hsig | exact Hctx | exact HDel |].
    apply ND_ImpI.
    - apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto].
    - exact Hbody.
  Qed.

  Lemma nd_bforall_sub_elim : forall G Delta sigma tau s t phi,
    has_type G s sigma ->
    has_type G t tau ->
    nd_prv m Ax G Delta (FmBForallSub sigma tau t phi) ->
    nd_prv m Ax G Delta (FmSub sigma tau s t) ->
    nd_prv m Ax G Delta (fm_subst0 s phi).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau s t phi Hs Ht Hall Hsub.
    pose proof (ND_ForallE m Ax G Delta sigma _ s Hs Hall) as Hinst.
    unfold fm_subst0 in Hinst at 1; simpl in Hinst.
    change (tm_subst (scons s TmVar) (tm_shift t)) with (tm_subst0 s (tm_shift t)) in Hinst.
    rewrite tm_subst0_shift in Hinst.
    eapply ND_ImpE; [exact Hinst | exact Hsub].
  Qed.

  Lemma nd_bforall_strict_intro : forall G Delta sigma tau t phi,
    is_closed sigma = true ->
    has_type G t tau ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax (sigma :: G) (FmStrictSub sigma tau (TmVar 0) (tm_shift t) :: map fm_shift Delta) phi ->
    nd_prv m Ax G Delta (FmBForallStrictSub sigma tau t phi).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau t phi Hsig Ht HDel Hbody.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    apply ND_ForallI; [exact Hsig | exact Hctx | exact HDel |].
    apply ND_ImpI.
    - apply wf_fm_StrictSub;
        [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto].
    - exact Hbody.
  Qed.

  Lemma nd_bforall_strict_elim : forall G Delta sigma tau s t phi,
    has_type G s sigma ->
    has_type G t tau ->
    nd_prv m Ax G Delta (FmBForallStrictSub sigma tau t phi) ->
    nd_prv m Ax G Delta (FmStrictSub sigma tau s t) ->
    nd_prv m Ax G Delta (fm_subst0 s phi).
  Proof.
    pose proof HAx_wf as _.
    intros G Delta sigma tau s t phi Hs Ht Hall Hsub.
    pose proof (ND_ForallE m Ax G Delta sigma _ s Hs Hall) as Hinst.
    unfold fm_subst0 in Hinst at 1; simpl in Hinst.
    rewrite fm_subst_StrictSub in Hinst; simpl in Hinst.
    change (tm_subst (scons s TmVar) (tm_shift t)) with (tm_subst0 s (tm_shift t)) in Hinst.
    rewrite tm_subst0_shift in Hinst.
    eapply ND_ImpE; [exact Hinst | exact Hsub].
  Qed.

  Lemma nd_bexists_sub_elim : forall G Delta sigma tau t phi psi,
    wf_fm G psi ->
    has_type G t tau ->
    nd_prv m Ax G Delta (FmBExistsSub sigma tau t phi) ->
    nd_prv m Ax (sigma :: G)
      (FmSub sigma tau (TmVar 0) (tm_shift t) :: phi :: map fm_shift Delta)
      (fm_shift psi) ->
    nd_prv m Ax G Delta psi.
  Proof.
    intros G Delta sigma tau t phi psi Hpsi Ht Hex Hbody.
    destruct (nd_wf m Ax _ _ _ HAx_wf Hex) as [Hctx [HDel Hwex]].
    destruct (wf_fm_exists_inv _ _ _ Hwex) as [Hsig Hwand].
    destruct (wf_fm_and_inv _ _ _ Hwand) as [Hwsub Hwphi].
    eapply ND_ExistsE; [exact Hpsi | exact Hex |].
    assert (Hctx1 : wf_ctx (sigma :: G) = true) by (apply wf_ctx_cons; auto).
    assert (HDel1 : Forall (wf_fm (sigma :: G)) (map fm_shift Delta))
      by (apply Forall_map_fm_shift; auto).
    assert (Hhyp : nd_prv m Ax (sigma :: G) (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi :: map fm_shift Delta)
                     (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi))
      by (apply nd_hyp0; auto).
    eapply nd_cut; [eapply ND_AndE2; exact Hhyp |].
    eapply nd_cut; [apply nd_weaken1; [exact Hwphi | eapply ND_AndE1; exact Hhyp] |].
    eapply ND_WeakHyp; [| | exact Hbody].
    - constructor; [exact Hwsub | constructor; [exact Hwphi | constructor; [exact Hwand | exact HDel1]]].
    - intros p [-> | [-> | Hp]]; [left; reflexivity | right; left; reflexivity | right; right; right; exact Hp].
  Qed.

End NDCombinators.

(** Equivalence wrappers for [\mu\mathsf{IPV}] *)

Lemma ipv_to_prv : forall G phi,
  muIPV_nd G [] phi -> muIPV_prv G phi.
Proof.
  intros G phi Hnd.
  apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic (muPV_axiom Intuitionistic)
                  (muPV_axiom_wf Intuitionistic) G phi)); exact Hnd.
Qed.

Lemma prv_to_ipv : forall G Delta phi,
  Forall (wf_fm G) Delta ->
  muIPV_prv G phi ->
  muIPV_nd G Delta phi.
Proof.
  intros G Delta phi HDel Hprv.
  apply (nd_from_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) G Delta phi HDel).
  apply (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic (muPV_axiom Intuitionistic)
                  (muPV_axiom_wf Intuitionistic) G phi)); exact Hprv.
Qed.

Lemma ipv_weaken1 : forall G Delta chi phi,
  wf_fm G chi ->
  muIPV_nd G Delta phi ->
  muIPV_nd G (chi :: Delta) phi.
Proof.
  exact (nd_weaken1 Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic)).
Qed.

(** ** Proposition 3.7(a)(1) & Remark 2.5: Universal Reflexivity and [0 \cong \mu X.\,X] *)

(** Universal substructure reflexivity for any closed sort [\sigma] and any
    derivations over an axiom set extending [\mu\mathsf{PV}]'s intuitionistic axioms. *)
Lemma sub_refl_gen_nd : forall Ax sigma G Delta t,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom Intuitionistic G0 psi -> Ax G0 psi) ->
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G t sigma ->
  nd_prv Intuitionistic Ax G Delta (FmSub sigma sigma t t).
Proof.
  intros Ax sigma G Delta t HAx_wf Hbase Hsig HDel Ht.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
  destruct sigma as [| | i | s1 s2 | s1 s2 | F].
  - (* TyZero: (D1) gives \bot, ex falso gives t \sqsubseteq t *)
    apply ND_BotE; [apply WF_Sub; auto |].
    apply ND_Ax; [exact HDel | apply Hbase, (Ax_D1_Zero Intuitionistic G t Ht)].
  - (* TyOne: (D1) t = \bullet + (S1) *)
    assert (Heq : nd_prv Intuitionistic Ax G Delta (FmEq TyOne t TmUnit))
      by (apply ND_Ax; [exact HDel | apply Hbase, (Ax_D1_One Intuitionistic G t Ht)]).
    assert (HS1 : nd_prv Intuitionistic Ax G Delta
                    (FmIff (FmSub TyOne TyOne t TmUnit) (FmEq TyOne t TmUnit))).
    { rewrite <- (FmGuardEq_same TyOne (FmEq TyOne t TmUnit)).
      apply ND_Ax; [exact HDel | apply Hbase, (Ax_S1 Intuitionistic G TyOne t Ht)]. }
    assert (Hsub : nd_prv Intuitionistic Ax G Delta (FmSub TyOne TyOne t TmUnit))
      by (eapply (nd_iff_r _ _ _ _ _ _ HS1); exact Heq).
    eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf G Delta TyOne TyOne t TmUnit t Ht);
      [apply T_Unit; exact Hctx | exact Ht | | exact Hsub].
    eapply (nd_eq_sym Intuitionistic Ax HAx_wf); [exact Ht | apply T_Unit; exact Hctx | exact Heq].
  - (* TyVar i: impossible since sigma is closed *)
    unfold is_closed in Hsig; simpl in Hsig; discriminate.
  - (* TySum s1 s2: (D3) bounded exhaustion + (S3) *)
    unfold is_closed in Hsig; simpl in Hsig.
    apply andb_true_iff in Hsig as [Hs1 Hs2].
    assert (Hexh : nd_prv Intuitionistic Ax G Delta
                     (FmOr
                       (FmBExistsSub s1 (TySum s1 s2) t
                         (FmEq (TySum s1 s2) (tm_shift t) (TmInl s1 s2 (TmVar 0))))
                       (FmBExistsSub s2 (TySum s1 s2) t
                         (FmEq (TySum s1 s2) (tm_shift t) (TmInr s1 s2 (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply Hbase, (Ax_D3_Exhaust Intuitionistic G s1 s2 t Ht)]).
    destruct (nd_wf _ _ _ _ _ HAx_wf Hexh) as [_ [_ Hwor]].
    destruct (wf_fm_or_inv _ _ _ Hwor) as [Hwl Hwr].
    eapply ND_OrE; [exact Hexh | |].
    + eapply (nd_bexists_sub_elim Intuitionistic Ax HAx_wf G _ s1 (TySum s1 s2) t
                (FmEq (TySum s1 s2) (tm_shift t) (TmInl s1 s2 (TmVar 0)))
                (FmSub (TySum s1 s2) (TySum s1 s2) t t));
        [apply WF_Sub; auto | exact Ht | apply nd_hyp0; auto |].
      simpl fm_shift.
      set (G1 := s1 :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub s1 (TySum s1 s2) (TmVar 0) (tm_shift t)
                 :: FmEq (TySum s1 s2) (tm_shift t) (TmInl s1 s2 (TmVar 0))
                 :: map fm_shift (FmBExistsSub s1 (TySum s1 s2) t
                      (FmEq (TySum s1 s2) (tm_shift t) (TmInl s1 s2 (TmVar 0))) :: Delta)).
      assert (Hts : has_type G1 (tm_shift t) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (Hv0 : has_type G1 (TmVar 0) s1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hinl : has_type G1 (TmInl s1 s2 (TmVar 0)) (TySum s1 s2)) by (apply T_Inl; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; auto |].
        apply Forall_map_fm_shift; [exact Hs1 | constructor; auto]. }
      assert (Heq : nd_prv Intuitionistic Ax G1 D1 (FmEq (TySum s1 s2) (tm_shift t) (TmInl s1 s2 (TmVar 0))))
        by (unfold D1; apply nd_hyp1; [exact Hctx1 | apply WF_Sub; auto | apply WF_Eq; auto | apply Forall_map_fm_shift; [exact Hs1 | constructor; auto]]).
      assert (Heq_sym : nd_prv Intuitionistic Ax G1 D1 (FmEq (TySum s1 s2) (TmInl s1 s2 (TmVar 0)) (tm_shift t)))
        by (eapply (nd_eq_sym Intuitionistic Ax HAx_wf); eauto).
      assert (HS3 : nd_prv Intuitionistic Ax G1 D1
                      (FmIff (FmSub (TySum s1 s2) (TySum s1 s2) (TmInl s1 s2 (TmVar 0)) (TmInl s1 s2 (TmVar 0)))
                             (FmOr (FmEq (TySum s1 s2) (TmInl s1 s2 (TmVar 0)) (TmInl s1 s2 (TmVar 0)))
                                   (FmSub (TySum s1 s2) s1 (TmInl s1 s2 (TmVar 0)) (TmVar 0))))).
      { rewrite <- (FmGuardEq_same (TySum s1 s2) (FmEq (TySum s1 s2) (TmInl s1 s2 (TmVar 0)) (TmInl s1 s2 (TmVar 0)))).
        apply ND_Ax; [exact HD1 | apply Hbase, (Ax_S3_L Intuitionistic G1 (TySum s1 s2) s1 s2 (TmInl s1 s2 (TmVar 0)) (TmVar 0) Hs2 Hinl Hv0)]. }
      assert (Hinl_sub : nd_prv Intuitionistic Ax G1 D1
                           (FmSub (TySum s1 s2) (TySum s1 s2) (TmInl s1 s2 (TmVar 0)) (TmInl s1 s2 (TmVar 0)))).
      { eapply (nd_iff_r _ _ _ _ _ _ HS3).
        apply ND_OrI1; [apply WF_Sub; auto | apply ND_EqI; auto]. }
      eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf); [exact Hts | exact Hinl | exact Hts | exact Heq_sym |].
      eapply (nd_sub_eq_l Intuitionistic Ax HAx_wf); [exact Hinl | exact Hts | exact Hinl | exact Heq_sym | exact Hinl_sub].
    + eapply (nd_bexists_sub_elim Intuitionistic Ax HAx_wf G _ s2 (TySum s1 s2) t
                (FmEq (TySum s1 s2) (tm_shift t) (TmInr s1 s2 (TmVar 0)))
                (FmSub (TySum s1 s2) (TySum s1 s2) t t));
        [apply WF_Sub; auto | exact Ht | apply nd_hyp0; auto |].
      simpl fm_shift.
      set (G1 := s2 :: G).
      assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := FmSub s2 (TySum s1 s2) (TmVar 0) (tm_shift t)
                 :: FmEq (TySum s1 s2) (tm_shift t) (TmInr s1 s2 (TmVar 0))
                 :: map fm_shift (FmBExistsSub s2 (TySum s1 s2) t
                      (FmEq (TySum s1 s2) (tm_shift t) (TmInr s1 s2 (TmVar 0))) :: Delta)).
      assert (Hts : has_type G1 (tm_shift t) (TySum s1 s2)) by (apply has_type_weaken; auto).
      assert (Hv0 : has_type G1 (TmVar 0) s2) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hinr : has_type G1 (TmInr s1 s2 (TmVar 0)) (TySum s1 s2)) by (apply T_Inr; auto).
      assert (HD1 : Forall (wf_fm G1) D1).
      { unfold D1; constructor; [apply WF_Sub; auto |].
        constructor; [apply WF_Eq; auto |].
        apply Forall_map_fm_shift; [exact Hs2 | constructor; auto]. }
      assert (Heq : nd_prv Intuitionistic Ax G1 D1 (FmEq (TySum s1 s2) (tm_shift t) (TmInr s1 s2 (TmVar 0))))
        by (unfold D1; apply nd_hyp1; [exact Hctx1 | apply WF_Sub; auto | apply WF_Eq; auto | apply Forall_map_fm_shift; [exact Hs2 | constructor; auto]]).
      assert (Heq_sym : nd_prv Intuitionistic Ax G1 D1 (FmEq (TySum s1 s2) (TmInr s1 s2 (TmVar 0)) (tm_shift t)))
        by (eapply (nd_eq_sym Intuitionistic Ax HAx_wf); eauto).
      assert (HS3 : nd_prv Intuitionistic Ax G1 D1
                      (FmIff (FmSub (TySum s1 s2) (TySum s1 s2) (TmInr s1 s2 (TmVar 0)) (TmInr s1 s2 (TmVar 0)))
                             (FmOr (FmEq (TySum s1 s2) (TmInr s1 s2 (TmVar 0)) (TmInr s1 s2 (TmVar 0)))
                                   (FmSub (TySum s1 s2) s2 (TmInr s1 s2 (TmVar 0)) (TmVar 0))))).
      { rewrite <- (FmGuardEq_same (TySum s1 s2) (FmEq (TySum s1 s2) (TmInr s1 s2 (TmVar 0)) (TmInr s1 s2 (TmVar 0)))).
        apply ND_Ax; [exact HD1 | apply Hbase, (Ax_S3_R Intuitionistic G1 (TySum s1 s2) s1 s2 (TmInr s1 s2 (TmVar 0)) (TmVar 0) Hs1 Hinr Hv0)]. }
      assert (Hinr_sub : nd_prv Intuitionistic Ax G1 D1
                           (FmSub (TySum s1 s2) (TySum s1 s2) (TmInr s1 s2 (TmVar 0)) (TmInr s1 s2 (TmVar 0)))).
      { eapply (nd_iff_r _ _ _ _ _ _ HS3).
        apply ND_OrI1; [apply WF_Sub; auto | apply ND_EqI; auto]. }
      eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf); [exact Hts | exact Hinr | exact Hts | exact Heq_sym |].
      eapply (nd_sub_eq_l Intuitionistic Ax HAx_wf); [exact Hinr | exact Hts | exact Hinr | exact Heq_sym | exact Hinr_sub].
  - (* TyProd s1 s2: (D2) \eta + (S2) *)
    set (p := TmPair (TmFst t) (TmSnd t)).
    assert (Hfst : has_type G (TmFst t) s1) by (eapply T_Fst; exact Ht).
    assert (Hsnd : has_type G (TmSnd t) s2) by (eapply T_Snd; exact Ht).
    assert (Hp : has_type G p (TyProd s1 s2)) by (apply T_Pair; auto).
    assert (Heta : nd_prv Intuitionistic Ax G Delta (FmEq (TyProd s1 s2) t p))
      by (apply ND_Ax; [exact HDel | apply Hbase, (Ax_D2_Eta Intuitionistic G s1 s2 t Ht)]).
    assert (Heta_sym : nd_prv Intuitionistic Ax G Delta (FmEq (TyProd s1 s2) p t))
      by (eapply (nd_eq_sym Intuitionistic Ax HAx_wf); eauto).
    assert (HS2 : nd_prv Intuitionistic Ax G Delta
                    (FmIff (FmSub (TyProd s1 s2) (TyProd s1 s2) p p)
                           (FmOr (FmOr (FmEq (TyProd s1 s2) p p)
                                       (FmSub (TyProd s1 s2) s1 p (TmFst t)))
                                 (FmSub (TyProd s1 s2) s2 p (TmSnd t))))).
    { rewrite <- (FmGuardEq_same (TyProd s1 s2) (FmEq (TyProd s1 s2) p p)).
      apply ND_Ax; [exact HDel | apply Hbase, (Ax_S2 Intuitionistic G (TyProd s1 s2) s1 s2 p (TmFst t) (TmSnd t) Hp Hfst Hsnd)]. }
    assert (Hp_sub : nd_prv Intuitionistic Ax G Delta (FmSub (TyProd s1 s2) (TyProd s1 s2) p p)).
    { eapply (nd_iff_r _ _ _ _ _ _ HS2).
      apply ND_OrI1; [apply WF_Sub; auto |].
      apply ND_OrI1; [apply WF_Sub; auto | apply ND_EqI; auto]. }
    eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf); [exact Ht | exact Hp | exact Ht | exact Heta_sym |].
    eapply (nd_sub_eq_l Intuitionistic Ax HAx_wf); [exact Hp | exact Ht | exact Hp | exact Heta_sym | exact Hp_sub].
  - (* TyMu F: (D4) \eta + (S4) *)
    set (io := TmIn F (TmOut t)).
    assert (Hout : has_type G (TmOut t) (unfold_mu F)) by (apply T_Out; exact Ht).
    assert (Hio : has_type G io (TyMu F)) by (apply T_In; auto).
    assert (Heta : nd_prv Intuitionistic Ax G Delta (FmEq (TyMu F) io t))
      by (apply ND_Ax; [exact HDel | apply Hbase, (Ax_D4_Eta Intuitionistic G F t Ht)]).
    assert (HS4 : nd_prv Intuitionistic Ax G Delta
                    (FmIff (FmSub (TyMu F) (TyMu F) io io)
                           (FmOr (FmEq (TyMu F) io io)
                                 (FmSub (TyMu F) (unfold_mu F) io (TmOut t))))).
    { rewrite <- (FmGuardEq_same (TyMu F) (FmEq (TyMu F) io io)).
      apply ND_Ax; [exact HDel | apply Hbase, (Ax_S4 Intuitionistic G (TyMu F) F io (TmOut t) Hsig Hio Hout)]. }
    assert (Hio_sub : nd_prv Intuitionistic Ax G Delta (FmSub (TyMu F) (TyMu F) io io)).
    { eapply (nd_iff_r _ _ _ _ _ _ HS4).
      apply ND_OrI1; [apply WF_Sub; auto | apply ND_EqI; auto]. }
    eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf); [exact Ht | exact Hio | exact Ht | exact Heta |].
    eapply (nd_sub_eq_l Intuitionistic Ax HAx_wf); [exact Hio | exact Ht | exact Hio | exact Heta | exact Hio_sub].
Qed.

Lemma sub_refl_nd : forall sigma G Delta t,
  is_closed sigma = true ->
  Forall (wf_fm G) Delta ->
  has_type G t sigma ->
  muIPV_nd G Delta (FmSub sigma sigma t t).
Proof.
  intros sigma G Delta t Hsig HDel Ht.
  apply (sub_refl_gen_nd (muPV_axiom Intuitionistic) sigma G Delta t
           (muPV_axiom_wf Intuitionistic) (fun _ _ H => H) Hsig HDel Ht).
Qed.

(** Proposition 3.7(a)(1): [\mu\mathsf{IPV} \vdash \forall x^\sigma.\, x \sqsubseteq_{\sigma,\sigma} x]
    for every closed sort [\sigma]. *)
Theorem prop_3_7_a_refl : forall sigma,
  is_closed sigma = true ->
  muIPV_prv [] (FmForall sigma (FmSub sigma sigma (TmVar 0) (TmVar 0))).
Proof.
  intros sigma Hsig.
  apply ipv_to_prv.
  apply ND_ForallI; [exact Hsig | reflexivity | constructor |].
  apply sub_refl_nd; [exact Hsig | constructor |].
  apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
Qed.

(** *** Remark 2.5: Definability of the Empty Sort [0 \cong \mu X.\,X] *)

Definition TyEmptyMu : ty := TyMu (TyVar 0).

Lemma is_closed_TyEmptyMu : is_closed TyEmptyMu = true.
Proof. reflexivity. Qed.

(** Remark 2.5(1): [u : \mu X.\,X \vdash_{\mu\mathsf{IPV}} \bot] via [\mathsf{SubInd}]
    applied to [\varphi(x) :\equiv \bot] and reflexivity [\out(x) \sqsubseteq \out(x)]. *)
Proposition remark_2_5_empty_mu_bot :
  muIPV_prv [TyEmptyMu] FmBot.
Proof.
  apply ipv_to_prv.
  assert (Hctx : wf_ctx [TyEmptyMu] = true) by reflexivity.
  assert (Hu : has_type [TyEmptyMu] (TmVar 0) TyEmptyMu)
    by (apply T_Var; [exact Hctx | reflexivity]).
  assert (Hax : muIPV_nd [TyEmptyMu] []
                  (SubInd_fm Intuitionistic TyEmptyMu TyEmptyMu (TmVar 0) FmBot)).
  { apply ND_Ax; [constructor |].
    apply Ax_SubInd; [reflexivity | exact Hu | apply WF_Bot; reflexivity | apply D0_Bot]. }
  assert (Hstep : muIPV_nd [TyEmptyMu] []
                    (FmBForallSub TyEmptyMu TyEmptyMu (TmVar 0)
                      (FmImp (ind_hyp_ante Intuitionistic TyEmptyMu FmBot) FmBot))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hu | constructor |].
    simpl.
    assert (Hctx1 : wf_ctx [TyEmptyMu; TyEmptyMu] = true) by reflexivity.
    assert (Hx : has_type [TyEmptyMu; TyEmptyMu] (TmVar 0) TyEmptyMu)
      by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hout : has_type [TyEmptyMu; TyEmptyMu] (TmOut (TmVar 0)) TyEmptyMu)
      by exact (T_Out [TyEmptyMu; TyEmptyMu] (TyVar 0) (TmVar 0) Hx).
    assert (HwIH : wf_fm [TyEmptyMu; TyEmptyMu]
                     (FmBForallSub TyEmptyMu TyEmptyMu (TmOut (TmVar 0)) FmBot))
      by (eapply wf_fm_BForallSub; [reflexivity | exact Hout | apply WF_Bot; reflexivity]).
    apply ND_ImpI; [exact HwIH |].
    apply (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
             _ _ TyEmptyMu TyEmptyMu (TmOut (TmVar 0)) (TmOut (TmVar 0)) FmBot);
      [exact Hout | exact Hout | |].
    - apply nd_hyp0; [exact Hctx1 | exact HwIH | constructor; [apply WF_Sub; [exact Hx | apply T_Var; reflexivity] | constructor]].
    - apply sub_refl_nd; [reflexivity | | exact Hout].
      constructor; [exact HwIH | constructor; [apply WF_Sub; [exact Hx | apply T_Var; reflexivity] | constructor]]. }
  assert (Hall : muIPV_nd [TyEmptyMu] [] (FmBForallSub TyEmptyMu TyEmptyMu (TmVar 0) FmBot))
    by (eapply ND_ImpE; [exact Hax | exact Hstep]).
  apply (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
           _ _ TyEmptyMu TyEmptyMu (TmVar 0) (TmVar 0) FmBot);
    [exact Hu | exact Hu | exact Hall |].
  apply sub_refl_nd; [reflexivity | constructor | exact Hu].
Qed.

(** Remark 2.5(1): Mutual witnessing terms between [0] and [E = \mu X.\,X]
    and provable isomorphism equations in [\mu\mathsf{IPV}]. *)
Definition zero_to_empty_mu : tm :=
  TmAbsurd TyEmptyMu (TmVar 0).

Definition empty_mu_elim (sigma : ty) : tm :=
  TmIter (TyVar 0) sigma (TmVar 0) (TmVar 0) TmUnit.

Lemma zero_to_empty_mu_typed : forall G,
  wf_ctx G = true ->
  has_type (TyZero :: G) zero_to_empty_mu TyEmptyMu.
Proof.
  intros G Hctx.
  apply T_Absurd; [reflexivity | apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]].
Qed.

Lemma empty_mu_elim_typed : forall G sigma,
  wf_ctx G = true ->
  is_closed sigma = true ->
  has_type (TyEmptyMu :: G) (empty_mu_elim sigma) sigma.
Proof.
  intros G sigma Hctx Hsig.
  assert (Hctx1 : wf_ctx (TyEmptyMu :: G) = true)
    by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  unfold empty_mu_elim.
  eapply T_Iter;
    [ exact Hsig
    | apply T_Var; [exact Hctx1 | reflexivity]
    | apply T_Var; [apply wf_ctx_cons; [exact Hsig | exact Hctx1] | reflexivity]
    | apply T_Unit; exact Hctx1 ].
Qed.

Proposition remark_2_5_iso_zero :
  muIPV_prv [TyZero]
    (FmEq TyZero (tm_subst0 zero_to_empty_mu (empty_mu_elim TyZero)) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  apply ND_BotE.
  - apply WF_Eq;
      [ eapply has_type_subst0_tm; [apply empty_mu_elim_typed; reflexivity | apply zero_to_empty_mu_typed; reflexivity]
      | apply T_Var; reflexivity ].
  - apply ND_Ax; [constructor | apply (Ax_D1_Zero Intuitionistic [TyZero] (TmVar 0)); apply T_Var; reflexivity].
Qed.

Proposition remark_2_5_iso_empty_mu :
  muIPV_prv [TyEmptyMu]
    (FmEq TyEmptyMu (tm_subst0 (empty_mu_elim TyZero) zero_to_empty_mu) (TmVar 0)).
Proof.
  apply ipv_to_prv.
  apply ND_BotE.
  - apply WF_Eq;
      [ eapply has_type_subst0_tm; [apply zero_to_empty_mu_typed; reflexivity | apply empty_mu_elim_typed; reflexivity]
      | apply T_Var; reflexivity ].
  - apply prv_to_ipv; [constructor | apply remark_2_5_empty_mu_bot].
Qed.

(** ** Proposition 3.7(a)(2)-(5): Tally Order Laws on [\mathsf{N}_1] *)

Lemma sub_zero_n1_nd : forall G Delta m,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  muIPV_nd G Delta (FmIff (FmSub TyN1 TyN1 m TmZeroN1) (FmEq TyN1 m TmZeroN1)).
Proof.
  intros G Delta m HDel Hm.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (has_type_ZeroN1 G Hctx) as H0.
  assert (Hinl : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hu : has_type G TmUnit TyOne) by (apply T_Unit; exact Hctx).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub TyN1 TyN1 m TmZeroN1)
                         (FmOr (FmEq TyN1 m TmZeroN1)
                               (FmSub TyN1 (unfold_mu FN1) m (TmInl TyOne TyN1 TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G TyN1 FN1 m _ eq_refl Hm Hinl)]).
  assert (HS3 : muIPV_nd G Delta
                  (FmIff (FmSub TyN1 (TySum TyOne TyN1) m (TmInl TyOne TyN1 TmUnit))
                         (FmOr FmBot (FmSub TyN1 TyOne m TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S3_L Intuitionistic G TyN1 TyOne TyN1 m TmUnit eq_refl Hm Hu)]).
  assert (HS1 : muIPV_nd G Delta (FmIff (FmSub TyN1 TyOne m TmUnit) FmBot))
    by (apply ND_Ax; [exact HDel | apply (Ax_S1 Intuitionistic G TyN1 m Hm)]).
  apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [apply WF_Sub; auto | apply WF_Eq; auto | |].
  - assert (Hweaken_S4 := nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) G Delta (FmSub TyN1 TyN1 m TmZeroN1) _ (WF_Sub G _ _ _ _ Hm H0) HS4).
    assert (Hor : muIPV_nd G (FmSub TyN1 TyN1 m TmZeroN1 :: Delta)
                    (FmOr (FmEq TyN1 m TmZeroN1)
                          (FmSub TyN1 (unfold_mu FN1) m (TmInl TyOne TyN1 TmUnit))))
      by (eapply (nd_iff_l _ _ _ _ _ _ Hweaken_S4); apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HDel]).
    eapply ND_OrE; [exact Hor | apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | constructor; [apply WF_Sub; auto | exact HDel]] |].
    apply ND_BotE; [apply WF_Eq; auto |].
    assert (Hsub_inl : muIPV_nd G (FmSub TyN1 (unfold_mu FN1) m (TmInl TyOne TyN1 TmUnit) :: FmSub TyN1 TyN1 m TmZeroN1 :: Delta)
                         (FmSub TyN1 (TySum TyOne TyN1) m (TmInl TyOne TyN1 TmUnit)))
      by (apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; [apply WF_Sub; auto | exact HDel]]).
    assert (Hor2 : muIPV_nd G (FmSub TyN1 (unfold_mu FN1) m (TmInl TyOne TyN1 TmUnit) :: FmSub TyN1 TyN1 m TmZeroN1 :: Delta)
                     (FmOr FmBot (FmSub TyN1 TyOne m TmUnit))).
    { eapply (nd_iff_l _ _ _ _ _ _); [| exact Hsub_inl].
      apply ipv_weaken1; [apply WF_Sub; auto | apply ipv_weaken1; [apply WF_Sub; auto | exact HS3]]. }
    eapply ND_OrE; [exact Hor2 | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | repeat constructor; auto; apply WF_Sub; auto] |].
    eapply (nd_iff_l _ _ _ _ _ _).
    + repeat (apply ipv_weaken1; [apply WF_Sub; auto |]); exact HS1.
    + apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | exact HDel]]].
  - assert (Hweaken_S4 := nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) G Delta (FmEq TyN1 m TmZeroN1) _ (WF_Eq G _ _ _ Hm H0) HS4).
    eapply (nd_iff_r _ _ _ _ _ _ Hweaken_S4).
    apply ND_OrI1; [apply WF_Sub; auto |].
    apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | exact HDel].
Qed.

(** Proposition 3.7(a)(2): [m \sqsubseteq 0_{\mathsf{N}_1} \leftrightarrow m = 0_{\mathsf{N}_1}] *)
Theorem prop_3_7_a_zero :
  muIPV_prv [TyN1]
    (FmIff (FmSub TyN1 TyN1 (TmVar 0) TmZeroN1)
           (FmEq TyN1 (TmVar 0) TmZeroN1)).
Proof.
  apply ipv_to_prv.
  apply sub_zero_n1_nd; [constructor | apply T_Var; reflexivity].
Qed.

Lemma sub_succ_n1_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmIff (FmSub TyN1 TyN1 m (TmSucc n))
           (FmOr (FmEq TyN1 m (TmSucc n)) (FmSub TyN1 TyN1 m n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (has_type_Succ G n Hn) as Hsn.
  assert (Hinr : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hn]).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub TyN1 TyN1 m (TmSucc n))
                         (FmOr (FmEq TyN1 m (TmSucc n))
                               (FmSub TyN1 (unfold_mu FN1) m (TmInr TyOne TyN1 n)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G TyN1 FN1 m _ eq_refl Hm Hinr)]).
  assert (HS3 : muIPV_nd G Delta
                  (FmIff (FmSub TyN1 (TySum TyOne TyN1) m (TmInr TyOne TyN1 n))
                         (FmOr FmBot (FmSub TyN1 TyN1 m n))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S3_R Intuitionistic G TyN1 TyOne TyN1 m n eq_refl Hm Hn)]).
  apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [apply WF_Sub; auto | apply WF_Or; [apply WF_Eq | apply WF_Sub]; auto | |].
  - set (D1 := FmSub TyN1 TyN1 m (TmSucc n) :: Delta).
    assert (Hor : muIPV_nd G D1
                    (FmOr (FmEq TyN1 m (TmSucc n))
                          (FmSub TyN1 (unfold_mu FN1) m (TmInr TyOne TyN1 n)))).
    { eapply (nd_iff_l _ _ _ _ _ _).
      - apply ipv_weaken1; [apply WF_Sub; auto | exact HS4].
      - apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HDel]. }
    eapply ND_OrE; [exact Hor | |].
    + apply ND_OrI1; [apply WF_Sub; auto |].
      apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | constructor; [apply WF_Sub; auto | exact HDel]].
    + assert (Hor2 : muIPV_nd G (FmSub TyN1 (unfold_mu FN1) m (TmInr TyOne TyN1 n) :: D1)
                       (FmOr FmBot (FmSub TyN1 TyN1 m n))).
      { eapply (nd_iff_l _ _ _ _ _ _).
        - apply ipv_weaken1; [apply WF_Sub; auto | apply ipv_weaken1; [apply WF_Sub; auto | exact HS3]].
        - apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; [apply WF_Sub; auto | exact HDel]]. }
      eapply ND_OrE; [exact Hor2 | |].
      * apply ND_BotE; [apply WF_Or; [apply WF_Eq | apply WF_Sub]; auto |].
        apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | exact HDel]]].
      * apply ND_OrI2; [apply WF_Eq; auto |].
        apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | exact HDel]]].
  - set (D1 := FmOr (FmEq TyN1 m (TmSucc n)) (FmSub TyN1 TyN1 m n) :: Delta).
    assert (Hwor : wf_fm G (FmOr (FmEq TyN1 m (TmSucc n)) (FmSub TyN1 TyN1 m n)))
      by (apply WF_Or; [apply WF_Eq | apply WF_Sub]; auto).
    eapply ND_OrE; [apply nd_hyp0; [exact Hctx | exact Hwor | exact HDel] | |].
    + eapply (nd_iff_r _ _ _ _ _ _).
      * apply ipv_weaken1; [apply WF_Eq; auto | apply ipv_weaken1; [exact Hwor | exact HS4]].
      * apply ND_OrI1; [apply WF_Sub; auto | apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | constructor; auto]].
    + eapply (nd_iff_r _ _ _ _ _ _).
      * apply ipv_weaken1; [apply WF_Sub; auto | apply ipv_weaken1; [exact Hwor | exact HS4]].
      * apply ND_OrI2; [apply WF_Eq; auto |].
        eapply (nd_iff_r _ _ _ _ _ _).
        -- apply ipv_weaken1; [apply WF_Sub; auto | apply ipv_weaken1; [exact Hwor | exact HS3]].
        -- apply ND_OrI2; [apply WF_Bot; exact Hctx | apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; auto]].
Qed.

(** Proposition 3.7(a)(3): [m \sqsubseteq \mathsf{S}(n) \leftrightarrow (m = \mathsf{S}(n) \lor m \sqsubseteq n)] *)
Theorem prop_3_7_a_succ_iff :
  muIPV_prv [TyN1; TyN1]
    (FmIff (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 1)))
           (FmOr (FmEq TyN1 (TmVar 0) (TmSucc (TmVar 1)))
                 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)))).
Proof.
  apply ipv_to_prv.
  apply sub_succ_n1_nd; [constructor | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

Lemma n_sub_succ_n_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmSucc n)).
Proof.
  intros G Delta n HDel Hn.
  eapply (nd_iff_r _ _ _ _ _ _ (sub_succ_n1_nd G Delta n n HDel Hn Hn)).
  apply ND_OrI2; [apply WF_Eq; [exact Hn | apply has_type_Succ; exact Hn] |].
  apply sub_refl_nd; [reflexivity | exact HDel | exact Hn].
Qed.

(** Predecessor projection and [\mathsf{S}]-injectivity / zero-successor disjointness *)

Definition TmPredN1 (u : tm) : tm :=
  TmCase (TmOut u) TmZeroN1 (TmVar 0).

Lemma has_type_PredN1 : forall G u,
  has_type G u TyN1 ->
  has_type G (TmPredN1 u) TyN1.
Proof.
  intros G u Hu.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold TmPredN1; apply T_Case with (sigma := TyOne) (tau := TyN1).
  - exact (T_Out G FN1 u Hu).
  - apply has_type_ZeroN1, wf_ctx_cons; [reflexivity | exact Hctx].
  - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
Qed.

Lemma pred_succ_eq_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmPredN1 (TmSucc n)) n).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  assert (Hinr : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hn]).
  assert (Hout_eq : muIPV_nd G Delta (FmEq (unfold_mu FN1) (TmOut (TmSucc n)) (TmInr TyOne TyN1 n)))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hinr)]).
  assert (Hf : has_type (unfold_mu FN1 :: G) (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) TyN1).
  { apply T_Case with (sigma := TyOne) (tau := TyN1).
    - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity].
    - apply has_type_ZeroN1, wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]].
    - apply T_Var; [apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]] | reflexivity]. }
  assert (Hcong := nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                     G Delta (unfold_mu FN1) TyN1
                     (TmCase (TmVar 0) TmZeroN1 (TmVar 0))
                     (TmOut (TmSucc n)) (TmInr TyOne TyN1 n)
                     Hf (T_Out _ FN1 _ (has_type_Succ _ _ Hn)) Hinr Hout_eq).
  unfold tm_subst0 in Hcong; simpl in Hcong.
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyN1 (TmCase (TmInr TyOne TyN1 n) TmZeroN1 (TmVar 0)) n)).
  { change n with (tm_subst0 n (TmVar 0)) at 2.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne TyN1 TyN1 n TmZeroN1 (TmVar 0) eq_refl Hn).
    - apply has_type_ZeroN1, wf_ctx_cons; [reflexivity | exact Hctx].
    - apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity]. }
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ apply has_type_PredN1, has_type_Succ; exact Hn
    | exact (has_type_subst0_tm _ _ _ _ _ Hf Hinr)
    | exact Hn
    | exact Hcong
    | exact Hbeta ].
Qed.

Lemma succ_inj_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m) (TmSucc n)) ->
  muIPV_nd G Delta (FmEq TyN1 m n).
Proof.
  intros G Delta m n HDel Hm Hn Heq.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  assert (Hf : has_type (TyN1 :: G) (TmPredN1 (TmVar 0)) TyN1)
    by (apply has_type_PredN1, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmPredN1 (TmVar 0)) (TmSucc m) (TmSucc n)
                Hf (has_type_Succ _ _ Hm) (has_type_Succ _ _ Hn) Heq) as Hpred_eq.
  unfold tm_subst0 in Hpred_eq; simpl in Hpred_eq.
  pose proof (pred_succ_eq_nd G Delta m HDel Hm) as Hpm.
  pose proof (pred_succ_eq_nd G Delta n HDel Hn) as Hpn.
  assert (Hpm_sym := nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                       G Delta TyN1 _ _ (has_type_subst0_tm _ _ _ _ _ Hf (has_type_Succ _ _ Hm)) Hm Hpm).
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ exact Hm
    | exact (has_type_subst0_tm _ _ _ _ _ Hf (has_type_Succ _ _ Hn))
    | exact Hn
    | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ exact Hm
        | exact (has_type_subst0_tm _ _ _ _ _ Hf (has_type_Succ _ _ Hm))
        | exact (has_type_subst0_tm _ _ _ _ _ Hf (has_type_Succ _ _ Hn))
        | exact Hpm_sym
        | exact Hpred_eq ]
    | exact Hpn ].
Qed.

Lemma zero_neq_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmNot (FmEq TyN1 TmZeroN1 (TmSucc n))).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  pose proof (has_type_ZeroN1 G Hctx) as H0.
  pose proof (has_type_Succ G n Hn) as Hsn.
  apply nd_not_intro; [apply WF_Eq; auto |].
  set (D1 := FmEq TyN1 TmZeroN1 (TmSucc n) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
  assert (Heq : muIPV_nd G D1 (FmEq TyN1 TmZeroN1 (TmSucc n)))
    by (apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | exact HDel]).
  assert (Hf : has_type (TyN1 :: G) (TmOut (TmVar 0)) (unfold_mu FN1))
    by (apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G D1 TyN1 (unfold_mu FN1) (TmOut (TmVar 0)) TmZeroN1 (TmSucc n)
                Hf H0 Hsn Heq) as Hout_eq.
  unfold tm_subst0 in Hout_eq; simpl in Hout_eq.
  assert (Hinl : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (Hinr : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hn]).
  assert (Hb1 : muIPV_nd G D1 (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hinl)]).
  assert (Hb2 : muIPV_nd G D1 (FmEq (unfold_mu FN1) (TmOut (TmSucc n)) (TmInr TyOne TyN1 n)))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Beta Intuitionistic G FN1 _ eq_refl Hinr)]).
  assert (Hlr : muIPV_nd G D1 (FmEq (TySum TyOne TyN1) (TmInl TyOne TyN1 TmUnit) (TmInr TyOne TyN1 n))).
  { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hinl | exact (T_Out _ FN1 _ Hsn) | exact Hinr
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hinl | exact (T_Out _ FN1 _ H0) | exact (T_Out _ FN1 _ Hsn)
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact (T_Out _ FN1 _ H0) | exact Hinl | exact Hb1]
          | exact Hout_eq ]
      | exact Hb2 ]. }
  eapply nd_not_elim; [| exact Hlr].
  apply ND_Ax; [exact HD1 | apply (Ax_D3_Disj Intuitionistic G TyOne TyN1 TmUnit n (T_Unit G Hctx) Hn)].
Qed.

(** Proposition 3.7(a)(4): [\neg(\mathsf{S}(n) \sqsubseteq n)] via [\mathsf{SubInd}] *)
Lemma succ_not_sub_self_nd : forall G Delta n,
  Forall (wf_fm G) Delta ->
  has_type G n TyN1 ->
  muIPV_nd G Delta (FmNot (FmSub TyN1 TyN1 (TmSucc n) n)).
Proof.
  intros G Delta n HDel Hn.
  pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
  set (phi := FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi).
  { apply wf_fm_Not, WF_Sub;
      [ apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  assert (HD0 : is_Delta0 phi)
    by (apply is_Delta0_Not, D0_Sub).
  assert (Hax : muIPV_nd G Delta (SubInd_fm Intuitionistic TyN1 TyN1 n phi))
    by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G TyN1 TyN1 n phi eq_refl Hn Hwphi HD0)]).
  assert (Hstep : muIPV_nd G Delta
                    (FmBForallSub TyN1 TyN1 n (FmImp (ind_hyp_ante Intuitionistic TyN1 phi) phi))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hn | exact HDel |].
    set (G1 := TyN1 :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hsx : has_type G1 (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hx).
    assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu FN1)) by (apply T_Out; exact Hx).
    assert (HwIH : wf_fm G1 (ind_hyp_ante Intuitionistic TyN1 phi)).
    { simpl; eapply wf_fm_BForallSub; [reflexivity | exact Hout |].
      apply wf_fm_Not, WF_Sub;
        [ apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
    apply ND_ImpI; [exact HwIH |].
    apply nd_not_intro; [apply WF_Sub; auto |].
    set (D1 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)
               :: ind_hyp_ante Intuitionistic TyN1 phi
               :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
               :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] |].
      apply Forall_map_fm_shift; auto. }
    assert (Hbad : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]).
    assert (HIH : muIPV_nd G1 D1 (ind_hyp_ante Intuitionistic TyN1 phi))
      by (unfold D1; apply nd_hyp1; [exact Hctx1 | apply WF_Sub; auto | exact HwIH | constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]]).
    (* Show TmVar 0 \sqsubseteq_{N_1, 1 + N_1} TmOut (TmVar 0) from Hbad *)
    assert (Heta : muIPV_nd G1 D1 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 FN1 (TmVar 0) Hx)]).
    assert (Heta_sym : muIPV_nd G1 D1 (FmEq TyN1 (TmVar 0) (TmIn FN1 (TmOut (TmVar 0)))))
      by (eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; auto | exact Hx | exact Heta]).
    assert (Hbad_io : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmIn FN1 (TmOut (TmVar 0)))))
      by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hsx | exact Hx | apply T_In; auto | exact Heta_sym | exact Hbad]).
    assert (HS4 : muIPV_nd G1 D1
                    (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmIn FN1 (TmOut (TmVar 0))))
                           (FmOr (FmEq TyN1 (TmSucc (TmVar 0)) (TmIn FN1 (TmOut (TmVar 0))))
                                 (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 0)) (TmOut (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_S4 Intuitionistic G1 TyN1 FN1 (TmSucc (TmVar 0)) (TmOut (TmVar 0)) eq_refl Hsx Hout)]).
    assert (Hor : muIPV_nd G1 D1
                    (FmOr (FmEq TyN1 (TmSucc (TmVar 0)) (TmIn FN1 (TmOut (TmVar 0))))
                          (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 0)) (TmOut (TmVar 0)))))
      by (eapply (nd_iff_l _ _ _ _ _ _ HS4); exact Hbad_io).
    assert (Hx_sub_out : muIPV_nd G1 D1 (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 0)))).
    { eapply ND_OrE; [exact Hor | |].
      - set (E1 := FmEq TyN1 (TmSucc (TmVar 0)) (TmIn FN1 (TmOut (TmVar 0)))).
        assert (HwE1 : wf_fm G1 E1) by (apply WF_Eq; [exact Hsx | apply T_In; auto]).
        assert (Heq_sx : muIPV_nd G1 (E1 :: D1) (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
        { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [ exact Hsx | exact (T_In _ FN1 _ eq_refl Hout) | exact Hx
            | apply nd_hyp0; [exact Hctx1 | exact HwE1 | exact HD1]
            | apply ipv_weaken1; [exact HwE1 | exact Heta] ]. }
        assert (Hf_out : has_type (TyN1 :: G1) (TmOut (TmVar 0)) (unfold_mu FN1))
          by (apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G1 (E1 :: D1) TyN1 (unfold_mu FN1) (TmOut (TmVar 0)) (TmSucc (TmVar 0)) (TmVar 0)
                      Hf_out Hsx Hx Heq_sx) as Hout_sx.
        unfold tm_subst0 in Hout_sx; simpl in Hout_sx.
        assert (Hinr : has_type G1 (TmInr TyOne TyN1 (TmVar 0)) (unfold_mu FN1))
          by (apply T_Inr; [reflexivity | exact Hx]).
        assert (Hbeta : muIPV_nd G1 (E1 :: D1)
                          (FmEq (unfold_mu FN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))
          by (apply ND_Ax; [constructor; auto | apply (Ax_D4_Beta Intuitionistic G1 FN1 _ eq_refl Hinr)]).
        assert (Hinr_eq_out : muIPV_nd G1 (E1 :: D1)
                                (FmEq (unfold_mu FN1) (TmInr TyOne TyN1 (TmVar 0)) (TmOut (TmVar 0)))).
        { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [ exact Hinr | exact (T_Out _ FN1 _ Hsx) | exact Hout
            | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact (T_Out _ FN1 _ Hsx) | exact Hinr | exact Hbeta]
            | exact Hout_sx ]. }
        assert (HS3 : muIPV_nd G1 (E1 :: D1)
                        (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (TmInr TyOne TyN1 (TmVar 0)))
                               (FmOr FmBot (FmSub TyN1 TyN1 (TmVar 0) (TmVar 0)))))
          by (apply ND_Ax; [constructor; auto | apply (Ax_S3_R Intuitionistic G1 TyN1 TyOne TyN1 (TmVar 0) (TmVar 0) eq_refl Hx Hx)]).
        assert (Hx_inr : muIPV_nd G1 (E1 :: D1)
                           (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmInr TyOne TyN1 (TmVar 0)))).
        { eapply (nd_iff_r _ _ _ _ _ _ HS3).
          apply ND_OrI2; [apply WF_Bot; exact Hctx1 |].
          apply sub_refl_nd; [reflexivity | constructor; auto | exact Hx]. }
        eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hx | exact Hinr | exact Hout | exact Hinr_eq_out | exact Hx_inr].
      - set (E2 := FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 0)) (TmOut (TmVar 0))).
        assert (HwE2 : wf_fm G1 E2) by (apply WF_Sub; auto).
        assert (Htrans : muIPV_nd G1 (E2 :: D1)
                           (FmImp (FmAnd (FmSub TyN1 TyN1 (TmVar 0) (TmSucc (TmVar 0))) E2)
                                  (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 0)))))
          by (apply ND_Ax; [constructor; auto | apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 (unfold_mu FN1) (TmVar 0) (TmSucc (TmVar 0)) (TmOut (TmVar 0)) Hx Hsx Hout)]).
        eapply ND_ImpE; [exact Htrans |].
        apply ND_AndI.
        + apply n_sub_succ_n_nd; [constructor; auto | exact Hx].
        + apply nd_hyp0; [exact Hctx1 | exact HwE2 | exact HD1]. }
    (* Instantiate IH at y := TmVar 0 to get ~(S(x) <= x), contradicting Hbad *)
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 0))
                  (fm_ren (up_ren S) phi) Hx Hout HIH Hx_sub_out) as Hnot_sx.
    unfold phi, fm_subst0 in Hnot_sx; simpl in Hnot_sx.
    eapply nd_not_elim; [exact Hnot_sx | exact Hbad]. }
  assert (Hall : muIPV_nd G Delta (FmBForallSub TyN1 TyN1 n phi))
    by (eapply ND_ImpE; [exact Hax | exact Hstep]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 n n phi Hn Hn Hall
                (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn)) as Hres.
  unfold phi, fm_subst0 in Hres; simpl in Hres.
  exact Hres.
Qed.

Theorem prop_3_7_a_irrefl :
  muIPV_prv [TyN1]
    (FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  apply succ_not_sub_self_nd; [constructor | apply T_Var; reflexivity].
Qed.

(** Proposition 3.7(a)(5): [\mathsf{S}(m) \sqsubseteq \mathsf{S}(n) \leftrightarrow m \sqsubseteq n] *)
Lemma succ_sub_mono_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmImp (FmSub TyN1 TyN1 m n) (FmSub TyN1 TyN1 (TmSucc m) (TmSucc n))).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  (* Induct on x <= n for phi(x) := (shift m <= x -> S(shift m) <= S(x)) *)
  set (phi := FmImp (FmSub TyN1 TyN1 (tm_shift m) (TmVar 0))
                    (FmSub TyN1 TyN1 (TmSucc (tm_shift m)) (TmSucc (TmVar 0)))).
  assert (Hwphi : wf_fm (TyN1 :: G) phi).
  { apply WF_Imp; apply WF_Sub;
      try (apply has_type_Succ);
      try (apply has_type_weaken; [reflexivity | exact Hm]);
      (apply T_Var; [apply wf_ctx_cons; auto | reflexivity]). }
  assert (HD0 : is_Delta0 phi) by (apply D0_Imp; apply D0_Sub).
  assert (Hax : muIPV_nd G Delta (SubInd_fm Intuitionistic TyN1 TyN1 n phi))
    by (apply ND_Ax; [exact HDel | apply (Ax_SubInd Intuitionistic G TyN1 TyN1 n phi eq_refl Hn Hwphi HD0)]).
  assert (Hstep : muIPV_nd G Delta
                    (FmBForallSub TyN1 TyN1 n (FmImp (ind_hyp_ante Intuitionistic TyN1 phi) phi))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hn | exact HDel |].
    set (G1 := TyN1 :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hm1 : has_type G1 (tm_shift m) TyN1) by (apply has_type_weaken; [reflexivity | exact Hm]).
    assert (Hout : has_type G1 (TmOut (TmVar 0)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx).
    assert (HwIH : wf_fm G1 (ind_hyp_ante Intuitionistic TyN1 phi)).
    { simpl; eapply wf_fm_BForallSub; [reflexivity | exact Hout |].
      apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) phi Hwphi);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := FmSub TyN1 TyN1 (tm_shift m) (TmVar 0)
               :: ind_hyp_ante Intuitionistic TyN1 phi
               :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
               :: map fm_shift Delta).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto |].
      constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] |].
      apply Forall_map_fm_shift; auto. }
    assert (Hexh : muIPV_nd G1 D1
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))))
                       (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_Exhaust Intuitionistic G1 TyOne TyN1 (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - (* Base: out(x) = inl(u0) -> x = 0_{N_1} -> m = 0_{N_1} = x -> S(m) <= S(x) *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))).
      assert (HwExL : wf_fm G1 ExL).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExL :: D1) TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))
                (FmSub TyN1 TyN1 (TmSucc (tm_shift m)) (TmSucc (TmVar 0))));
        [apply WF_Sub; apply has_type_Succ; auto | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyOne :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExL :: D1)).
      assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hm2 : has_type G2 (tm_shift (tm_shift m)) TyN1) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx2).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hu0 | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inl; [reflexivity | exact Hu0]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : muIPV_nd G2 D2 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))))
        by (unfold D2; apply nd_hyp1; [exact Hctx2 | apply WF_Sub; [exact Hu0 | exact Hout2] | apply WF_Eq; [exact Hout2 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hu_unit : muIPV_nd G2 D2 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D1_One Intuitionistic G2 (TmVar 0) Hu0)]).
      assert (Hf_in_inl : has_type (TyOne :: G2) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
        by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyOne TyN1 (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) (TmVar 0) TmUnit
                    Hf_in_inl Hu0 (T_Unit G2 Hctx2) Hu_unit) as Hin_inl_eq.
      unfold tm_subst0 in Hin_inl_eq; simpl in Hin_inl_eq.
      assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0))
                    (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))
                    Hf_in Hout2 (T_Inl G2 TyOne TyN1 _ eq_refl Hu0) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 FN1 (TmVar 1) Hx2)]).
      assert (Hx_zero : muIPV_nd G2 D2 (FmEq TyN1 (TmVar 1) TmZeroN1)).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hx2 | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]] | apply has_type_ZeroN1; exact Hctx2
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]]
              | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inl_eq ]. }
      assert (Hmx2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmVar 1))).
      { apply ND_Hyp; [exact Hctx2 | exact HD2 |].
        right; right; right; left; reflexivity. }
      assert (Hm_sub0 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) TmZeroN1))
        by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hm2 | exact Hx2 | apply has_type_ZeroN1; exact Hctx2 | exact Hx_zero | exact Hmx2]).
      assert (Hm_eq0 : muIPV_nd G2 D2 (FmEq TyN1 (tm_shift (tm_shift m)) TmZeroN1))
        by (eapply (nd_iff_l _ _ _ _ _ _ (sub_zero_n1_nd G2 D2 _ HD2 Hm2)); exact Hm_sub0).
      assert (Hm_eq_x : muIPV_nd G2 D2 (FmEq TyN1 (tm_shift (tm_shift m)) (TmVar 1))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hm2 | apply has_type_ZeroN1; exact Hctx2 | exact Hx2
          | exact Hm_eq0
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hx2 | apply has_type_ZeroN1; exact Hctx2 | exact Hx_zero] ]. }
      assert (Hf_succ : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
        by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyN1 TyN1 (TmSucc (TmVar 0)) (tm_shift (tm_shift m)) (TmVar 1)
                    Hf_succ Hm2 Hx2 Hm_eq_x) as Hsm_eq_sx.
      unfold tm_subst0 in Hsm_eq_sx; simpl in Hsm_eq_sx.
      assert (Hsm_sym := nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                           G2 D2 TyN1 _ _ (has_type_Succ _ _ Hm2) (has_type_Succ _ _ Hx2) Hsm_eq_sx).
      simpl fm_shift.
      eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ apply has_type_Succ; exact Hx2 | apply has_type_Succ; exact Hm2 | apply has_type_Succ; exact Hx2
        | exact Hsm_sym
        | apply sub_refl_nd; [reflexivity | exact HD2 | apply has_type_Succ; exact Hx2] ].
    - (* Step: out(x) = inr(y) with y <= out(x) -> x = S(y) -> m = S(y) or m <= y *)
      set (ExR := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
      assert (HwExR : wf_fm G1 ExR).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExR :: D1) TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))
                (FmSub TyN1 TyN1 (TmSucc (tm_shift m)) (TmSucc (TmVar 0))));
        [apply WF_Sub; apply has_type_Succ; auto | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyN1 :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExR :: D1)).
      assert (Hy : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hm2 : has_type G2 (tm_shift (tm_shift m)) TyN1) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx2).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hy | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hy]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Hy_sub_out : muIPV_nd G2 D2 (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1))))
        by (unfold D2; apply nd_hyp0; [exact Hctx2 | apply WF_Sub; [exact Hy | exact Hout2] | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
      assert (Heq_out : muIPV_nd G2 D2 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))))
        by (unfold D2; apply nd_hyp1; [exact Hctx2 | apply WF_Sub; [exact Hy | exact Hout2] | apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0))
                    (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))
                    Hf_in Hout2 (T_Inr G2 TyOne TyN1 _ eq_refl Hy) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 FN1 (TmVar 1) Hx2)]).
      assert (Hx_sy : muIPV_nd G2 D2 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | apply has_type_Succ; exact Hy
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
          | exact Hin_out_eq ]. }
      assert (Hmx2 : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmVar 1))).
      { apply ND_Hyp; [exact Hctx2 | exact HD2 |].
        right; right; right; left; reflexivity. }
      assert (Hm_sub_sy : muIPV_nd G2 D2 (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmSucc (TmVar 0))))
        by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hm2 | exact Hx2 | apply has_type_Succ; exact Hy | exact Hx_sy | exact Hmx2]).
      assert (Hor_sy : muIPV_nd G2 D2
                         (FmOr (FmEq TyN1 (tm_shift (tm_shift m)) (TmSucc (TmVar 0)))
                               (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmVar 0))))
        by (eapply (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G2 D2 _ _ HD2 Hm2 Hy)); exact Hm_sub_sy).
      simpl fm_shift.
      eapply ND_OrE; [exact Hor_sy | |].
      + set (E1 := FmEq TyN1 (tm_shift (tm_shift m)) (TmSucc (TmVar 0))).
        assert (HwE1 : wf_fm G2 E1) by (apply WF_Eq; [exact Hm2 | apply has_type_Succ; exact Hy]).
        assert (Hm_eq_x : muIPV_nd G2 (E1 :: D2) (FmEq TyN1 (tm_shift (tm_shift m)) (TmVar 1))).
        { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [ exact Hm2 | apply has_type_Succ; exact Hy | exact Hx2
            | apply nd_hyp0; [exact Hctx2 | exact HwE1 | exact HD2]
            | apply ipv_weaken1; [exact HwE1 | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hx2 | apply has_type_Succ; exact Hy | exact Hx_sy]] ]. }
        assert (Hf_succ : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
          by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
        pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G2 (E1 :: D2) TyN1 TyN1 (TmSucc (TmVar 0)) (tm_shift (tm_shift m)) (TmVar 1)
                      Hf_succ Hm2 Hx2 Hm_eq_x) as Hsm_eq_sx.
        unfold tm_subst0 in Hsm_eq_sx; simpl in Hsm_eq_sx.
        assert (Hsm_sym := nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                             G2 (E1 :: D2) TyN1 _ _ (has_type_Succ _ _ Hm2) (has_type_Succ _ _ Hx2) Hsm_eq_sx).
        eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply has_type_Succ; exact Hx2 | apply has_type_Succ; exact Hm2 | apply has_type_Succ; exact Hx2
          | exact Hsm_sym
          | apply sub_refl_nd; [reflexivity | constructor; auto | apply has_type_Succ; exact Hx2] ].
      + set (E2 := FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmVar 0)).
        assert (HwE2 : wf_fm G2 E2) by (apply WF_Sub; auto).
        assert (HIH2 : muIPV_nd G2 (E2 :: D2) (fm_shift (ind_hyp_ante Intuitionistic TyN1 phi))).
        { apply ND_Hyp; [exact Hctx2 | constructor; auto |].
          right; right; right; right; right; left; reflexivity. }
        simpl ind_hyp_ante in HIH2.
        unfold fm_shift in HIH2; rewrite fm_ren_BForallSub in HIH2; simpl tm_ren in HIH2.
        pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                      G2 (E2 :: D2) TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1))
                      (fm_ren (up_ren S) (fm_ren (up_ren S) phi))
                      Hy Hout2 HIH2
                      (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic) _ _ E2 _ HwE2 Hy_sub_out)) as HIH_y.
        assert (HIH_eq :
          fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) phi)) =
          FmImp (FmSub TyN1 TyN1 (tm_shift (tm_shift m)) (TmVar 0))
                (FmSub TyN1 TyN1 (TmSucc (tm_shift (tm_shift m))) (TmSucc (TmVar 0)))).
        { unfold phi, fm_subst0, tm_shift; simpl.
          rewrite !tm_ren_comp, !tm_subst_ren, !tm_ren_as_subst; reflexivity. }
        rewrite HIH_eq in HIH_y.
        assert (Hsm_sy : muIPV_nd G2 (E2 :: D2)
                           (FmSub TyN1 TyN1 (TmSucc (tm_shift (tm_shift m))) (TmSucc (TmVar 0))))
          by (eapply ND_ImpE; [exact HIH_y | apply nd_hyp0; [exact Hctx2 | exact HwE2 | exact HD2]]).
        assert (Hx_sy_sym : muIPV_nd G2 (E2 :: D2) (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 1)))
          by (apply ipv_weaken1; [exact HwE2 | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hx2 | apply has_type_Succ; exact Hy | exact Hx_sy]]).
        assert (Hsm_x : muIPV_nd G2 (E2 :: D2)
                          (FmSub TyN1 TyN1 (TmSucc (tm_shift (tm_shift m))) (TmVar 1)))
          by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
                [apply has_type_Succ; exact Hm2 | apply has_type_Succ; exact Hy | exact Hx2 | exact Hx_sy_sym | exact Hsm_sy]).
        eapply (nd_iff_r _ _ _ _ _ _ (sub_succ_n1_nd G2 (E2 :: D2) _ _ (Forall_cons _ HwE2 HD2) (has_type_Succ _ _ Hm2) Hx2)).
        apply ND_OrI2; [apply WF_Eq; apply has_type_Succ; auto | exact Hsm_x]. }
  assert (Hall : muIPV_nd G Delta (FmBForallSub TyN1 TyN1 n phi))
    by (eapply ND_ImpE; [exact Hax | exact Hstep]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 n n phi Hn Hn Hall
                (sub_refl_nd TyN1 G Delta n eq_refl HDel Hn)) as Hres.
  unfold phi, fm_subst0 in Hres; simpl in Hres.
  change (tm_subst (scons n TmVar) (tm_shift m)) with (tm_subst0 n (tm_shift m)) in Hres.
  rewrite tm_subst0_shift in Hres.
  exact Hres.
Qed.

Lemma succ_cancel_nd : forall G Delta m n,
  Forall (wf_fm G) Delta ->
  has_type G m TyN1 ->
  has_type G n TyN1 ->
  muIPV_nd G Delta
    (FmIff (FmSub TyN1 TyN1 (TmSucc m) (TmSucc n))
           (FmSub TyN1 TyN1 m n)).
Proof.
  intros G Delta m n HDel Hm Hn.
  pose proof (has_type_wf_ctx _ _ _ Hm) as Hctx.
  pose proof (has_type_Succ G m Hm) as Hsm.
  pose proof (has_type_Succ G n Hn) as Hsn.
  apply ND_AndI.
  - apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := FmSub TyN1 TyN1 (TmSucc m) (TmSucc n) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
    assert (Hor : muIPV_nd G D1 (FmOr (FmEq TyN1 (TmSucc m) (TmSucc n)) (FmSub TyN1 TyN1 (TmSucc m) n))).
    { eapply (nd_iff_l _ _ _ _ _ _ (sub_succ_n1_nd G D1 _ _ HD1 Hsm Hn)).
      apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HDel]. }
    eapply ND_OrE; [exact Hor | |].
    + set (E1 := FmEq TyN1 (TmSucc m) (TmSucc n)).
      assert (HwE1 : wf_fm G E1) by (apply WF_Eq; auto).
      assert (Heq_mn : muIPV_nd G (E1 :: D1) (FmEq TyN1 m n))
        by (apply succ_inj_nd; [constructor; auto | exact Hm | exact Hn | apply nd_hyp0; [exact Hctx | exact HwE1 | exact HD1]]).
      assert (Heq_nm := nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic) G (E1 :: D1) TyN1 m n Hm Hn Heq_mn).
      eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact Hn | exact Hm | exact Hn | exact Heq_nm | apply sub_refl_nd; [reflexivity | constructor; auto | exact Hn]].
    + set (E2 := FmSub TyN1 TyN1 (TmSucc m) n).
      assert (HwE2 : wf_fm G E2) by (apply WF_Sub; auto).
      assert (Htrans : muIPV_nd G (E2 :: D1)
                         (FmImp (FmAnd (FmSub TyN1 TyN1 m (TmSucc m)) E2)
                                (FmSub TyN1 TyN1 m n)))
        by (apply ND_Ax; [constructor; auto | apply (Ax_S5_Trans Intuitionistic G TyN1 TyN1 TyN1 m (TmSucc m) n Hm Hsm Hn)]).
      eapply ND_ImpE; [exact Htrans |].
      apply ND_AndI; [apply n_sub_succ_n_nd; [constructor; auto | exact Hm] | apply nd_hyp0; [exact Hctx | exact HwE2 | exact HD1]].
  - apply succ_sub_mono_nd; auto.
Qed.

Theorem prop_3_7_a_succ_cancel :
  muIPV_prv [TyN1; TyN1]
    (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
           (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
Proof.
  apply ipv_to_prv.
  apply succ_cancel_nd; [constructor | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

(** ** Proposition 3.7(b): Negation-Free Characterization of [\sqsubset] on [\mu]-Types *)

Lemma not_in_sub_body_nd : forall F G Delta z,
  is_closed (TyMu F) = true ->
  Forall (wf_fm G) Delta ->
  has_type G z (unfold_mu F) ->
  muIPV_nd G Delta (FmNot (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)).
Proof.
  intros F G Delta z HcMu HDel Hz.
  pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
  assert (Hinz : has_type G (TmIn F z) (TyMu F)) by (apply T_In; auto).
  assert (Hnz : has_type G (TmNorm z) TyN1) by (eapply T_Norm; exact Hz).
  assert (Hninz : has_type G (TmNorm (TmIn F z)) TyN1) by (eapply T_Norm; exact Hinz).
  apply nd_not_intro; [apply WF_Sub; auto |].
  set (D1 := FmSub (TyMu F) (unfold_mu F) (TmIn F z) z :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
  assert (Hmono : muIPV_nd G D1
                    (FmImp (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)
                           (FmSub TyN1 TyN1 (TmNorm (TmIn F z)) (TmNorm z))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_S5_NormMono Intuitionistic G (TyMu F) (unfold_mu F) (TmIn F z) z Hinz Hz)]).
  assert (Hn_sub : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm (TmIn F z)) (TmNorm z)))
    by (eapply ND_ImpE; [exact Hmono | apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HDel]]).
  assert (HN2 : muIPV_nd G D1 (FmEq TyN1 (TmNorm (TmIn F z)) (TmSucc (TmNorm z))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_N2_In Intuitionistic G F z HcMu Hz)]).
  assert (Hsn_sub : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmSucc (TmNorm z)) (TmNorm z)))
    by (eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hninz | apply has_type_Succ; exact Hnz | exact Hnz | exact HN2 | exact Hn_sub]).
  eapply nd_not_elim; [apply succ_not_sub_self_nd; [exact HD1 | exact Hnz] | exact Hsn_sub].
Qed.

Lemma strict_sub_mu_iff_nd : forall F G Delta y x,
  is_closed (TyMu F) = true ->
  Forall (wf_fm G) Delta ->
  has_type G y (TyMu F) ->
  has_type G x (TyMu F) ->
  muIPV_nd G Delta
    (FmIff (FmStrictSub (TyMu F) (TyMu F) y x)
           (FmSub (TyMu F) (unfold_mu F) y (TmOut x))).
Proof.
  intros F G Delta y x HcMu HDel Hy Hx.
  pose proof (has_type_wf_ctx _ _ _ Hy) as Hctx.
  assert (Hout : has_type G (TmOut x) (unfold_mu F)) by (apply T_Out; exact Hx).
  assert (Hio : has_type G (TmIn F (TmOut x)) (TyMu F)) by (apply T_In; auto).
  assert (Heta : muIPV_nd G Delta (FmEq (TyMu F) (TmIn F (TmOut x)) x))
    by (apply ND_Ax; [exact HDel | apply (Ax_D4_Eta Intuitionistic G F x Hx)]).
  assert (Heta_sym : muIPV_nd G Delta (FmEq (TyMu F) x (TmIn F (TmOut x))))
    by (eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hio | exact Hx | exact Heta]).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub (TyMu F) (TyMu F) y (TmIn F (TmOut x)))
                         (FmOr (FmEq (TyMu F) y (TmIn F (TmOut x)))
                               (FmSub (TyMu F) (unfold_mu F) y (TmOut x))))).
  { rewrite <- (FmGuardEq_same (TyMu F) (FmEq (TyMu F) y (TmIn F (TmOut x)))).
    apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G (TyMu F) F y (TmOut x) HcMu Hy Hout)]. }
  rewrite FmStrictSub_same.
  apply (nd_iff_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [apply WF_And; [apply WF_Sub | apply wf_fm_Not, WF_Eq]; auto | apply WF_Sub; auto | |].
  - set (A := FmAnd (FmSub (TyMu F) (TyMu F) y x) (FmNot (FmEq (TyMu F) y x))).
    assert (HwA : wf_fm G A) by (apply WF_And; [apply WF_Sub | apply wf_fm_Not, WF_Eq]; auto).
    assert (HD1 : Forall (wf_fm G) (A :: Delta)) by (constructor; auto).
    assert (HhypA : muIPV_nd G (A :: Delta) A) by (apply nd_hyp0; auto).
    assert (Hy_sub_x : muIPV_nd G (A :: Delta) (FmSub (TyMu F) (TyMu F) y x))
      by (eapply ND_AndE1; exact HhypA).
    assert (Hy_neq_x : muIPV_nd G (A :: Delta) (FmNot (FmEq (TyMu F) y x)))
      by (eapply ND_AndE2; exact HhypA).
    assert (Hy_sub_io : muIPV_nd G (A :: Delta) (FmSub (TyMu F) (TyMu F) y (TmIn F (TmOut x)))).
    { eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact Hy | exact Hx | exact Hio | apply ipv_weaken1; [exact HwA | exact Heta_sym] | exact Hy_sub_x]. }
    assert (Hor : muIPV_nd G (A :: Delta)
                    (FmOr (FmEq (TyMu F) y (TmIn F (TmOut x)))
                          (FmSub (TyMu F) (unfold_mu F) y (TmOut x)))).
    { eapply (nd_iff_l _ _ _ _ _ _); [apply ipv_weaken1; [exact HwA | exact HS4] | exact Hy_sub_io]. }
    eapply ND_OrE; [exact Hor | | apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HD1]].
    set (E1 := FmEq (TyMu F) y (TmIn F (TmOut x))).
    assert (HwE1 : wf_fm G E1) by (apply WF_Eq; auto).
    apply ND_BotE; [apply WF_Sub; auto |].
    eapply nd_not_elim; [apply ipv_weaken1; [exact HwE1 | exact Hy_neq_x] |].
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hy | exact Hio | exact Hx
      | apply nd_hyp0; [exact Hctx | exact HwE1 | exact HD1]
      | apply ipv_weaken1; [exact HwE1 | apply ipv_weaken1; [exact HwA | exact Heta]] ].
  - set (B := FmSub (TyMu F) (unfold_mu F) y (TmOut x)).
    assert (HwB : wf_fm G B) by (apply WF_Sub; auto).
    assert (HD1 : Forall (wf_fm G) (B :: Delta)) by (constructor; auto).
    assert (HhypB : muIPV_nd G (B :: Delta) B) by (apply nd_hyp0; auto).
    apply ND_AndI.
    + assert (Hy_sub_io : muIPV_nd G (B :: Delta) (FmSub (TyMu F) (TyMu F) y (TmIn F (TmOut x)))).
      { eapply (nd_iff_r _ _ _ _ _ _); [apply ipv_weaken1; [exact HwB | exact HS4] |].
        apply ND_OrI2; [apply WF_Eq; auto | exact HhypB]. }
      eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact Hy | exact Hio | exact Hx | apply ipv_weaken1; [exact HwB | exact Heta] | exact Hy_sub_io].
    + apply nd_not_intro; [apply WF_Eq; auto |].
      set (E := FmEq (TyMu F) y x).
      assert (HwE : wf_fm G E) by (apply WF_Eq; auto).
      assert (Hy_io : muIPV_nd G (E :: B :: Delta) (FmEq (TyMu F) y (TmIn F (TmOut x)))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hy | exact Hx | exact Hio
          | apply nd_hyp0; [exact Hctx | exact HwE | exact HD1]
          | apply ipv_weaken1; [exact HwE | apply ipv_weaken1; [exact HwB | exact Heta_sym]] ]. }
      assert (Hio_sub_out : muIPV_nd G (E :: B :: Delta)
                              (FmSub (TyMu F) (unfold_mu F) (TmIn F (TmOut x)) (TmOut x))).
      { eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hy | exact Hio | exact Hout | exact Hy_io | apply ipv_weaken1; [exact HwE | exact HhypB]]. }
      eapply nd_not_elim;
        [ apply not_in_sub_body_nd; [exact HcMu | constructor; auto | exact Hout]
        | exact Hio_sub_out ].
Qed.

(** Proposition 3.7(b): [\mu\mathsf{IPV} \vdash y \sqsubset_{\tau,\tau} x \leftrightarrow y \sqsubseteq_{\tau,F(\tau)} \out(x)]
    for every closed [\tau = \mu X.\,F(X)]. *)
Theorem prop_3_7_b_strict_sub_mu : forall F,
  is_closed (TyMu F) = true ->
  muIPV_prv [TyMu F; TyMu F]
    (FmIff (FmStrictSub (TyMu F) (TyMu F) (TmVar 0) (TmVar 1))
           (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (TmOut (TmVar 1)))).
Proof.
  intros F HcMu.
  assert (Hctx : wf_ctx [TyMu F; TyMu F] = true)
    by (unfold wf_ctx; simpl; rewrite !HcMu; reflexivity).
  apply ipv_to_prv.
  apply strict_sub_mu_iff_nd;
    [ exact HcMu
    | constructor
    | apply T_Var; [exact Hctx | reflexivity]
    | apply T_Var; [exact Hctx | reflexivity] ].
Qed.

(** Corollary of Proposition 3.7(b): General classical [\Delta^{\sqsubset}_0-\mathsf{IND}]
    (eq. (563), with strict [\sqsubset] guard) is derivable inside [\mu\mathsf{IPV}]
    for ALL closed sorts [\tau]. *)
Theorem subind_classical_in_muIPV : forall G tau rho u phi,
  is_closed tau = true ->
  has_type G u rho ->
  wf_fm (tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G (SubInd_fm Classical tau rho u phi).
Proof.
  intros G tau rho u phi Htau Hu Hphi HD0.
  destruct tau as [| | i | s1 s2 | s1 s2 | F];
    try (apply H_Ax, (Ax_SubInd Intuitionistic G _ rho u phi Htau Hu Hphi HD0)).
  (* Case tau = TyMu F *)
  apply ipv_to_prv.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (Hax : muIPV_nd G [] (SubInd_fm Intuitionistic (TyMu F) rho u phi))
    by (apply ND_Ax; [constructor | apply (Ax_SubInd Intuitionistic G (TyMu F) rho u phi Htau Hu Hphi HD0)]).
  set (Prem := FmBForallSub (TyMu F) rho u
                 (FmImp (FmBForallStrictSub (TyMu F) (TyMu F) (TmVar 0) (fm_ren (up_ren S) phi)) phi)).
  assert (Hphi2 : wf_fm (TyMu F :: TyMu F :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyMu F :: G) (TyMu F :: TyMu F :: G) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  assert (HwPrem : wf_fm G Prem).
  { eapply wf_fm_BForallSub; [exact Htau | exact Hu |].
    apply WF_Imp; [| exact Hphi].
    eapply wf_fm_BForallStrictSub;
      [exact Htau | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hphi2]. }
  apply ND_ImpI; [exact HwPrem |].
  eapply ND_ImpE; [apply ipv_weaken1; [exact HwPrem | exact Hax] |].
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact Htau | exact Hu | constructor; [exact HwPrem | constructor] |].
  set (G1 := TyMu F :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hx : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F)) by (apply T_Out; exact Hx).
  assert (HwIH_out : wf_fm G1 (ind_hyp_ante Intuitionistic (TyMu F) phi))
    by (simpl; eapply wf_fm_BForallSub; [exact Htau | exact Hout | exact Hphi2]).
  apply ND_ImpI; [exact HwIH_out |].
  set (D1 := ind_hyp_ante Intuitionistic (TyMu F) phi
             :: FmSub (TyMu F) rho (TmVar 0) (tm_shift u)
             :: [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1).
  { unfold D1; constructor; [exact HwIH_out |].
    constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] |].
    constructor; [apply wf_fm_weaken; auto | constructor]. }
  assert (HPrem1 : muIPV_nd G1 D1 (fm_shift Prem))
    by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]).
  unfold Prem, fm_shift in HPrem1; rewrite fm_ren_BForallSub in HPrem1.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D1 (TyMu F) rho (TmVar 0) (tm_shift u) _
                Hx (has_type_weaken _ _ _ _ Htau Hu) HPrem1
                (ND_Hyp _ _ _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl)))) as Hstep_x.
  assert (Hstep_x_eq :
    fm_subst0 (TmVar 0)
      (fm_ren (up_ren S)
        (FmImp (FmBForallStrictSub (TyMu F) (TyMu F) (TmVar 0) (fm_ren (up_ren S) phi)) phi)) =
    FmImp (FmBForallStrictSub (TyMu F) (TyMu F) (TmVar 0) (fm_ren (up_ren S) phi)) phi).
  { unfold fm_subst0; rewrite fm_subst_ren.
    transitivity (fm_subst TmVar
      (FmImp (FmBForallStrictSub (TyMu F) (TyMu F) (TmVar 0) (fm_ren (up_ren S) phi)) phi));
      [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
  rewrite Hstep_x_eq in Hstep_x.
  eapply ND_ImpE; [exact Hstep_x |].
  apply (nd_bforall_strict_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact Htau | exact Hx | exact HD1 |].
  set (G2 := TyMu F :: G1).
  assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
  assert (Hy : has_type G2 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hx2 : has_type G2 (TmVar 1) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
  assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (unfold_mu F)) by (apply T_Out; exact Hx2).
  set (D2 := FmStrictSub (TyMu F) (TyMu F) (TmVar 0) (TmVar 1) :: map fm_shift D1).
  assert (HD2 : Forall (wf_fm G2) D2)
    by (constructor; [apply wf_fm_StrictSub; auto | apply Forall_map_fm_shift; auto]).
  assert (Hy_strict : muIPV_nd G2 D2 (FmStrictSub (TyMu F) (TyMu F) (TmVar 0) (TmVar 1)))
    by (apply nd_hyp0; [exact Hctx2 | apply wf_fm_StrictSub; auto | apply Forall_map_fm_shift; auto]).
  assert (Hy_sub_out : muIPV_nd G2 D2 (FmSub (TyMu F) (unfold_mu F) (TmVar 0) (TmOut (TmVar 1))))
    by (eapply (nd_iff_l _ _ _ _ _ _ (strict_sub_mu_iff_nd F G2 D2 _ _ Htau HD2 Hy Hx2)); exact Hy_strict).
  assert (HIH2 : muIPV_nd G2 D2 (fm_shift (ind_hyp_ante Intuitionistic (TyMu F) phi)))
    by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
  simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallSub in HIH2; simpl tm_ren in HIH2.
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G2 D2 (TyMu F) (unfold_mu F) (TmVar 0) (TmOut (TmVar 1)) _
                Hy Hout2 HIH2 Hy_sub_out) as Hres.
  unfold fm_subst0 in Hres.
  rewrite fm_ren_comp, fm_subst_ren in Hres.
  replace (fm_subst (fun x : nat => scons (TmVar 0) TmVar (up_ren S (up_ren S x))) phi)
    with (fm_ren (up_ren S) phi) in Hres; [exact Hres |].
  rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity.
Qed.

(** ** Proposition 3.7(c): Global Cobham Unfolding Principle in [\mu\mathsf{IPV}] *)

Lemma tm_subst0_up_ren_S : forall arg t,
  tm_subst (up_tm (scons arg TmVar)) (tm_ren (up_ren S) t) = t.
Proof.
  intros arg t.
  rewrite tm_subst_ren.
  transitivity (tm_subst TmVar t); [| apply tm_subst_id].
  apply tm_subst_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_subst0_iter_step_cand : forall arg F sigma v0 t b,
  tm_subst0 arg (iter_step_cand F sigma v0 (tm_ren (up_ren S) t) (tm_shift b)) =
  iter_step_cand F sigma (tm_subst0 arg v0) t b.
Proof.
  intros arg F sigma v0 t b.
  unfold iter_step_cand, tm_subst0.
  rewrite !tm_subst_comp, !tm_subst_ren.
  set (br1 := TmIter F sigma (TmVar 0)
                (tm_ren (up_ren S) (tm_ren (up_ren S) t))
                (tm_shift (tm_shift b))).
  set (br0 := TmIter F sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b)).
  apply tm_subst_ext; intros [|i]; simpl; [| reflexivity].
  f_equal; f_equal.
  unfold br1, br0; simpl.
  f_equal.
  - rewrite !tm_ren_comp, tm_subst_ren.
    rewrite tm_ren_as_subst.
    apply tm_subst_ext; intros [|k]; reflexivity.
  - unfold tm_shift; rewrite !tm_ren_comp, tm_subst_ren.
    rewrite tm_ren_as_subst.
    apply tm_subst_ext; intro k; reflexivity.
Qed.

Section GlobalCobhamUnfolding.
  Variable G : ctx.
  Variable F sigma rho_b rho_u : ty.
  Variable u t b : tm.
  Variable Phi : fm.

  Hypothesis HcMu : is_closed (TyMu F) = true.
  Hypothesis Hcsig : is_closed sigma = true.
  Hypothesis Hu : has_type G u rho_u.
  Hypothesis Ht : has_type (ty_subst0 sigma F :: G) t sigma.
  Hypothesis Hb : has_type G b rho_b.
  Hypothesis HwPhi : wf_fm (TyMu F :: G) Phi.
  Hypothesis HD0Phi : is_Delta0 Phi.

  (** Shifted [\mathsf{iter}^b_z(w, t)] and candidate [\tilde{r}(\out(w))]
      in context [w : \mu X.\,F(X), \Gamma]. *)
  Definition cobham_iter_w : tm :=
    TmIter F sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b).

  Definition cobham_cand_out_w : tm :=
    iter_step_cand F sigma (TmOut (TmVar 0)) (tm_ren (up_ren S) t) (tm_shift b).

  Definition cobham_Psi : fm :=
    FmAnd Phi (FmEq sigma cobham_iter_w cobham_cand_out_w).

  (** Step obligation of Proposition 3.7(c):
      For all [w \sqsubseteq u], assuming [\Psi(w')] for all [w' \sqsubseteq \out(w)]
      implies both [|\tilde{r}(\out(w))| \sqsubseteq |b|] and
      [\mathsf{iter}^b_z(w, t) = \tilde{r}(\out(w)) \to \Phi(w)]. *)
  Definition cobham_step_obligation : fm :=
    FmBForallSub (TyMu F) rho_u u
      (FmImp (ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi)
             (FmAnd (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                    (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi))).

  Lemma has_type_cobham_t1 :
    has_type (ty_subst0 sigma F :: TyMu F :: G) (tm_ren (up_ren S) t) sigma.
  Proof.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof (is_closed_subst0 sigma F Hcsig HcMu) as HcFs.
    apply (has_type_ren (ty_subst0 sigma F :: G) (ty_subst0 sigma F :: TyMu F :: G)
             (up_ren S) t sigma Ht).
    - repeat (apply wf_ctx_cons; auto).
    - intros [|k] a Hk; exact Hk.
  Qed.

  Lemma has_type_cobham_iter_w :
    has_type (TyMu F :: G) cobham_iter_w sigma.
  Proof.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    unfold cobham_iter_w.
    eapply T_Iter;
      [ exact Hcsig
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_cobham_t1
      | eapply has_type_weaken; eauto ].
  Qed.

  Lemma has_type_cobham_cand_out_w :
    has_type (TyMu F :: G) cobham_cand_out_w sigma.
  Proof.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    unfold cobham_cand_out_w.
    eapply has_type_iter_step_cand;
      [ exact HcMu
      | exact Hcsig
      | apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_cobham_t1
      | eapply has_type_weaken; eauto ].
  Qed.

  Lemma wf_fm_cobham_Psi :
    wf_fm (TyMu F :: G) cobham_Psi.
  Proof.
    apply WF_And; [exact HwPhi |].
    apply WF_Eq; [apply has_type_cobham_iter_w | apply has_type_cobham_cand_out_w].
  Qed.

  Lemma prop_3_7_c_Psi_all :
    muIPV_prv G cobham_step_obligation ->
    muIPV_prv G (FmBForallSub (TyMu F) rho_u u cobham_Psi).
  Proof.
    intro Hstep.
    apply ipv_to_prv.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    pose proof wf_fm_cobham_Psi as HwPsi.
    assert (HD0Psi : is_Delta0 cobham_Psi)
      by (apply D0_And; [exact HD0Phi | apply D0_Eq]).
    assert (Hax : muIPV_nd G [] (SubInd_fm Intuitionistic (TyMu F) rho_u u cobham_Psi))
      by (apply ND_Ax; [constructor | apply (Ax_SubInd Intuitionistic G (TyMu F) rho_u u cobham_Psi HcMu Hu HwPsi HD0Psi)]).
    eapply ND_ImpE; [exact Hax |].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HcMu | exact Hu | constructor |].
    set (G1 := TyMu F :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hw : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hout : has_type G1 (TmOut (TmVar 0)) (unfold_mu F)) by (apply T_Out; exact Hw).
    assert (HwIH : wf_fm G1 (ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi)).
    { simpl; eapply wf_fm_BForallSub; [exact HcMu | exact Hout |].
      apply (wf_fm_ren G1 (TyMu F :: G1) (up_ren S) cobham_Psi HwPsi);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D1 := [ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi;
                FmSub (TyMu F) rho_u (TmVar 0) (tm_shift u)]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [exact HwIH | constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] | constructor]]).
    assert (Hstep1 : muIPV_nd G1 D1 (fm_shift cobham_step_obligation))
      by (apply prv_to_ipv; [exact HD1 | apply H_Weak; [exact HcMu | exact Hstep]]).
    unfold cobham_step_obligation, fm_shift in Hstep1; rewrite fm_ren_BForallSub in Hstep1.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 (TyMu F) rho_u (TmVar 0) (tm_shift u) _
                  Hw (has_type_weaken _ _ _ _ HcMu Hu) Hstep1
                  (ND_Hyp _ _ _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl)))) as Hob.
    assert (Hob_eq :
      fm_subst0 (TmVar 0)
        (fm_ren (up_ren S)
          (FmImp (ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi)
                 (FmAnd (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                        (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi)))) =
      FmImp (ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi)
            (FmAnd (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                   (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi))).
    { unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar
        (FmImp (ind_hyp_ante Intuitionistic (TyMu F) cobham_Psi)
               (FmAnd (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                      (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi))));
        [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
    rewrite Hob_eq in Hob.
    assert (Hboth : muIPV_nd G1 D1
                      (FmAnd (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                             (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi)))
      by (eapply ND_ImpE; [exact Hob | apply ND_Hyp; [exact Hctx1 | exact HD1 | left; reflexivity]]).
    assert (Hguard : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b))))
      by (eapply ND_AndE1; exact Hboth).
    assert (HimpPhi : muIPV_nd G1 D1 (FmImp (FmEq sigma cobham_iter_w cobham_cand_out_w) Phi))
      by (eapply ND_AndE2; exact Hboth).
    assert (HI1 : muIPV_nd G1 D1
                    (FmImp (FmSub TyN1 TyN1 (TmNorm cobham_cand_out_w) (TmNorm (tm_shift b)))
                           (FmEq sigma
                             (TmIter F sigma (TmIn F (TmOut (TmVar 0))) (tm_ren (up_ren S) t) (tm_shift b))
                             cobham_cand_out_w))).
    { apply ND_Ax; [exact HD1 |].
      unfold cobham_cand_out_w.
      apply (Ax_I1 Intuitionistic G1 F sigma rho_b (TmOut (TmVar 0)) (tm_ren (up_ren S) t) (tm_shift b)
               HcMu Hcsig Hout has_type_cobham_t1 (has_type_weaken _ _ _ _ HcMu Hb)). }
    assert (Heq_io : muIPV_nd G1 D1
                       (FmEq sigma
                         (TmIter F sigma (TmIn F (TmOut (TmVar 0))) (tm_ren (up_ren S) t) (tm_shift b))
                         cobham_cand_out_w))
      by (eapply ND_ImpE; [exact HI1 | exact Hguard]).
    assert (Heta : muIPV_nd G1 D1 (FmEq (TyMu F) (TmIn F (TmOut (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Eta Intuitionistic G1 F (TmVar 0) Hw)]).
    set (f_iter := TmIter F sigma (TmVar 0)
                     (tm_ren (up_ren S) (tm_ren (up_ren S) t))
                     (tm_shift (tm_shift b))).
    assert (Hf_iter : has_type (TyMu F :: G1) f_iter sigma).
    { unfold f_iter; eapply T_Iter.
      - exact Hcsig.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
      - pose proof (is_closed_subst0 sigma F Hcsig HcMu) as HcFs.
        apply (has_type_ren _ (ty_subst0 sigma F :: TyMu F :: G1) (up_ren S) _ sigma has_type_cobham_t1);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk].
      - apply has_type_weaken; [exact HcMu | eapply has_type_weaken; eauto]. }
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 (TyMu F) sigma f_iter (TmIn F (TmOut (TmVar 0))) (TmVar 0)
                  Hf_iter (T_In _ _ _ HcMu Hout) Hw Heta) as Hiter_cong.
    assert (Hsub_f1 : tm_subst0 (TmIn F (TmOut (TmVar 0))) f_iter =
                      TmIter F sigma (TmIn F (TmOut (TmVar 0))) (tm_ren (up_ren S) t) (tm_shift b)).
    { unfold f_iter, tm_subst0; simpl.
      rewrite tm_subst0_up_ren_S.
      change (tm_subst (scons (TmIn F (TmOut (TmVar 0))) TmVar) (tm_shift (tm_shift b)))
        with (tm_subst0 (TmIn F (TmOut (TmVar 0))) (tm_shift (tm_shift b))).
      rewrite tm_subst0_shift; reflexivity. }
    assert (Hsub_f2 : tm_subst0 (TmVar 0) f_iter = cobham_iter_w).
    { unfold f_iter, cobham_iter_w, tm_subst0; simpl.
      rewrite tm_subst0_up_ren_S.
      change (tm_subst (scons (TmVar 0) TmVar) (tm_shift (tm_shift b)))
        with (tm_subst0 (TmVar 0) (tm_shift (tm_shift b))).
      rewrite tm_subst0_shift; reflexivity. }
    rewrite Hsub_f1, Hsub_f2 in Hiter_cong.
    assert (Hio_iter : has_type G1 (TmIter F sigma (TmIn F (TmOut (TmVar 0))) (tm_ren (up_ren S) t) (tm_shift b)) sigma)
      by exact (T_Iter G1 F sigma rho_b (TmIn F (TmOut (TmVar 0))) (tm_ren (up_ren S) t) (tm_shift b)
                  Hcsig (T_In _ _ _ HcMu Hout) has_type_cobham_t1 (has_type_weaken _ _ _ _ HcMu Hb)).
    assert (Heq_w : muIPV_nd G1 D1 (FmEq sigma cobham_iter_w cobham_cand_out_w)).
    { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ apply has_type_cobham_iter_w
        | exact Hio_iter
        | apply has_type_cobham_cand_out_w
        | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [ exact Hio_iter
            | apply has_type_cobham_iter_w
            | exact Hiter_cong ]
        | exact Heq_io ]. }
    apply ND_AndI; [eapply ND_ImpE; [exact HimpPhi | exact Heq_w] | exact Heq_w].
  Qed.

  (** Proposition 3.7(c), Part 1: [\mu\mathsf{IPV} \vdash \forall w \sqsubseteq u.\,\Phi(w)] *)
  Theorem prop_3_7_c_cobham_invariant :
    muIPV_prv G cobham_step_obligation ->
    muIPV_prv G (FmBForallSub (TyMu F) rho_u u Phi).
  Proof.
    intro Hstep.
    pose proof (prop_3_7_c_Psi_all Hstep) as HPsi.
    apply ipv_to_prv.
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HcMu | exact Hu | constructor |].
    simpl.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    set (G1 := TyMu F :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hw : has_type G1 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    set (D1 := [FmSub (TyMu F) rho_u (TmVar 0) (tm_shift u)]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; [exact Hw | apply has_type_weaken; auto] | constructor]).
    assert (HPsi1 : muIPV_nd G1 D1 (fm_shift (FmBForallSub (TyMu F) rho_u u cobham_Psi))).
    { apply prv_to_ipv; [exact HD1 |].
      apply H_Weak; [exact HcMu | exact HPsi]. }
    unfold fm_shift in HPsi1; rewrite fm_ren_BForallSub in HPsi1.
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 (TyMu F) rho_u (TmVar 0) (tm_shift u) _
                  Hw (has_type_weaken _ _ _ _ HcMu Hu) HPsi1
                  (ND_Hyp _ _ _ _ _ Hctx1 HD1 (or_introl eq_refl))) as Hinst.
    replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) cobham_Psi)) with cobham_Psi in Hinst.
    - eapply ND_AndE1; exact Hinst.
    - symmetry; unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar cobham_Psi);
        [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
  Qed.

  (** Proposition 3.7(c), Part 2: Unobstructed recursive equation
      [\mathsf{in}(v) \sqsubseteq u \to \mathsf{iter}^b_z(\mathsf{in}(v), t) =_\sigma \tilde{r}(v)] *)
  Theorem prop_3_7_c_cobham_unfold : forall v,
    has_type G v (unfold_mu F) ->
    muIPV_prv G cobham_step_obligation ->
    muIPV_prv G
      (FmImp (FmSub (TyMu F) rho_u (TmIn F v) u)
             (FmEq sigma (TmIter F sigma (TmIn F v) t b)
                         (iter_step_cand F sigma v t b))).
  Proof.
    intros v Hv Hstep.
    pose proof (prop_3_7_c_Psi_all Hstep) as HPsi.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
    assert (Hinv : has_type G (TmIn F v) (TyMu F)) by (apply T_In; auto).
    apply ipv_to_prv.
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub (TyMu F) rho_u (TmIn F v) u]).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (HPsi_nd : muIPV_nd G D1 (FmBForallSub (TyMu F) rho_u u cobham_Psi))
      by (apply prv_to_ipv; [exact HD1 | exact HPsi]).
    pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G D1 (TyMu F) rho_u (TmIn F v) u cobham_Psi
                  Hinv Hu HPsi_nd
                  (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hinst.
    unfold cobham_Psi, fm_subst0 in Hinst.
    pose proof (ND_AndE2 _ _ _ _ _ _ Hinst) as Heq1.
    change (muIPV_nd G D1
              (FmEq sigma (tm_subst0 (TmIn F v) cobham_iter_w)
                          (tm_subst0 (TmIn F v) cobham_cand_out_w))) in Heq1.
    assert (Hlhs : tm_subst0 (TmIn F v) cobham_iter_w = TmIter F sigma (TmIn F v) t b).
    { unfold cobham_iter_w, tm_subst0; simpl.
      rewrite tm_subst0_up_ren_S.
      change (tm_subst (scons (TmIn F v) TmVar) (tm_shift b)) with (tm_subst0 (TmIn F v) (tm_shift b)).
      rewrite tm_subst0_shift; reflexivity. }
    assert (Hrhs : tm_subst0 (TmIn F v) cobham_cand_out_w =
                   iter_step_cand F sigma (TmOut (TmIn F v)) t b).
    { unfold cobham_cand_out_w.
      rewrite tm_subst0_iter_step_cand; reflexivity. }
    rewrite Hlhs, Hrhs in Heq1.
    assert (Hbeta : muIPV_nd G D1 (FmEq (unfold_mu F) (TmOut (TmIn F v)) v))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Beta Intuitionistic G F v HcMu Hv)]).
    set (f_cand := iter_step_cand F sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b)).
    assert (Hf_cand : has_type (unfold_mu F :: G) f_cand sigma).
    { pose proof (is_closed_unfold_mu F HcMu) as HcUnf.
      pose proof (is_closed_subst0 sigma F Hcsig HcMu) as HcFs.
      unfold f_cand; eapply has_type_iter_step_cand;
        [ exact HcMu
        | exact Hcsig
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | apply (has_type_ren (ty_subst0 sigma F :: G) (ty_subst0 sigma F :: unfold_mu F :: G)
                   (up_ren S) t sigma Ht);
            [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]
        | eapply has_type_weaken; eauto ]. }
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G D1 (unfold_mu F) sigma f_cand (TmOut (TmIn F v)) v
                  Hf_cand (T_Out _ _ _ Hinv) Hv Hbeta) as Hcand_cong.
    unfold f_cand in Hcand_cong.
    rewrite !tm_subst0_iter_step_cand in Hcand_cong; simpl in Hcand_cong.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact (T_Iter G F sigma rho_b (TmIn F v) t b Hcsig Hinv Ht Hb)
      | exact (has_type_iter_step_cand G F sigma rho_b (TmOut (TmIn F v)) t b HcMu Hcsig (T_Out _ _ _ Hinv) Ht Hb)
      | exact (has_type_iter_step_cand G F sigma rho_b v t b HcMu Hcsig Hv Ht Hb)
      | exact Heq1
      | exact Hcand_cong ].
  Qed.

End GlobalCobhamUnfolding.

(** ** Lemma 3.8(a)-(d): Derived Structural Induction Principles in [\mu\mathsf{IPV}] *)

(** Lemma 3.8(a): Unbounded Well-Founded Structural Induction *)
Theorem lemma_3_8_a_unbounded_ind : forall G tau phi,
  is_closed tau = true ->
  wf_fm (tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G
    (FmImp
      (FmForall tau (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi)) phi))
      (FmForall tau phi)).
Proof.
  intros G tau phi Htau Hphi HD0.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx1.
  unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ Hctx].
  apply ipv_to_prv.
  set (Glob := FmForall tau (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi)) phi)).
  assert (Hphi2 : wf_fm (tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (tau :: G) (tau :: tau :: G) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  assert (HwGlob : wf_fm G Glob).
  { apply WF_Forall; [exact Htau |].
    apply WF_Imp; [| exact Hphi].
    eapply wf_fm_BForallStrictSub;
      [exact Htau | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | exact Hphi2]. }
  apply ND_ImpI; [exact HwGlob |].
  apply ND_ForallI; [exact Htau | exact Hctx | constructor; [exact HwGlob | constructor] |].
  simpl.
  set (G1 := tau :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hu : has_type G1 (TmVar 0) tau) by (apply T_Var; [exact Hctx1 | reflexivity]).
  set (phi1 := fm_ren (up_ren S) phi).
  assert (HD0_1 : is_Delta0 phi1) by (apply is_Delta0_ren; exact HD0).
  pose proof (subind_classical_in_muIPV G1 tau tau (TmVar 0) phi1 Htau Hu Hphi2 HD0_1) as Hsubind.
  set (D1 := [fm_shift Glob]).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (constructor; [apply wf_fm_weaken; auto | constructor]).
  assert (Hsubind_nd : muIPV_nd G1 D1 (SubInd_fm Classical tau tau (TmVar 0) phi1))
    by (apply prv_to_ipv; [exact HD1 | exact Hsubind]).
  assert (Hstep : muIPV_nd G1 D1
                    (FmBForallSub tau tau (TmVar 0)
                      (FmImp (ind_hyp_ante Classical tau phi1) phi1))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact Htau | exact Hu | exact HD1 |].
    set (G2 := tau :: G1).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G2 (TmVar 0) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
    set (D2 := [FmSub tau tau (TmVar 0) (TmVar 1); fm_shift (fm_shift Glob)]).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [apply WF_Sub; [exact Hx | apply T_Var; [exact Hctx2 | reflexivity]] |].
      constructor; [apply wf_fm_weaken; [exact Htau | apply wf_fm_weaken; auto] | constructor]. }
    assert (HGlob2 : muIPV_nd G2 D2 (fm_shift (fm_shift Glob)))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
    unfold Glob in HGlob2.
    pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hx HGlob2) as Hinst.
    change (muIPV_nd G2 D2
              (fm_subst0 (TmVar 0)
                (fm_ren (up_ren S)
                  (fm_ren (up_ren S)
                    (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi)) phi))))) in Hinst.
    replace (fm_subst0 (TmVar 0)
              (fm_ren (up_ren S)
                (fm_ren (up_ren S)
                  (FmImp (FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi)) phi))))
      with (FmImp (ind_hyp_ante Classical tau phi1) phi1) in Hinst; [exact Hinst |].
    unfold ind_hyp_ante, phi1.
    destruct tau;
      (unfold FmBForallStrictSub, fm_subst0; rewrite FmStrictSub_same; simpl;
       rewrite !fm_ren_comp, !fm_subst_ren, !fm_ren_as_subst;
       f_equal;
       [ f_equal; f_equal; apply fm_subst_ext; intros [|k]; reflexivity
       | apply fm_subst_ext; intros [|k]; reflexivity ]). }
  assert (Hall : muIPV_nd G1 D1 (FmBForallSub tau tau (TmVar 0) phi1))
    by (eapply ND_ImpE; [exact Hsubind_nd | exact Hstep]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D1 tau tau (TmVar 0) (TmVar 0) phi1 Hu Hu Hall
                (sub_refl_nd tau G1 D1 (TmVar 0) Htau HD1 Hu)) as Hres.
  replace (fm_subst0 (TmVar 0) phi1) with phi in Hres; [exact Hres |].
  symmetry; unfold phi1, fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** Generalized list induction in [\mathsf{ND}^{\mathrm{i}}] over any axiom set [Ax]
    extending [\mu\mathsf{PV}]'s base axioms that provides [\mathsf{SubInd}] for
    [\text{up\_ren } S\;\varphi] on [\tau^*]. Reused for both Lemma 3.8(b) and Proposition 3.9. *)
Definition list_ind_step_fm (tau : ty) (phi : fm) : fm :=
  FmForall tau
    (FmForall (TyList tau)
      (FmImp (fm_ren (up_ren S) phi)
             (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0))
                              (fun i => TmVar (S (S i)))) phi))).

Definition list_ind_fm (tau : ty) (phi : fm) : fm :=
  FmImp (FmAnd (fm_subst0 (TmNil tau) phi) (list_ind_step_fm tau phi))
        (FmForall (TyList tau) phi).

Lemma wf_fm_list_ind_step : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  wf_fm G (list_ind_step_fm tau phi).
Proof.
  intros G tau phi Htau Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  unfold wf_ctx in HctxL; simpl in HctxL; apply andb_true_iff in HctxL as [HcL Hctx].
  apply WF_Forall; [exact Htau |].
  apply WF_Forall; [exact HcL |].
  assert (Hctx2 : wf_ctx (TyList tau :: tau :: G) = true)
    by (repeat (apply wf_ctx_cons; auto)).
  apply WF_Imp.
  - apply (wf_fm_ren (TyList tau :: G) (TyList tau :: tau :: G) (up_ren S) phi Hphi Hctx2).
    intros [|k] a Hk; exact Hk.
  - apply (wf_fm_subst (TyList tau :: G) (TyList tau :: tau :: G) _ phi Hphi Hctx2).
    intros [|k] a Hk; simpl in *.
    + inversion Hk; subst.
      apply has_type_Cons; [apply T_Var; [exact Hctx2 | reflexivity] | apply T_Var; [exact Hctx2 | reflexivity]].
    + apply T_Var; [exact Hctx2 | exact Hk].
Qed.

Lemma gen_list_ind_nd : forall Ax G tau phi,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom Intuitionistic G0 psi -> Ax G0 psi) ->
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  Ax (TyList tau :: G)
     (SubInd_fm Intuitionistic (TyList tau) (TyList tau) (TmVar 0) (fm_ren (up_ren S) phi)) ->
  nd_prv Intuitionistic Ax G [] (list_ind_fm tau phi).
Proof.
  intros Ax G tau phi HAx_wf Hbase Htau Hphi Hsub_ax.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  unfold wf_ctx in HctxL; simpl in HctxL; apply andb_true_iff in HctxL as [_ Hctx].
  set (Prem := FmAnd (fm_subst0 (TmNil tau) phi) (list_ind_step_fm tau phi)).
  assert (HwNil : wf_fm G (fm_subst0 (TmNil tau) phi))
    by (eapply wf_fm_subst0; [exact Hphi | apply has_type_Nil; auto]).
  assert (HwStep : wf_fm G (list_ind_step_fm tau phi))
    by (apply wf_fm_list_ind_step; auto).
  assert (HwPrem : wf_fm G Prem) by (apply WF_And; auto).
  apply ND_ImpI; [exact HwPrem |].
  apply ND_ForallI; [exact HcL | exact Hctx | constructor; [exact HwPrem | constructor] |].
  simpl.
  set (G1 := TyList tau :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hu : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx1 | reflexivity]).
  set (phi1 := fm_ren (up_ren S) phi).
  assert (Hphi1 : wf_fm (TyList tau :: G1) phi1).
  { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: G1) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (D1 := [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply wf_fm_weaken; auto | constructor]).
  assert (Hsubind : nd_prv Intuitionistic Ax G1 D1
                      (SubInd_fm Intuitionistic (TyList tau) (TyList tau) (TmVar 0) phi1))
    by (apply ND_Ax; [exact HD1 | exact Hsub_ax]).
  assert (Hstep_all : nd_prv Intuitionistic Ax G1 D1
                        (FmBForallSub (TyList tau) (TyList tau) (TmVar 0)
                          (FmImp (ind_hyp_ante Intuitionistic (TyList tau) phi1) phi1))).
  { apply (nd_bforall_sub_intro Intuitionistic Ax HAx_wf);
      [exact HcL | exact Hu | exact HD1 |].
    set (G2 := TyList tau :: G1).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hout : has_type G2 (TmOut (TmVar 0)) (unfold_mu (FList tau)))
      by (apply T_Out; exact Hx).
    assert (Hout' : has_type G2 (TmOut (TmVar 0)) (TySum TyOne (TyProd tau (TyList tau))))
      by (rewrite <- unfold_mu_FList; exact Hout).
    assert (HwIH : wf_fm G2 (ind_hyp_ante Intuitionistic (TyList tau) phi1)).
    { simpl; eapply wf_fm_BForallSub; [exact HcL | exact Hout |].
      apply (wf_fm_ren (TyList tau :: G1) (TyList tau :: G2) (up_ren S) phi1 Hphi1);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D2 := [ind_hyp_ante Intuitionistic (TyList tau) phi1;
                FmSub (TyList tau) (TyList tau) (TmVar 0) (TmVar 1);
                fm_shift (fm_shift Prem)]).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply T_Var; [exact Hctx2 | reflexivity]] |].
      constructor; [apply wf_fm_weaken; [exact HcL | apply wf_fm_weaken; auto] | constructor]. }
    assert (HcProd : is_closed (TyProd tau (TyList tau)) = true)
      by (apply is_closed_Prod; auto).
    assert (Hexh : nd_prv Intuitionistic Ax G2 D2
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                               (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
                       (FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                               (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))))
      by (apply ND_Ax; [exact HD2 | apply Hbase, (Ax_D3_Exhaust Intuitionistic G2 TyOne (TyProd tau (TyList tau)) (TmOut (TmVar 0)) Hout')]).
    eapply ND_OrE; [exact Hexh | |].
    - (* Nil case *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                          (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
      assert (HwExL : wf_fm G2 ExL).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout' |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HcProd | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic Ax HAx_wf
                G2 (ExL :: D2) TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                      (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout' | apply nd_hyp0; auto |].
      set (G3 := TyOne :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                         (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))
                 :: map fm_shift (ExL :: D2)).
      assert (Hu0 : has_type G3 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) (TyList tau)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne (TyProd tau (TyList tau))))
        by (rewrite <- unfold_mu_FList; apply T_Out; exact Hx3).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hu0 | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inl; [exact HcProd | exact Hu0]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : nd_prv Intuitionistic Ax G3 D3
                          (FmEq (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 1))
                                (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hu0 | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inl; [exact HcProd | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hu_unit : nd_prv Intuitionistic Ax G3 D3 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD3 | apply Hbase, (Ax_D1_One Intuitionistic G3 (TmVar 0) Hu0)]).
      assert (Hf_in_inl : has_type (TyOne :: G3)
                            (TmIn (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))) (TyList tau)).
      { apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inl; [exact HcProd | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      pose proof (nd_eq_cong Intuitionistic Ax HAx_wf
                    G3 D3 TyOne (TyList tau)
                    (TmIn (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                    (TmVar 0) TmUnit Hf_in_inl Hu0 (T_Unit G3 Hctx3) Hu_unit) as Hin_inl_eq.
      unfold tm_subst0 in Hin_inl_eq; simpl in Hin_inl_eq.
      assert (Hf_in : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G3)
                        (TmIn (FList tau) (TmVar 0)) (TyList tau)).
      { change (TyList tau) with (TyMu (FList tau)) at 2.
        apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcProd] | exact Hctx3] | reflexivity]]. }
      pose proof (nd_eq_cong Intuitionistic Ax HAx_wf
                    G3 D3 (TySum TyOne (TyProd tau (TyList tau))) (TyList tau)
                    (TmIn (FList tau) (TmVar 0))
                    (TmOut (TmVar 1)) (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))
                    Hf_in Hout3 (T_Inl G3 TyOne (TyProd tau (TyList tau)) _ HcProd Hu0) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : nd_prv Intuitionistic Ax G3 D3 (FmEq (TyList tau) (TmIn (FList tau) (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply Hbase, (Ax_D4_Eta Intuitionistic G3 (FList tau) (TmVar 1) Hx3)]).
      assert (Hnil_eq_x : nd_prv Intuitionistic Ax G3 D3 (FmEq (TyList tau) (TmNil tau) (TmVar 1))).
      { apply (nd_eq_sym Intuitionistic Ax HAx_wf G3 D3 (TyList tau) (TmVar 1) (TmNil tau) Hx3 (has_type_Nil G3 tau Htau Hctx3)).
        eapply (nd_eq_trans Intuitionistic Ax HAx_wf);
          [ exact Hx3 | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inl; [exact HcProd | exact Hu0]] | apply has_type_Nil; auto
          | eapply (nd_eq_trans Intuitionistic Ax HAx_wf);
              [ exact Hx3 | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; exact Hout3] | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inl; [exact HcProd | exact Hu0]]
              | eapply (nd_eq_sym Intuitionistic Ax HAx_wf); [change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; exact Hout3] | exact Hx3 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inl_eq ]. }
      assert (HPrem3 : nd_prv Intuitionistic Ax G3 D3 (fm_shift (fm_shift (fm_shift Prem)))).
      { apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]. }
      pose proof (ND_AndE1 _ _ _ _ _ _ HPrem3) as Hbase3.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyList tau :: G3) P3).
      { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Hsub_nil : fm_subst0 (TmNil tau) P3 = fm_shift (fm_shift (fm_shift (fm_subst0 (TmNil tau) phi)))).
      { unfold P3, fm_shift, fm_subst0; rewrite !fm_ren_comp, !fm_ren_subst, fm_subst_ren.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      assert (Hsub_x : fm_subst0 (TmVar 1) P3 = fm_shift phi1).
      { unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      rewrite <- Hsub_x.
      eapply ND_EqE; [exact HwP3 | exact Hnil_eq_x | rewrite Hsub_nil; exact Hbase3].
    - (* Cons case *)
      set (ExR := FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                          (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
      assert (HwExR : wf_fm G2 ExR).
      { eapply wf_fm_BExistsSub; [exact HcProd | exact Hout' |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic Ax HAx_wf
                G2 (ExR :: D2) (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                      (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout' | apply nd_hyp0; auto |].
      set (G3 := TyProd tau (TyList tau) :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                         (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                 :: map fm_shift (ExR :: D2)).
      assert (Hp : has_type G3 (TmVar 0) (TyProd tau (TyList tau))) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Ha : has_type G3 (TmFst (TmVar 0)) tau) by (eapply T_Fst; exact Hp).
      assert (Hell : has_type G3 (TmSnd (TmVar 0)) (TyList tau)) by (eapply T_Snd; exact Hp).
      assert (Hx3 : has_type G3 (TmVar 1) (TyList tau)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne (TyProd tau (TyList tau))))
        by (rewrite <- unfold_mu_FList; exact (T_Out _ (FList tau) _ Hx3)).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hp | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] |].
        apply Forall_map_fm_shift; [exact HcProd | constructor; auto]. }
      assert (Hp_sub_out : nd_prv Intuitionistic Ax G3 D3
                             (FmSub (TyProd tau (TyList tau)) (unfold_mu (FList tau)) (TmVar 0) (TmOut (TmVar 1)))).
      { rewrite unfold_mu_FList.
        unfold D3; apply nd_hyp0; [exact Hctx3 | apply WF_Sub; [exact Hp | exact Hout3] | constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [exact HcProd | constructor; auto]]]. }
      assert (Heq_out : nd_prv Intuitionistic Ax G3 D3
                          (FmEq (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 1))
                                (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hp | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [exact HcProd | constructor; auto]]).
      assert (Hp_eta : nd_prv Intuitionistic Ax G3 D3
                         (FmEq (TyProd tau (TyList tau)) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        by (apply ND_Ax; [exact HD3 | apply Hbase, (Ax_D2_Eta Intuitionistic G3 tau (TyList tau) (TmVar 0) Hp)]).
      assert (HS2 : nd_prv Intuitionistic Ax G3 D3
                      (FmIff (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0))
                                    (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                             (FmOr (FmOr (FmGuardEq (TyList tau) (TyProd tau (TyList tau))
                                           (FmEq (TyList tau) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
                                         (FmSub (TyList tau) tau (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
                                   (FmSub (TyList tau) (TyList tau) (TmSnd (TmVar 0)) (TmSnd (TmVar 0))))))
        by (apply ND_Ax; [exact HD3 | apply Hbase, (Ax_S2 Intuitionistic G3 (TyList tau) tau (TyList tau) (TmSnd (TmVar 0)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hell Ha Hell)]).
      assert (Hell_sub_pair : nd_prv Intuitionistic Ax G3 D3
                                (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0))
                                       (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
      { eapply (nd_iff_r _ _ _ _ _ _ HS2).
        apply ND_OrI2.
        - apply WF_Or; [apply wf_fm_GuardEq; [exact Hctx3 | discriminate] | apply WF_Sub; auto].
        - apply (sub_refl_gen_nd Ax (TyList tau) G3 D3 (TmSnd (TmVar 0)) HAx_wf Hbase HcL HD3 Hell). }
      assert (Hell_sub_p : nd_prv Intuitionistic Ax G3 D3
                             (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0)) (TmVar 0))).
      { eapply (nd_sub_eq_r Intuitionistic Ax HAx_wf);
          [ exact Hell | exact (T_Pair _ _ _ _ _ Ha Hell) | exact Hp
          | eapply (nd_eq_sym Intuitionistic Ax HAx_wf); [exact Hp | exact (T_Pair _ _ _ _ _ Ha Hell) | exact Hp_eta]
          | exact Hell_sub_pair ]. }
      assert (Hell_sub_out : nd_prv Intuitionistic Ax G3 D3
                               (FmSub (TyList tau) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)))).
      { eapply ND_ImpE.
        - apply ND_Ax; [exact HD3 | apply Hbase, (Ax_S5_Trans Intuitionistic G3 (TyList tau) (TyProd tau (TyList tau)) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmVar 0) (TmOut (TmVar 1)) Hell Hp (T_Out _ _ _ Hx3))].
        - apply ND_AndI; [exact Hell_sub_p | exact Hp_sub_out]. }
      assert (HIH3 : nd_prv Intuitionistic Ax G3 D3
                       (fm_shift (ind_hyp_ante Intuitionistic (TyList tau) phi1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH3; unfold fm_shift in HIH3; rewrite fm_ren_BForallSub in HIH3; simpl tm_ren in HIH3.
      pose proof (nd_bforall_sub_elim Intuitionistic Ax HAx_wf
                    G3 D3 (TyList tau) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)) _
                    Hell (T_Out _ _ _ Hx3) HIH3 Hell_sub_out) as Hphi_ell.
      assert (HPrem3 : nd_prv Intuitionistic Ax G3 D3 (fm_shift (fm_shift (fm_shift Prem))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]).
      pose proof (ND_AndE2 _ _ _ _ _ _ HPrem3) as Hstep3.
      pose proof (ND_ForallE _ _ _ _ _ _ (TmFst (TmVar 0)) Ha Hstep3) as Hstep3a.
      pose proof (ND_ForallE _ _ _ _ _ _ (TmSnd (TmVar 0)) Hell Hstep3a) as Hstep3b.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyList tau :: G3) P3).
      { apply (wf_fm_ren (TyList tau :: G) (TyList tau :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Heq_ih : fm_subst0 (TmSnd (TmVar 0))
                         (fm_ren (up_ren S) (fm_ren (up_ren S) phi1)) =
                       fm_subst0 (TmSnd (TmVar 0)) P3).
      { unfold P3, phi1, fm_subst0; rewrite !fm_ren_comp, !fm_subst_ren.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      assert (Hstep3b_eq :
        fm_subst0 (TmSnd (TmVar 0))
          (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
            (fm_ren (up_ren (up_ren S))
              (fm_ren (up_ren (up_ren S))
                (fm_ren (up_ren (up_ren S))
                  (FmImp (fm_ren (up_ren S) phi)
                         (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0))
                                          (fun i => TmVar (S (S i)))) phi)))))) =
        FmImp (fm_subst0 (TmSnd (TmVar 0)) P3)
              (fm_subst0 (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0))) P3)).
      { unfold P3, fm_subst0; simpl.
        rewrite !fm_ren_comp, !fm_ren_subst, !fm_subst_comp, !fm_subst_ren.
        f_equal; apply fm_subst_ext; intros [|k]; reflexivity. }
      change (nd_prv Intuitionistic Ax G3 D3
        (fm_subst0 (TmSnd (TmVar 0))
          (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
            (fm_ren (up_ren (up_ren S))
              (fm_ren (up_ren (up_ren S))
                (fm_ren (up_ren (up_ren S))
                  (FmImp (fm_ren (up_ren S) phi)
                         (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0))
                                          (fun i => TmVar (S (S i)))) phi)))))))) in Hstep3b.
      rewrite Heq_ih in Hphi_ell.
      rewrite Hstep3b_eq in Hstep3b.
      assert (Hphi_cons : nd_prv Intuitionistic Ax G3 D3
                            (fm_subst0 (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0))) P3))
        by (eapply ND_ImpE; [exact Hstep3b | exact Hphi_ell]).
      (* Show TmCons tau (TmFst p) (TmSnd p) = TmVar 1 *)
      assert (Hf_in_inr : has_type (TyProd tau (TyList tau) :: G3)
                            (TmIn (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))) (TyList tau)).
      { apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      pose proof (nd_eq_cong Intuitionistic Ax HAx_wf
                    G3 D3 (TyProd tau (TyList tau)) (TyList tau)
                    (TmIn (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                    (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
                    Hf_in_inr Hp (T_Pair _ _ _ _ _ Ha Hell) Hp_eta) as Hin_inr_eq.
      unfold tm_subst0 in Hin_inr_eq; simpl in Hin_inr_eq.
      assert (Hf_in : has_type (TySum TyOne (TyProd tau (TyList tau)) :: G3)
                        (TmIn (FList tau) (TmVar 0)) (TyList tau)).
      { apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcProd] | exact Hctx3] | reflexivity]]. }
      pose proof (nd_eq_cong Intuitionistic Ax HAx_wf
                    G3 D3 (TySum TyOne (TyProd tau (TyList tau))) (TyList tau)
                    (TmIn (FList tau) (TmVar 0))
                    (TmOut (TmVar 1)) (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                    Hf_in Hout3 (T_Inr G3 TyOne (TyProd tau (TyList tau)) _ eq_refl Hp) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : nd_prv Intuitionistic Ax G3 D3 (FmEq (TyList tau) (TmIn (FList tau) (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply Hbase, (Ax_D4_Eta Intuitionistic G3 (FList tau) (TmVar 1) Hx3)]).
      assert (Hcons_eq_x : nd_prv Intuitionistic Ax G3 D3
                             (FmEq (TyList tau) (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1))).
      { apply (nd_eq_sym Intuitionistic Ax HAx_wf G3 D3 (TyList tau) (TmVar 1) _ Hx3 (has_type_Cons _ _ _ _ Ha Hell)).
        eapply (nd_eq_trans Intuitionistic Ax HAx_wf);
          [ exact Hx3 | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hp]] | apply has_type_Cons; auto
          | eapply (nd_eq_trans Intuitionistic Ax HAx_wf);
              [ exact Hx3 | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; exact Hout3] | change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hp]]
              | eapply (nd_eq_sym Intuitionistic Ax HAx_wf); [change (TyList tau) with (TyMu (FList tau)); apply T_In; [exact HcL | rewrite unfold_mu_FList; exact Hout3] | exact Hx3 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inr_eq ]. }
      assert (Hsub_x : fm_subst0 (TmVar 1) P3 = fm_shift phi1).
      { unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      rewrite <- Hsub_x.
      eapply ND_EqE; [exact HwP3 | exact Hcons_eq_x | exact Hphi_cons]. }
  assert (Hall : nd_prv Intuitionistic Ax G1 D1 (FmBForallSub (TyList tau) (TyList tau) (TmVar 0) phi1))
    by (eapply ND_ImpE; [exact Hsubind | exact Hstep_all]).
  pose proof (nd_bforall_sub_elim Intuitionistic Ax HAx_wf
                G1 D1 (TyList tau) (TyList tau) (TmVar 0) (TmVar 0) phi1 Hu Hu Hall
                (sub_refl_gen_nd Ax (TyList tau) G1 D1 (TmVar 0) HAx_wf Hbase HcL HD1 Hu)) as Hres.
  replace (fm_subst0 (TmVar 0) phi1) with phi in Hres; [exact Hres |].
  symmetry; unfold phi1, fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** Lemma 3.8(b): Parametric List Induction on [\tau^*] in [\mu\mathsf{IPV}] *)
Theorem lemma_3_8_b_list_ind : forall G tau phi,
  is_closed tau = true ->
  wf_fm (TyList tau :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G (list_ind_fm tau phi).
Proof.
  intros G tau phi Htau Hphi HD0.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxL.
  apply ipv_to_prv.
  apply (gen_list_ind_nd (muPV_axiom Intuitionistic) G tau phi
           (muPV_axiom_wf Intuitionistic) (fun _ _ H => H) Htau Hphi).
  apply Ax_SubInd;
    [ exact HcL
    | apply T_Var; [exact HctxL | reflexivity]
    | apply (wf_fm_ren (TyList tau :: G) (TyList tau :: TyList tau :: G) (up_ren S) phi Hphi);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]
    | apply is_Delta0_ren; exact HD0 ].
Qed.

(** Lemma 3.8(c): Binary Tree Induction on [T = \mu Y.\, 1 + (Y \times Y)] in [\mu\mathsf{IPV}] *)
Definition tree_ind_step_fm (phi : fm) : fm :=
  FmForall TyPureTree
    (FmForall TyPureTree
      (FmImp (FmAnd (fm_ren (scons 1 (fun i => S (S i))) phi)
                    (fm_ren (up_ren S) phi))
             (fm_subst (scons (TmNode (TmVar 1) (TmVar 0))
                              (fun i => TmVar (S (S i)))) phi))).

Definition tree_ind_fm (phi : fm) : fm :=
  FmImp (FmAnd (fm_subst0 TmLeaf phi) (tree_ind_step_fm phi))
        (FmForall TyPureTree phi).

Theorem lemma_3_8_c_tree_ind : forall G phi,
  wf_fm (TyPureTree :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G (tree_ind_fm phi).
Proof.
  intros G phi Hphi HD0.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxT.
  unfold wf_ctx in HctxT; simpl in HctxT.
  set (Prem := FmAnd (fm_subst0 TmLeaf phi) (tree_ind_step_fm phi)).
  assert (HwLeaf : wf_fm G (fm_subst0 TmLeaf phi))
    by (eapply wf_fm_subst0; [exact Hphi | apply has_type_Leaf; exact HctxT]).
  assert (HwStep : wf_fm G (tree_ind_step_fm phi)).
  { apply WF_Forall; [reflexivity |].
    apply WF_Forall; [reflexivity |].
    assert (Hctx2 : wf_ctx (TyPureTree :: TyPureTree :: G) = true)
      by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp.
    - apply WF_And.
      + apply (wf_fm_ren (TyPureTree :: G) (TyPureTree :: TyPureTree :: G) _ phi Hphi Hctx2).
        intros [|k] a Hk; exact Hk.
      + apply (wf_fm_ren (TyPureTree :: G) (TyPureTree :: TyPureTree :: G) _ phi Hphi Hctx2).
        intros [|k] a Hk; exact Hk.
    - apply (wf_fm_subst (TyPureTree :: G) (TyPureTree :: TyPureTree :: G) _ phi Hphi Hctx2).
      intros [|k] a Hk; simpl in *.
      + inversion Hk; subst; apply has_type_Node; (apply T_Var; [exact Hctx2 | reflexivity]).
      + apply T_Var; [exact Hctx2 | exact Hk]. }
  assert (HwPrem : wf_fm G Prem) by (apply WF_And; auto).
  apply ipv_to_prv.
  apply ND_ImpI; [exact HwPrem |].
  apply ND_ForallI; [reflexivity | exact HctxT | constructor; [exact HwPrem | constructor] |].
  simpl.
  set (G1 := TyPureTree :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hu : has_type G1 (TmVar 0) TyPureTree) by (apply T_Var; [exact Hctx1 | reflexivity]).
  set (phi1 := fm_ren (up_ren S) phi).
  assert (Hphi1 : wf_fm (TyPureTree :: G1) phi1).
  { apply (wf_fm_ren (TyPureTree :: G) (TyPureTree :: G1) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (D1 := [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply wf_fm_weaken; auto | constructor]).
  assert (Hsubind : muIPV_nd G1 D1
                      (SubInd_fm Intuitionistic TyPureTree TyPureTree (TmVar 0) phi1))
    by (apply ND_Ax; [exact HD1 | apply (Ax_SubInd Intuitionistic G1 TyPureTree TyPureTree (TmVar 0) phi1 eq_refl Hu Hphi1 (is_Delta0_ren _ _ HD0))]).
  assert (Hstep_all : muIPV_nd G1 D1
                        (FmBForallSub TyPureTree TyPureTree (TmVar 0)
                          (FmImp (ind_hyp_ante Intuitionistic TyPureTree phi1) phi1))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hu | exact HD1 |].
    set (G2 := TyPureTree :: G1).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G2 (TmVar 0) TyPureTree) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hout : has_type G2 (TmOut (TmVar 0)) (TySum TyOne (TyProd TyPureTree TyPureTree)))
      by exact (T_Out _ FPureTree _ Hx).
    assert (HwIH : wf_fm G2 (ind_hyp_ante Intuitionistic TyPureTree phi1)).
    { simpl; eapply wf_fm_BForallSub; [reflexivity | exact Hout |].
      apply (wf_fm_ren (TyPureTree :: G1) (TyPureTree :: G2) (up_ren S) phi1 Hphi1);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D2 := [ind_hyp_ante Intuitionistic TyPureTree phi1;
                FmSub TyPureTree TyPureTree (TmVar 0) (TmVar 1);
                fm_shift (fm_shift Prem)]).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply T_Var; [exact Hctx2 | reflexivity]] |].
      constructor; [apply wf_fm_weaken; [reflexivity | apply wf_fm_weaken; auto] | constructor]. }
    assert (Hexh : muIPV_nd G2 D2
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                               (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))))
                       (FmBExistsSub (TyProd TyPureTree TyPureTree) (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                               (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D3_Exhaust Intuitionistic G2 TyOne (TyProd TyPureTree TyPureTree) (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - (* Leaf case *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                          (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))).
      assert (HwExL : wf_fm G2 ExL).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G2 (ExL :: D2) TyOne (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                      (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout | apply nd_hyp0; auto |].
      set (G3 := TyOne :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub TyOne (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                         (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 :: map fm_shift (ExL :: D2)).
      assert (Hu0 : has_type G3 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) TyPureTree) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne (TyProd TyPureTree TyPureTree)))
        by exact (T_Out _ FPureTree _ Hx3).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hu0 | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inl; [reflexivity | exact Hu0]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : muIPV_nd G3 D3
                          (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 1))
                                (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hu0 | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hu_unit : muIPV_nd G3 D3 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D1_One Intuitionistic G3 (TmVar 0) Hu0)]).
      assert (Hf_in_inl : has_type (TyOne :: G3)
                            (TmIn FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))) TyPureTree)
        by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyOne TyPureTree
                    (TmIn FPureTree (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))
                    (TmVar 0) TmUnit Hf_in_inl Hu0 (T_Unit G3 Hctx3) Hu_unit) as Hin_inl_eq.
      unfold tm_subst0 in Hin_inl_eq; simpl in Hin_inl_eq.
      assert (Hf_in : has_type (TySum TyOne (TyProd TyPureTree TyPureTree) :: G3)
                        (TmIn FPureTree (TmVar 0)) TyPureTree)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 (TySum TyOne (TyProd TyPureTree TyPureTree)) TyPureTree
                    (TmIn FPureTree (TmVar 0))
                    (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                    Hf_in Hout3 (T_Inl G3 TyOne (TyProd TyPureTree TyPureTree) _ eq_refl Hu0) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G3 D3 (FmEq TyPureTree (TmIn FPureTree (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Eta Intuitionistic G3 FPureTree (TmVar 1) Hx3)]).
      assert (Hleaf_eq_x : muIPV_nd G3 D3 (FmEq TyPureTree TmLeaf (TmVar 1))).
      { apply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic) G3 D3 TyPureTree (TmVar 1) TmLeaf Hx3 (has_type_Leaf G3 Hctx3)).
        eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hx3 | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]] | apply has_type_Leaf; exact Hctx3
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ exact Hx3 | apply T_In; [reflexivity | exact Hout3] | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]]
              | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout3] | exact Hx3 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inl_eq ]. }
      assert (HPrem3 : muIPV_nd G3 D3 (fm_shift (fm_shift (fm_shift Prem))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]).
      pose proof (ND_AndE1 _ _ _ _ _ _ HPrem3) as Hbase3.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyPureTree :: G3) P3).
      { apply (wf_fm_ren (TyPureTree :: G) (TyPureTree :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Hsub_leaf : fm_subst0 TmLeaf P3 = fm_shift (fm_shift (fm_shift (fm_subst0 TmLeaf phi)))).
      { unfold P3, fm_shift, fm_subst0; rewrite !fm_ren_comp, !fm_ren_subst, fm_subst_ren.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      assert (Hsub_x : fm_subst0 (TmVar 1) P3 = fm_shift phi1).
      { unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      rewrite <- Hsub_x.
      eapply ND_EqE; [exact HwP3 | exact Hleaf_eq_x | rewrite Hsub_leaf; exact Hbase3].
    - (* Node case *)
      set (ExR := FmBExistsSub (TyProd TyPureTree TyPureTree) (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                          (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))).
      assert (HwExR : wf_fm G2 ExR).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G2 (ExR :: D2) (TyProd TyPureTree TyPureTree) (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                      (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout | apply nd_hyp0; auto |].
      set (G3 := TyProd TyPureTree TyPureTree :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub (TyProd TyPureTree TyPureTree) (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (tm_shift (TmOut (TmVar 0)))
                         (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                 :: map fm_shift (ExR :: D2)).
      assert (Hp : has_type G3 (TmVar 0) (TyProd TyPureTree TyPureTree)) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hl : has_type G3 (TmFst (TmVar 0)) TyPureTree) by (eapply T_Fst; exact Hp).
      assert (Hr : has_type G3 (TmSnd (TmVar 0)) TyPureTree) by (eapply T_Snd; exact Hp).
      assert (Hx3 : has_type G3 (TmVar 1) TyPureTree) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne (TyProd TyPureTree TyPureTree)))
        by exact (T_Out _ FPureTree _ Hx3).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hp | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Hp_sub_out : muIPV_nd G3 D3
                             (FmSub (TyProd TyPureTree TyPureTree) (unfold_mu FPureTree) (TmVar 0) (TmOut (TmVar 1))))
        by (unfold D3; apply nd_hyp0; [exact Hctx3 | apply WF_Sub; [exact Hp | exact Hout3] | constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
      assert (Heq_out : muIPV_nd G3 D3
                          (FmEq (TySum TyOne (TyProd TyPureTree TyPureTree)) (TmOut (TmVar 1))
                                (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hp | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hp_eta : muIPV_nd G3 D3
                         (FmEq (TyProd TyPureTree TyPureTree) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D2_Eta Intuitionistic G3 TyPureTree TyPureTree (TmVar 0) Hp)]).
      assert (Hp_eta_sym := nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                              G3 D3 (TyProd TyPureTree TyPureTree) _ _ Hp (T_Pair _ _ _ _ _ Hl Hr) Hp_eta).
      (* Both l = fst p and r = snd p satisfy <= out(x) *)
      assert (Hl_sub_out : muIPV_nd G3 D3 (FmSub TyPureTree (unfold_mu FPureTree) (TmFst (TmVar 0)) (TmOut (TmVar 1)))).
      { assert (HS2l : muIPV_nd G3 D3
                         (FmIff (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmFst (TmVar 0))
                                       (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                                (FmOr (FmOr FmBot (FmSub TyPureTree TyPureTree (TmFst (TmVar 0)) (TmFst (TmVar 0))))
                                      (FmSub TyPureTree TyPureTree (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))
          by (apply ND_Ax; [exact HD3 | apply (Ax_S2 Intuitionistic G3 TyPureTree TyPureTree TyPureTree (TmFst (TmVar 0)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hl Hl Hr)]).
        assert (Hl_pair : muIPV_nd G3 D3 (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmFst (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
        { eapply (nd_iff_r _ _ _ _ _ _ HS2l).
          apply ND_OrI1; [apply WF_Sub; auto | apply ND_OrI2; [apply WF_Bot; exact Hctx3 | apply sub_refl_nd; [reflexivity | exact HD3 | exact Hl]]]. }
        assert (Hl_p : muIPV_nd G3 D3 (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmFst (TmVar 0)) (TmVar 0)))
          by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hl | exact (T_Pair _ _ _ _ _ Hl Hr) | exact Hp | exact Hp_eta_sym | exact Hl_pair]).
        eapply ND_ImpE;
          [ apply ND_Ax; [exact HD3 | apply (Ax_S5_Trans Intuitionistic G3 TyPureTree (TyProd TyPureTree TyPureTree) (unfold_mu FPureTree) (TmFst (TmVar 0)) (TmVar 0) (TmOut (TmVar 1)) Hl Hp Hout3)]
          | apply ND_AndI; [exact Hl_p | exact Hp_sub_out] ]. }
      assert (Hr_sub_out : muIPV_nd G3 D3 (FmSub TyPureTree (unfold_mu FPureTree) (TmSnd (TmVar 0)) (TmOut (TmVar 1)))).
      { assert (HS2r : muIPV_nd G3 D3
                         (FmIff (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmSnd (TmVar 0))
                                       (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                                (FmOr (FmOr FmBot (FmSub TyPureTree TyPureTree (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
                                      (FmSub TyPureTree TyPureTree (TmSnd (TmVar 0)) (TmSnd (TmVar 0))))))
          by (apply ND_Ax; [exact HD3 | apply (Ax_S2 Intuitionistic G3 TyPureTree TyPureTree TyPureTree (TmSnd (TmVar 0)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hr Hl Hr)]).
        assert (Hr_pair : muIPV_nd G3 D3 (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
        { eapply (nd_iff_r _ _ _ _ _ _ HS2r).
          apply ND_OrI2; [apply WF_Or; [apply WF_Bot; exact Hctx3 | apply WF_Sub; auto] | apply sub_refl_nd; [reflexivity | exact HD3 | exact Hr]]. }
        assert (Hr_p : muIPV_nd G3 D3 (FmSub TyPureTree (TyProd TyPureTree TyPureTree) (TmSnd (TmVar 0)) (TmVar 0)))
          by (eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hr | exact (T_Pair _ _ _ _ _ Hl Hr) | exact Hp | exact Hp_eta_sym | exact Hr_pair]).
        eapply ND_ImpE;
          [ apply ND_Ax; [exact HD3 | apply (Ax_S5_Trans Intuitionistic G3 TyPureTree (TyProd TyPureTree TyPureTree) (unfold_mu FPureTree) (TmSnd (TmVar 0)) (TmVar 0) (TmOut (TmVar 1)) Hr Hp Hout3)]
          | apply ND_AndI; [exact Hr_p | exact Hp_sub_out] ]. }
      assert (HIH3 : muIPV_nd G3 D3 (fm_shift (ind_hyp_ante Intuitionistic TyPureTree phi1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH3; unfold fm_shift in HIH3; rewrite fm_ren_BForallSub in HIH3; simpl tm_ren in HIH3.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyPureTree (unfold_mu FPureTree) (TmFst (TmVar 0)) (TmOut (TmVar 1)) _
                    Hl Hout3 HIH3 Hl_sub_out) as Hphi_l.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyPureTree (unfold_mu FPureTree) (TmSnd (TmVar 0)) (TmOut (TmVar 1)) _
                    Hr Hout3 HIH3 Hr_sub_out) as Hphi_r.
      assert (HPrem3 : muIPV_nd G3 D3 (fm_shift (fm_shift (fm_shift Prem))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]).
      pose proof (ND_AndE2 _ _ _ _ _ _ HPrem3) as Hstep3.
      pose proof (ND_ForallE _ _ _ _ _ _ (TmFst (TmVar 0)) Hl Hstep3) as Hstep3a.
      pose proof (ND_ForallE _ _ _ _ _ _ (TmSnd (TmVar 0)) Hr Hstep3a) as Hstep3b.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyPureTree :: G3) P3).
      { apply (wf_fm_ren (TyPureTree :: G) (TyPureTree :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Heq_l1 : fm_subst0 (TmFst (TmVar 0)) (fm_ren (up_ren S) (fm_ren (up_ren S) phi1)) =
                       fm_subst0 (TmFst (TmVar 0)) P3)
        by (unfold P3, phi1, fm_subst0; rewrite !fm_ren_comp, !fm_subst_ren; apply fm_subst_ext; intros [|k]; reflexivity).
      assert (Heq_r1 : fm_subst0 (TmSnd (TmVar 0)) (fm_ren (up_ren S) (fm_ren (up_ren S) phi1)) =
                       fm_subst0 (TmSnd (TmVar 0)) P3)
        by (unfold P3, phi1, fm_subst0; rewrite !fm_ren_comp, !fm_subst_ren; apply fm_subst_ext; intros [|k]; reflexivity).
      assert (Hstep3b_eq :
        fm_subst0 (TmSnd (TmVar 0))
          (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
            (fm_ren (up_ren (up_ren S))
              (fm_ren (up_ren (up_ren S))
                (fm_ren (up_ren (up_ren S))
                  (FmImp (FmAnd (fm_ren (scons 1 (fun i => S (S i))) phi)
                                (fm_ren (up_ren S) phi))
                         (fm_subst (scons (TmNode (TmVar 1) (TmVar 0))
                                          (fun i => TmVar (S (S i)))) phi)))))) =
        FmImp (FmAnd (fm_subst0 (TmFst (TmVar 0)) P3) (fm_subst0 (TmSnd (TmVar 0)) P3))
              (fm_subst0 (TmNode (TmFst (TmVar 0)) (TmSnd (TmVar 0))) P3)).
      { unfold P3, fm_subst0; simpl.
        rewrite !fm_ren_comp, !fm_ren_subst, !fm_subst_comp, !fm_subst_ren.
        f_equal; [f_equal |]; apply fm_subst_ext; intros [|k]; reflexivity. }
      change (muIPV_nd G3 D3
        (fm_subst0 (TmSnd (TmVar 0))
          (fm_subst (up_tm (scons (TmFst (TmVar 0)) TmVar))
            (fm_ren (up_ren (up_ren S))
              (fm_ren (up_ren (up_ren S))
                (fm_ren (up_ren (up_ren S))
                  (FmImp (FmAnd (fm_ren (scons 1 (fun i => S (S i))) phi)
                                (fm_ren (up_ren S) phi))
                         (fm_subst (scons (TmNode (TmVar 1) (TmVar 0))
                                          (fun i => TmVar (S (S i)))) phi)))))))) in Hstep3b.
      rewrite Heq_l1 in Hphi_l; rewrite Heq_r1 in Hphi_r.
      rewrite Hstep3b_eq in Hstep3b.
      assert (Hphi_node : muIPV_nd G3 D3
                            (fm_subst0 (TmNode (TmFst (TmVar 0)) (TmSnd (TmVar 0))) P3))
        by (eapply ND_ImpE; [exact Hstep3b | apply ND_AndI; [exact Hphi_l | exact Hphi_r]]).
      assert (Hf_in_inr : has_type (TyProd TyPureTree TyPureTree :: G3)
                            (TmIn FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))) TyPureTree)
        by (apply T_In; [reflexivity | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 (TyProd TyPureTree TyPureTree) TyPureTree
                    (TmIn FPureTree (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0)))
                    (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
                    Hf_in_inr Hp (T_Pair _ _ _ _ _ Hl Hr) Hp_eta) as Hin_inr_eq.
      unfold tm_subst0 in Hin_inr_eq; simpl in Hin_inr_eq.
      assert (Hf_in : has_type (TySum TyOne (TyProd TyPureTree TyPureTree) :: G3)
                        (TmIn FPureTree (TmVar 0)) TyPureTree)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 (TySum TyOne (TyProd TyPureTree TyPureTree)) TyPureTree
                    (TmIn FPureTree (TmVar 0))
                    (TmOut (TmVar 1)) (TmInr TyOne (TyProd TyPureTree TyPureTree) (TmVar 0))
                    Hf_in Hout3 (T_Inr G3 TyOne (TyProd TyPureTree TyPureTree) _ eq_refl Hp) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G3 D3 (FmEq TyPureTree (TmIn FPureTree (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Eta Intuitionistic G3 FPureTree (TmVar 1) Hx3)]).
      assert (Hnode_eq_x : muIPV_nd G3 D3
                             (FmEq TyPureTree (TmNode (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1))).
      { apply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic) G3 D3 TyPureTree (TmVar 1) _ Hx3 (has_type_Node _ _ _ Hl Hr)).
        eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hx3 | apply T_In; [reflexivity | apply T_Inr; [reflexivity | exact Hp]] | apply has_type_Node; auto
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ exact Hx3 | apply T_In; [reflexivity | exact Hout3] | apply T_In; [reflexivity | apply T_Inr; [reflexivity | exact Hp]]
              | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout3] | exact Hx3 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inr_eq ]. }
      assert (Hsub_x : fm_subst0 (TmVar 1) P3 = fm_shift phi1)
        by (unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity).
      rewrite <- Hsub_x.
      eapply ND_EqE; [exact HwP3 | exact Hnode_eq_x | exact Hphi_node]. }
  assert (Hall : muIPV_nd G1 D1 (FmBForallSub TyPureTree TyPureTree (TmVar 0) phi1))
    by (eapply ND_ImpE; [exact Hsubind | exact Hstep_all]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D1 TyPureTree TyPureTree (TmVar 0) (TmVar 0) phi1 Hu Hu Hall
                (sub_refl_nd TyPureTree G1 D1 (TmVar 0) eq_refl HD1 Hu)) as Hres.
  replace (fm_subst0 (TmVar 0) phi1) with phi in Hres; [exact Hres |].
  symmetry; unfold phi1, fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** Lemma 3.8(d): Nested / Rose Tree Induction on [R = \mathsf{Rose}(\alpha)] in [\mu\mathsf{IPV}] *)
Definition rose_ind_fm (alpha : ty) (phi : fm) : fm :=
  let R := TyRose alpha in
  FmImp
    (FmForall alpha
      (FmForall (TyList R)
        (FmImp (FmBForallSub R (TyList R) (TmVar 0)
                 (fm_ren (up_ren (fun i => S (S i))) phi))
               (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0))
                                (fun i => TmVar (S (S i)))) phi))))
    (FmForall R phi).

Theorem lemma_3_8_d_rose_ind : forall G alpha phi,
  is_closed alpha = true ->
  wf_fm (TyRose alpha :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G (rose_ind_fm alpha phi).
Proof.
  intros G alpha phi Halp Hphi HD0.
  set (R := TyRose alpha).
  pose proof (is_closed_TyRose alpha Halp) as HcR.
  pose proof (is_closed_TyList R HcR) as HcLR.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxR.
  unfold wf_ctx in HctxR; simpl in HctxR; apply andb_true_iff in HctxR as [_ Hctx].
  set (Prem :=
    FmForall alpha
      (FmForall (TyList R)
        (FmImp (FmBForallSub R (TyList R) (TmVar 0)
                 (fm_ren (up_ren (fun i => S (S i))) phi))
               (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0))
                                (fun i => TmVar (S (S i)))) phi)))).
  assert (HwPrem : wf_fm G Prem).
  { apply WF_Forall; [exact Halp |].
    apply WF_Forall; [exact HcLR |].
    assert (Hctx2 : wf_ctx (TyList R :: alpha :: G) = true)
      by (repeat (apply wf_ctx_cons; auto)).
    apply WF_Imp.
    - eapply wf_fm_BForallSub; [exact HcR | apply T_Var; [exact Hctx2 | reflexivity] |].
      apply (wf_fm_ren (R :: G) (R :: TyList R :: alpha :: G) _ phi Hphi);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk].
    - apply (wf_fm_subst (R :: G) (TyList R :: alpha :: G) _ phi Hphi Hctx2).
      intros [|k] a Hk; simpl in *.
      + inversion Hk; subst; apply has_type_RoseNode; (apply T_Var; [exact Hctx2 | reflexivity]).
      + apply T_Var; [exact Hctx2 | exact Hk]. }
  apply ipv_to_prv.
  apply ND_ImpI; [exact HwPrem |].
  apply ND_ForallI; [exact HcR | exact Hctx | constructor; [exact HwPrem | constructor] |].
  simpl.
  set (G1 := R :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hu : has_type G1 (TmVar 0) R) by (apply T_Var; [exact Hctx1 | reflexivity]).
  set (phi1 := fm_ren (up_ren S) phi).
  assert (Hphi1 : wf_fm (R :: G1) phi1).
  { apply (wf_fm_ren (R :: G) (R :: G1) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (D1 := [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply wf_fm_weaken; auto | constructor]).
  assert (Hsubind : muIPV_nd G1 D1
                      (SubInd_fm Intuitionistic R R (TmVar 0) phi1))
    by (apply ND_Ax; [exact HD1 | apply (Ax_SubInd Intuitionistic G1 R R (TmVar 0) phi1 HcR Hu Hphi1 (is_Delta0_ren _ _ HD0))]).
  assert (Hstep_all : muIPV_nd G1 D1
                        (FmBForallSub R R (TmVar 0)
                          (FmImp (ind_hyp_ante Intuitionistic R phi1) phi1))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HcR | exact Hu | exact HD1 |].
    set (G2 := R :: G1).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G2 (TmVar 0) R) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hout : has_type G2 (TmOut (TmVar 0)) (unfold_mu (FRose alpha)))
      by (apply T_Out; exact Hx).
    assert (Hout' : has_type G2 (TmOut (TmVar 0)) (TyProd alpha (TyList R)))
      by (rewrite <- unfold_mu_FRose; exact Hout).
    assert (Ha : has_type G2 (TmFst (TmOut (TmVar 0))) alpha) by (eapply T_Fst; exact Hout').
    assert (Hell : has_type G2 (TmSnd (TmOut (TmVar 0))) (TyList R)) by (eapply T_Snd; exact Hout').
    assert (HwIH : wf_fm G2 (ind_hyp_ante Intuitionistic R phi1)).
    { unfold R; simpl; eapply wf_fm_BForallSub; [exact HcR | exact Hout |].
      apply (wf_fm_ren (R :: G1) (R :: G2) (up_ren S) phi1 Hphi1);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D2 := [ind_hyp_ante Intuitionistic R phi1;
                FmSub R R (TmVar 0) (TmVar 1);
                fm_shift (fm_shift Prem)]).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply T_Var; [exact Hctx2 | reflexivity]] |].
      constructor; [apply wf_fm_weaken; [exact HcR | apply wf_fm_weaken; auto] | constructor]. }
    assert (HPrem2 : muIPV_nd G2 D2 (fm_shift (fm_shift Prem)))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; left; reflexivity]).
    pose proof (ND_ForallE _ _ _ _ _ _ (TmFst (TmOut (TmVar 0))) Ha HPrem2) as HPrem2a.
    pose proof (ND_ForallE _ _ _ _ _ _ (TmSnd (TmOut (TmVar 0))) Hell HPrem2a) as HPrem2b.
    set (P2 := fm_ren (up_ren (fun i => S (S i))) phi).
    assert (HwP2 : wf_fm (R :: G2) P2).
    { apply (wf_fm_ren (R :: G) (R :: G2) _ phi Hphi);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    assert (HPrem2b_eq :
      fm_subst0 (TmSnd (TmOut (TmVar 0)))
        (fm_subst (up_tm (scons (TmFst (TmOut (TmVar 0))) TmVar))
          (fm_ren (up_ren (up_ren S))
            (fm_ren (up_ren (up_ren S))
              (FmImp (FmBForallSub R (TyList R) (TmVar 0)
                       (fm_ren (up_ren (fun i => S (S i))) phi))
                     (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0))
                                      (fun i => TmVar (S (S i)))) phi))))) =
      FmImp (FmBForallSub R (TyList R) (TmSnd (TmOut (TmVar 0))) P2)
            (fm_subst0 (TmRoseNode alpha (TmFst (TmOut (TmVar 0))) (TmSnd (TmOut (TmVar 0)))) P2)).
    { unfold P2, FmBForallSub, fm_subst0; simpl.
      rewrite !fm_ren_comp, !fm_ren_subst, !fm_subst_comp, !fm_subst_ren, !fm_ren_as_subst.
      f_equal;
        [ f_equal; f_equal; apply fm_subst_ext; intros [|k]; reflexivity
        | apply fm_subst_ext; intros [|k]; reflexivity ]. }
    change (muIPV_nd G2 D2
      (fm_subst0 (TmSnd (TmOut (TmVar 0)))
        (fm_subst (up_tm (scons (TmFst (TmOut (TmVar 0))) TmVar))
          (fm_ren (up_ren (up_ren S))
            (fm_ren (up_ren (up_ren S))
              (FmImp (FmBForallSub R (TyList R) (TmVar 0)
                       (fm_ren (up_ren (fun i => S (S i))) phi))
                     (fm_subst (scons (TmRoseNode alpha (TmVar 1) (TmVar 0))
                                      (fun i => TmVar (S (S i)))) phi))))))) in HPrem2b.
    rewrite HPrem2b_eq in HPrem2b.
    assert (Hout_eta : muIPV_nd G2 D2
                         (FmEq (TyProd alpha (TyList R)) (TmOut (TmVar 0))
                               (TmPair (TmFst (TmOut (TmVar 0))) (TmSnd (TmOut (TmVar 0))))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Eta Intuitionistic G2 alpha (TyList R) (TmOut (TmVar 0)) Hout')]).
    assert (Hchildren : muIPV_nd G2 D2 (FmBForallSub R (TyList R) (TmSnd (TmOut (TmVar 0))) P2)).
    { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact HcR | exact Hell | exact HD2 |].
      set (G3 := R :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      assert (Hr : has_type G3 (TmVar 0) R) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) R) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TyProd alpha (TyList R)))
        by (rewrite <- unfold_mu_FRose; apply T_Out; exact Hx3).
      assert (Ha3 : has_type G3 (TmFst (TmOut (TmVar 1))) alpha) by (eapply T_Fst; exact Hout3).
      assert (Hell3 : has_type G3 (TmSnd (TmOut (TmVar 1))) (TyList R)) by (eapply T_Snd; exact Hout3).
      set (D3 := FmSub R (TyList R) (TmVar 0) (TmSnd (TmOut (TmVar 1))) :: map fm_shift D2).
      assert (HD3 : Forall (wf_fm G3) D3)
        by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
      assert (Hr_sub_ell : muIPV_nd G3 D3 (FmSub R (TyList R) (TmVar 0) (TmSnd (TmOut (TmVar 1)))))
        by (apply nd_hyp0; [exact Hctx3 | apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
      assert (HS2 : muIPV_nd G3 D3
                      (FmIff (FmSub R (TyProd alpha (TyList R)) (TmVar 0)
                                    (TmPair (TmFst (TmOut (TmVar 1))) (TmSnd (TmOut (TmVar 1)))))
                             (FmOr (FmOr (FmGuardEq R (TyProd alpha (TyList R))
                                           (FmEq R (TmVar 0) (TmPair (TmFst (TmOut (TmVar 1))) (TmSnd (TmOut (TmVar 1))))))
                                         (FmSub R alpha (TmVar 0) (TmFst (TmOut (TmVar 1)))))
                                   (FmSub R (TyList R) (TmVar 0) (TmSnd (TmOut (TmVar 1)))))))
        by (apply ND_Ax; [exact HD3 | apply (Ax_S2 Intuitionistic G3 R alpha (TyList R) (TmVar 0) (TmFst (TmOut (TmVar 1))) (TmSnd (TmOut (TmVar 1))) Hr Ha3 Hell3)]).
      assert (Hr_pair : muIPV_nd G3 D3
                          (FmSub R (TyProd alpha (TyList R)) (TmVar 0)
                                 (TmPair (TmFst (TmOut (TmVar 1))) (TmSnd (TmOut (TmVar 1)))))).
      { eapply (nd_iff_r _ _ _ _ _ _ HS2).
        apply ND_OrI2; [apply WF_Or; [apply wf_fm_GuardEq; [exact Hctx3 | discriminate] | apply WF_Sub; auto] | exact Hr_sub_ell]. }
      assert (Hout_eta3 : muIPV_nd G3 D3
                            (FmEq (TyProd alpha (TyList R)) (TmOut (TmVar 1))
                                  (TmPair (TmFst (TmOut (TmVar 1))) (TmSnd (TmOut (TmVar 1))))))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D2_Eta Intuitionistic G3 alpha (TyList R) (TmOut (TmVar 1)) Hout3)]).
      assert (Hr_out : muIPV_nd G3 D3 (FmSub R (unfold_mu (FRose alpha)) (TmVar 0) (TmOut (TmVar 1)))).
      { rewrite unfold_mu_FRose.
        eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hr | exact (T_Pair _ _ _ _ _ Ha3 Hell3) | exact Hout3
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hout3 | exact (T_Pair _ _ _ _ _ Ha3 Hell3) | exact Hout_eta3]
          | exact Hr_pair ]. }
      assert (HIH3 : muIPV_nd G3 D3 (fm_shift (ind_hyp_ante Intuitionistic R phi1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; left; reflexivity]).
      unfold R in HIH3; simpl ind_hyp_ante in HIH3; unfold fm_shift in HIH3; rewrite fm_ren_BForallSub in HIH3; simpl tm_ren in HIH3.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 R (unfold_mu (FRose alpha)) (TmVar 0) (TmOut (TmVar 1)) _
                    Hr (T_Out _ _ _ Hx3) HIH3 Hr_out) as Hphi_r.
      replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) phi1))) with P2 in Hphi_r; [exact Hphi_r |].
      symmetry; unfold P2, phi1, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst.
      apply fm_subst_ext; intros [|k]; reflexivity. }
    assert (Hphi_rose : muIPV_nd G2 D2
                          (fm_subst0 (TmRoseNode alpha (TmFst (TmOut (TmVar 0))) (TmSnd (TmOut (TmVar 0)))) P2))
      by (eapply ND_ImpE; [exact HPrem2b | exact Hchildren]).
    assert (Hf_in : has_type (TyProd alpha (TyList R) :: G2) (TmIn (FRose alpha) (TmVar 0)) R).
    { change R with (TyMu (FRose alpha)) at 2.
      apply T_In; [exact HcR | rewrite unfold_mu_FRose; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; auto | exact Hctx2] | reflexivity]]. }
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G2 D2 (TyProd alpha (TyList R)) R (TmIn (FRose alpha) (TmVar 0))
                  (TmOut (TmVar 0)) (TmPair (TmFst (TmOut (TmVar 0))) (TmSnd (TmOut (TmVar 0))))
                  Hf_in Hout' (T_Pair _ _ _ _ _ Ha Hell) Hout_eta) as Hin_pair_eq.
    unfold tm_subst0 in Hin_pair_eq; simpl in Hin_pair_eq.
    assert (Heta : muIPV_nd G2 D2 (FmEq R (TmIn (FRose alpha) (TmOut (TmVar 0))) (TmVar 0)))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 (FRose alpha) (TmVar 0) Hx)]).
    assert (Hrose_eq_x : muIPV_nd G2 D2
                           (FmEq R (TmRoseNode alpha (TmFst (TmOut (TmVar 0))) (TmSnd (TmOut (TmVar 0)))) (TmVar 0))).
    { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ apply has_type_RoseNode; auto | apply T_In; [exact HcR | exact Hout] | exact Hx
        | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [exact HcR | exact Hout] | apply has_type_RoseNode; auto | exact Hin_pair_eq]
        | exact Heta ]. }
    assert (Hsub_x : fm_subst0 (TmVar 0) P2 = phi1)
      by (unfold P2, phi1, fm_subst0; rewrite fm_subst_ren, fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity).
    change (muIPV_nd G2 D2 phi1).
    rewrite <- Hsub_x.
    eapply ND_EqE; [exact HwP2 | exact Hrose_eq_x | exact Hphi_rose]. }
  assert (Hall : muIPV_nd G1 D1 (FmBForallSub R R (TmVar 0) phi1))
    by (eapply ND_ImpE; [exact Hsubind | exact Hstep_all]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D1 R R (TmVar 0) (TmVar 0) phi1 Hu Hu Hall
                (sub_refl_nd R G1 D1 (TmVar 0) HcR HD1 Hu)) as Hres.
  replace (fm_subst0 (TmVar 0) phi1) with phi in Hres; [exact Hres |].
  symmetry; unfold phi1, fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** ** Part 5A: Context Instantiation Helpers, Peano Induction on [\mathsf{N}_1], and Tally Semiring Laws *)

Lemma ipv_eq_sym : forall G Delta sigma t1 t2,
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq sigma t2 t1).
Proof.
  intros G Delta sigma t1 t2 H.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H) as [_ [_ Hwf]].
  inversion Hwf; subst.
  apply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta sigma t1 t2); assumption.
Qed.

Lemma ipv_eq_trans : forall G Delta sigma t1 t2 t3,
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq sigma t2 t3) ->
  muIPV_nd G Delta (FmEq sigma t1 t3).
Proof.
  intros G Delta sigma t1 t2 t3 H12 H23.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H12) as [_ [_ Hwf12]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) H23) as [_ [_ Hwf23]].
  inversion Hwf12; inversion Hwf23; subst.
  apply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta sigma t1 t2 t3); assumption.
Qed.

Lemma ipv_eq_cong : forall G Delta sigma tau f t1 t2,
  has_type (sigma :: G) f tau ->
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmEq tau (tm_subst0 t1 f) (tm_subst0 t2 f)).
Proof.
  intros G Delta sigma tau f t1 t2 Hf Heq.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [_ [_ Hwf]].
  inversion Hwf; subst.
  apply (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta sigma tau f t1 t2); assumption.
Qed.

Lemma ipv_sub_eq_l : forall G Delta sigma tau t1 t2 u,
  muIPV_nd G Delta (FmEq sigma t1 t2) ->
  muIPV_nd G Delta (FmSub sigma tau t1 u) ->
  muIPV_nd G Delta (FmSub sigma tau t2 u).
Proof.
  intros G Delta sigma tau t1 t2 u Heq Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [_ [_ Hwfeq]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [_ Hwfsub]].
  inversion Hwfeq; inversion Hwfsub; subst.
  apply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta sigma tau t1 t2 u); assumption.
Qed.

Lemma ipv_sub_eq_r : forall G Delta sigma tau u t1 t2,
  muIPV_nd G Delta (FmEq tau t1 t2) ->
  muIPV_nd G Delta (FmSub sigma tau u t1) ->
  muIPV_nd G Delta (FmSub sigma tau u t2).
Proof.
  intros G Delta sigma tau u t1 t2 Heq Hsub.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Heq) as [_ [_ Hwfeq]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hsub) as [_ [_ Hwfsub]].
  inversion Hwfeq; inversion Hwfsub; subst.
  apply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic) G Delta sigma tau u t1 t2); assumption.
Qed.

Lemma ipv_inst1 : forall G Delta s0 a phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  muIPV_prv [s0] phi ->
  muIPV_nd G Delta (fm_subst (scons a TmVar) phi).
Proof.
  intros G Delta s0 a phi HDel Ha Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0] G (scons a TmVar) phi Hprv Hctx).
  intros [| [|x]] ty Hnth; simpl in Hnth; try discriminate.
  inversion Hnth; subst; exact Ha.
Qed.

Lemma ipv_inst2 : forall G Delta s0 s1 a b phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  muIPV_prv [s0; s1] phi ->
  muIPV_nd G Delta (fm_subst (scons a (scons b TmVar)) phi).
Proof.
  intros G Delta s0 s1 a b phi HDel Ha Hb Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1] G (scons a (scons b TmVar)) phi Hprv Hctx).
  intros [| [| [|x]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

Lemma ipv_inst3 : forall G Delta s0 s1 s2 a b c phi,
  Forall (wf_fm G) Delta ->
  has_type G a s0 ->
  has_type G b s1 ->
  has_type G c s2 ->
  muIPV_prv [s0; s1; s2] phi ->
  muIPV_nd G Delta (fm_subst (scons a (scons b (scons c TmVar))) phi).
Proof.
  intros G Delta s0 s1 s2 a b c phi HDel Ha Hb Hc Hprv.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  apply prv_to_ipv; [exact HDel |].
  apply (hilbert_subst Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [s0; s1; s2] G
           (scons a (scons b (scons c TmVar))) phi Hprv Hctx).
  intros [| [| [| [|x]]]] ty Hnth; simpl in Hnth; try discriminate;
    inversion Hnth; subst; assumption.
Qed.

(** Derived Peano Induction on [\mathsf{N}_1] in [\mu\mathsf{IPV}] *)
Definition n1_ind_step_fm (phi : fm) : fm :=
  FmForall TyN1
    (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi)).

Definition n1_ind_fm (phi : fm) : fm :=
  FmImp (FmAnd (fm_subst0 TmZeroN1 phi) (n1_ind_step_fm phi))
        (FmForall TyN1 phi).

Theorem n1_ind_prv : forall G phi,
  wf_fm (TyN1 :: G) phi ->
  is_Delta0 phi ->
  muIPV_prv G (n1_ind_fm phi).
Proof.
  intros G phi Hphi HD0.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as HctxN.
  unfold wf_ctx in HctxN; simpl in HctxN.
  set (Prem := FmAnd (fm_subst0 TmZeroN1 phi) (n1_ind_step_fm phi)).
  assert (Hw0 : wf_fm G (fm_subst0 TmZeroN1 phi))
    by (eapply wf_fm_subst0; [exact Hphi | apply has_type_ZeroN1; exact HctxN]).
  assert (HwStep : wf_fm G (n1_ind_step_fm phi)).
  { apply WF_Forall; [reflexivity |].
    assert (Hctx1 : wf_ctx (TyN1 :: G) = true) by (apply wf_ctx_cons; auto).
    apply WF_Imp; [exact Hphi |].
    apply (wf_fm_subst (TyN1 :: G) (TyN1 :: G) _ phi Hphi Hctx1).
    intros [|k] a Hk; simpl in *.
    - inversion Hk; subst; apply has_type_Succ, T_Var; [exact Hctx1 | reflexivity].
    - apply T_Var; [exact Hctx1 | exact Hk]. }
  assert (HwPrem : wf_fm G Prem) by (apply WF_And; auto).
  apply ipv_to_prv.
  apply ND_ImpI; [exact HwPrem |].
  apply ND_ForallI; [reflexivity | exact HctxN | constructor; [exact HwPrem | constructor] |].
  simpl.
  set (G1 := TyN1 :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hu : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
  set (phi1 := fm_ren (up_ren S) phi).
  assert (Hphi1 : wf_fm (TyN1 :: G1) phi1).
  { apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) phi Hphi);
      [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]. }
  set (D1 := [fm_shift Prem]).
  assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply wf_fm_weaken; auto | constructor]).
  assert (Hsubind : muIPV_nd G1 D1
                      (SubInd_fm Intuitionistic TyN1 TyN1 (TmVar 0) phi1))
    by (apply ND_Ax; [exact HD1 | apply (Ax_SubInd Intuitionistic G1 TyN1 TyN1 (TmVar 0) phi1 eq_refl Hu Hphi1 (is_Delta0_ren _ _ HD0))]).
  assert (Hstep_all : muIPV_nd G1 D1
                        (FmBForallSub TyN1 TyN1 (TmVar 0)
                          (FmImp (ind_hyp_ante Intuitionistic TyN1 phi1) phi1))).
  { apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact Hu | exact HD1 |].
    set (G2 := TyN1 :: G1).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hx : has_type G2 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hout : has_type G2 (TmOut (TmVar 0)) (TySum TyOne TyN1))
      by exact (T_Out _ FN1 _ Hx).
    assert (HwIH : wf_fm G2 (ind_hyp_ante Intuitionistic TyN1 phi1)).
    { simpl; eapply wf_fm_BForallSub; [reflexivity | exact Hout |].
      apply (wf_fm_ren (TyN1 :: G1) (TyN1 :: G2) (up_ren S) phi1 Hphi1);
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    apply ND_ImpI; [exact HwIH |].
    set (D2 := [ind_hyp_ante Intuitionistic TyN1 phi1;
                FmSub TyN1 TyN1 (TmVar 0) (TmVar 1);
                fm_shift (fm_shift Prem)]).
    assert (HD2 : Forall (wf_fm G2) D2).
    { constructor; [exact HwIH |].
      constructor; [apply WF_Sub; [exact Hx | apply T_Var; [exact Hctx2 | reflexivity]] |].
      constructor; [apply wf_fm_weaken; [reflexivity | apply wf_fm_weaken; auto] | constructor]. }
    assert (Hexh : muIPV_nd G2 D2
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))))
                       (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D3_Exhaust Intuitionistic G2 TyOne TyN1 (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - set (ExL := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))).
      assert (HwExL : wf_fm G2 ExL).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G2 (ExL :: D2) TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout | apply nd_hyp0; auto |].
      set (G3 := TyOne :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExL :: D2)).
      assert (Hu0 : has_type G3 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx3).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hu0 | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inl; [reflexivity | exact Hu0]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : muIPV_nd G3 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hu0 | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hu_unit : muIPV_nd G3 D3 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D1_One Intuitionistic G3 (TmVar 0) Hu0)]).
      assert (Hf_in_inl : has_type (TyOne :: G3) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
        by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyOne TyN1 (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) (TmVar 0) TmUnit
                    Hf_in_inl Hu0 (T_Unit G3 Hctx3) Hu_unit) as Hin_inl_eq.
      unfold tm_subst0 in Hin_inl_eq; simpl in Hin_inl_eq.
      assert (Hf_in : has_type (unfold_mu FN1 :: G3) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0))
                    (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))
                    Hf_in Hout3 (T_Inl G3 TyOne TyN1 _ eq_refl Hu0) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G3 D3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Eta Intuitionistic G3 FN1 (TmVar 1) Hx3)]).
      assert (H0_eq_x : muIPV_nd G3 D3 (FmEq TyN1 TmZeroN1 (TmVar 1))).
      { apply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic) G3 D3 TyN1 (TmVar 1) TmZeroN1 Hx3 (has_type_ZeroN1 G3 Hctx3)).
        eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hx3 | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]] | apply has_type_ZeroN1; exact Hctx3
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ exact Hx3 | apply T_In; [reflexivity | exact Hout3] | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]]
              | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout3] | exact Hx3 | exact Heta]
              | exact Hin_out_eq ]
          | exact Hin_inl_eq ]. }
      assert (HPrem3 : muIPV_nd G3 D3 (fm_shift (fm_shift (fm_shift Prem))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]).
      pose proof (ND_AndE1 _ _ _ _ _ _ HPrem3) as Hbase3.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyN1 :: G3) P3).
      { apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Hsub0 : fm_subst0 TmZeroN1 P3 = fm_shift (fm_shift (fm_shift (fm_subst0 TmZeroN1 phi)))).
      { unfold P3, fm_shift, fm_subst0; rewrite !fm_ren_comp, !fm_ren_subst, fm_subst_ren.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      assert (Hsubx : fm_subst0 (TmVar 1) P3 = fm_shift phi1).
      { unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst.
        apply fm_subst_ext; intros [|k]; reflexivity. }
      change (muIPV_nd G3 D3 (fm_shift phi1)); rewrite <- Hsubx.
      eapply ND_EqE; [exact HwP3 | exact H0_eq_x | rewrite Hsub0; exact Hbase3].
    - set (ExR := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
      assert (HwExR : wf_fm G2 ExR).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G2 (ExR :: D2) TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))
                phi1);
        [exact Hphi1 | exact Hout | apply nd_hyp0; auto |].
      set (G3 := TyN1 :: G2).
      assert (Hctx3 : wf_ctx G3 = true) by (apply wf_ctx_cons; auto).
      set (D3 := FmSub TyN1 (TySum TyOne TyN1) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))
                 :: map fm_shift (ExR :: D2)).
      assert (Hy : has_type G3 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hx3 : has_type G3 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx3 | reflexivity]).
      assert (Hout3 : has_type G3 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx3).
      assert (HD3 : Forall (wf_fm G3) D3).
      { unfold D3; constructor; [apply WF_Sub; [exact Hy | exact Hout3] |].
        constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hy]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Hy_sub_out : muIPV_nd G3 D3 (FmSub TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1))))
        by (unfold D3; apply nd_hyp0; [exact Hctx3 | apply WF_Sub; [exact Hy | exact Hout3] | constructor; [apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
      assert (Heq_out : muIPV_nd G3 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))))
        by (unfold D3; apply nd_hyp1; [exact Hctx3 | apply WF_Sub; [exact Hy | exact Hout3] | apply WF_Eq; [exact Hout3 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (HIH3 : muIPV_nd G3 D3 (fm_shift (ind_hyp_ante Intuitionistic TyN1 phi1)))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH3; unfold fm_shift in HIH3; rewrite fm_ren_BForallSub in HIH3; simpl tm_ren in HIH3.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 TyN1 (unfold_mu FN1) (TmVar 0) (TmOut (TmVar 1)) _
                    Hy Hout3 HIH3 Hy_sub_out) as Hphi_y.
      assert (HPrem3 : muIPV_nd G3 D3 (fm_shift (fm_shift (fm_shift Prem))))
        by (apply ND_Hyp; [exact Hctx3 | exact HD3 | right; right; right; right; right; left; reflexivity]).
      pose proof (ND_AndE2 _ _ _ _ _ _ HPrem3) as Hstep3.
      pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) Hy Hstep3) as Hstep3y.
      set (P3 := fm_ren (up_ren (fun i => S (S (S i)))) phi).
      assert (HwP3 : wf_fm (TyN1 :: G3) P3).
      { apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G3) _ phi Hphi);
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      assert (Heq_ih : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (fm_ren (up_ren S) phi1)) =
                       fm_subst0 (TmVar 0) P3)
        by (unfold P3, phi1, fm_subst0; rewrite !fm_ren_comp, !fm_subst_ren; apply fm_subst_ext; intros [|k]; reflexivity).
      assert (Hstep3y_eq :
        fm_subst0 (TmVar 0)
          (fm_ren (up_ren S)
            (fm_ren (up_ren S)
              (fm_ren (up_ren S)
                (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi))))) =
        FmImp (fm_subst0 (TmVar 0) P3) (fm_subst0 (TmSucc (TmVar 0)) P3)).
      { unfold P3, fm_subst0; simpl.
        rewrite !fm_ren_comp, !fm_ren_subst, !fm_subst_comp, !fm_subst_ren.
        f_equal; apply fm_subst_ext; intros [|k]; reflexivity. }
      change (muIPV_nd G3 D3
        (fm_subst0 (TmVar 0)
          (fm_ren (up_ren S)
            (fm_ren (up_ren S)
              (fm_ren (up_ren S)
                (FmImp phi (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi))))))) in Hstep3y.
      rewrite Heq_ih in Hphi_y; rewrite Hstep3y_eq in Hstep3y.
      assert (Hphi_sy : muIPV_nd G3 D3 (fm_subst0 (TmSucc (TmVar 0)) P3))
        by (eapply ND_ImpE; [exact Hstep3y | exact Hphi_y]).
      assert (Hf_in : has_type (unfold_mu FN1 :: G3) (TmIn FN1 (TmVar 0)) TyN1)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G3 D3 (unfold_mu FN1) TyN1 (TmIn FN1 (TmVar 0))
                    (TmOut (TmVar 1)) (TmInr TyOne TyN1 (TmVar 0))
                    Hf_in Hout3 (T_Inr G3 TyOne TyN1 _ eq_refl Hy) Heq_out) as Hin_out_eq.
      unfold tm_subst0 in Hin_out_eq; simpl in Hin_out_eq.
      assert (Heta : muIPV_nd G3 D3 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD3 | apply (Ax_D4_Eta Intuitionistic G3 FN1 (TmVar 1) Hx3)]).
      assert (Hsy_eq_x : muIPV_nd G3 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 1))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply has_type_Succ; exact Hy | apply T_In; [reflexivity | exact Hout3] | exact Hx3
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_In; [reflexivity | exact Hout3] | apply has_type_Succ; exact Hy | exact Hin_out_eq]
          | exact Heta ]. }
      assert (Hsubx : fm_subst0 (TmVar 1) P3 = fm_shift phi1)
        by (unfold P3, phi1, fm_shift, fm_subst0; rewrite !fm_ren_comp, fm_subst_ren, fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity).
      change (muIPV_nd G3 D3 (fm_shift phi1)); rewrite <- Hsubx.
      eapply ND_EqE; [exact HwP3 | exact Hsy_eq_x | exact Hphi_sy]. }
  assert (Hall : muIPV_nd G1 D1 (FmBForallSub TyN1 TyN1 (TmVar 0) phi1))
    by (eapply ND_ImpE; [exact Hsubind | exact Hstep_all]).
  pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 D1 TyN1 TyN1 (TmVar 0) (TmVar 0) phi1 Hu Hu Hall
                (sub_refl_nd TyN1 G1 D1 (TmVar 0) eq_refl HD1 Hu)) as Hres.
  replace (fm_subst0 (TmVar 0) phi1) with phi in Hres; [exact Hres |].
  symmetry; unfold phi1, fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** *** Tally Semiring Identities & Order Laws in [\mu\mathsf{IPV}] (Example 4.1) *)

Lemma n1_ind_apply : forall G phi,
  wf_fm (TyN1 :: G) phi ->
  is_Delta0 phi ->
  muIPV_nd G [] (fm_subst0 TmZeroN1 phi) ->
  muIPV_nd (TyN1 :: G) [phi] (fm_subst (scons (TmSucc (TmVar 0)) (fun i => TmVar (S i))) phi) ->
  muIPV_prv (TyN1 :: G) phi.
Proof.
  intros G phi Hphi HD0 Hbase Hstep.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx1.
  unfold wf_ctx in Hctx1; simpl in Hctx1.
  apply ipv_to_prv.
  assert (Hind : muIPV_nd G [] (n1_ind_fm phi))
    by (apply prv_to_ipv; [constructor | apply n1_ind_prv; auto]).
  assert (Hall : muIPV_nd G [] (FmForall TyN1 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI; [exact Hbase |].
    apply ND_ForallI; [reflexivity | exact Hctx1 | constructor |].
    simpl; apply ND_ImpI; [exact Hphi | exact Hstep]. }
  assert (Hall1 : muIPV_nd (TyN1 :: G) [] (fm_shift (FmForall TyN1 phi)))
    by (apply prv_to_ipv; [constructor | apply H_Weak; [reflexivity | apply ipv_to_prv; exact Hall]]).
  pose proof (ND_ForallE _ _ _ _ _ _ (TmVar 0) (T_Var (TyN1 :: G) 0 TyN1 (wf_fm_wf_ctx _ _ Hphi) eq_refl) Hall1) as Hinst.
  change (muIPV_nd (TyN1 :: G) [] (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi))) in Hinst.
  replace (fm_subst0 (TmVar 0) (fm_ren (up_ren S) phi)) with phi in Hinst; [exact Hinst |].
  symmetry; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar phi);
    [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id].
Qed.

(** [n \sqsubseteq m \oplus n] *)
Lemma le_add_l_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))).
Proof.
  apply (n1_ind_apply [TyN1] (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)))).
  - apply WF_Sub; [apply T_Var; reflexivity | apply T_Add; apply T_Var; reflexivity].
  - apply D0_Sub.
  - unfold fm_subst0; simpl.
    assert (Hn : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H0n : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] (TmVar 0) Hn)]).
    eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hn | exact Hn | apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn] | exact Hn | exact H0n]
      | apply sub_refl_nd; [reflexivity | constructor | exact Hn] ].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hadd : has_type G1 (TmAdd (TmVar 0) (TmVar 1)) TyN1) by (apply T_Add; auto).
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))]).
    assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Hsub_s : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmVar 1) (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 TyN1 (TmVar 1) (TmAdd (TmVar 0) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1))) Hn Hadd (has_type_Succ _ _ Hadd))]
        | apply ND_AndI; [exact HIH | apply n_sub_succ_n_nd; [exact HD1 | exact Hadd]] ]. }
    assert (Hax : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 (TmVar 0) (TmVar 1) Hm Hn)]).
    eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hn | apply has_type_Succ; exact Hadd | apply T_Add; [apply has_type_Succ; exact Hm | exact Hn]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_Succ; exact Hm | exact Hn] | apply has_type_Succ; exact Hadd | exact Hax]
      | exact Hsub_s ].
Qed.

(** [m \oplus 0_{\mathsf{N}_1} = m] *)
Theorem add_zero_r_prv :
  muIPV_prv [TyN1]
    (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)).
Proof.
  apply (n1_ind_apply [] (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0))).
  - apply WF_Eq; [apply T_Add; [apply T_Var; reflexivity | apply has_type_ZeroN1; reflexivity] | apply T_Var; reflexivity].
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [] TmZeroN1 (has_type_ZeroN1 [] eq_refl))].
  - simpl.
    assert (Hm : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H0 : has_type [TyN1] TmZeroN1 TyN1) by (apply has_type_ZeroN1; reflexivity).
    set (D1 := [FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)]).
    assert (HD1 : Forall (wf_fm [TyN1]) D1)
      by (constructor; [apply WF_Eq; [apply T_Add; auto | exact Hm] | constructor]).
    assert (Hax : muIPV_nd [TyN1] D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) TmZeroN1) (TmSucc (TmAdd (TmVar 0) TmZeroN1))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic [TyN1] (TmVar 0) TmZeroN1 Hm H0)]).
    assert (Hf : has_type [TyN1; TyN1] (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; reflexivity).
    assert (HIH : muIPV_nd [TyN1] D1 (FmEq TyN1 (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  [TyN1] D1 TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd (TmVar 0) TmZeroN1) (TmVar 0)
                  Hf (T_Add _ _ _ Hm H0) Hm HIH) as Hcong.
    unfold tm_subst0 in Hcong; simpl in Hcong.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_Succ; exact Hm | exact H0]
      | apply has_type_Succ, T_Add; [exact Hm | exact H0]
      | apply has_type_Succ; exact Hm
      | exact Hax | exact Hcong ].
Qed.

(** [m \oplus \mathsf{S}(n) = \mathsf{S}(m \oplus n)] *)
Theorem add_succ_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
               (TmSucc (TmAdd (TmVar 0) (TmVar 1)))).
Proof.
  apply (n1_ind_apply [TyN1]
           (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1)))
                      (TmSucc (TmAdd (TmVar 0) (TmVar 1))))).
  - apply WF_Eq;
      [ apply T_Add; [apply T_Var; reflexivity | apply has_type_Succ, T_Var; reflexivity]
      | apply has_type_Succ, T_Add; apply T_Var; reflexivity ].
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hn : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hsn : has_type [TyN1] (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hn).
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmSucc (TmVar 0))) (TmSucc (TmVar 0))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ Hsn)]).
    assert (H2 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ Hn)]).
    assert (Hf : has_type [TyN1; TyN1] (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  [TyN1] [] TyN1 TyN1 (TmSucc (TmVar 0)) (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
                  Hf (T_Add _ _ _ (has_type_ZeroN1 [TyN1] eq_refl) Hn) Hn H2) as H2s.
    unfold tm_subst0 in H2s; simpl in H2s.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hsn]
      | exact Hsn
      | apply has_type_Succ, T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn]
      | exact H1
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply has_type_Succ, T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn] | exact Hsn | exact H2s] ].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hsn : has_type G1 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hn).
    set (D1 := [FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; [apply T_Add; auto | apply has_type_Succ, T_Add; auto] | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmVar 0) (TmSucc (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Ha1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmSucc (TmVar 1)))
                                            (TmSucc (TmAdd (TmVar 0) (TmSucc (TmVar 1))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hsn)]).
    assert (Ha2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1))
                                            (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hn)]).
    assert (Hf : has_type (TyN1 :: G1) (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                  Hf (T_Add _ _ _ Hm Hsn) (has_type_Succ _ _ (T_Add _ _ _ Hm Hn)) HIH) as HIHs.
    unfold tm_subst0 in HIHs; simpl in HIHs.
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                  Hf (T_Add _ _ _ (has_type_Succ _ _ Hm) Hn) (has_type_Succ _ _ (T_Add _ _ _ Hm Hn)) Ha2) as Ha2s.
    unfold tm_subst0 in Ha2s; simpl in Ha2s.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_Succ; exact Hm | exact Hsn]
      | apply has_type_Succ, has_type_Succ, T_Add; [exact Hm | exact Hn]
      | apply has_type_Succ, T_Add; [apply has_type_Succ; exact Hm | exact Hn]
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply T_Add; [apply has_type_Succ; exact Hm | exact Hsn]
          | apply has_type_Succ, T_Add; [exact Hm | exact Hsn]
          | apply has_type_Succ, has_type_Succ, T_Add; [exact Hm | exact Hn]
          | exact Ha1 | exact HIHs ]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply has_type_Succ, T_Add; [apply has_type_Succ; exact Hm | exact Hn] | apply has_type_Succ, has_type_Succ, T_Add; [exact Hm | exact Hn] | exact Ha2s] ].
Qed.

(** [m \oplus n = n \oplus m] *)
Theorem add_comm_prv :
  muIPV_prv [TyN1; TyN1]
    (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))).
Proof.
  apply (n1_ind_apply [TyN1] (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0)))).
  - apply WF_Eq; apply T_Add; apply T_Var; reflexivity.
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hn : has_type [TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (H1 : muIPV_nd [TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic [TyN1] _ Hn)]).
    pose proof (ipv_inst1 [TyN1] [] TyN1 (TmVar 0) _ (Forall_nil _) Hn add_zero_r_prv) as H2.
    simpl in H2.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn]
      | exact Hn
      | apply T_Add; [exact Hn | apply has_type_ZeroN1; reflexivity]
      | exact H1
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply T_Add; [exact Hn | apply has_type_ZeroN1; reflexivity] | exact Hn | exact H2] ].
  - simpl.
    set (G1 := [TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    set (D1 := [FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; apply T_Add; auto | constructor]).
    assert (HIH : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 1) (TmVar 0))))
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Ha1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hn)]).
    pose proof (ipv_inst2 G1 D1 TyN1 TyN1 (TmVar 1) (TmVar 0) _ HD1 Hn Hm add_succ_r_prv) as Ha2.
    simpl in Ha2.
    assert (Hf : has_type (TyN1 :: G1) (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                  Hf (T_Add _ _ _ Hm Hn) (T_Add _ _ _ Hn Hm) HIH) as HIHs.
    unfold tm_subst0 in HIHs; simpl in HIHs.
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_Succ; exact Hm | exact Hn]
      | apply has_type_Succ, T_Add; [exact Hn | exact Hm]
      | apply T_Add; [exact Hn | apply has_type_Succ; exact Hm]
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply T_Add; [apply has_type_Succ; exact Hm | exact Hn]
          | apply has_type_Succ, T_Add; [exact Hm | exact Hn]
          | apply has_type_Succ, T_Add; [exact Hn | exact Hm]
          | exact Ha1 | exact HIHs ]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply T_Add; [exact Hn | apply has_type_Succ; exact Hm] | apply has_type_Succ, T_Add; [exact Hn | exact Hm] | exact Ha2] ].
Qed.

(** [m \sqsubseteq m \oplus n] *)
Lemma le_add_r_prv :
  muIPV_prv [TyN1; TyN1]
    (FmSub TyN1 TyN1 (TmVar 0) (TmAdd (TmVar 0) (TmVar 1))).
Proof.
  apply ipv_to_prv.
  assert (Hm : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  pose proof (ipv_inst2 [TyN1; TyN1] [] TyN1 TyN1 (TmVar 1) (TmVar 0) _ (Forall_nil _) Hn Hm le_add_l_prv) as H1.
  simpl in H1.
  pose proof (ipv_inst2 [TyN1; TyN1] [] TyN1 TyN1 (TmVar 1) (TmVar 0) _ (Forall_nil _) Hn Hm add_comm_prv) as Hc.
  simpl in Hc.
  eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact Hm | apply T_Add; [exact Hn | exact Hm] | apply T_Add; [exact Hm | exact Hn] | exact Hc | exact H1].
Qed.

(** [n_1 \sqsubseteq n_2 \to m \oplus n_1 \sqsubseteq m \oplus n_2] *)
Theorem add_le_mono_l_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
           (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                  (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2))))).
  - apply WF_Imp; [apply WF_Sub; apply T_Var; reflexivity | apply WF_Sub; apply T_Add; apply T_Var; reflexivity].
  - apply D0_Imp; apply D0_Sub.
  - unfold fm_subst0; simpl.
    assert (Hn1 : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn2 : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D0 := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
    assert (HD0 : Forall (wf_fm [TyN1; TyN1]) D0) by (constructor; [apply WF_Sub; auto | constructor]).
    assert (Heq1 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N1_AddZero Intuitionistic _ _ Hn1)]).
    assert (Heq2 : muIPV_nd [TyN1; TyN1] D0 (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 1)) (TmVar 1)))
      by (apply ND_Ax; [exact HD0 | apply (Ax_N1_AddZero Intuitionistic _ _ Hn2)]).
    eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn1] | exact Hn2 | apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn2]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn2] | exact Hn2 | exact Heq2] |].
    eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hn1 | apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn1] | exact Hn2
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hn1] | exact Hn1 | exact Heq1]
      | apply ND_Hyp; [reflexivity | exact HD0 | left; reflexivity] ].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hm : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn1 : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hn2 : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IHf := FmImp (FmSub TyN1 TyN1 (TmVar 1) (TmVar 2))
                      (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))).
    assert (HwIH : wf_fm G1 IHf) by (apply WF_Imp; [apply WF_Sub | apply WF_Sub; apply T_Add]; auto).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub TyN1 TyN1 (TmVar 1) (TmVar 2); IHf]).
    assert (HD1 : Forall (wf_fm G1) D1) by (constructor; [apply WF_Sub; auto | constructor; [exact HwIH | constructor]]).
    assert (Hsub_add : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 1)) (TmAdd (TmVar 0) (TmVar 2)))).
    { eapply ND_ImpE;
        [ apply ND_Hyp; [reflexivity | exact HD1 | right; left; reflexivity]
        | apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity] ]. }
    assert (Hsub_s : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmSucc (TmAdd (TmVar 0) (TmVar 2)))))
      by (eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G1 D1 _ _ HD1 (T_Add _ _ _ Hm Hn1) (T_Add _ _ _ Hm Hn2))); exact Hsub_add).
    assert (Ha1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hn1)]).
    assert (Ha2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 2)) (TmSucc (TmAdd (TmVar 0) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hm Hn2)]).
    eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply has_type_Succ; exact Hm | exact Hn1]
      | apply has_type_Succ, T_Add; [exact Hm | exact Hn2]
      | apply T_Add; [apply has_type_Succ; exact Hm | exact Hn2]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_Succ; exact Hm | exact Hn2] | apply has_type_Succ, T_Add; [exact Hm | exact Hn2] | exact Ha2] |].
    eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply has_type_Succ, T_Add; [exact Hm | exact Hn1]
      | apply T_Add; [apply has_type_Succ; exact Hm | exact Hn1]
      | apply has_type_Succ, T_Add; [exact Hm | exact Hn2]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply T_Add; [apply has_type_Succ; exact Hm | exact Hn1] | apply has_type_Succ, T_Add; [exact Hm | exact Hn1] | exact Ha1]
      | exact Hsub_s ].
Qed.

(** [m_1 \sqsubseteq m_2 \to m_1 \oplus n \sqsubseteq m_2 \oplus n] *)
Theorem add_le_mono_r_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmImp (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))
           (FmSub TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 2)) (TmAdd (TmVar 1) (TmVar 2)))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  assert (Hm1 : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hm2 : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type G (TmVar 2) TyN1) by (apply T_Var; reflexivity).
  apply ND_ImpI; [apply WF_Sub; auto |].
  set (D := [FmSub TyN1 TyN1 (TmVar 0) (TmVar 1)]).
  assert (HD : Forall (wf_fm G) D) by (constructor; [apply WF_Sub; auto | constructor]).
  pose proof (ipv_inst3 G D TyN1 TyN1 TyN1 (TmVar 2) (TmVar 0) (TmVar 1) _ HD Hn Hm1 Hm2 add_le_mono_l_prv) as Hmono.
  simpl in Hmono.
  assert (Hnm : muIPV_nd G D (FmSub TyN1 TyN1 (TmAdd (TmVar 2) (TmVar 0)) (TmAdd (TmVar 2) (TmVar 1))))
    by (eapply ND_ImpE; [exact Hmono | apply ND_Hyp; [reflexivity | exact HD | left; reflexivity]]).
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 2) (TmVar 0) _ HD Hn Hm1 add_comm_prv) as Hc1; simpl in Hc1.
  pose proof (ipv_inst2 G D TyN1 TyN1 (TmVar 2) (TmVar 1) _ HD Hn Hm2 add_comm_prv) as Hc2; simpl in Hc2.
  eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ apply T_Add; [exact Hm1 | exact Hn] | apply T_Add; [exact Hn | exact Hm2] | apply T_Add; [exact Hm2 | exact Hn] | exact Hc2
    | eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [apply T_Add; [exact Hn | exact Hm1] | apply T_Add; [exact Hm1 | exact Hn] | apply T_Add; [exact Hn | exact Hm2] | exact Hc1 | exact Hnm] ].
Qed.

(** [(k \oplus m) \oplus n = k \oplus (m \oplus n)] *)
Theorem add_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
               (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))).
Proof.
  apply (n1_ind_apply [TyN1; TyN1]
           (FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                      (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))).
  - apply WF_Eq; repeat (apply T_Add || (apply T_Var; reflexivity)).
  - apply D0_Eq.
  - unfold fm_subst0; simpl.
    assert (Hm : has_type [TyN1; TyN1] (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type [TyN1; TyN1] (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (H1 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic _ _ Hm)]).
    assert (Hf : has_type [TyN1; TyN1; TyN1] (TmAdd (TmVar 0) (TmVar 2)) TyN1)
      by (apply T_Add; apply T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  [TyN1; TyN1] [] TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 2))
                  (TmAdd TmZeroN1 (TmVar 0)) (TmVar 0)
                  Hf (T_Add _ _ _ (has_type_ZeroN1 [TyN1; TyN1] eq_refl) Hm) Hm H1) as H1c.
    unfold tm_subst0 in H1c; simpl in H1c.
    assert (H2 : muIPV_nd [TyN1; TyN1] [] (FmEq TyN1 (TmAdd TmZeroN1 (TmAdd (TmVar 0) (TmVar 1))) (TmAdd (TmVar 0) (TmVar 1))))
      by (apply ND_Ax; [constructor | apply (Ax_N1_AddZero Intuitionistic _ _ (T_Add _ _ _ Hm Hn))]).
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply T_Add; [apply has_type_ZeroN1; reflexivity | exact Hm] | exact Hn]
      | apply T_Add; [exact Hm | exact Hn]
      | apply T_Add; [apply has_type_ZeroN1; reflexivity | apply T_Add; [exact Hm | exact Hn]]
      | exact H1c
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply T_Add; [apply has_type_ZeroN1; reflexivity | apply T_Add; [exact Hm | exact Hn]] | apply T_Add; [exact Hm | exact Hn] | exact H2] ].
  - simpl.
    set (G1 := [TyN1; TyN1; TyN1]).
    assert (Hk : has_type G1 (TmVar 0) TyN1) by (apply T_Var; reflexivity).
    assert (Hm : has_type G1 (TmVar 1) TyN1) by (apply T_Var; reflexivity).
    assert (Hn : has_type G1 (TmVar 2) TyN1) by (apply T_Var; reflexivity).
    set (IHf := FmEq TyN1 (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2))
                          (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2)))).
    set (D1 := [IHf]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Eq; repeat (apply T_Add || assumption) | constructor]).
    assert (HIH : muIPV_nd G1 D1 IHf)
      by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
    assert (Ha1 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmVar 1)) (TmSucc (TmAdd (TmVar 0) (TmVar 1)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hk Hm)]).
    assert (Hf_addn : has_type (TyN1 :: G1) (TmAdd (TmVar 0) (TmVar 3)) TyN1)
      by (apply T_Add; apply T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmAdd (TmVar 0) (TmVar 3)) _ _
                  Hf_addn (T_Add _ _ _ (has_type_Succ _ _ Hk) Hm) (has_type_Succ _ _ (T_Add _ _ _ Hk Hm)) Ha1) as Ha1c.
    unfold tm_subst0 in Ha1c; simpl in Ha1c.
    assert (Ha2 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                                            (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ (T_Add _ _ _ Hk Hm) Hn)]).
    assert (Hf_s : has_type (TyN1 :: G1) (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 D1 TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                  Hf_s (T_Add _ _ _ (T_Add _ _ _ Hk Hm) Hn) (T_Add _ _ _ Hk (T_Add _ _ _ Hm Hn)) HIH) as HIHs.
    unfold tm_subst0 in HIHs; simpl in HIHs.
    assert (Ha3 : muIPV_nd G1 D1 (FmEq TyN1 (TmAdd (TmSucc (TmVar 0)) (TmAdd (TmVar 1) (TmVar 2)))
                                            (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_N1_AddSucc Intuitionistic G1 _ _ Hk (T_Add _ _ _ Hm Hn))]).
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply T_Add; [apply T_Add; [apply has_type_Succ; exact Hk | exact Hm] | exact Hn]
      | apply has_type_Succ, T_Add; [exact Hk | apply T_Add; [exact Hm | exact Hn]]
      | apply T_Add; [apply has_type_Succ; exact Hk | apply T_Add; [exact Hm | exact Hn]]
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply T_Add; [apply T_Add; [apply has_type_Succ; exact Hk | exact Hm] | exact Hn]
          | apply has_type_Succ, T_Add; [apply T_Add; [exact Hk | exact Hm] | exact Hn]
          | apply has_type_Succ, T_Add; [exact Hk | apply T_Add; [exact Hm | exact Hn]]
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ apply T_Add; [apply T_Add; [apply has_type_Succ; exact Hk | exact Hm] | exact Hn]
              | apply T_Add; [apply has_type_Succ, T_Add; [exact Hk | exact Hm] | exact Hn]
              | apply has_type_Succ, T_Add; [apply T_Add; [exact Hk | exact Hm] | exact Hn]
              | exact Ha1c | exact Ha2 ]
          | exact HIHs ]
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [apply T_Add; [apply has_type_Succ; exact Hk | apply T_Add; [exact Hm | exact Hn]] | apply has_type_Succ, T_Add; [exact Hk | apply T_Add; [exact Hm | exact Hn]] | exact Ha3] ].
Qed.

(** ** Part 5B: List Substructures, Disjointness, Injectivity, Length, and Word Concatenation *)

Lemma ty_subst0_FList : forall sigma tau,
  ty_subst0 sigma (FList tau) = TySum TyOne (TyProd tau sigma).
Proof.
  intros sigma tau; unfold ty_subst0, FList, ty_shift; simpl.
  rewrite ty_subst_ren; simpl; rewrite ty_subst_id; reflexivity.
Qed.

Lemma ty_inst1_FList_R : forall arg tau,
  ty_inst [arg] (TyProd (ty_shift tau) (TyVar 0)) = TyProd tau arg.
Proof.
  intros arg tau; rewrite ty_inst_singleton; unfold ty_subst0, ty_shift; simpl.
  rewrite ty_subst_ren; simpl; rewrite ty_subst_id; reflexivity.
Qed.

Lemma ty_inst1_shift : forall arg tau,
  ty_inst [arg] (ty_shift tau) = tau.
Proof.
  intros arg tau; rewrite ty_inst_singleton; apply ty_subst0_shift.
Qed.

Fixpoint ty_size (s : ty) : nat :=
  match s with
  | TyVar _ | TyZero | TyOne => 1
  | TyProd a b | TySum a b => S (ty_size a + ty_size b)
  | TyMu F => S (ty_size F)
  end.

Lemma ty_size_ren : forall s xi,
  ty_size (ty_ren xi s) = ty_size s.
Proof.
  intro s; induction s; intro xi; simpl; auto.
Qed.

Lemma hd_sub_cons_nd : forall G Delta tau a ell,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G ell (TyList tau) ->
  muIPV_nd G Delta (FmSub tau (TyList tau) a (TmCons tau a ell)).
Proof.
  intros G Delta tau a ell HDel Ha Hell.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hpair : has_type G (TmPair a ell) (TyProd tau (TyList tau))) by (apply T_Pair; auto).
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hpair]).
  assert (Ha_a : muIPV_nd G Delta (FmSub tau tau a a))
    by (apply sub_refl_nd; auto).
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub tau (TyProd tau (TyList tau)) a (TmPair a ell))
                         (FmOr (FmOr (FmGuardEq tau (TyProd tau (TyList tau)) (FmEq tau a (TmPair a ell)))
                                     (FmSub tau tau a a))
                               (FmSub tau (TyList tau) a ell))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G tau tau (TyList tau) a a ell Ha Ha Hell)]).
  assert (Ha_pair : muIPV_nd G Delta (FmSub tau (TyProd tau (TyList tau)) a (TmPair a ell))).
  { eapply (nd_iff_r _ _ _ _ _ _ HS2).
    apply ND_OrI1; [apply WF_Sub; auto | apply ND_OrI2; [apply wf_fm_GuardEq; [exact Hctx | intro Heq; pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia] | exact Ha_a]]. }
  assert (HS3 : muIPV_nd G Delta
                  (FmIff (FmSub tau (TySum TyOne (TyProd tau (TyList tau))) a
                                (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)))
                         (FmOr (FmGuardEq tau (TySum TyOne (TyProd tau (TyList tau)))
                                 (FmEq tau a (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))
                               (FmSub tau (TyProd tau (TyList tau)) a (TmPair a ell)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S3_R Intuitionistic G tau TyOne (TyProd tau (TyList tau)) a (TmPair a ell) eq_refl Ha Hpair)]).
  assert (Ha_inr : muIPV_nd G Delta (FmSub tau (unfold_mu (FList tau)) a (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)))).
  { rewrite unfold_mu_FList.
    eapply (nd_iff_r _ _ _ _ _ _ HS3).
    apply ND_OrI2; [apply wf_fm_GuardEq; [exact Hctx | intro Heq; pose proof (f_equal ty_size Heq) as Hsz; simpl in Hsz; lia] | exact Ha_pair]. }
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub tau (TyList tau) a (TmCons tau a ell))
                         (FmOr (FmGuardEq tau (TyList tau) (FmEq tau a (TmCons tau a ell)))
                               (FmSub tau (unfold_mu (FList tau)) a (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G tau (FList tau) a _ HcL Ha Hinr)]).
  eapply (nd_iff_r _ _ _ _ _ _ HS4).
  apply ND_OrI2; [| exact Ha_inr].
  apply wf_fm_GuardEq; [exact Hctx |].
  intro Heq; pose proof (f_equal ty_size Heq) as Hsz.
  unfold TyList, FList, ty_shift in Hsz; simpl in Hsz; rewrite ty_size_ren in Hsz; lia.
Qed.

Lemma tl_sub_cons_nd : forall G Delta tau a ell,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G ell (TyList tau) ->
  muIPV_nd G Delta (FmSub (TyList tau) (TyList tau) ell (TmCons tau a ell)).
Proof.
  intros G Delta tau a ell HDel Ha Hell.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hpair : has_type G (TmPair a ell) (TyProd tau (TyList tau))) by (apply T_Pair; auto).
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hpair]).
  assert (HS2 : muIPV_nd G Delta
                  (FmIff (FmSub (TyList tau) (TyProd tau (TyList tau)) ell (TmPair a ell))
                         (FmOr (FmOr (FmGuardEq (TyList tau) (TyProd tau (TyList tau)) (FmEq (TyList tau) ell (TmPair a ell)))
                                     (FmSub (TyList tau) tau ell a))
                               (FmSub (TyList tau) (TyList tau) ell ell))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S2 Intuitionistic G (TyList tau) tau (TyList tau) ell a ell Hell Ha Hell)]).
  assert (Hell_pair : muIPV_nd G Delta (FmSub (TyList tau) (TyProd tau (TyList tau)) ell (TmPair a ell))).
  { eapply (nd_iff_r _ _ _ _ _ _ HS2).
    apply ND_OrI2; [apply WF_Or; [apply wf_fm_GuardEq; [exact Hctx | discriminate] | apply WF_Sub; auto] |].
    apply sub_refl_nd; auto. }
  assert (HS3 : muIPV_nd G Delta
                  (FmIff (FmSub (TyList tau) (TySum TyOne (TyProd tau (TyList tau))) ell
                                (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)))
                         (FmOr (FmGuardEq (TyList tau) (TySum TyOne (TyProd tau (TyList tau)))
                                 (FmEq (TyList tau) ell (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))
                               (FmSub (TyList tau) (TyProd tau (TyList tau)) ell (TmPair a ell)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S3_R Intuitionistic G (TyList tau) TyOne (TyProd tau (TyList tau)) ell (TmPair a ell) eq_refl Hell Hpair)]).
  assert (Hell_inr : muIPV_nd G Delta (FmSub (TyList tau) (unfold_mu (FList tau)) ell (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)))).
  { rewrite unfold_mu_FList.
    eapply (nd_iff_r _ _ _ _ _ _ HS3).
    apply ND_OrI2; [apply wf_fm_GuardEq; [exact Hctx | discriminate] | exact Hell_pair]. }
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub (TyList tau) (TyList tau) ell (TmCons tau a ell))
                         (FmOr (FmGuardEq (TyList tau) (TyList tau) (FmEq (TyList tau) ell (TmCons tau a ell)))
                               (FmSub (TyList tau) (unfold_mu (FList tau)) ell (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G (TyList tau) (FList tau) ell _ HcL Hell Hinr)]).
  eapply (nd_iff_r _ _ _ _ _ _ HS4).
  rewrite FmGuardEq_same.
  apply ND_OrI2; [apply WF_Eq; [exact Hell | apply has_type_Cons; auto] | exact Hell_inr].
Qed.

Lemma nil_neq_cons_nd : forall G Delta tau a ell,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G ell (TyList tau) ->
  muIPV_nd G Delta (FmNot (FmEq (TyList tau) (TmNil tau) (TmCons tau a ell))).
Proof.
  intros G Delta tau a ell HDel Ha Hell.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcP.
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  assert (Hcons : has_type G (TmCons tau a ell) (TyList tau)) by (apply has_type_Cons; auto).
  apply nd_not_intro; [apply WF_Eq; auto |].
  set (D1 := FmEq (TyList tau) (TmNil tau) (TmCons tau a ell) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
  assert (Hf : has_type (TyList tau :: G) (TmOut (TmVar 0)) (unfold_mu (FList tau)))
    by (apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G D1 (TyList tau) (unfold_mu (FList tau)) (TmOut (TmVar 0))
                (TmNil tau) (TmCons tau a ell)
                Hf Hnil Hcons (nd_hyp0 _ _ _ _ _ Hctx (WF_Eq _ _ _ _ Hnil Hcons) HDel)) as Hout_eq.
  unfold tm_subst0 in Hout_eq; simpl in Hout_eq.
  assert (Hinl : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | apply T_Unit; exact Hctx]).
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  assert (Hb1 : muIPV_nd G D1 (FmEq (unfold_mu (FList tau)) (TmOut (TmNil tau)) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinl)]).
  assert (Hb2 : muIPV_nd G D1 (FmEq (unfold_mu (FList tau)) (TmOut (TmCons tau a ell)) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinr)]).
  assert (Hlr : muIPV_nd G D1 (FmEq (unfold_mu (FList tau))
                                    (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                                    (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)))).
  { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact Hinl | exact (T_Out _ (FList tau) _ Hcons) | exact Hinr
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact Hinl | exact (T_Out _ (FList tau) _ Hnil) | exact (T_Out _ (FList tau) _ Hcons)
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact (T_Out _ (FList tau) _ Hnil) | exact Hinl | exact Hb1]
          | exact Hout_eq ]
      | exact Hb2 ]. }
  rewrite unfold_mu_FList in Hlr.
  eapply nd_not_elim; [| exact Hlr].
  apply ND_Ax; [exact HD1 | apply (Ax_D3_Disj Intuitionistic G TyOne (TyProd tau (TyList tau)) TmUnit (TmPair a ell) (T_Unit G Hctx) (T_Pair _ _ _ _ _ Ha Hell))].
Qed.

Lemma cons_inj_hd_nd : forall G Delta tau a1 ell1 a2 ell2,
  Forall (wf_fm G) Delta ->
  has_type G a1 tau ->
  has_type G ell1 (TyList tau) ->
  has_type G a2 tau ->
  has_type G ell2 (TyList tau) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmCons tau a1 ell1) (TmCons tau a2 ell2)) ->
  muIPV_nd G Delta (FmEq tau a1 a2).
Proof.
  intros G Delta tau a1 ell1 a2 ell2 HDel Ha1 Hell1 Ha2 Hell2 Heq.
  pose proof (has_type_wf_ctx _ _ _ Ha1) as Hctx.
  pose proof (has_type_closed _ _ _ Ha1) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcP.
  assert (Hproj_red : forall a ell,
    has_type G a tau -> has_type G ell (TyList tau) ->
    muIPV_nd G Delta (FmEq tau (TmCase (TmOut (TmCons tau a ell)) (tm_shift a1) (TmFst (TmVar 0))) a)).
  { intros a ell Ha Hell.
    assert (Hpair : has_type G (TmPair a ell) (TyProd tau (TyList tau))) by (apply T_Pair; auto).
    assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (unfold_mu (FList tau)))
      by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hpair]).
    assert (Hb1 : muIPV_nd G Delta (FmEq (unfold_mu (FList tau)) (TmOut (TmCons tau a ell))
                                         (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinr)]).
    set (fc := TmCase (TmVar 0) (tm_shift (tm_shift a1)) (TmFst (TmVar 0))).
    assert (Hfc : has_type (unfold_mu (FList tau) :: G) fc tau).
    { rewrite unfold_mu_FList; unfold fc.
      apply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau)).
      - apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Hctx] | reflexivity].
      - apply has_type_weaken; [reflexivity | apply has_type_weaken; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Ha1]].
      - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Hctx]] | reflexivity]. }
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (unfold_mu (FList tau)) tau fc
                  (TmOut (TmCons tau a ell)) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))
                  Hfc (T_Out _ (FList tau) _ (has_type_Cons _ _ _ _ Ha Hell)) Hinr Hb1) as Hc1.
    assert (Hfc_sub : forall w, tm_subst0 w fc = TmCase w (tm_shift a1) (TmFst (TmVar 0))).
    { intro w; unfold fc, tm_subst0; simpl.
      f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
    rewrite !Hfc_sub in Hc1.
    assert (Hb2 : muIPV_nd G Delta
                    (FmEq tau (TmCase (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (tm_shift a1) (TmFst (TmVar 0)))
                              (TmFst (TmPair a ell)))).
    { change (TmFst (TmPair a ell)) with (tm_subst0 (TmPair a ell) (TmFst (TmVar 0))).
      apply ND_Ax; [exact HDel |].
      apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau (TyList tau)) tau (TmPair a ell) (tm_shift a1) (TmFst (TmVar 0)) eq_refl Hpair).
      - apply has_type_weaken; [reflexivity | exact Ha1].
      - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]. }
    assert (Hb3 : muIPV_nd G Delta (FmEq tau (TmFst (TmPair a ell)) a))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G tau (TyList tau) a ell Ha Hell)]).
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hc1 | exact Hb2] | exact Hb3]. }
  set (f_hd := TmCase (TmOut (TmVar 0)) (tm_shift (tm_shift a1)) (TmFst (TmVar 0))).
  assert (Hf_hd : has_type (TyList tau :: G) f_hd tau).
  { unfold f_hd; apply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau)).
    - rewrite <- unfold_mu_FList; apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply has_type_weaken; [reflexivity | apply has_type_weaken; [exact HcL | exact Ha1]].
    - eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; auto] | reflexivity]. }
  pose proof (ipv_eq_cong G Delta (TyList tau) tau f_hd (TmCons tau a1 ell1) (TmCons tau a2 ell2) Hf_hd Heq) as Hpeq.
  assert (Hf_hd_sub : forall w, tm_subst0 w f_hd = TmCase (TmOut w) (tm_shift a1) (TmFst (TmVar 0)))
    by (intro w; unfold f_hd, tm_subst0; simpl; f_equal; rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity).
  rewrite !Hf_hd_sub in Hpeq.
  pose proof (Hproj_red a1 ell1 Ha1 Hell1) as Hr1.
  pose proof (Hproj_red a2 ell2 Ha2 Hell2) as Hr2.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hr1 | exact Hpeq] | exact Hr2].
Qed.

Lemma cons_inj_tl_nd : forall G Delta tau a1 ell1 a2 ell2,
  Forall (wf_fm G) Delta ->
  has_type G a1 tau ->
  has_type G ell1 (TyList tau) ->
  has_type G a2 tau ->
  has_type G ell2 (TyList tau) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmCons tau a1 ell1) (TmCons tau a2 ell2)) ->
  muIPV_nd G Delta (FmEq (TyList tau) ell1 ell2).
Proof.
  intros G Delta tau a1 ell1 a2 ell2 HDel Ha1 Hell1 Ha2 Hell2 Heq.
  pose proof (has_type_wf_ctx _ _ _ Ha1) as Hctx.
  pose proof (has_type_closed _ _ _ Ha1) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcP.
  assert (Hnil_subst : forall sub, tm_subst sub (TmNil tau) = TmNil tau)
    by (intro sub; reflexivity).
  assert (Hproj_red : forall a ell,
    has_type G a tau -> has_type G ell (TyList tau) ->
    muIPV_nd G Delta (FmEq (TyList tau) (TmCase (TmOut (TmCons tau a ell)) (TmNil tau) (TmSnd (TmVar 0))) ell)).
  { intros a ell Ha Hell.
    assert (Hpair : has_type G (TmPair a ell) (TyProd tau (TyList tau))) by (apply T_Pair; auto).
    assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (unfold_mu (FList tau)))
      by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hpair]).
    assert (Hb1 : muIPV_nd G Delta (FmEq (unfold_mu (FList tau)) (TmOut (TmCons tau a ell))
                                         (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))))
      by (apply ND_Ax; [exact HDel | apply (Ax_D4_Beta Intuitionistic G (FList tau) _ HcL Hinr)]).
    set (fc := TmCase (TmVar 0) (TmNil tau) (TmSnd (TmVar 0))).
    assert (Hfc : has_type (unfold_mu (FList tau) :: G) fc (TyList tau)).
    { rewrite unfold_mu_FList; unfold fc.
      apply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau)).
      - apply T_Var; [apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Hctx] | reflexivity].
      - apply has_type_Nil; [exact Htau | apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Hctx]]].
      - eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; [apply is_closed_Sum; [reflexivity | exact HcP] | exact Hctx]] | reflexivity]. }
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G Delta (unfold_mu (FList tau)) (TyList tau) fc
                  (TmOut (TmCons tau a ell)) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell))
                  Hfc (T_Out _ (FList tau) _ (has_type_Cons _ _ _ _ Ha Hell)) Hinr Hb1) as Hc1.
    unfold fc, tm_subst0 in Hc1; simpl in Hc1.
    assert (Hb2 : muIPV_nd G Delta
                    (FmEq (TyList tau) (TmCase (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a ell)) (TmNil tau) (TmSnd (TmVar 0)))
                                       (TmSnd (TmPair a ell)))).
    { change (TmSnd (TmPair a ell)) with (tm_subst0 (TmPair a ell) (TmSnd (TmVar 0))).
      apply ND_Ax; [exact HDel |].
      apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau (TyList tau)) (TyList tau) (TmPair a ell) (TmNil tau) (TmSnd (TmVar 0)) eq_refl Hpair).
      - apply has_type_Nil; [exact Htau | apply wf_ctx_cons; [reflexivity | exact Hctx]].
      - eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]. }
    assert (Hb3 : muIPV_nd G Delta (FmEq (TyList tau) (TmSnd (TmPair a ell)) ell))
      by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G tau (TyList tau) a ell Ha Hell)]).
    eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact (has_type_subst0_tm _ _ _ _ _ Hfc (T_Out _ (FList tau) _ (has_type_Cons _ _ _ _ Ha Hell)))
      | eapply T_Snd; exact Hpair
      | exact Hell
      | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ exact (has_type_subst0_tm _ _ _ _ _ Hfc (T_Out _ (FList tau) _ (has_type_Cons _ _ _ _ Ha Hell)))
          | exact (has_type_subst0_tm _ _ _ _ _ Hfc Hinr)
          | eapply T_Snd; exact Hpair
          | exact Hc1 | exact Hb2 ]
      | exact Hb3 ]. }
  set (f_tl := TmCase (TmOut (TmVar 0)) (TmNil tau) (TmSnd (TmVar 0))).
  assert (Hf_tl : has_type (TyList tau :: G) f_tl (TyList tau)).
  { unfold f_tl; apply T_Case with (sigma := TyOne) (tau := TyProd tau (TyList tau)).
    - rewrite <- unfold_mu_FList; apply T_Out, T_Var; [apply wf_ctx_cons; auto | reflexivity].
    - apply has_type_Nil; [exact Htau | apply wf_ctx_cons; [reflexivity | apply wf_ctx_cons; auto]].
    - eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [exact HcP | apply wf_ctx_cons; auto] | reflexivity]. }
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta (TyList tau) (TyList tau) f_tl (TmCons tau a1 ell1) (TmCons tau a2 ell2)
                Hf_tl (has_type_Cons _ _ _ _ Ha1 Hell1) (has_type_Cons _ _ _ _ Ha2 Hell2) Heq) as Hpeq.
  unfold f_tl, tm_subst0 in Hpeq; simpl in Hpeq.
  pose proof (Hproj_red a1 ell1 Ha1 Hell1) as Hr1.
  pose proof (Hproj_red a2 ell2 Ha2 Hell2) as Hr2.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ exact Hell1
    | exact (has_type_subst0_tm _ _ _ _ _ Hf_tl (has_type_Cons _ _ _ _ Ha2 Hell2))
    | exact Hell2
    | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ exact Hell1
        | exact (has_type_subst0_tm _ _ _ _ _ Hf_tl (has_type_Cons _ _ _ _ Ha1 Hell1))
        | exact (has_type_subst0_tm _ _ _ _ _ Hf_tl (has_type_Cons _ _ _ _ Ha2 Hell2))
        | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [exact (has_type_subst0_tm _ _ _ _ _ Hf_tl (has_type_Cons _ _ _ _ Ha1 Hell1)) | exact Hell1 | exact Hr1]
        | exact Hpeq ]
    | exact Hr2 ].
Qed.

(** *** Structural Norm Helpers for [\mathsf{N}_1] and [\tau^*] *)

Lemma norm_ZeroN1_eq_Nil_nd : forall G Delta tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmNorm (TmNil tau))).
Proof.
  intros G Delta tau Htau Hctx HDel.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcP.
  assert (Hu : has_type G TmUnit TyOne) by (apply T_Unit; exact Hctx).
  assert (Hinl0 : has_type G (TmInl TyOne TyN1 TmUnit) (unfold_mu FN1))
    by (apply T_Inl; [reflexivity | exact Hu]).
  assert (HinlL : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | exact Hu]).
  assert (Ha1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmNorm (TmInl TyOne TyN1 TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G FN1 _ eq_refl Hinl0)]).
  assert (Ha2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInl TyOne TyN1 TmUnit)) (TmSucc (TmNorm TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne TyN1 TmUnit eq_refl Hu)]).
  assert (Hb1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil tau)) (TmSucc (TmNorm (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G (FList tau) _ HcL HinlL)]).
  assert (Hb2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)) (TmSucc (TmNorm TmUnit))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inl Intuitionistic G TyOne (TyProd tau (TyList tau)) TmUnit HcP Hu)]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                Hf_s (T_Norm _ _ _ Hinl0) (has_type_Succ _ _ (T_Norm _ _ _ Hu)) Ha2) as Ha2s.
  unfold tm_subst0 in Ha2s; simpl in Ha2s.
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                Hf_s (T_Norm _ _ _ HinlL) (has_type_Succ _ _ (T_Norm _ _ _ Hu)) Hb2) as Hb2s.
  unfold tm_subst0 in Hb2s; simpl in Hb2s.
  assert (Ha_tot : muIPV_nd G Delta (FmEq TyN1 (TmNorm TmZeroN1) (TmSucc (TmSucc (TmNorm TmUnit))))).
  { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply (T_Norm _ _ _ (has_type_ZeroN1 G Hctx)) | apply has_type_Succ; exact (T_Norm _ _ _ Hinl0) | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hu)
      | exact Ha1 | exact Ha2s ]. }
  assert (Hb_tot : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmNil tau)) (TmSucc (TmSucc (TmNorm TmUnit))))).
  { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply (T_Norm _ _ _ (has_type_Nil G tau Htau Hctx)) | apply has_type_Succ; exact (T_Norm _ _ _ HinlL) | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hu)
      | exact Hb1 | exact Hb2s ]. }
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ apply (T_Norm _ _ _ (has_type_ZeroN1 G Hctx)) | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hu) | apply (T_Norm _ _ _ (has_type_Nil G tau Htau Hctx))
    | exact Ha_tot
    | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [apply (T_Norm _ _ _ (has_type_Nil G tau Htau Hctx)) | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hu) | exact Hb_tot] ].
Qed.

Lemma norm_Succ_eq_nd : forall G Delta r,
  Forall (wf_fm G) Delta ->
  has_type G r TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc r)) (TmSucc (TmSucc (TmNorm r)))).
Proof.
  intros G Delta r HDel Hr.
  pose proof (has_type_wf_ctx _ _ _ Hr) as Hctx.
  assert (Hinr : has_type G (TmInr TyOne TyN1 r) (unfold_mu FN1))
    by (apply T_Inr; [reflexivity | exact Hr]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc r)) (TmSucc (TmNorm (TmInr TyOne TyN1 r)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G FN1 _ eq_refl Hinr)]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInr TyOne TyN1 r)) (TmSucc (TmNorm r))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inr Intuitionistic G TyOne TyN1 r eq_refl Hr)]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                Hf_s (T_Norm _ _ _ Hinr) (has_type_Succ _ _ (T_Norm _ _ _ Hr)) H2) as H2s.
  unfold tm_subst0 in H2s; simpl in H2s.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ exact (T_Norm _ _ _ (has_type_Succ _ _ Hr))
    | apply has_type_Succ; exact (T_Norm _ _ _ Hinr)
    | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hr)
    | exact H1 | exact H2s ].
Qed.

Lemma norm_Cons_eq_nd : forall G Delta tau a w,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmNorm (TmCons tau a w))
               (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm a) (TmNorm w)))))).
Proof.
  intros G Delta tau a w HDel Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hp : has_type G (TmPair a w) (TyProd tau (TyList tau))) by (apply T_Pair; auto).
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | exact Hp]).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons tau a w))
                                           (TmSucc (TmNorm (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_In Intuitionistic G (FList tau) _ HcL Hinr)]).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)))
                                           (TmSucc (TmNorm (TmPair a w)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Inr Intuitionistic G TyOne (TyProd tau (TyList tau)) (TmPair a w) eq_refl Hp)]).
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair a w))
                                           (TmSucc (TmAdd (TmNorm a) (TmNorm w)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_N2_Pair Intuitionistic G tau (TyList tau) a w Ha Hw)]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  assert (Hf_ss : has_type (TyN1 :: G) (TmSucc (TmSucc (TmVar 0))) TyN1)
    by (apply has_type_Succ; exact Hf_s).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                Hf_s (T_Norm _ _ _ Hinr) (has_type_Succ _ _ (T_Norm _ _ _ Hp)) H2) as H2s.
  unfold tm_subst0 in H2s; simpl in H2s.
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) _ _
                Hf_ss (T_Norm _ _ _ Hp) (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw))) H3) as H3ss.
  unfold tm_subst0 in H3ss; simpl in H3ss.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ exact (T_Norm _ _ _ (has_type_Cons _ _ _ _ Ha Hw))
    | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hp)
    | apply has_type_Succ, has_type_Succ, has_type_Succ, T_Add; [exact (T_Norm _ _ _ Ha) | exact (T_Norm _ _ _ Hw)]
    | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ exact (T_Norm _ _ _ (has_type_Cons _ _ _ _ Ha Hw))
        | apply has_type_Succ; exact (T_Norm _ _ _ Hinr)
        | apply has_type_Succ, has_type_Succ; exact (T_Norm _ _ _ Hp)
        | exact H1 | exact H2s ]
    | exact H3ss ].
Qed.

(** *** Parametric List Length [\mathsf{list\_len}_\tau : \tau^* \to \mathsf{N}_1] *)

Definition list_len_step : tm :=
  TmCase (TmVar 0) TmZeroN1 (TmSucc (TmSnd (TmVar 0))).

Definition TmListLenB (tau : ty) (b u : tm) : tm :=
  TmIter (FList tau) TyN1 u list_len_step b.

Definition TmListLen (tau : ty) (u : tm) : tm :=
  TmListLenB tau u u.

Lemma has_type_list_len_step : forall G tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  has_type (ty_subst0 TyN1 (FList tau) :: G) list_len_step TyN1.
Proof.
  intros G tau Htau Hctx.
  rewrite ty_subst0_FList.
  assert (HcP : is_closed (TyProd tau TyN1) = true) by (apply is_closed_Prod; auto).
  assert (HcS : is_closed (TySum TyOne (TyProd tau TyN1)) = true) by (apply is_closed_Sum; auto).
  unfold list_len_step.
  apply T_Case with (sigma := TyOne) (tau := TyProd tau TyN1).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply has_type_ZeroN1; repeat (apply wf_ctx_cons; auto).
  - apply has_type_Succ; eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Lemma wf_ty_ren_inv : forall tau xi n m,
  wf_ty m (ty_ren xi tau) = true ->
  (forall i, xi i < m -> i < n) ->
  wf_ty n tau = true.
Proof.
  intro tau; induction tau as [| | x | a IHa b IHb | a IHa b IHb | F IHF];
    intros xi n m Hwf Hxi; simpl in *; auto.
  - apply Nat.ltb_lt in Hwf; apply Nat.ltb_lt, Hxi, Hwf.
  - apply andb_true_iff in Hwf as [H1 H2]; rewrite (IHa _ _ _ H1 Hxi), (IHb _ _ _ H2 Hxi); reflexivity.
  - apply andb_true_iff in Hwf as [H1 H2]; rewrite (IHa _ _ _ H1 Hxi), (IHb _ _ _ H2 Hxi); reflexivity.
  - apply (IHF (up_ren xi) (S n) (S m) Hwf).
    intros [|i] Hi; simpl in *; [lia | pose proof (Hxi i); lia].
Qed.

Lemma is_closed_of_TyList : forall tau,
  is_closed (TyList tau) = true ->
  is_closed tau = true.
Proof.
  intros tau HcL.
  unfold TyList, is_closed in HcL; simpl in HcL.
  apply andb_true_iff in HcL as [Hsh _].
  apply (wf_ty_ren_inv tau S 0 1 Hsh); intros i Hi; lia.
Qed.

Lemma has_type_ListLenB : forall G tau rho_b b u,
  has_type G u (TyList tau) ->
  has_type G b rho_b ->
  has_type G (TmListLenB tau b u) TyN1.
Proof.
  intros G tau rho_b b u Hu Hb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (is_closed_of_TyList tau (has_type_closed _ _ _ Hu)) as Htau.
  unfold TmListLenB.
  eapply T_Iter; [reflexivity | exact Hu | apply has_type_list_len_step; auto | exact Hb].
Qed.

Lemma has_type_ListLen : forall G tau u,
  has_type G u (TyList tau) ->
  has_type G (TmListLen tau u) TyN1.
Proof.
  intros G tau u Hu; eapply has_type_ListLenB; eauto.
Qed.

Lemma list_len_cand_nil_nd : forall G Delta tau rho_b b,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList tau) TyN1
        (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) list_len_step b)
      TmZeroN1).
Proof.
  intros G Delta tau rho_b b Htau HDel Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (br := TmIter (FList tau) TyN1 (TmVar 0) list_len_step (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList tau] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_list_len_step; [exact Htau | apply wf_ctx_cons; auto]
      | apply has_type_weaken; eauto ]. }
  assert (Hwf_sh : wf_ty 1 (ty_shift tau) = true)
    by (unfold ty_shift; apply (wf_ty_ren tau 0 1 S Htau); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (ty_shift tau) (TyVar 0))))
                    (TmMap (FList tau)
                      (TmInl (ty_inst [TyList tau] TyOne) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))) TmUnit)
                      [br])
                    (TmInl (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (ty_shift tau) (TyVar 0)))
                      (TmMap TyOne TmUnit [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0)) [TyList tau] [TyN1] [br] TmUnit Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hbr | apply T_Unit; exact Hctx]. }
  rewrite !ty_inst1_FList_R in HD5;
    change (ty_inst [TyN1] TyOne) with TyOne in HD5;
    change (ty_inst [TyList tau] TyOne) with TyOne in HD5.
  assert (Hmap1 : has_type G (TmMap TyOne TmUnit [br]) TyOne).
  { change TyOne with (ty_inst [TyN1] TyOne) at 2.
    apply (T_Map G TyOne [TyList tau] [TyN1] TmUnit [br] Hctx eq_refl);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | apply T_Unit; exact Hctx | exact Hbr]. }
  assert (Hf : has_type (ty_subst0 TyN1 (FList tau) :: G) list_len_step TyN1)
    by (apply has_type_list_len_step; auto).
  assert (HmapF : has_type G (TmMap (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) [br])
                    (ty_subst0 TyN1 (FList tau))).
  { rewrite <- ty_inst_singleton.
    apply (T_Map G (FList tau) [TyList tau] [TyN1] _ [br] Hctx);
      [ simpl; rewrite Hwf_sh; reflexivity
      | simpl; rewrite HcL; reflexivity
      | reflexivity | reflexivity
      | rewrite ty_inst_singleton, ty_subst0_FList; apply T_Inl; [apply is_closed_Prod; auto | apply T_Unit; exact Hctx]
      | exact Hbr ]. }
  rewrite ty_subst0_FList in Hf, HmapF.
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta (TySum TyOne (TyProd tau TyN1)) TyN1 list_len_step
                (TmMap (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) [br])
                (TmInl TyOne (TyProd tau TyN1) (TmMap TyOne TmUnit [br]))
                Hf HmapF (T_Inl G TyOne (TyProd tau TyN1) _ (is_closed_Prod tau TyN1 Htau eq_refl) Hmap1) HD5) as Hcong.
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyN1
                      (tm_subst0 (TmInl TyOne (TyProd tau TyN1) (TmMap TyOne TmUnit [br])) list_len_step)
                      TmZeroN1)).
  { change (tm_subst0 (TmInl TyOne (TyProd tau TyN1) (TmMap TyOne TmUnit [br])) list_len_step)
      with (TmCase (TmInl TyOne (TyProd tau TyN1) (TmMap TyOne TmUnit [br])) TmZeroN1 (TmSucc (TmSnd (TmVar 0)))).
    change TmZeroN1 with (tm_subst0 (TmMap TyOne TmUnit [br]) TmZeroN1) at 2.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd tau TyN1) TyN1 (TmMap TyOne TmUnit [br])
             TmZeroN1 (TmSucc (TmSnd (TmVar 0))) (is_closed_Prod tau TyN1 Htau eq_refl) Hmap1).
    - apply has_type_ZeroN1, wf_ctx_cons; auto.
    - apply has_type_Succ; eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; auto | exact Hctx] | reflexivity]. }
  unfold iter_step_cand.
  change (tm_ren (up_ren S) list_len_step) with list_len_step.
  eapply ipv_eq_trans; [exact Hcong | exact Hbeta].
Qed.

Lemma list_len_cand_cons_nd : forall G Delta tau rho_b b a w,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyN1
      (iter_step_cand (FList tau) TyN1
        (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) list_len_step b)
      (TmSucc (TmListLenB tau b w))).
Proof.
  intros G Delta tau rho_b b a w HDel Ha Hw Hb.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  set (br := TmIter (FList tau) TyN1 (TmVar 0) list_len_step (tm_shift b)).
  assert (Hbr : has_type_branches G [TyList tau] [TyN1] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_list_len_step; [exact Htau | apply wf_ctx_cons; auto]
      | apply has_type_weaken; eauto ]. }
  assert (Hwf_sh : wf_ty 1 (ty_shift tau) = true)
    by (unfold ty_shift; apply (wf_ty_ren tau 0 1 S Htau); intros; lia).
  assert (Hwf2 : wf_ty 1 (TyProd (ty_shift tau) (TyVar 0)) = true)
    by (simpl; rewrite Hwf_sh; reflexivity).
  assert (Hp : has_type G (TmPair a w) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))))
    by (rewrite ty_inst1_FList_R; apply T_Pair; auto).
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (ty_shift tau) (TyVar 0))))
                     (TmMap (FList tau)
                       (TmInr (ty_inst [TyList tau] TyOne) (ty_inst [TyList tau] (TyProd (ty_shift tau) (TyVar 0))) (TmPair a w))
                       [br])
                     (TmInr (ty_inst [TyN1] TyOne) (ty_inst [TyN1] (TyProd (ty_shift tau) (TyVar 0)))
                       (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift tau) (TyVar 0)) [TyList tau] [TyN1] [br] (TmPair a w)
             Hctx eq_refl Hwf2);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hbr | exact Hp]. }
  rewrite !ty_inst1_FList_R in HD5r;
    change (ty_inst [TyN1] TyOne) with TyOne in HD5r;
    change (ty_inst [TyList tau] TyOne) with TyOne in HD5r.
  assert (HD5p : muIPV_nd G Delta
                   (FmEq (TyProd (ty_inst [TyN1] (ty_shift tau)) (ty_inst [TyN1] (TyVar 0)))
                     (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br])
                     (TmPair (TmMap (ty_shift tau) a [br]) (TmMap (TyVar 0) w [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift tau) (TyVar 0) [TyList tau] [TyN1] [br] a w
             Hctx Hwf_sh eq_refl);
      [ simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hbr
      | rewrite ty_inst1_shift; exact Ha | exact Hw ]. }
  rewrite !ty_inst1_shift in HD5p; change (ty_inst [TyN1] (TyVar 0)) with TyN1 in HD5p.
  assert (HD5v : muIPV_nd G Delta
                   (FmEq TyN1 (TmMap (TyVar 0) w [br]) (TmListLenB tau b w))).
  { assert (Hsub_br : tm_subst0 w br = TmListLenB tau b w)
      by (unfold br, TmListLenB, tm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Var Intuitionistic G [TyList tau] [TyN1] [br] 0 (TyList tau) TyN1 br w
             Hctx);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hbr | reflexivity | reflexivity | reflexivity | exact Hw]. }
  set (M := TmMap (ty_shift tau) a [br]).
  set (N := TmMap (TyVar 0) w [br]).
  assert (HM : has_type G M tau).
  { rewrite <- (ty_inst1_shift TyN1 tau); unfold M.
    apply (T_Map G (ty_shift tau) [TyList tau] [TyN1] a [br] Hctx Hwf_sh);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | rewrite ty_inst1_shift; exact Ha | exact Hbr]. }
  assert (HN : has_type G N TyN1).
  { unfold N; change TyN1 with (ty_inst [TyN1] (TyVar 0)).
    apply (T_Map G (TyVar 0) [TyList tau] [TyN1] w [br] Hctx eq_refl);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hw | exact Hbr]. }
  assert (HmapP : has_type G (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br]) (TyProd tau TyN1)).
  { rewrite <- (ty_inst1_FList_R TyN1 tau).
    apply (T_Map G (TyProd (ty_shift tau) (TyVar 0)) [TyList tau] [TyN1] (TmPair a w) [br] Hctx Hwf2);
      [simpl; rewrite HcL; reflexivity | reflexivity | reflexivity | exact Hp | exact Hbr]. }
  assert (Hf_inr : has_type (TyProd tau TyN1 :: G) (TmInr TyOne (TyProd tau TyN1) (TmVar 0)) (TySum TyOne (TyProd tau TyN1)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; auto | exact Hctx] | reflexivity]]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta (TyProd tau TyN1) (TySum TyOne (TyProd tau TyN1))
                (TmInr TyOne (TyProd tau TyN1) (TmVar 0))
                (TmMap (TyProd (ty_shift tau) (TyVar 0)) (TmPair a w) [br]) (TmPair M N)
                Hf_inr HmapP (T_Pair _ _ _ _ _ HM HN) HD5p) as HD5p_inr.
  unfold tm_subst0 in HD5p_inr; simpl in HD5p_inr.
  assert (HmapF : has_type G (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                    (TySum TyOne (TyProd tau TyN1))).
  { rewrite <- ty_subst0_FList, <- ty_inst_singleton.
    apply (T_Map G (FList tau) [TyList tau] [TyN1] _ [br] Hctx);
      [ simpl; rewrite Hwf_sh; reflexivity
      | simpl; rewrite HcL; reflexivity | reflexivity | reflexivity
      | rewrite ty_inst_singleton, ty_subst0_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]
      | exact Hbr ]. }
  assert (HD5_tot : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd tau TyN1))
                        (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                        (TmInr TyOne (TyProd tau TyN1) (TmPair M N)))).
  { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact HmapF | apply T_Inr; [reflexivity | exact HmapP] | apply T_Inr; [reflexivity | apply T_Pair; auto]
      | exact HD5r | exact HD5p_inr ]. }
  assert (Hf : has_type (TySum TyOne (TyProd tau TyN1) :: G) list_len_step TyN1)
    by (rewrite <- ty_subst0_FList; apply has_type_list_len_step; auto).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta (TySum TyOne (TyProd tau TyN1)) TyN1 list_len_step
                (TmMap (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) [br])
                (TmInr TyOne (TyProd tau TyN1) (TmPair M N))
                Hf HmapF (T_Inr G TyOne (TyProd tau TyN1) _ eq_refl (T_Pair _ _ _ _ _ HM HN)) HD5_tot) as Hcong1.
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyN1
                      (tm_subst0 (TmInr TyOne (TyProd tau TyN1) (TmPair M N)) list_len_step)
                      (TmSucc (TmSnd (TmPair M N))))).
  { unfold list_len_step, tm_subst0; simpl.
    change (TmSucc (TmSnd (TmPair M N))) with (tm_subst0 (TmPair M N) (TmSucc (TmSnd (TmVar 0)))).
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd tau TyN1) TyN1 (TmPair M N)
             TmZeroN1 (TmSucc (TmSnd (TmVar 0))) eq_refl (T_Pair _ _ _ _ _ HM HN)).
    - apply has_type_ZeroN1, wf_ctx_cons; auto.
    - apply has_type_Succ; eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [apply is_closed_Prod; auto | exact Hctx] | reflexivity]. }
  assert (Hsnd : muIPV_nd G Delta (FmEq TyN1 (TmSnd (TmPair M N)) N))
    by (apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G tau TyN1 M N HM HN)]).
  assert (Hsnd_len : muIPV_nd G Delta (FmEq TyN1 (TmSnd (TmPair M N)) (TmListLenB tau b w)))
    by (eapply ipv_eq_trans; [exact Hsnd | exact HD5v]).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _ Hf_s Hsnd_len) as Hsucc_eq.
  unfold tm_subst0 in Hsucc_eq; simpl in Hsucc_eq.
  unfold iter_step_cand.
  change (tm_ren (up_ren S) list_len_step) with list_len_step.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hcong1 | exact Hbeta] | exact Hsucc_eq].
Qed.

(** Proposition 3.7(c) verification for [\mathsf{list\_len}_\tau^b(w)] on all [w \sqsubseteq_{\tau^*,\rho_b} b] *)
Lemma list_len_step_obligation_prv : forall G tau rho_b b,
  is_closed tau = true ->
  has_type G b rho_b ->
  muIPV_prv G
    (cobham_step_obligation (FList tau) TyN1 rho_b b list_len_step b
      (FmSub TyN1 TyN1
        (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0)))
        (TmNorm (TmVar 0)))).
Proof.
  intros G tau rho_b b Htau Hb.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  pose proof (is_closed_Prod tau (TyList tau) Htau HcL) as HcP.
  set (Phi := FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0))).
  set (Psi := cobham_Psi (FList tau) TyN1 list_len_step b Phi).
  assert (HwPhi : wf_fm (TyList tau :: G) Phi).
  { apply WF_Sub; eapply T_Norm.
    - eapply has_type_ListLenB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; eauto].
    - apply T_Var; [apply wf_ctx_cons; auto | reflexivity]. }
  assert (HwPsi : wf_fm (TyList tau :: G) Psi)
    by (apply (wf_fm_cobham_Psi G (FList tau) TyN1 rho_b (TyList tau) (TmNil tau) list_len_step b Phi HcL eq_refl (has_type_Nil G tau Htau Hctx) (has_type_list_len_step G tau Htau Hctx) Hb HwPhi)).
  apply ipv_to_prv.
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [exact HcL | exact Hb | constructor |].
  set (G1 := TyList tau :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hw : has_type G1 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hb1 : has_type G1 (tm_shift b) rho_b) by (apply has_type_weaken; auto).
  assert (Hout : has_type G1 (TmOut (TmVar 0)) (TySum TyOne (TyProd tau (TyList tau))))
    by (rewrite <- unfold_mu_FList; exact (T_Out _ (FList tau) _ Hw)).
  assert (HwIH : wf_fm G1 (ind_hyp_ante Intuitionistic (TyList tau) Psi)).
  { simpl; eapply wf_fm_BForallSub; [exact HcL | exact (T_Out _ (FList tau) _ Hw) |].
    apply (wf_fm_ren G1 (TyList tau :: G1) (up_ren S) Psi HwPsi);
      [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
  apply ND_ImpI; [exact HwIH |].
  set (D1 := [ind_hyp_ante Intuitionistic (TyList tau) Psi;
              FmSub (TyList tau) rho_b (TmVar 0) (tm_shift b)]).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (constructor; [exact HwIH | constructor; [apply WF_Sub; auto | constructor]]).
  (* Note: once |cand| <= |w| is proved, BOTH |cand| <= |b| (via w <= b -> |w| <= |b|)
     and (iter = cand -> |iter| <= |w|) follow immediately! So we prove |cand| <= |w| first! *)
  assert (Hcand_ty : has_type G1 (cobham_cand_out_w (FList tau) TyN1 list_len_step b) TyN1)
    by (apply (has_type_cobham_cand_out_w G (FList tau) TyN1 rho_b rho_b b list_len_step b HcL eq_refl Hb (has_type_list_len_step G tau Htau Hctx) Hb)).
  assert (Hiter_ty : has_type G1 (cobham_iter_w (FList tau) TyN1 list_len_step b) TyN1)
    by (apply (has_type_cobham_iter_w G (FList tau) TyN1 rho_b rho_b b list_len_step b HcL eq_refl Hb (has_type_list_len_step G tau Htau Hctx) Hb)).
  assert (Hcand_le_w : muIPV_nd G1 D1
                         (FmSub TyN1 TyN1
                           (TmNorm (cobham_cand_out_w (FList tau) TyN1 list_len_step b))
                           (TmNorm (TmVar 0)))).
  { assert (Hexh : muIPV_nd G1 D1
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                               (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
                       (FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                               (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_Exhaust Intuitionistic G1 TyOne (TyProd tau (TyList tau)) (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - (* out(w) = inl(u0) *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                          (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
      assert (HwExL : wf_fm G1 ExL).
      { eapply wf_fm_BExistsSub; [reflexivity | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [exact HcP | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExL :: D1) TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                      (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList tau) TyN1 list_len_step b)) (TmNorm (TmVar 0))));
        [apply WF_Sub; eapply T_Norm; eauto | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyOne :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyOne (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                         (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))
                 :: map fm_shift (ExL :: D1)).
      assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw2 : has_type G2 (TmVar 1) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hb2 : has_type G2 (tm_shift (tm_shift b)) rho_b) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne (TyProd tau (TyList tau))))
        by (rewrite <- unfold_mu_FList; exact (T_Out _ (FList tau) _ Hw2)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hu0 | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inl; [exact HcP | exact Hu0]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : muIPV_nd G2 D2
                          (FmEq (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 1))
                                (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0))))
        by (unfold D2; apply nd_hyp1; [exact Hctx2 | apply WF_Sub; [exact Hu0 | exact Hout2] | apply WF_Eq; [exact Hout2 | apply T_Inl; [exact HcP | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]).
      assert (Hu_unit : muIPV_nd G2 D2 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D1_One Intuitionistic G2 (TmVar 0) Hu0)]).
      assert (Hf_inl : has_type (TyOne :: G2) (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)) (TySum TyOne (TyProd tau (TyList tau))))
        by (apply T_Inl; [exact HcP | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyOne (TySum TyOne (TyProd tau (TyList tau)))
                    (TmInl TyOne (TyProd tau (TyList tau)) (TmVar 0)) (TmVar 0) TmUnit
                    Hf_inl Hu0 (T_Unit G2 Hctx2) Hu_unit) as Hinl_u.
      unfold tm_subst0 in Hinl_u; simpl in Hinl_u.
      assert (Hout_inl : muIPV_nd G2 D2
                           (FmEq (unfold_mu (FList tau)) (TmOut (TmVar 1))
                                 (TmInl TyOne (TyProd tau (TyList tau)) TmUnit))).
      { rewrite unfold_mu_FList.
        eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hout2 | apply T_Inl; [exact HcP | exact Hu0] | apply T_Inl; [exact HcP | apply T_Unit; exact Hctx2] | exact Heq_out | exact Hinl_u]. }
      (* Also w = TmNil tau *)
      assert (Hf_in : has_type (unfold_mu (FList tau) :: G2) (TmIn (FList tau) (TmVar 0)) (TyList tau))
        by (apply T_In; [exact HcL | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2] | reflexivity]]).
      assert (Hinl_ty : has_type G2 (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
        by (rewrite unfold_mu_FList; apply T_Inl; [exact HcP | apply T_Unit; exact Hctx2]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu (FList tau)) (TyList tau) (TmIn (FList tau) (TmVar 0))
                    (TmOut (TmVar 1)) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                    Hf_in (T_Out _ (FList tau) _ Hw2) Hinl_ty Hout_inl) as Hin_eq.
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      assert (Heta : muIPV_nd G2 D2 (FmEq (TyList tau) (TmIn (FList tau) (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 (FList tau) (TmVar 1) Hw2)]).
      assert (Hw_nil : muIPV_nd G2 D2 (FmEq (TyList tau) (TmNil tau) (TmVar 1))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply has_type_Nil; auto | apply T_In; [exact HcL | exact (T_Out _ (FList tau) _ Hw2)] | exact Hw2
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [apply T_In; [exact HcL | exact (T_Out _ (FList tau) _ Hw2)] | apply has_type_Nil; auto | exact Hin_eq]
          | exact Heta ]. }
      set (f_c := iter_step_cand (FList tau) TyN1 (TmVar 0) list_len_step (tm_shift (tm_shift (tm_shift b)))).
      assert (Hf_c : has_type (unfold_mu (FList tau) :: G2) f_c TyN1).
      { unfold f_c; change list_len_step with (tm_ren (up_ren S) list_len_step) at 1.
        eapply has_type_iter_step_cand;
          [ exact HcL | reflexivity
          | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2] | reflexivity]
          | apply has_type_list_len_step; [exact Htau | apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2]]
          | apply has_type_weaken; [apply is_closed_unfold_mu; exact HcL | exact Hb2] ]. }
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu (FList tau)) TyN1 f_c
                    (TmOut (TmVar 1)) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit)
                    Hf_c (T_Out _ (FList tau) _ Hw2) Hinl_ty Hout_inl) as Hcand_c.
      unfold f_c in Hcand_c.
      change list_len_step with (tm_ren (up_ren S) list_len_step) in Hcand_c.
      rewrite !tm_subst0_iter_step_cand in Hcand_c; simpl tm_subst0 in Hcand_c.
      pose proof (list_len_cand_nil_nd G2 D2 tau rho_b (tm_shift (tm_shift b)) Htau HD2 Hb2) as Hc_nil.
      assert (Hcand_0 : muIPV_nd G2 D2
                          (FmEq TyN1
                            (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b)))
                            TmZeroN1)).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
          | eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact Hinl_ty | apply has_type_list_len_step; auto | exact Hb2]
          | apply has_type_ZeroN1; exact Hctx2
          | exact Hcand_c | exact Hc_nil ]. }
      assert (Hf_n1 : has_type (TyN1 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyN1 TyN1 (TmNorm (TmVar 0)) _ _
                    Hf_n1
                    (has_type_iter_step_cand G2 (FList tau) TyN1 rho_b (TmOut (TmVar 1)) list_len_step _ HcL eq_refl (T_Out _ (FList tau) _ Hw2) (has_type_list_len_step G2 tau Htau Hctx2) Hb2)
                    (has_type_ZeroN1 G2 Hctx2) Hcand_0) as Hncand_0.
      unfold tm_subst0 in Hncand_0; simpl in Hncand_0.
      assert (Hf_nL : has_type (TyList tau :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (TyList tau) TyN1 (TmNorm (TmVar 0)) _ _
                    Hf_nL (has_type_Nil G2 tau Htau Hctx2) Hw2 Hw_nil) as Hnnil_w.
      unfold tm_subst0 in Hnnil_w; simpl in Hnnil_w.
      pose proof (norm_ZeroN1_eq_Nil_nd G2 D2 tau Htau Hctx2 HD2) as H0_nil.
      assert (Hncand_w : muIPV_nd G2 D2
                           (FmEq TyN1
                             (TmNorm (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b))))
                             (TmNorm (TmVar 1)))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
          | eapply T_Norm; exact (has_type_Nil G2 tau Htau Hctx2)
          | eapply T_Norm; exact Hw2
          | eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [ eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
              | eapply T_Norm; apply has_type_ZeroN1; exact Hctx2
              | eapply T_Norm; exact (has_type_Nil G2 tau Htau Hctx2)
              | exact Hncand_0 | exact H0_nil ]
          | exact Hnnil_w ]. }
      assert (Hsh_cand :
        fm_shift (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList tau) TyN1 list_len_step b)) (TmNorm (TmVar 0))) =
        FmSub TyN1 TyN1
          (TmNorm (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b))))
          (TmNorm (TmVar 1))).
      { unfold cobham_cand_out_w, iter_step_cand, fm_shift, tm_subst0, list_len_step; simpl.
        repeat f_equal. unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
      rewrite Hsh_cand.
      eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ eapply T_Norm; exact Hw2
        | eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
        | eapply T_Norm; exact Hw2
        | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2] | eapply T_Norm; exact Hw2 | exact Hncand_w]
        | apply sub_refl_nd; [reflexivity | exact HD2 | eapply T_Norm; exact Hw2] ].
    - (* out(w) = inr(p) *)
      set (ExR := FmBExistsSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                          (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))).
      assert (HwExR : wf_fm G1 ExR).
      { eapply wf_fm_BExistsSub; [exact HcP | exact Hout |].
        apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]. }
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExR :: D1) (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                      (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0)))
                (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList tau) TyN1 list_len_step b)) (TmNorm (TmVar 0))));
        [apply WF_Sub; eapply T_Norm; eauto | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyProd tau (TyList tau) :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau))) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd tau (TyList tau))) (tm_shift (TmOut (TmVar 0)))
                         (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                 :: map fm_shift (ExR :: D1)).
      assert (Hp : has_type G2 (TmVar 0) (TyProd tau (TyList tau))) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Ha : has_type G2 (TmFst (TmVar 0)) tau) by (eapply T_Fst; exact Hp).
      assert (Hw' : has_type G2 (TmSnd (TmVar 0)) (TyList tau)) by (eapply T_Snd; exact Hp).
      assert (Hw2 : has_type G2 (TmVar 1) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hb2 : has_type G2 (tm_shift (tm_shift b)) rho_b) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne (TyProd tau (TyList tau))))
        by (rewrite <- unfold_mu_FList; exact (T_Out _ (FList tau) _ Hw2)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hp | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hp]] |].
        apply Forall_map_fm_shift; [exact HcP | constructor; auto]. }
      assert (Hp_sub_out : muIPV_nd G2 D2 (FmSub (TyProd tau (TyList tau)) (unfold_mu (FList tau)) (TmVar 0) (TmOut (TmVar 1)))).
      { rewrite unfold_mu_FList; unfold D2; apply nd_hyp0; [exact Hctx2 | apply WF_Sub; [exact Hp | exact Hout2] | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [exact HcP | constructor; auto]]]. }
      assert (Heq_out : muIPV_nd G2 D2
                          (FmEq (TySum TyOne (TyProd tau (TyList tau))) (TmOut (TmVar 1))
                                (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))))
        by (unfold D2; apply nd_hyp1; [exact Hctx2 | apply WF_Sub; [exact Hp | exact Hout2] | apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hp]] | apply Forall_map_fm_shift; [exact HcP | constructor; auto]]).
      assert (Hp_eta : muIPV_nd G2 D2 (FmEq (TyProd tau (TyList tau)) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Eta Intuitionistic G2 tau (TyList tau) (TmVar 0) Hp)]).
      (* w' = snd p <= out(w) -> IH gives |len^b(w')| <= |w'| *)
      assert (Hw'_sub_out : muIPV_nd G2 D2 (FmSub (TyList tau) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)))).
      { assert (HS2 : muIPV_nd G2 D2
                        (FmIff (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                               (FmOr (FmOr (FmGuardEq (TyList tau) (TyProd tau (TyList tau))
                                             (FmEq (TyList tau) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
                                           (FmSub (TyList tau) tau (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
                                     (FmSub (TyList tau) (TyList tau) (TmSnd (TmVar 0)) (TmSnd (TmVar 0))))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_S2 Intuitionistic G2 (TyList tau) tau (TyList tau) (TmSnd (TmVar 0)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hw' Ha Hw')]).
        assert (Hw'_pair : muIPV_nd G2 D2 (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
        { eapply (nd_iff_r _ _ _ _ _ _ HS2).
          apply ND_OrI2; [apply WF_Or; [apply wf_fm_GuardEq; [exact Hctx2 | discriminate] | apply WF_Sub; auto] | apply sub_refl_nd; auto]. }
        assert (Hw'_p : muIPV_nd G2 D2 (FmSub (TyList tau) (TyProd tau (TyList tau)) (TmSnd (TmVar 0)) (TmVar 0))).
        { eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [ exact Hw' | exact (T_Pair _ _ _ _ _ Ha Hw') | exact Hp
            | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hp | exact (T_Pair _ _ _ _ _ Ha Hw') | exact Hp_eta]
            | exact Hw'_pair ]. }
        eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 (TyList tau) (TyProd tau (TyList tau)) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmVar 0) (TmOut (TmVar 1)) Hw' Hp (T_Out _ (FList tau) _ Hw2))]
          | apply ND_AndI; [exact Hw'_p | exact Hp_sub_out] ]. }
      assert (HIH2 : muIPV_nd G2 D2 (fm_shift (ind_hyp_ante Intuitionistic (TyList tau) Psi)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallSub in HIH2; simpl tm_ren in HIH2.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (TyList tau) (unfold_mu (FList tau)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)) _
                    Hw' (T_Out _ (FList tau) _ Hw2) HIH2 Hw'_sub_out) as HPsi_w'.
      pose proof (ND_AndE1 _ _ _ _ _ _ HPsi_w') as HPhi_w'.
      assert (HPhi_w'_eq :
        muIPV_nd G2 D2
          (FmSub TyN1 TyN1
            (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0))))
            (TmNorm (TmSnd (TmVar 0))))).
      { replace (FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0)))) (TmNorm (TmSnd (TmVar 0))))
          with (fm_subst0 (TmSnd (TmVar 0)) (fm_ren (up_ren S) (fm_ren (up_ren S) Phi)));
          [exact HPhi_w' |].
        unfold Phi, TmListLenB, fm_subst0; simpl.
        repeat f_equal. unfold tm_shift; rewrite !tm_ren_comp, tm_subst_ren, tm_ren_as_subst.
        apply tm_subst_ext; intro k; reflexivity. }
      (* Out(w) = inr(pair(a, w')) and w = cons a w' *)
      assert (Hf_inr : has_type (TyProd tau (TyList tau) :: G2)
                         (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                         (TySum TyOne (TyProd tau (TyList tau))))
        by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (TyProd tau (TyList tau)) (TySum TyOne (TyProd tau (TyList tau)))
                    (TmInr TyOne (TyProd tau (TyList tau)) (TmVar 0))
                    (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))
                    Hf_inr Hp (T_Pair _ _ _ _ _ Ha Hw') Hp_eta) as Hinr_p.
      unfold tm_subst0 in Hinr_p; simpl in Hinr_p.
      assert (Hout_inr : muIPV_nd G2 D2
                           (FmEq (unfold_mu (FList tau)) (TmOut (TmVar 1))
                                 (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))).
      { rewrite unfold_mu_FList.
        eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [exact Hout2 | apply T_Inr; [reflexivity | exact Hp] | apply T_Inr; [reflexivity | apply T_Pair; auto] | exact Heq_out | exact Hinr_p]. }
      assert (Hinr_ty : has_type G2 (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) (unfold_mu (FList tau)))
        by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
      assert (Hf_in : has_type (unfold_mu (FList tau) :: G2) (TmIn (FList tau) (TmVar 0)) (TyList tau))
        by (apply T_In; [exact HcL | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2] | reflexivity]]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu (FList tau)) (TyList tau) (TmIn (FList tau) (TmVar 0))
                    (TmOut (TmVar 1)) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                    Hf_in (T_Out _ (FList tau) _ Hw2) Hinr_ty Hout_inr) as Hin_eq.
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      assert (Heta : muIPV_nd G2 D2 (FmEq (TyList tau) (TmIn (FList tau) (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 (FList tau) (TmVar 1) Hw2)]).
      assert (Hw_cons : muIPV_nd G2 D2 (FmEq (TyList tau) (TmCons tau (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply has_type_Cons; auto | apply T_In; [exact HcL | exact (T_Out _ (FList tau) _ Hw2)] | exact Hw2
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [apply T_In; [exact HcL | exact (T_Out _ (FList tau) _ Hw2)] | apply has_type_Cons; auto | exact Hin_eq]
          | exact Heta ]. }
      set (f_c := iter_step_cand (FList tau) TyN1 (TmVar 0) list_len_step (tm_shift (tm_shift (tm_shift b)))).
      assert (Hf_c : has_type (unfold_mu (FList tau) :: G2) f_c TyN1).
      { unfold f_c; change list_len_step with (tm_ren (up_ren S) list_len_step) at 1.
        eapply has_type_iter_step_cand;
          [ exact HcL | reflexivity
          | apply T_Var; [apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2] | reflexivity]
          | apply has_type_list_len_step; [exact Htau | apply wf_ctx_cons; [apply is_closed_unfold_mu; exact HcL | exact Hctx2]]
          | apply has_type_weaken; [apply is_closed_unfold_mu; exact HcL | exact Hb2] ]. }
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (unfold_mu (FList tau)) TyN1 f_c
                    (TmOut (TmVar 1)) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                    Hf_c (T_Out _ (FList tau) _ Hw2) Hinr_ty Hout_inr) as Hcand_c.
      unfold f_c in Hcand_c.
      change list_len_step with (tm_ren (up_ren S) list_len_step) in Hcand_c.
      rewrite !tm_subst0_iter_step_cand in Hcand_c; simpl tm_subst0 in Hcand_c.
      pose proof (list_len_cand_cons_nd G2 D2 tau rho_b (tm_shift (tm_shift b)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) HD2 Ha Hw' Hb2) as Hc_cons.
      assert (Hlen_ty : has_type G2 (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0))) TyN1)
        by (eapply has_type_ListLenB; eauto).
      assert (Hcand_s : muIPV_nd G2 D2
                          (FmEq TyN1
                            (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b)))
                            (TmSucc (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0)))))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
          | eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact Hinr_ty | apply has_type_list_len_step; auto | exact Hb2]
          | apply has_type_Succ; exact Hlen_ty
          | exact Hcand_c | exact Hc_cons ]. }
      (* Now: |cand| = |S(len)| = S(S(|len|)) <= S(S(|w'|)) <= S(S(|a| + |w'|)) <= S(S(S(|a| + |w'|))) = |a :: w'| = |w| *)
      assert (Hf_n1 : has_type (TyN1 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyN1 TyN1 (TmNorm (TmVar 0)) _ _
                    Hf_n1
                    (has_type_iter_step_cand G2 (FList tau) TyN1 rho_b (TmOut (TmVar 1)) list_len_step _ HcL eq_refl (T_Out _ (FList tau) _ Hw2) (has_type_list_len_step G2 tau Htau Hctx2) Hb2)
                    (has_type_Succ _ _ Hlen_ty) Hcand_s) as Hncand_s.
      unfold tm_subst0 in Hncand_s; simpl in Hncand_s.
      pose proof (norm_Succ_eq_nd G2 D2 _ HD2 Hlen_ty) as Hns_eq.
      pose proof (ipv_inst2 G2 D2 TyN1 TyN1 (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))) _
                    HD2 (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw') le_add_l_prv) as Hw'_le_add.
      simpl in Hw'_le_add.
      assert (Hlen_le_add : muIPV_nd G2 D2
                              (FmSub TyN1 TyN1
                                (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0))))
                                (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 TyN1 TyN1 TyN1 _ _ _ (T_Norm _ _ _ Hlen_ty) (T_Norm _ _ _ Hw') (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw')))]
          | apply ND_AndI; [exact HPhi_w'_eq | exact Hw'_le_add] ]. }
      assert (Hss_le : muIPV_nd G2 D2
                         (FmSub TyN1 TyN1
                           (TmSucc (TmSucc (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0))))))
                           (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))).
      { eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G2 D2 _ _ HD2 (has_type_Succ _ _ (T_Norm _ _ _ Hlen_ty)) (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw'))))).
        eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G2 D2 _ _ HD2 (T_Norm _ _ _ Hlen_ty) (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw')))).
        exact Hlen_le_add. }
      assert (Hss_le_sss : muIPV_nd G2 D2
                             (FmSub TyN1 TyN1
                               (TmSucc (TmSucc (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0))))))
                               (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))))))))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 TyN1 TyN1 TyN1 _ _ _
                            (has_type_Succ _ _ (has_type_Succ _ _ (T_Norm _ _ _ Hlen_ty)))
                            (has_type_Succ _ _ (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw'))))
                            (has_type_Succ _ _ (has_type_Succ _ _ (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Ha) (T_Norm _ _ _ Hw'))))))]
          | apply ND_AndI; [exact Hss_le | apply n_sub_succ_n_nd; [exact HD2 | apply has_type_Succ, has_type_Succ, T_Add; eapply T_Norm; eauto]] ]. }
      pose proof (norm_Cons_eq_nd G2 D2 tau (TmFst (TmVar 0)) (TmSnd (TmVar 0)) HD2 Ha Hw') as Hncons_eq.
      assert (Hf_nL : has_type (TyList tau :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 (TyList tau) TyN1 (TmNorm (TmVar 0)) _ _
                    Hf_nL (has_type_Cons _ _ _ _ Ha Hw') Hw2 Hw_cons) as Hncons_w.
      unfold tm_subst0 in Hncons_w; simpl in Hncons_w.
      assert (Hsss_eq_w : muIPV_nd G2 D2
                            (FmEq TyN1
                              (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
                              (TmNorm (TmVar 1)))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ apply has_type_Succ, has_type_Succ, has_type_Succ, T_Add; [exact (T_Norm _ _ _ Ha) | exact (T_Norm _ _ _ Hw')]
          | eapply T_Norm; exact (has_type_Cons _ _ _ _ Ha Hw')
          | eapply T_Norm; exact Hw2
          | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
              [eapply T_Norm; exact (has_type_Cons _ _ _ _ Ha Hw') | apply has_type_Succ, has_type_Succ, has_type_Succ, T_Add; [exact (T_Norm _ _ _ Ha) | exact (T_Norm _ _ _ Hw')] | exact Hncons_eq]
          | exact Hncons_w ]. }
      assert (Hncand_eq_ss : muIPV_nd G2 D2
                               (FmEq TyN1
                                 (TmNorm (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b))))
                                 (TmSucc (TmSucc (TmNorm (TmListLenB tau (tm_shift (tm_shift b)) (TmSnd (TmVar 0)))))))).
      { eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
          [ eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
          | eapply T_Norm; apply has_type_Succ; exact Hlen_ty
          | apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hlen_ty
          | exact Hncand_s | exact Hns_eq ]. }
      assert (Hsh_cand :
        fm_shift (FmSub TyN1 TyN1 (TmNorm (cobham_cand_out_w (FList tau) TyN1 list_len_step b)) (TmNorm (TmVar 0))) =
        FmSub TyN1 TyN1
          (TmNorm (iter_step_cand (FList tau) TyN1 (TmOut (TmVar 1)) list_len_step (tm_shift (tm_shift b))))
          (TmNorm (TmVar 1))).
      { unfold cobham_cand_out_w, iter_step_cand, fm_shift, tm_subst0, list_len_step; simpl.
        repeat f_equal. unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity. }
      rewrite Hsh_cand.
      eapply (nd_sub_eq_r Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
        | apply has_type_Succ, has_type_Succ, has_type_Succ, T_Add; [exact (T_Norm _ _ _ Ha) | exact (T_Norm _ _ _ Hw')]
        | eapply T_Norm; exact Hw2
        | exact Hsss_eq_w |].
      eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hlen_ty
        | eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2]
        | apply has_type_Succ, has_type_Succ, has_type_Succ, T_Add; [exact (T_Norm _ _ _ Ha) | exact (T_Norm _ _ _ Hw')]
        | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic));
            [eapply T_Norm; eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact (T_Out _ (FList tau) _ Hw2) | apply has_type_list_len_step; auto | exact Hb2] | apply has_type_Succ, has_type_Succ; eapply T_Norm; exact Hlen_ty | exact Hncand_eq_ss]
        | exact Hss_le_sss ]. }
  (* Conclude both |cand| <= |b| and (iter = cand -> |iter| <= |w|) *)
  apply ND_AndI.
  - assert (Hw_le_b : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift b)))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_S5_NormMono Intuitionistic G1 (TyList tau) rho_b (TmVar 0) (tm_shift b) Hw Hb1)]
        | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] ]. }
    eapply ND_ImpE;
      [ apply ND_Ax; [exact HD1 | apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 TyN1 _ _ _ (T_Norm _ _ _ Hcand_ty) (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hb1))]
      | apply ND_AndI; [exact Hcand_le_w | exact Hw_le_b] ].
  - apply ND_ImpI; [apply WF_Eq; auto |].
    set (E := FmEq TyN1 (cobham_iter_w (FList tau) TyN1 list_len_step b) (cobham_cand_out_w (FList tau) TyN1 list_len_step b)).
    assert (HwE : wf_fm G1 E) by (apply WF_Eq; auto).
    assert (Hf_n1 : has_type (TyN1 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G1 (E :: D1) TyN1 TyN1 (TmNorm (TmVar 0)) _ _
                  Hf_n1 Hiter_ty Hcand_ty (nd_hyp0 _ _ _ _ _ Hctx1 HwE HD1)) as Hn_eq.
    unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
    unfold Phi, TmListLenB; change (TmIter (FList tau) TyN1 (TmVar 0) list_len_step (tm_shift b)) with (cobham_iter_w (FList tau) TyN1 list_len_step b).
    eapply (nd_sub_eq_l Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ exact (T_Norm _ _ _ Hcand_ty) | exact (T_Norm _ _ _ Hiter_ty) | exact (T_Norm _ _ _ Hw)
      | eapply (nd_eq_sym Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact (T_Norm _ _ _ Hiter_ty) | exact (T_Norm _ _ _ Hcand_ty) | exact Hn_eq]
      | apply ipv_weaken1; [exact HwE | exact Hcand_le_w] ].
Qed.

Lemma list_len_B_nil_nd : forall G Delta tau rho_b b,
  is_closed tau = true ->
  Forall (wf_fm G) Delta ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList tau) rho_b (TmNil tau) b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLenB tau b (TmNil tau)) TmZeroN1).
Proof.
  intros G Delta tau rho_b b Htau HDel Hb Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (HwPhi : wf_fm (TyList tau :: G)
                    (FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0)))).
  { apply WF_Sub; [eapply T_Norm; eapply has_type_ListLenB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; eauto] | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]. }
  assert (Hinl : has_type G (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inl; [apply is_closed_Prod; auto | apply T_Unit; exact Hctx]).
  pose proof (prop_3_7_c_cobham_unfold G (FList tau) TyN1 rho_b rho_b b list_len_step b
                (FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0)))
                HcL eq_refl Hb (has_type_list_len_step G tau Htau Hctx) Hb HwPhi (D0_Sub _ _ _ _)
                (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) Hinl
                (list_len_step_obligation_prv G tau rho_b b Htau Hb)) as Hunf.
  assert (Heq1 : muIPV_nd G Delta
                   (FmEq TyN1 (TmListLenB tau b (TmNil tau))
                     (iter_step_cand (FList tau) TyN1 (TmInl TyOne (TyProd tau (TyList tau)) TmUnit) list_len_step b)))
    by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Hunf] | exact Hsub]).
  pose proof (list_len_cand_nil_nd G Delta tau rho_b b Htau HDel Hb) as Heq2.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ eapply has_type_ListLenB; [apply has_type_Nil; auto | exact Hb]
    | eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact Hinl | apply has_type_list_len_step; auto | exact Hb]
    | apply has_type_ZeroN1; exact Hctx
    | exact Heq1 | exact Heq2 ].
Qed.

Lemma list_len_B_cons_nd : forall G Delta tau rho_b b a w,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList tau) rho_b (TmCons tau a w) b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLenB tau b (TmCons tau a w)) (TmSucc (TmListLenB tau b w))).
Proof.
  intros G Delta tau rho_b b a w HDel Ha Hw Hb Hsub.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Ha) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (HwPhi : wf_fm (TyList tau :: G)
                    (FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0)))).
  { apply WF_Sub; [eapply T_Norm; eapply has_type_ListLenB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; eauto] | eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]. }
  assert (Hinr : has_type G (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) (unfold_mu (FList tau)))
    by (rewrite unfold_mu_FList; apply T_Inr; [reflexivity | apply T_Pair; auto]).
  pose proof (prop_3_7_c_cobham_unfold G (FList tau) TyN1 rho_b rho_b b list_len_step b
                (FmSub TyN1 TyN1 (TmNorm (TmListLenB tau (tm_shift b) (TmVar 0))) (TmNorm (TmVar 0)))
                HcL eq_refl Hb (has_type_list_len_step G tau Htau Hctx) Hb HwPhi (D0_Sub _ _ _ _)
                (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) Hinr
                (list_len_step_obligation_prv G tau rho_b b Htau Hb)) as Hunf.
  assert (Heq1 : muIPV_nd G Delta
                   (FmEq TyN1 (TmListLenB tau b (TmCons tau a w))
                     (iter_step_cand (FList tau) TyN1 (TmInr TyOne (TyProd tau (TyList tau)) (TmPair a w)) list_len_step b)))
    by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Hunf] | exact Hsub]).
  pose proof (list_len_cand_cons_nd G Delta tau rho_b b a w HDel Ha Hw Hb) as Heq2.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ eapply has_type_ListLenB; [apply has_type_Cons; auto | exact Hb]
    | eapply has_type_iter_step_cand; [exact HcL | reflexivity | exact Hinr | apply has_type_list_len_step; auto | exact Hb]
    | apply has_type_Succ; eapply has_type_ListLenB; eauto
    | exact Heq1 | exact Heq2 ].
Qed.

Lemma tm_ren_list_len_step : forall r,
  tm_ren (up_ren r) list_len_step = list_len_step.
Proof.
  intro r; reflexivity.
Qed.

Lemma tm_subst_list_len_step : forall sub,
  tm_subst (up_tm sub) list_len_step = list_len_step.
Proof.
  intro sub; reflexivity.
Qed.

Lemma tm_ren_ListLenB : forall r tau b u,
  tm_ren r (TmListLenB tau b u) = TmListLenB tau (tm_ren r b) (tm_ren r u).
Proof.
  intros r tau b u; reflexivity.
Qed.

Lemma tm_subst_ListLenB : forall sub tau b u,
  tm_subst sub (TmListLenB tau b u) = TmListLenB tau (tm_subst sub b) (tm_subst sub u).
Proof.
  intros sub tau b u; reflexivity.
Qed.

Lemma tm_ren_ListLen : forall r tau u,
  tm_ren r (TmListLen tau u) = TmListLen tau (tm_ren r u).
Proof.
  intros r tau u; reflexivity.
Qed.

Lemma tm_subst_ListLen : forall sub tau u,
  tm_subst sub (TmListLen tau u) = TmListLen tau (tm_subst sub u).
Proof.
  intros sub tau u; reflexivity.
Qed.

(** Two-bound agreement for [\mathsf{list\_len}_\tau]: holding two arbitrary bounds
    [b_1 : \rho_1] and [b_2 : \rho_2] fixed in [G], quantifier-free list induction
    (Lemma 3.8(b)) proves [\mathsf{list\_len}_\tau^{b_1}(w) = \mathsf{list\_len}_\tau^{b_2}(w)]
    whenever [w \sqsubseteq b_1] and [w \sqsubseteq b_2]. *)
Lemma list_len_two_bounds_eq_nd : forall G Delta tau rho1 rho2 b1 b2 w,
  Forall (wf_fm G) Delta ->
  has_type G w (TyList tau) ->
  has_type G b1 rho1 ->
  has_type G b2 rho2 ->
  muIPV_nd G Delta (FmSub (TyList tau) rho1 w b1) ->
  muIPV_nd G Delta (FmSub (TyList tau) rho2 w b2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLenB tau b1 w) (TmListLenB tau b2 w)).
Proof.
  intros G Delta tau rho1 rho2 b1 b2 w HDel Hw Hb1 Hb2 Hsub1 Hsub2.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  pose proof (has_type_closed _ _ _ Hw) as HcL.
  pose proof (is_closed_of_TyList tau HcL) as Htau.
  set (phi :=
    FmImp (FmAnd (FmSub (TyList tau) rho1 (TmVar 0) (tm_shift b1))
                 (FmSub (TyList tau) rho2 (TmVar 0) (tm_shift b2)))
          (FmEq TyN1 (TmListLenB tau (tm_shift b1) (TmVar 0))
                     (TmListLenB tau (tm_shift b2) (TmVar 0)))).
  assert (Hwphi : wf_fm (TyList tau :: G) phi).
  { apply WF_Imp.
    - apply WF_And;
        (apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
    - apply WF_Eq;
        (eapply has_type_ListLenB; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; eauto]). }
  assert (HD0phi : is_Delta0 phi)
    by (apply D0_Imp; [apply D0_And; apply D0_Sub | apply D0_Eq]).
  assert (Hind : muIPV_nd G Delta (list_ind_fm tau phi))
    by (apply prv_to_ipv; [exact HDel | apply lemma_3_8_b_list_ind; auto]).
  assert (Hall : muIPV_nd G Delta (FmForall (TyList tau) phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI.
    - (* Base case: x = nil *)
      assert (Hbase_eq :
        fm_subst0 (TmNil tau) phi =
        FmImp (FmAnd (FmSub (TyList tau) rho1 (TmNil tau) b1)
                     (FmSub (TyList tau) rho2 (TmNil tau) b2))
              (FmEq TyN1 (TmListLenB tau b1 (TmNil tau))
                         (TmListLenB tau b2 (TmNil tau)))).
      { unfold phi, fm_subst0; simpl.
        rewrite !tm_subst_scons_shift; reflexivity. }
      rewrite Hbase_eq.
      set (A0 := FmAnd (FmSub (TyList tau) rho1 (TmNil tau) b1)
                       (FmSub (TyList tau) rho2 (TmNil tau) b2)).
      assert (HwA0 : wf_fm G A0)
        by (apply WF_And; [apply WF_Sub; [apply has_type_Nil; auto | exact Hb1] | apply WF_Sub; [apply has_type_Nil; auto | exact Hb2]]).
      apply ND_ImpI; [exact HwA0 |].
      set (D0 := A0 :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; auto).
      assert (HA0 : muIPV_nd G D0 A0) by (apply nd_hyp0; auto).
      pose proof (list_len_B_nil_nd G D0 tau rho1 b1 Htau HD0 Hb1 (ND_AndE1 _ _ _ _ _ _ HA0)) as He1.
      pose proof (list_len_B_nil_nd G D0 tau rho2 b2 Htau HD0 Hb2 (ND_AndE2 _ _ _ _ _ _ HA0)) as He2.
      eapply ipv_eq_trans; [exact He1 | apply ipv_eq_sym; exact He2].
    - (* Step case: forall a l, phi(l) -> phi(a :: l) *)
      unfold list_ind_step_fm.
      apply ND_ForallI; [exact Htau | exact Hctx | exact HDel |].
      apply ND_ForallI; [exact HcL | apply wf_ctx_cons; auto | apply Forall_map_fm_shift; auto |].
      set (G2 := TyList tau :: tau :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      assert (Hell : has_type G2 (TmVar 0) (TyList tau)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Ha : has_type G2 (TmVar 1) tau) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hb1_2 : has_type G2 (tm_shift (tm_shift b1)) rho1) by (repeat (apply has_type_weaken; auto)).
      assert (Hb2_2 : has_type G2 (tm_shift (tm_shift b2)) rho2) by (repeat (apply has_type_weaken; auto)).
      assert (Hcons : has_type G2 (TmCons tau (TmVar 1) (TmVar 0)) (TyList tau)) by (apply has_type_Cons; auto).
      assert (Hren_phi :
        fm_ren (up_ren S) phi =
        FmImp (FmAnd (FmSub (TyList tau) rho1 (TmVar 0) (tm_shift (tm_shift b1)))
                     (FmSub (TyList tau) rho2 (TmVar 0) (tm_shift (tm_shift b2))))
              (FmEq TyN1 (TmListLenB tau (tm_shift (tm_shift b1)) (TmVar 0))
                         (TmListLenB tau (tm_shift (tm_shift b2)) (TmVar 0)))).
      { unfold phi, TmListLenB; simpl.
        replace (tm_ren (up_ren S) (tm_shift b1)) with (tm_shift (tm_shift b1))
          by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        replace (tm_ren (up_ren S) (tm_shift b2)) with (tm_shift (tm_shift b2))
          by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        reflexivity. }
      assert (Hsub_phi :
        fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmImp (FmAnd (FmSub (TyList tau) rho1 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b1)))
                     (FmSub (TyList tau) rho2 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b2))))
              (FmEq TyN1 (TmListLenB tau (tm_shift (tm_shift b1)) (TmCons tau (TmVar 1) (TmVar 0)))
                         (TmListLenB tau (tm_shift (tm_shift b2)) (TmCons tau (TmVar 1) (TmVar 0))))).
      { unfold phi, TmListLenB; simpl.
        replace (tm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift b1))
          with (tm_shift (tm_shift b1))
          by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity).
        replace (tm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift b2))
          with (tm_shift (tm_shift b2))
          by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity).
        reflexivity. }
      rewrite Hren_phi, Hsub_phi.
      set (IHl := FmImp (FmAnd (FmSub (TyList tau) rho1 (TmVar 0) (tm_shift (tm_shift b1)))
                               (FmSub (TyList tau) rho2 (TmVar 0) (tm_shift (tm_shift b2))))
                        (FmEq TyN1 (TmListLenB tau (tm_shift (tm_shift b1)) (TmVar 0))
                                   (TmListLenB tau (tm_shift (tm_shift b2)) (TmVar 0)))).
      set (Ac := FmAnd (FmSub (TyList tau) rho1 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b1)))
                       (FmSub (TyList tau) rho2 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b2)))).
      assert (HwIHl : wf_fm G2 IHl)
        by (apply WF_Imp; [apply WF_And; apply WF_Sub; auto | apply WF_Eq; eapply has_type_ListLenB; eauto]).
      assert (HwAc : wf_fm G2 Ac)
        by (apply WF_And; apply WF_Sub; auto).
      apply ND_ImpI; [exact HwIHl |].
      apply ND_ImpI; [exact HwAc |].
      set (D2 := Ac :: IHl :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (unfold D2; constructor; [exact HwAc | constructor; [exact HwIHl | repeat (apply Forall_map_fm_shift; auto)]]).
      assert (HAc : muIPV_nd G2 D2 Ac)
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hcons1 : muIPV_nd G2 D2 (FmSub (TyList tau) rho1 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b1))))
        by (exact (ND_AndE1 _ _ _ _ _ _ HAc)).
      assert (Hcons2 : muIPV_nd G2 D2 (FmSub (TyList tau) rho2 (TmCons tau (TmVar 1) (TmVar 0)) (tm_shift (tm_shift b2))))
        by (exact (ND_AndE2 _ _ _ _ _ _ HAc)).
      assert (Hell_cons : muIPV_nd G2 D2 (FmSub (TyList tau) (TyList tau) (TmVar 0) (TmCons tau (TmVar 1) (TmVar 0))))
        by (apply tl_sub_cons_nd; auto).
      assert (Hell1 : muIPV_nd G2 D2 (FmSub (TyList tau) rho1 (TmVar 0) (tm_shift (tm_shift b1)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 (TyList tau) (TyList tau) rho1 _ _ _ Hell Hcons Hb1_2)]
          | apply ND_AndI; [exact Hell_cons | exact Hcons1] ]. }
      assert (Hell2 : muIPV_nd G2 D2 (FmSub (TyList tau) rho2 (TmVar 0) (tm_shift (tm_shift b2)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 (TyList tau) (TyList tau) rho2 _ _ _ Hell Hcons Hb2_2)]
          | apply ND_AndI; [exact Hell_cons | exact Hcons2] ]. }
      assert (HIH_eq : muIPV_nd G2 D2
                         (FmEq TyN1 (TmListLenB tau (tm_shift (tm_shift b1)) (TmVar 0))
                                    (TmListLenB tau (tm_shift (tm_shift b2)) (TmVar 0)))).
      { eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]
          | apply ND_AndI; [exact Hell1 | exact Hell2] ]. }
      pose proof (list_len_B_cons_nd G2 D2 tau rho1 (tm_shift (tm_shift b1)) (TmVar 1) (TmVar 0) HD2 Ha Hell Hb1_2 Hcons1) as Hunf1.
      pose proof (list_len_B_cons_nd G2 D2 tau rho2 (tm_shift (tm_shift b2)) (TmVar 1) (TmVar 0) HD2 Ha Hell Hb2_2 Hcons2) as Hunf2.
      assert (Hf_s : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
        by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 (TmSucc (TmVar 0)) _ _ Hf_s HIH_eq) as Hsucc_eq.
      unfold tm_subst0 in Hsucc_eq; simpl in Hsucc_eq.
      eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hunf1 | exact Hsucc_eq] | apply ipv_eq_sym; exact Hunf2]. }
  pose proof (ND_ForallE _ _ _ _ (TyList tau) phi w Hw Hall) as Hinst.
  assert (Hinst_eq :
    fm_subst0 w phi =
    FmImp (FmAnd (FmSub (TyList tau) rho1 w b1) (FmSub (TyList tau) rho2 w b2))
          (FmEq TyN1 (TmListLenB tau b1 w) (TmListLenB tau b2 w))).
  { unfold phi, TmListLenB, fm_subst0; simpl.
    rewrite !tm_subst_scons_shift; reflexivity. }
  rewrite Hinst_eq in Hinst.
  eapply ND_ImpE; [exact Hinst | apply ND_AndI; [exact Hsub1 | exact Hsub2]].
Qed.

Lemma list_len_bound_indep_nd : forall G Delta tau rho_b b w,
  Forall (wf_fm G) Delta ->
  has_type G w (TyList tau) ->
  has_type G b rho_b ->
  muIPV_nd G Delta (FmSub (TyList tau) rho_b w b) ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLenB tau b w) (TmListLen tau w)).
Proof.
  intros G Delta tau rho_b b w HDel Hw Hb Hwb.
  pose proof (has_type_closed _ _ _ Hw) as HcL.
  unfold TmListLen.
  eapply list_len_two_bounds_eq_nd;
    [exact HDel | exact Hw | exact Hb | exact Hw | exact Hwb | apply sub_refl_nd; auto].
Qed.

Lemma list_len_nil_nd : forall G Delta tau,
  is_closed tau = true ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyN1 (TmListLen tau (TmNil tau)) TmZeroN1).
Proof.
  intros G Delta tau Htau Hctx HDel.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hnil : has_type G (TmNil tau) (TyList tau)) by (apply has_type_Nil; auto).
  unfold TmListLen.
  eapply list_len_B_nil_nd;
    [exact Htau | exact HDel | exact Hnil | apply sub_refl_nd; auto].
Qed.

Lemma list_len_cons_nd : forall G Delta tau a w,
  Forall (wf_fm G) Delta ->
  has_type G a tau ->
  has_type G w (TyList tau) ->
  muIPV_nd G Delta
    (FmEq TyN1 (TmListLen tau (TmCons tau a w)) (TmSucc (TmListLen tau w))).
Proof.
  intros G Delta tau a w HDel Ha Hw.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  pose proof (has_type_closed _ _ _ Hw) as HcL.
  assert (Hcons : has_type G (TmCons tau a w) (TyList tau)) by (apply has_type_Cons; auto).
  pose proof (list_len_B_cons_nd G Delta tau (TyList tau) (TmCons tau a w) a w
                HDel Ha Hw Hcons (sub_refl_nd _ _ _ _ HcL HDel Hcons)) as Hunf.
  pose proof (list_len_bound_indep_nd G Delta tau (TyList tau) (TmCons tau a w) w
                HDel Hw Hcons (tl_sub_cons_nd G Delta tau a w HDel Ha Hw)) as Hindep.
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1)
    by (apply has_type_Succ, T_Var; [apply wf_ctx_cons; auto | reflexivity]).
  pose proof (nd_eq_cong Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G Delta TyN1 TyN1 (TmSucc (TmVar 0)) _ _
                Hf_s (has_type_ListLenB _ _ _ _ _ Hw Hcons) (has_type_ListLen _ _ _ Hw) Hindep) as Hsucc_eq.
  unfold tm_subst0 in Hsucc_eq; simpl in Hsucc_eq.
  unfold TmListLen at 1.
  eapply (nd_eq_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [ eapply has_type_ListLenB; [exact Hcons | exact Hcons]
    | apply has_type_Succ; eapply has_type_ListLenB; [exact Hw | exact Hcons]
    | apply has_type_Succ, has_type_ListLen; exact Hw
    | exact Hunf | exact Hsucc_eq ].
Qed.

Theorem list_len_nil_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv [] (FmEq TyN1 (TmListLen tau (TmNil tau)) TmZeroN1).
Proof.
  intros tau Htau; apply ipv_to_prv, list_len_nil_nd; auto; constructor.
Qed.

Theorem list_len_cons_prv : forall tau,
  is_closed tau = true ->
  muIPV_prv []
    (FmForall tau
      (FmForall (TyList tau)
        (FmEq TyN1
          (TmListLen tau (TmCons tau (TmVar 1) (TmVar 0)))
          (TmSucc (TmListLen tau (TmVar 0)))))).
Proof.
  intros tau Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  apply ipv_to_prv.
  apply ND_ForallI; [exact Htau | reflexivity | constructor |].
  apply ND_ForallI; [exact HcL | apply wf_ctx_cons; auto | constructor |].
  apply list_len_cons_nd;
    [ constructor
    | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]
    | apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity] ].
Qed.

(** *** Binary Word Concatenation [\mathsf{app}_{\mathsf{W}_2} : \mathsf{W}_2 \times \mathsf{W}_2 \to \mathsf{W}_2] (Example 4.2(1)) *)

Lemma ipv_cons_cong_nd : forall G Delta tau a1 a2 w1 w2,
  muIPV_nd G Delta (FmEq tau a1 a2) ->
  muIPV_nd G Delta (FmEq (TyList tau) w1 w2) ->
  muIPV_nd G Delta (FmEq (TyList tau) (TmCons tau a1 w1) (TmCons tau a2 w2)).
Proof.
  intros G Delta tau a1 a2 w1 w2 Ha Hw.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Ha) as [Hctx [_ Hwfa]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hw) as [_ [_ Hwfw]].
  inversion Hwfa; inversion Hwfw; subst.
  pose proof (has_type_closed _ _ _ H2) as Htau.
  pose proof (is_closed_TyList tau Htau) as HcL.
  assert (Hf1 : has_type (tau :: G) (TmCons tau (TmVar 0) (tm_shift w1)) (TyList tau))
    by (apply has_type_Cons; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta tau (TyList tau) (TmCons tau (TmVar 0) (tm_shift w1)) a1 a2 Hf1 Ha) as Hc1.
  assert (He1 : forall x, tm_subst0 x (TmCons tau (TmVar 0) (tm_shift w1)) = TmCons tau x w1)
    by (intro x; unfold TmCons, tm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
  rewrite !He1 in Hc1.
  assert (Hf2 : has_type (TyList tau :: G) (TmCons tau (tm_shift a2) (TmVar 0)) (TyList tau))
    by (apply has_type_Cons; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyList tau) (TyList tau) (TmCons tau (tm_shift a2) (TmVar 0)) w1 w2 Hf2 Hw) as Hc2.
  assert (He2 : forall y, tm_subst0 y (TmCons tau (tm_shift a2) (TmVar 0)) = TmCons tau a2 y)
    by (intro y; unfold TmCons, tm_subst0; simpl; rewrite tm_subst_scons_shift; reflexivity).
  rewrite !He2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

Definition app_W2_step (v : tm) : tm :=
  TmCase (TmVar 0) (tm_shift (tm_shift v))
    (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))).

Definition TmAppW2B (b u v : tm) : tm :=
  TmIter (FList TyTwo) TyW2 u (app_W2_step v) b.

Definition TmAppW2 (u v : tm) : tm :=
  TmAppW2B (TmPair u v) u v.

Lemma tm_ren_app_W2_step : forall r v,
  tm_ren (up_ren r) (app_W2_step v) = app_W2_step (tm_ren r v).
Proof.
  intros r v; unfold app_W2_step; simpl.
  f_equal. unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro k; reflexivity.
Qed.

Lemma tm_subst_app_W2_step : forall sub v,
  tm_subst (up_tm sub) (app_W2_step v) = app_W2_step (tm_subst sub v).
Proof.
  intros sub v; unfold app_W2_step; simpl.
  f_equal. rewrite !up_tm_tm_shift; reflexivity.
Qed.

Lemma tm_ren_AppW2B : forall r b u v,
  tm_ren r (TmAppW2B b u v) = TmAppW2B (tm_ren r b) (tm_ren r u) (tm_ren r v).
Proof.
  intros r b u v; unfold TmAppW2B; cbn [tm_ren]; rewrite tm_ren_app_W2_step; reflexivity.
Qed.

Lemma tm_subst_AppW2B : forall sub b u v,
  tm_subst sub (TmAppW2B b u v) = TmAppW2B (tm_subst sub b) (tm_subst sub u) (tm_subst sub v).
Proof.
  intros sub b u v; unfold TmAppW2B; cbn [tm_subst]; rewrite tm_subst_app_W2_step; reflexivity.
Qed.

Lemma tm_ren_AppW2 : forall r u v,
  tm_ren r (TmAppW2 u v) = TmAppW2 (tm_ren r u) (tm_ren r v).
Proof.
  intros r u v; unfold TmAppW2; rewrite tm_ren_AppW2B; reflexivity.
Qed.

Lemma tm_subst_AppW2 : forall sub u v,
  tm_subst sub (TmAppW2 u v) = TmAppW2 (tm_subst sub u) (tm_subst sub v).
Proof.
  intros sub u v; unfold TmAppW2; rewrite tm_subst_AppW2B; reflexivity.
Qed.

Lemma has_type_app_W2_step : forall G v,
  has_type G v TyW2 ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) (app_W2_step v) TyW2.
Proof.
  intros G v Hv.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  change (ty_subst0 TyW2 (FList TyTwo)) with (TySum TyOne (TyProd TyTwo TyW2)).
  unfold app_W2_step.
  apply T_Case with (sigma := TyOne) (tau := TyProd TyTwo TyW2).
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
  - apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hv]].
  - apply has_type_Cons.
    + eapply T_Fst; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
    + eapply T_Snd; apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity].
Qed.

Lemma has_type_AppW2B : forall G rho_b b u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G b rho_b ->
  has_type G (TmAppW2B b u v) TyW2.
Proof.
  intros G rho_b b u v Hu Hv Hb.
  unfold TmAppW2B.
  eapply T_Iter; [reflexivity | exact Hu | apply has_type_app_W2_step; exact Hv | exact Hb].
Qed.

Lemma has_type_AppW2 : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (TmAppW2 u v) TyW2.
Proof.
  intros G u v Hu Hv; eapply has_type_AppW2B; [exact Hu | exact Hv | apply T_Pair; [exact Hu | exact Hv]].
Qed.

(** Functorial map on the closed constant sort [\mathsf{2} = 1 + 1] is provably the identity *)
Lemma map_TyTwo_id_nd : forall G Delta alpha beta br d,
  is_closed alpha = true ->
  is_closed beta = true ->
  Forall (wf_fm G) Delta ->
  has_type_branches G [alpha] [beta] [br] ->
  has_type G d TyTwo ->
  muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo d [br]) d).
Proof.
  intros G Delta alpha beta br d Halp Hbet HDel Hbr Hd.
  pose proof (has_type_wf_ctx _ _ _ Hd) as Hctx.
  assert (Hmap_ty : has_type G (TmMap TyTwo d [br]) TyTwo).
  { change TyTwo with (ty_inst [beta] TyTwo) at 2.
    apply (T_Map G TyTwo [alpha] [beta] d [br] Hctx eq_refl);
      [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hd | exact Hbr]. }
  assert (Hbr0 : has_type (alpha :: G) br beta) by (inversion Hbr; subst; assumption).
  assert (Hexh : muIPV_nd G Delta
                   (FmOr
                     (FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))))
                     (FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyOne d Hd)]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0)))).
    assert (HwExL : wf_fm G ExL)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: Delta) TyOne TyTwo d
              (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0)))
              (FmEq TyTwo (TmMap TyTwo d [br]) d));
      [apply WF_Eq; auto | exact Hd | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift d)
               :: FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hd1 : has_type G1 (tm_shift d) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hd1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]. }
    set (br1 := tm_ren (up_ren S) br).
    assert (Hbr0_1 : has_type (alpha :: G1) br1 beta).
    { unfold br1; apply (has_type_ren (alpha :: G) (alpha :: G1) (up_ren S) br beta Hbr0);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk]. }
    assert (Hbr1 : has_type_branches G1 [alpha] [beta] [br1])
      by (apply TB_Cons; [exact Hbr0_1 | apply TB_Nil]).
    assert (Heq_d : muIPV_nd G1 D1 (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    assert (Hf_m : has_type (TyTwo :: G1) (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1]) TyTwo).
    { change TyTwo with (ty_inst [beta] TyTwo) at 3.
      apply (T_Map (TyTwo :: G1) TyTwo [alpha] [beta] (TmVar 0) [tm_ren (up_ren S) br1] (wf_ctx_cons TyTwo G1 eq_refl Hctx1) eq_refl);
        [ simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | apply TB_Cons; [| apply TB_Nil];
          apply (has_type_ren (alpha :: G1) (alpha :: TyTwo :: G1) (up_ren S) br1 beta Hbr0_1);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk] ]. }
    pose proof (ipv_eq_cong G1 D1 TyTwo TyTwo (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1])
                  (tm_shift d) (TmInl TyOne TyOne (TmVar 0)) Hf_m Heq_d) as Hc1.
    assert (Hsub_m : forall w, tm_subst0 w (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1]) = TmMap TyTwo w [br1])
      by (intro w; unfold tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
    rewrite !Hsub_m in Hc1.
    assert (HD5L : muIPV_nd G1 D1
                     (FmEq (TySum (ty_inst [beta] TyOne) (ty_inst [beta] TyOne))
                       (TmMap TyTwo (TmInl (ty_inst [alpha] TyOne) (ty_inst [alpha] TyOne) (TmVar 0)) [br1])
                       (TmInl (ty_inst [beta] TyOne) (ty_inst [beta] TyOne) (TmMap TyOne (TmVar 0) [br1])))).
    { apply ND_Ax; [exact HD1 |].
      apply (Ax_D5_SumL Intuitionistic G1 TyOne TyOne [alpha] [beta] [br1] (TmVar 0) Hctx1 eq_refl eq_refl);
        [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hbr1 | exact Hu0]. }
    change (ty_inst [beta] TyOne) with TyOne in HD5L.
    change (ty_inst [alpha] TyOne) with TyOne in HD5L.
    assert (Hmap1 : has_type G1 (TmMap TyOne (TmVar 0) [br1]) TyOne).
    { change TyOne with (ty_inst [beta] TyOne) at 2.
      apply (T_Map G1 TyOne [alpha] [beta] (TmVar 0) [br1] Hctx1 eq_refl);
        [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hu0 | exact Hbr1]. }
    assert (Hu_eq1 : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne (TmVar 0) [br1]) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 _ Hmap1)]).
    assert (Hu_eq2 : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 _ Hu0)]).
    assert (Hu_eq : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne (TmVar 0) [br1]) (TmVar 0)))
      by (eapply ipv_eq_trans; [exact Hu_eq1 | apply ipv_eq_sym; exact Hu_eq2]).
    assert (Hf_inl : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInl TyOne TyOne (TmVar 0)) _ _ Hf_inl Hu_eq) as Hinl_eq.
    unfold tm_subst0 in Hinl_eq; simpl in Hinl_eq.
    change (fm_shift (FmEq TyTwo (TmMap TyTwo d [br]) d))
      with (FmEq TyTwo (TmMap TyTwo (tm_shift d) [br1]) (tm_shift d)).
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hc1 | exact HD5L] | exact Hinl_eq] | apply ipv_eq_sym; exact Heq_d].
  - set (ExR := FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: Delta) TyOne TyTwo d
              (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0)))
              (FmEq TyTwo (TmMap TyTwo d [br]) d));
      [apply WF_Eq; auto | exact Hd | apply nd_hyp0; auto |].
    set (G1 := TyOne :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift d)
               :: FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: Delta)).
    assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hd1 : has_type G1 (tm_shift d) TyTwo) by (apply has_type_weaken; auto).
    assert (HD1 : Forall (wf_fm G1) D1).
    { unfold D1; constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hd1 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]. }
    set (br1 := tm_ren (up_ren S) br).
    assert (Hbr0_1 : has_type (alpha :: G1) br1 beta).
    { unfold br1; apply (has_type_ren (alpha :: G) (alpha :: G1) (up_ren S) br beta Hbr0);
        [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk]. }
    assert (Hbr1 : has_type_branches G1 [alpha] [beta] [br1])
      by (apply TB_Cons; [exact Hbr0_1 | apply TB_Nil]).
    assert (Heq_d : muIPV_nd G1 D1 (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity]).
    assert (Hf_m : has_type (TyTwo :: G1) (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1]) TyTwo).
    { change TyTwo with (ty_inst [beta] TyTwo) at 3.
      apply (T_Map (TyTwo :: G1) TyTwo [alpha] [beta] (TmVar 0) [tm_ren (up_ren S) br1] (wf_ctx_cons TyTwo G1 eq_refl Hctx1) eq_refl);
        [ simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | apply TB_Cons; [| apply TB_Nil];
          apply (has_type_ren (alpha :: G1) (alpha :: TyTwo :: G1) (up_ren S) br1 beta Hbr0_1);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] s Hk; exact Hk] ]. }
    pose proof (ipv_eq_cong G1 D1 TyTwo TyTwo (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1])
                  (tm_shift d) (TmInr TyOne TyOne (TmVar 0)) Hf_m Heq_d) as Hc1.
    assert (Hsub_m : forall w, tm_subst0 w (TmMap TyTwo (TmVar 0) [tm_ren (up_ren S) br1]) = TmMap TyTwo w [br1])
      by (intro w; unfold tm_subst0; simpl; do 2 f_equal; apply tm_subst0_up_ren_S).
    rewrite !Hsub_m in Hc1.
    assert (HD5R : muIPV_nd G1 D1
                     (FmEq (TySum (ty_inst [beta] TyOne) (ty_inst [beta] TyOne))
                       (TmMap TyTwo (TmInr (ty_inst [alpha] TyOne) (ty_inst [alpha] TyOne) (TmVar 0)) [br1])
                       (TmInr (ty_inst [beta] TyOne) (ty_inst [beta] TyOne) (TmMap TyOne (TmVar 0) [br1])))).
    { apply ND_Ax; [exact HD1 |].
      apply (Ax_D5_SumR Intuitionistic G1 TyOne TyOne [alpha] [beta] [br1] (TmVar 0) Hctx1 eq_refl eq_refl);
        [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hbr1 | exact Hu0]. }
    change (ty_inst [beta] TyOne) with TyOne in HD5R.
    change (ty_inst [alpha] TyOne) with TyOne in HD5R.
    assert (Hmap1 : has_type G1 (TmMap TyOne (TmVar 0) [br1]) TyOne).
    { change TyOne with (ty_inst [beta] TyOne) at 2.
      apply (T_Map G1 TyOne [alpha] [beta] (TmVar 0) [br1] Hctx1 eq_refl);
        [simpl; rewrite Halp; reflexivity | simpl; rewrite Hbet; reflexivity | reflexivity | exact Hu0 | exact Hbr1]. }
    assert (Hu_eq1 : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne (TmVar 0) [br1]) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 _ Hmap1)]).
    assert (Hu_eq2 : muIPV_nd G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G1 _ Hu0)]).
    assert (Hu_eq : muIPV_nd G1 D1 (FmEq TyOne (TmMap TyOne (TmVar 0) [br1]) (TmVar 0)))
      by (eapply ipv_eq_trans; [exact Hu_eq1 | apply ipv_eq_sym; exact Hu_eq2]).
    assert (Hf_inr : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo)
      by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
    pose proof (ipv_eq_cong G1 D1 TyOne TyTwo (TmInr TyOne TyOne (TmVar 0)) _ _ Hf_inr Hu_eq) as Hinr_eq.
    unfold tm_subst0 in Hinr_eq; simpl in Hinr_eq.
    change (fm_shift (FmEq TyTwo (TmMap TyTwo d [br]) d))
      with (FmEq TyTwo (TmMap TyTwo (tm_shift d) [br1]) (tm_shift d)).
    eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hc1 | exact HD5R] | exact Hinr_eq] | apply ipv_eq_sym; exact Heq_d].
Qed.

Lemma app_W2_cand_nil_nd : forall G Delta rho_b b v u1,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  has_type G b rho_b ->
  has_type G u1 TyOne ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2
        (TmInl TyOne (TyProd TyTwo TyW2) u1) (app_W2_step v) b)
      v).
Proof.
  intros G Delta rho_b b v u1 HDel Hv Hb Hu1.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) (app_W2_step v)) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyW2] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; rewrite tm_ren_app_W2_step.
    eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_app_W2_step, has_type_weaken; [reflexivity | exact Hv]
      | apply has_type_weaken; eauto ]. }
  assert (HD5 : muIPV_nd G Delta
                  (FmEq (TySum (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))))
                    (TmMap (FList TyTwo)
                      (TmInl (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))) u1)
                      [br])
                    (TmInl (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0)))
                      (TmMap TyOne u1 [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] u1 Hctx eq_refl eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hbr | exact Hu1]. }
  change (ty_inst [TyW2] TyOne) with TyOne in HD5.
  change (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))) with (TyProd TyTwo TyW2) in HD5.
  assert (Hmap1 : has_type G (TmMap TyOne u1 [br]) TyOne).
  { change TyOne with (ty_inst [TyW2] TyOne) at 2.
    apply (T_Map G TyOne [TyW2] [TyW2] u1 [br] Hctx eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hu1 | exact Hbr]. }
  assert (Hf : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G) (app_W2_step v) TyW2)
    by (apply has_type_app_W2_step; exact Hv).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 (app_W2_step v)
                (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) u1) [br])
                (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne u1 [br]))
                Hf HD5) as Hcong.
  assert (Hsub_step : forall arg,
    tm_subst0 arg (app_W2_step v) =
    TmCase arg (tm_shift v) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).
  { intro arg; unfold app_W2_step, tm_subst0; simpl.
    f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyW2
                      (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne u1 [br])) (app_W2_step v))
                      v)).
  { rewrite Hsub_step.
    replace v with (tm_subst0 (TmMap TyOne u1 [br]) (tm_shift v)) at 2
      by (apply tm_subst0_shift).
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 (TmMap TyOne u1 [br])
             (tm_shift v) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) eq_refl Hmap1).
    - apply has_type_weaken; [reflexivity | exact Hv].
    - apply has_type_Cons;
        [ eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  unfold iter_step_cand.
  eapply ipv_eq_trans; [exact Hcong | exact Hbeta].
Qed.

Lemma app_W2_cand_cons_nd : forall G Delta rho_b b v d w,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G w TyW2 ->
  has_type G v TyW2 ->
  has_type G b rho_b ->
  muIPV_nd G Delta
    (FmEq TyW2
      (iter_step_cand (FList TyTwo) TyW2
        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d w)) (app_W2_step v) b)
      (TmCons TyTwo d (TmAppW2B b w v))).
Proof.
  intros G Delta rho_b b v d w HDel Hd Hw Hv Hb.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) (app_W2_step v)) (tm_shift b)).
  assert (Hbr : has_type_branches G [TyW2] [TyW2] [br]).
  { apply TB_Cons; [| apply TB_Nil].
    unfold br; rewrite tm_ren_app_W2_step.
    eapply T_Iter;
      [ reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
      | apply has_type_app_W2_step, has_type_weaken; [reflexivity | exact Hv]
      | apply has_type_weaken; eauto ]. }
  assert (Hp : has_type G (TmPair d w) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))))
    by (change (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))) with (TyProd TyTwo TyW2); apply T_Pair; auto).
  assert (HD5r : muIPV_nd G Delta
                   (FmEq (TySum (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))))
                     (TmMap (FList TyTwo)
                       (TmInr (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))) (TmPair d w))
                       [br])
                     (TmInr (ty_inst [TyW2] TyOne) (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0)))
                       (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair d w) [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair d w)
             Hctx eq_refl eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hbr | exact Hp]. }
  change (ty_inst [TyW2] TyOne) with TyOne in HD5r.
  change (ty_inst [TyW2] (TyProd (ty_shift TyTwo) (TyVar 0))) with (TyProd TyTwo TyW2) in HD5r.
  assert (HD5p : muIPV_nd G Delta
                   (FmEq (TyProd (ty_inst [TyW2] (ty_shift TyTwo)) (ty_inst [TyW2] (TyVar 0)))
                     (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair d w) [br])
                     (TmPair (TmMap (ty_shift TyTwo) d [br]) (TmMap (TyVar 0) w [br])))).
  { apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] d w
             Hctx eq_refl eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hbr | exact Hd | exact Hw]. }
  change (ty_inst [TyW2] (ty_shift TyTwo)) with TyTwo in HD5p.
  change (ty_inst [TyW2] (TyVar 0)) with TyW2 in HD5p.
  change (ty_shift TyTwo) with TyTwo in HD5p.
  assert (HD5d : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo d [br]) d))
    by (apply (map_TyTwo_id_nd G Delta TyW2 TyW2 br d eq_refl eq_refl HDel Hbr Hd)).
  assert (HD5v : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) w [br]) (TmAppW2B b w v))).
  { assert (Hsub_br : tm_subst0 w br = TmAppW2B b w v).
    { unfold br, TmAppW2B, tm_subst0; rewrite tm_ren_app_W2_step; cbn [tm_subst scons].
      rewrite tm_subst_app_W2_step, !tm_subst_scons_shift; reflexivity. }
    rewrite <- Hsub_br.
    apply ND_Ax; [exact HDel |].
    apply (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br w Hctx);
      [reflexivity | reflexivity | reflexivity | exact Hbr | reflexivity | reflexivity | reflexivity | exact Hw]. }
  set (M := TmMap TyTwo d [br]).
  set (N := TmMap (TyVar 0) w [br]).
  assert (HM : has_type G M TyTwo).
  { change TyTwo with (ty_inst [TyW2] TyTwo); unfold M.
    apply (T_Map G TyTwo [TyW2] [TyW2] d [br] Hctx eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hd | exact Hbr]. }
  assert (HN : has_type G N TyW2).
  { change TyW2 with (ty_inst [TyW2] (TyVar 0)); unfold N.
    apply (T_Map G (TyVar 0) [TyW2] [TyW2] w [br] Hctx eq_refl);
      [reflexivity | reflexivity | reflexivity | exact Hw | exact Hbr]. }
  assert (Hf_inr : has_type (TyProd TyTwo TyW2 :: G) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
                (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)) _ _ Hf_inr HD5p) as HD5p_inr.
  unfold tm_subst0 in HD5p_inr; simpl in HD5p_inr.
  change (ty_shift TyTwo) with TyTwo in HD5r.
  assert (HD5_tot : muIPV_nd G Delta
                      (FmEq (TySum TyOne (TyProd TyTwo TyW2))
                        (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d w)) [br])
                        (TmInr TyOne (TyProd TyTwo TyW2) (TmPair M N))))
    by (eapply ipv_eq_trans; [exact HD5r | exact HD5p_inr]).
  assert (Hf : has_type (TySum TyOne (TyProd TyTwo TyW2) :: G) (app_W2_step v) TyW2)
    by (apply has_type_app_W2_step; exact Hv).
  pose proof (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 (app_W2_step v) _ _ Hf HD5_tot) as Hcong1.
  assert (Hsub_step : forall arg,
    tm_subst0 arg (app_W2_step v) =
    TmCase arg (tm_shift v) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).
  { intro arg; unfold app_W2_step, tm_subst0; simpl.
    f_equal. rewrite up_tm_tm_shift, tm_subst_scons_shift; reflexivity. }
  assert (Hbeta : muIPV_nd G Delta
                    (FmEq TyW2
                      (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair M N)) (app_W2_step v))
                      (TmCons TyTwo (TmFst (TmPair M N)) (TmSnd (TmPair M N))))).
  { rewrite Hsub_step.
    change (TmCons TyTwo (TmFst (TmPair M N)) (TmSnd (TmPair M N)))
      with (tm_subst0 (TmPair M N) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).
    apply ND_Ax; [exact HDel |].
    apply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 (TmPair M N)
             (tm_shift v) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) eq_refl (T_Pair _ _ _ _ _ HM HN)).
    - apply has_type_weaken; [reflexivity | exact Hv].
    - apply has_type_Cons;
        [ eapply T_Fst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] ]. }
  assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair M N)) d)).
  { eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_D2_Fst Intuitionistic G TyTwo TyW2 M N HM HN)]
      | exact HD5d ]. }
  assert (Hsnd : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair M N)) (TmAppW2B b w v))).
  { eapply ipv_eq_trans;
      [ apply ND_Ax; [exact HDel | apply (Ax_D2_Snd Intuitionistic G TyTwo TyW2 M N HM HN)]
      | exact HD5v ]. }
  pose proof (ipv_cons_cong_nd G Delta TyTwo _ _ _ _ Hfst Hsnd) as Hcons_eq.
  unfold iter_step_cand.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hcong1 | exact Hbeta] | exact Hcons_eq].
Qed.

(** Arithmetic helper: [\mathsf{S}(\mathsf{S}(\mathsf{S}(k \oplus m))) \oplus n = \mathsf{S}(\mathsf{S}(\mathsf{S}(k \oplus (m \oplus n))))] *)
Lemma add_sss_assoc_prv :
  muIPV_prv [TyN1; TyN1; TyN1]
    (FmEq TyN1
      (TmAdd (TmSucc (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 1))))) (TmVar 2))
      (TmSucc (TmSucc (TmSucc (TmAdd (TmVar 0) (TmAdd (TmVar 1) (TmVar 2))))))).
Proof.
  apply ipv_to_prv.
  set (G := [TyN1; TyN1; TyN1]).
  assert (Hk : has_type G (TmVar 0) TyN1) by (apply T_Var; reflexivity).
  assert (Hm : has_type G (TmVar 1) TyN1) by (apply T_Var; reflexivity).
  assert (Hn : has_type G (TmVar 2) TyN1) by (apply T_Var; reflexivity).
  assert (Hkm : has_type G (TmAdd (TmVar 0) (TmVar 1)) TyN1) by (apply T_Add; auto).
  assert (Hf_s : has_type (TyN1 :: G) (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ, T_Var; reflexivity).
  assert (Hf_ss : has_type (TyN1 :: G) (TmSucc (TmSucc (TmVar 0))) TyN1) by (apply has_type_Succ; exact Hf_s).
  assert (Hf_sss : has_type (TyN1 :: G) (TmSucc (TmSucc (TmSucc (TmVar 0)))) TyN1) by (apply has_type_Succ; exact Hf_ss).
  assert (H1 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 1))))) (TmVar 2))
                                        (TmSucc (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 1)))) (TmVar 2)))))
    by (apply ND_Ax; [constructor | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_Succ _ _ (has_type_Succ _ _ Hkm)) Hn)]).
  assert (H2 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmSucc (TmSucc (TmAdd (TmVar 0) (TmVar 1)))) (TmVar 2))
                                        (TmSucc (TmAdd (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2)))))
    by (apply ND_Ax; [constructor | apply (Ax_N1_AddSucc Intuitionistic G _ _ (has_type_Succ _ _ Hkm) Hn)]).
  assert (H3 : muIPV_nd G [] (FmEq TyN1 (TmAdd (TmSucc (TmAdd (TmVar 0) (TmVar 1))) (TmVar 2))
                                        (TmSucc (TmAdd (TmAdd (TmVar 0) (TmVar 1)) (TmVar 2)))))
    by (apply ND_Ax; [constructor | apply (Ax_N1_AddSucc Intuitionistic G _ _ Hkm Hn)]).
  pose proof (prv_to_ipv G [] _ (Forall_nil _) add_assoc_prv) as H4.
  pose proof (ipv_eq_cong G [] TyN1 TyN1 _ _ _ Hf_s H2) as H2s; unfold tm_subst0 in H2s; simpl in H2s.
  pose proof (ipv_eq_cong G [] TyN1 TyN1 _ _ _ Hf_ss H3) as H3ss; unfold tm_subst0 in H3ss; simpl in H3ss.
  pose proof (ipv_eq_cong G [] TyN1 TyN1 _ _ _ Hf_sss H4) as H4sss; unfold tm_subst0 in H4sss; simpl in H4sss.
  eapply ipv_eq_trans; [eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact H1 | exact H2s] | exact H3ss] | exact H4sss].
Qed.

(** Proposition 3.7(c) verification for [\mathsf{app}_{\mathsf{W}_2}^{\langle u_0, v \rangle}(w, v)]
    on all [w \sqsubseteq_{\mathsf{W}_2, \mathsf{W}_2} u_0], with invariant
    [|\mathsf{app}^{\langle u_0, v \rangle}(w, v)| \sqsubseteq |w| \oplus |v|]. *)
Lemma tm_ren_iter_step_cand : forall r F sigma v0 t b,
  tm_ren r (iter_step_cand F sigma v0 t b) =
  iter_step_cand F sigma (tm_ren r v0) (tm_ren (up_ren r) t) (tm_ren r b).
Proof.
  intros r F sigma v0 t b.
  unfold iter_step_cand, tm_subst0.
  rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; intros [|k]; simpl; [| reflexivity].
  f_equal; f_equal; f_equal;
    unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intros [|i]; reflexivity.
Qed.

Lemma app_W2_step_obligation_prv : forall G u0 v,
  has_type G u0 TyW2 ->
  has_type G v TyW2 ->
  muIPV_prv G
    (cobham_step_obligation (FList TyTwo) TyW2 TyW2
      u0 (app_W2_step v) (TmPair u0 v)
      (FmSub TyN1 TyN1
        (TmNorm (TmAppW2B (tm_shift (TmPair u0 v)) (TmVar 0) (tm_shift v)))
        (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))).
Proof.
  intros G u0 v Hu0 Hv.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  set (b := TmPair u0 v).
  assert (Hb : has_type G b (TyProd TyW2 TyW2)) by (apply T_Pair; auto).
  set (Phi := FmSub TyN1 TyN1
                (TmNorm (TmAppW2B (tm_shift b) (TmVar 0) (tm_shift v)))
                (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))).
  set (Psi := cobham_Psi (FList TyTwo) TyW2 (app_W2_step v) b Phi).
  assert (HwPhi : wf_fm (TyW2 :: G) Phi).
  { apply WF_Sub.
    - eapply T_Norm; eapply has_type_AppW2B;
        [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | apply has_type_weaken; auto
        | apply has_type_weaken; eauto ].
    - apply T_Add;
        [ eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
        | eapply T_Norm; apply has_type_weaken; eauto ]. }
  assert (HwPsi : wf_fm (TyW2 :: G) Psi)
    by (apply (wf_fm_cobham_Psi G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) TyW2 u0 (app_W2_step v) b Phi
                 eq_refl eq_refl Hu0 (has_type_app_W2_step G v Hv) Hb HwPhi)).
  apply ipv_to_prv.
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
    [reflexivity | exact Hu0 | constructor |].
  set (G1 := TyW2 :: G).
  assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  assert (Hw : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hu0_1 : has_type G1 (tm_shift u0) TyW2) by (apply has_type_weaken; auto).
  assert (Hv_1 : has_type G1 (tm_shift v) TyW2) by (apply has_type_weaken; auto).
  assert (Hb_1 : has_type G1 (tm_shift b) (TyProd TyW2 TyW2)) by (apply has_type_weaken; auto).
  assert (Hout : has_type G1 (TmOut (TmVar 0)) (TySum TyOne (TyProd TyTwo TyW2)))
    by (exact (T_Out _ (FList TyTwo) _ Hw)).
  assert (HwIH : wf_fm G1 (ind_hyp_ante Intuitionistic TyW2 Psi)).
  { simpl; eapply wf_fm_BForallSub; [reflexivity | exact (T_Out _ (FList TyTwo) _ Hw) |].
    apply (wf_fm_ren G1 (TyW2 :: G1) (up_ren S) Psi HwPsi);
      [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
  apply ND_ImpI; [exact HwIH |].
  set (D1 := [ind_hyp_ante Intuitionistic TyW2 Psi;
              FmSub TyW2 TyW2 (TmVar 0) (tm_shift u0)]).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (constructor; [exact HwIH | constructor; [apply WF_Sub; auto | constructor]]).
  assert (Hcand_ty : has_type G1 (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b) TyW2)
    by (apply (has_type_cobham_cand_out_w G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) TyW2 u0 (app_W2_step v) b
                 eq_refl eq_refl Hu0 (has_type_app_W2_step G v Hv) Hb)).
  assert (Hiter_ty : has_type G1 (cobham_iter_w (FList TyTwo) TyW2 (app_W2_step v) b) TyW2)
    by (apply (has_type_cobham_iter_w G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) TyW2 u0 (app_W2_step v) b
                 eq_refl eq_refl Hu0 (has_type_app_W2_step G v Hv) Hb)).
  (* Key bound: |cand(out(w))| <= |w| + |v| *)
  assert (Hcand_le_wv : muIPV_nd G1 D1
                          (FmSub TyN1 TyN1
                            (TmNorm (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b))
                            (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))).
  { assert (Hexh : muIPV_nd G1 D1
                     (FmOr
                       (FmBExistsSub TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                               (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))))
                       (FmBExistsSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                         (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                               (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_Exhaust Intuitionistic G1 TyOne (TyProd TyTwo TyW2) (TmOut (TmVar 0)) Hout)]).
    eapply ND_OrE; [exact Hexh | |].
    - (* out(w) = inl(u1) *)
      set (ExL := FmBExistsSub TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                          (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
      assert (HwExL : wf_fm G1 ExL)
        by (eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExL :: D1) TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                      (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0)))
                (FmSub TyN1 TyN1
                  (TmNorm (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b))
                  (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))));
        [apply WF_Sub; [eapply T_Norm; exact Hcand_ty | apply T_Add; eapply T_Norm; eauto] | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyOne :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                         (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))
                 :: map fm_shift (ExL :: D1)).
      assert (Hu1 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hw2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hv2 : has_type G2 (tm_shift (tm_shift v)) TyW2) by (apply has_type_weaken; auto).
      assert (Hb2 : has_type G2 (tm_shift (tm_shift b)) (TyProd TyW2 TyW2)) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne (TyProd TyTwo TyW2)))
        by (exact (T_Out _ (FList TyTwo) _ Hw2)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hu1 | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inl; [reflexivity | exact Hu1]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Heq_out : muIPV_nd G2 D2
                          (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
                                (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
      set (f_c := iter_step_cand (FList TyTwo) TyW2 (TmVar 0)
                    (tm_ren (up_ren S) (app_W2_step (tm_shift (tm_shift v))))
                    (tm_shift (tm_shift (tm_shift b)))).
      assert (Hf_c : has_type (unfold_mu (FList TyTwo) :: G2) f_c TyW2).
      { unfold f_c; eapply has_type_iter_step_cand;
          [ reflexivity | reflexivity
          | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | rewrite tm_ren_app_W2_step; apply has_type_app_W2_step, has_type_weaken; [reflexivity | exact Hv2]
          | apply has_type_weaken; [reflexivity | exact Hb2] ]. }
      pose proof (ipv_eq_cong G2 D2 (unfold_mu (FList TyTwo)) TyW2 f_c
                    (TmOut (TmVar 1)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))
                    Hf_c Heq_out) as Hcand_c.
      unfold f_c in Hcand_c; rewrite !tm_subst0_iter_step_cand in Hcand_c; simpl tm_subst0 in Hcand_c.
      pose proof (app_W2_cand_nil_nd G2 D2 (TyProd TyW2 TyW2) (tm_shift (tm_shift b)) (tm_shift (tm_shift v)) (TmVar 0)
                    HD2 Hv2 Hb2 Hu1) as Hc_nil.
      assert (Hcand_v : muIPV_nd G2 D2
                          (FmEq TyW2
                            (iter_step_cand (FList TyTwo) TyW2 (TmOut (TmVar 1))
                              (app_W2_step (tm_shift (tm_shift v))) (tm_shift (tm_shift b)))
                            (tm_shift (tm_shift v))))
        by (eapply ipv_eq_trans; [exact Hcand_c | exact Hc_nil]).
      assert (Hf_nW : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 (TmNorm (TmVar 0)) _ _ Hf_nW Hcand_v) as Hncand_v.
      unfold tm_subst0 in Hncand_v; simpl in Hncand_v.
      pose proof (ipv_inst2 G2 D2 TyN1 TyN1 (TmNorm (TmVar 1)) (TmNorm (tm_shift (tm_shift v))) _
                    HD2 (T_Norm _ _ _ Hw2) (T_Norm _ _ _ Hv2) le_add_l_prv) as Hv_le_wv.
      simpl in Hv_le_wv.
      assert (Hsh_cand :
        fm_shift
          (FmSub TyN1 TyN1
            (TmNorm (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b))
            (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))) =
        FmSub TyN1 TyN1
          (TmNorm (iter_step_cand (FList TyTwo) TyW2 (TmOut (TmVar 1))
                    (app_W2_step (tm_shift (tm_shift v))) (tm_shift (tm_shift b))))
          (TmAdd (TmNorm (TmVar 1)) (TmNorm (tm_shift (tm_shift v))))).
      { unfold cobham_cand_out_w, fm_shift; cbn [fm_ren tm_ren].
        rewrite tm_ren_app_W2_step, tm_ren_iter_step_cand, tm_ren_app_W2_step; reflexivity. }
      rewrite Hsh_cand.
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand_v | exact Hv_le_wv].
    - (* out(w) = inr(p) *)
      set (ExR := FmBExistsSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                    (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                          (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))).
      assert (HwExR : wf_fm G1 ExR)
        by (eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                G1 (ExR :: D1) (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 0))
                (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                      (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)))
                (FmSub TyN1 TyN1
                  (TmNorm (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b))
                  (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))));
        [apply WF_Sub; [eapply T_Norm; exact Hcand_ty | apply T_Add; eapply T_Norm; eauto] | exact Hout | apply nd_hyp0; auto |].
      set (G2 := TyProd TyTwo TyW2 :: G1).
      assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
      set (D2 := FmSub (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmVar 0) (tm_shift (TmOut (TmVar 0)))
                 :: FmEq (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (TmOut (TmVar 0)))
                         (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
                 :: map fm_shift (ExR :: D1)).
      assert (Hp : has_type G2 (TmVar 0) (TyProd TyTwo TyW2)) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hd : has_type G2 (TmFst (TmVar 0)) TyTwo) by (eapply T_Fst; exact Hp).
      assert (Hw' : has_type G2 (TmSnd (TmVar 0)) TyW2) by (eapply T_Snd; exact Hp).
      assert (Hw2 : has_type G2 (TmVar 1) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hv2 : has_type G2 (tm_shift (tm_shift v)) TyW2) by (apply has_type_weaken; auto).
      assert (Hb2 : has_type G2 (tm_shift (tm_shift b)) (TyProd TyW2 TyW2)) by (apply has_type_weaken; auto).
      assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne (TyProd TyTwo TyW2)))
        by (exact (T_Out _ (FList TyTwo) _ Hw2)).
      assert (HD2 : Forall (wf_fm G2) D2).
      { unfold D2; constructor; [apply WF_Sub; [exact Hp | exact Hout2] |].
        constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hp]] |].
        apply Forall_map_fm_shift; [reflexivity | constructor; auto]. }
      assert (Hp_sub_out : muIPV_nd G2 D2 (FmSub (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmVar 0) (TmOut (TmVar 1))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Heq_out : muIPV_nd G2 D2
                          (FmEq (TySum TyOne (TyProd TyTwo TyW2)) (TmOut (TmVar 1))
                                (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
      assert (Hp_eta : muIPV_nd G2 D2 (FmEq (TyProd TyTwo TyW2) (TmVar 0) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D2_Eta Intuitionistic G2 TyTwo TyW2 (TmVar 0) Hp)]).
      (* w' = snd p <= out(w) -> IH gives |app^b(w', v)| <= |w'| + |v| *)
      assert (Hw'_sub_out : muIPV_nd G2 D2 (FmSub TyW2 (unfold_mu (FList TyTwo)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)))).
      { assert (HS2 : muIPV_nd G2 D2
                        (FmIff (FmSub TyW2 (TyProd TyTwo TyW2) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))
                               (FmOr (FmOr (FmGuardEq TyW2 (TyProd TyTwo TyW2)
                                             (FmEq TyW2 (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0)))))
                                           (FmSub TyW2 TyTwo (TmSnd (TmVar 0)) (TmFst (TmVar 0))))
                                     (FmSub TyW2 TyW2 (TmSnd (TmVar 0)) (TmSnd (TmVar 0))))))
          by (apply ND_Ax; [exact HD2 | apply (Ax_S2 Intuitionistic G2 TyW2 TyTwo TyW2 (TmSnd (TmVar 0)) (TmFst (TmVar 0)) (TmSnd (TmVar 0)) Hw' Hd Hw')]).
        assert (Hw'_pair : muIPV_nd G2 D2 (FmSub TyW2 (TyProd TyTwo TyW2) (TmSnd (TmVar 0)) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))).
        { eapply (nd_iff_r _ _ _ _ _ _ HS2).
          apply ND_OrI2; [apply WF_Or; [apply wf_fm_GuardEq; [exact Hctx2 | discriminate] | apply WF_Sub; auto] | apply sub_refl_nd; auto]. }
        assert (Hw'_p : muIPV_nd G2 D2 (FmSub TyW2 (TyProd TyTwo TyW2) (TmSnd (TmVar 0)) (TmVar 0)))
          by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hp_eta | exact Hw'_pair]).
        eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 TyW2 (TyProd TyTwo TyW2) (unfold_mu (FList TyTwo)) (TmSnd (TmVar 0)) (TmVar 0) (TmOut (TmVar 1)) Hw' Hp (T_Out _ (FList TyTwo) _ Hw2))]
          | apply ND_AndI; [exact Hw'_p | exact Hp_sub_out] ]. }
      assert (HIH2 : muIPV_nd G2 D2 (fm_shift (ind_hyp_ante Intuitionistic TyW2 Psi)))
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
      simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallSub in HIH2; simpl tm_ren in HIH2.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G2 D2 TyW2 (unfold_mu (FList TyTwo)) (TmSnd (TmVar 0)) (TmOut (TmVar 1)) _
                    Hw' (T_Out _ (FList TyTwo) _ Hw2) HIH2 Hw'_sub_out) as HPsi_w'.
      pose proof (ND_AndE1 _ _ _ _ _ _ HPsi_w') as HPhi_w'.
      assert (HPhi_w'_eq :
        muIPV_nd G2 D2
          (FmSub TyN1 TyN1
            (TmNorm (TmAppW2B (tm_shift (tm_shift b)) (TmSnd (TmVar 0)) (tm_shift (tm_shift v))))
            (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v)))))).
      { replace (FmSub TyN1 TyN1
                   (TmNorm (TmAppW2B (tm_shift (tm_shift b)) (TmSnd (TmVar 0)) (tm_shift (tm_shift v))))
                   (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v)))))
          with (fm_subst0 (TmSnd (TmVar 0)) (fm_ren (up_ren S) (fm_ren (up_ren S) Phi)));
          [exact HPhi_w' |].
        unfold Phi, fm_subst0; cbn [fm_ren fm_subst tm_ren tm_subst].
        rewrite !tm_ren_AppW2B, !tm_subst_AppW2B; cbn [tm_ren tm_subst up_ren scons].
        assert (Hsh2 : forall x,
          tm_subst (scons (TmSnd (TmVar 0)) TmVar) (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift x))) =
          tm_shift (tm_shift x))
          by (intro x; unfold tm_shift; rewrite !tm_ren_comp, tm_subst_ren, tm_ren_as_subst;
              apply tm_subst_ext; intro k; reflexivity).
        rewrite !Hsh2; reflexivity. }
      (* Out(w) = inr(pair(d, w')) and w = cons d w' *)
      assert (Hf_inr : has_type (TyProd TyTwo TyW2 :: G2)
                         (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))
                         (TySum TyOne (TyProd TyTwo TyW2)))
        by (apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G2 D2 (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
                    (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0)) _ _ Hf_inr Hp_eta) as Hinr_p.
      unfold tm_subst0 in Hinr_p; simpl in Hinr_p.
      assert (Hout_inr : muIPV_nd G2 D2
                           (FmEq (unfold_mu (FList TyTwo)) (TmOut (TmVar 1))
                                 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmFst (TmVar 0)) (TmSnd (TmVar 0))))))
        by (eapply ipv_eq_trans; [exact Heq_out | exact Hinr_p]).
      assert (Hf_in : has_type (unfold_mu (FList TyTwo) :: G2) (TmIn (FList TyTwo) (TmVar 0)) TyW2)
        by (apply T_In; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
      pose proof (ipv_eq_cong G2 D2 (unfold_mu (FList TyTwo)) TyW2 (TmIn (FList TyTwo) (TmVar 0)) _ _ Hf_in Hout_inr) as Hin_eq.
      unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
      assert (Heta : muIPV_nd G2 D2 (FmEq TyW2 (TmIn (FList TyTwo) (TmOut (TmVar 1))) (TmVar 1)))
        by (apply ND_Ax; [exact HD2 | apply (Ax_D4_Eta Intuitionistic G2 (FList TyTwo) (TmVar 1) Hw2)]).
      assert (Hw_cons : muIPV_nd G2 D2 (FmEq TyW2 (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0))) (TmVar 1)))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hin_eq | exact Heta]).
      set (f_c := iter_step_cand (FList TyTwo) TyW2 (TmVar 0)
                    (tm_ren (up_ren S) (app_W2_step (tm_shift (tm_shift v))))
                    (tm_shift (tm_shift (tm_shift b)))).
      assert (Hf_c : has_type (unfold_mu (FList TyTwo) :: G2) f_c TyW2).
      { unfold f_c; eapply has_type_iter_step_cand;
          [ reflexivity | reflexivity
          | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | rewrite tm_ren_app_W2_step; apply has_type_app_W2_step, has_type_weaken; [reflexivity | exact Hv2]
          | apply has_type_weaken; [reflexivity | exact Hb2] ]. }
      pose proof (ipv_eq_cong G2 D2 (unfold_mu (FList TyTwo)) TyW2 f_c _ _ Hf_c Hout_inr) as Hcand_c.
      unfold f_c in Hcand_c; rewrite !tm_subst0_iter_step_cand in Hcand_c; simpl tm_subst0 in Hcand_c.
      pose proof (app_W2_cand_cons_nd G2 D2 (TyProd TyW2 TyW2) (tm_shift (tm_shift b)) (tm_shift (tm_shift v))
                    (TmFst (TmVar 0)) (TmSnd (TmVar 0)) HD2 Hd Hw' Hv2 Hb2) as Hc_cons.
      set (app_w' := TmAppW2B (tm_shift (tm_shift b)) (TmSnd (TmVar 0)) (tm_shift (tm_shift v))).
      assert (Happ_ty : has_type G2 app_w' TyW2) by (eapply has_type_AppW2B; eauto).
      assert (Hcand_cons : muIPV_nd G2 D2
                             (FmEq TyW2
                               (iter_step_cand (FList TyTwo) TyW2 (TmOut (TmVar 1))
                                 (app_W2_step (tm_shift (tm_shift v))) (tm_shift (tm_shift b)))
                               (TmCons TyTwo (TmFst (TmVar 0)) app_w')))
        by (eapply ipv_eq_trans; [exact Hcand_c | exact Hc_cons]).
      assert (Hf_nW : has_type (TyW2 :: G2) (TmNorm (TmVar 0)) TyN1)
        by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
      pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 (TmNorm (TmVar 0)) _ _ Hf_nW Hcand_cons) as Hncand_1.
      unfold tm_subst0 in Hncand_1; simpl in Hncand_1.
      pose proof (norm_Cons_eq_nd G2 D2 TyTwo (TmFst (TmVar 0)) app_w' HD2 Hd Happ_ty) as Hncand_2.
      assert (Hncand_eq : muIPV_nd G2 D2
                            (FmEq TyN1
                              (TmNorm (iter_step_cand (FList TyTwo) TyW2 (TmOut (TmVar 1))
                                        (app_W2_step (tm_shift (tm_shift v))) (tm_shift (tm_shift b))))
                              (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm app_w')))))))
        by (eapply ipv_eq_trans; [exact Hncand_1 | exact Hncand_2]).
      pose proof (ipv_inst3 G2 D2 TyN1 TyN1 TyN1
                    (TmNorm (TmFst (TmVar 0)))
                    (TmNorm app_w')
                    (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v))))
                    _ HD2 (T_Norm _ _ _ Hd) (T_Norm _ _ _ Happ_ty)
                    (T_Add _ _ _ (T_Norm _ _ _ Hw') (T_Norm _ _ _ Hv2))
                    add_le_mono_l_prv) as Hmono_imp.
      simpl in Hmono_imp.
      assert (Hd_add_le : muIPV_nd G2 D2
                            (FmSub TyN1 TyN1
                              (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm app_w'))
                              (TmAdd (TmNorm (TmFst (TmVar 0)))
                                     (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v)))))))
        by (eapply ND_ImpE; [exact Hmono_imp | exact HPhi_w'_eq]).
      assert (Hsss_le : muIPV_nd G2 D2
                          (FmSub TyN1 TyN1
                            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm app_w')))))
                            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0)))
                                                           (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v)))))))))).
      { eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G2 D2 _ _ HD2
                  (has_type_Succ _ _ (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Norm _ _ _ Happ_ty))))
                  (has_type_Succ _ _ (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Add _ _ _ (T_Norm _ _ _ Hw') (T_Norm _ _ _ Hv2))))))).
        eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G2 D2 _ _ HD2
                  (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Norm _ _ _ Happ_ty)))
                  (has_type_Succ _ _ (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Add _ _ _ (T_Norm _ _ _ Hw') (T_Norm _ _ _ Hv2)))))).
        eapply (nd_iff_r _ _ _ _ _ _ (succ_cancel_nd G2 D2 _ _ HD2
                  (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Norm _ _ _ Happ_ty))
                  (T_Add _ _ _ (T_Norm _ _ _ Hd) (T_Add _ _ _ (T_Norm _ _ _ Hw') (T_Norm _ _ _ Hv2))))).
        exact Hd_add_le. }
      pose proof (ipv_inst3 G2 D2 TyN1 TyN1 TyN1
                    (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v)))
                    _ HD2 (T_Norm _ _ _ Hd) (T_Norm _ _ _ Hw') (T_Norm _ _ _ Hv2)
                    add_sss_assoc_prv) as Hsss_assoc.
      simpl in Hsss_assoc.
      pose proof (norm_Cons_eq_nd G2 D2 TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)) HD2 Hd Hw') as Hn_dw'.
      pose proof (ipv_eq_cong G2 D2 TyW2 TyN1 (TmNorm (TmVar 0)) _ _ Hf_nW Hw_cons) as Hn_wcons.
      unfold tm_subst0 in Hn_wcons; simpl in Hn_wcons.
      assert (Hsss_eq_nw : muIPV_nd G2 D2
                             (FmEq TyN1
                               (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0))) (TmNorm (TmSnd (TmVar 0)))))))
                               (TmNorm (TmVar 1))))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hn_dw' | exact Hn_wcons]).
      assert (Hf_addv : has_type (TyN1 :: G2) (TmAdd (TmVar 0) (TmNorm (tm_shift (tm_shift (tm_shift v))))) TyN1)
        by (apply T_Add; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply T_Norm; apply has_type_weaken; [reflexivity | exact Hv2]]).
      pose proof (ipv_eq_cong G2 D2 TyN1 TyN1 (TmAdd (TmVar 0) (TmNorm (tm_shift (tm_shift (tm_shift v)))))
                    _ _ Hf_addv Hsss_eq_nw) as Hadd_nw.
      assert (Hadd_nw_sub : forall z,
        tm_subst0 z (TmAdd (TmVar 0) (TmNorm (tm_shift (tm_shift (tm_shift v))))) =
        TmAdd z (TmNorm (tm_shift (tm_shift v)))).
      { intro z; unfold tm_subst0; simpl; do 2 f_equal.
        unfold tm_shift; rewrite !tm_ren_comp, tm_subst_ren, tm_ren_as_subst.
        apply tm_subst_ext; intro k; reflexivity. }
      rewrite !Hadd_nw_sub in Hadd_nw.
      assert (Hrhs_eq : muIPV_nd G2 D2
                          (FmEq TyN1
                            (TmSucc (TmSucc (TmSucc (TmAdd (TmNorm (TmFst (TmVar 0)))
                                                           (TmAdd (TmNorm (TmSnd (TmVar 0))) (TmNorm (tm_shift (tm_shift v))))))))
                            (TmAdd (TmNorm (TmVar 1)) (TmNorm (tm_shift (tm_shift v))))))
        by (eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hsss_assoc | exact Hadd_nw]).
      assert (Hsh_cand :
        fm_shift
          (FmSub TyN1 TyN1
            (TmNorm (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b))
            (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))) =
        FmSub TyN1 TyN1
          (TmNorm (iter_step_cand (FList TyTwo) TyW2 (TmOut (TmVar 1))
                    (app_W2_step (tm_shift (tm_shift v))) (tm_shift (tm_shift b))))
          (TmAdd (TmNorm (TmVar 1)) (TmNorm (tm_shift (tm_shift v))))).
      { unfold cobham_cand_out_w, fm_shift; cbn [fm_ren tm_ren].
        rewrite tm_ren_app_W2_step, tm_ren_iter_step_cand, tm_ren_app_W2_step; reflexivity. }
      rewrite Hsh_cand.
      eapply ipv_sub_eq_r; [exact Hrhs_eq |].
      eapply ipv_sub_eq_l; [apply ipv_eq_sym; exact Hncand_eq | exact Hsss_le]. }
  (* Conclude both |cand| <= |<u0, v>| and (iter = cand -> |iter| <= |w| + |v|) *)
  apply ND_AndI.
  - assert (Hw_le_u0 : muIPV_nd G1 D1 (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (tm_shift u0)))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_S5_NormMono Intuitionistic G1 TyW2 TyW2 (TmVar 0) (tm_shift u0) Hw Hu0_1)]
        | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] ]. }
    pose proof (ipv_inst3 G1 D1 TyN1 TyN1 TyN1
                  (TmNorm (TmVar 0)) (TmNorm (tm_shift u0)) (TmNorm (tm_shift v))
                  _ HD1 (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hu0_1) (T_Norm _ _ _ Hv_1)
                  add_le_mono_r_prv) as Hwv_imp.
    simpl in Hwv_imp.
    assert (Hwv_le_u0v : muIPV_nd G1 D1
                           (FmSub TyN1 TyN1
                             (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))
                             (TmAdd (TmNorm (tm_shift u0)) (TmNorm (tm_shift v)))))
      by (eapply ND_ImpE; [exact Hwv_imp | exact Hw_le_u0]).
    assert (Hu0v_le_s : muIPV_nd G1 D1
                          (FmSub TyN1 TyN1
                            (TmAdd (TmNorm (tm_shift u0)) (TmNorm (tm_shift v)))
                            (TmSucc (TmAdd (TmNorm (tm_shift u0)) (TmNorm (tm_shift v))))))
      by (apply n_sub_succ_n_nd; [exact HD1 | apply T_Add; eapply T_Norm; eauto]).
    assert (Hnb : muIPV_nd G1 D1
                    (FmEq TyN1 (TmNorm (tm_shift b))
                               (TmSucc (TmAdd (TmNorm (tm_shift u0)) (TmNorm (tm_shift v))))))
      by (unfold b; simpl tm_shift; apply ND_Ax; [exact HD1 | apply (Ax_N2_Pair Intuitionistic G1 TyW2 TyW2 (tm_shift u0) (tm_shift v) Hu0_1 Hv_1)]).
    assert (Hu0v_le_b : muIPV_nd G1 D1
                          (FmSub TyN1 TyN1
                            (TmAdd (TmNorm (tm_shift u0)) (TmNorm (tm_shift v)))
                            (TmNorm (tm_shift b))))
      by (eapply ipv_sub_eq_r; [apply ipv_eq_sym; exact Hnb | exact Hu0v_le_s]).
    assert (Hwv_le_b : muIPV_nd G1 D1
                         (FmSub TyN1 TyN1
                           (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v)))
                           (TmNorm (tm_shift b)))).
    { eapply ND_ImpE;
        [ apply ND_Ax; [exact HD1 | apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 TyN1 _ _ _
                          (T_Add _ _ _ (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hv_1))
                          (T_Add _ _ _ (T_Norm _ _ _ Hu0_1) (T_Norm _ _ _ Hv_1))
                          (T_Norm _ _ _ Hb_1))]
        | apply ND_AndI; [exact Hwv_le_u0v | exact Hu0v_le_b] ]. }
    eapply ND_ImpE;
      [ apply ND_Ax; [exact HD1 | apply (Ax_S5_Trans Intuitionistic G1 TyN1 TyN1 TyN1 _ _ _
                        (T_Norm _ _ _ Hcand_ty)
                        (T_Add _ _ _ (T_Norm _ _ _ Hw) (T_Norm _ _ _ Hv_1))
                        (T_Norm _ _ _ Hb_1))]
      | apply ND_AndI; [exact Hcand_le_wv | exact Hwv_le_b] ].
  - apply ND_ImpI; [apply WF_Eq; auto |].
    set (E := FmEq TyW2 (cobham_iter_w (FList TyTwo) TyW2 (app_W2_step v) b)
                        (cobham_cand_out_w (FList TyTwo) TyW2 (app_W2_step v) b)).
    assert (HwE : wf_fm G1 E) by (apply WF_Eq; auto).
    assert (Hf_nW : has_type (TyW2 :: G1) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]).
    pose proof (ipv_eq_cong G1 (E :: D1) TyW2 TyN1 (TmNorm (TmVar 0)) _ _
                  Hf_nW (nd_hyp0 _ _ _ _ _ Hctx1 HwE HD1)) as Hn_eq.
    unfold tm_subst0 in Hn_eq; simpl in Hn_eq.
    change (muIPV_nd G1 (E :: D1) Phi).
    unfold Phi, TmAppW2B.
    replace (app_W2_step (tm_shift v)) with (tm_ren (up_ren S) (app_W2_step v))
      by (apply tm_ren_app_W2_step).
    change (TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) (app_W2_step v)) (tm_shift b))
      with (cobham_iter_w (FList TyTwo) TyW2 (app_W2_step v) b).
    eapply ipv_sub_eq_l;
      [apply ipv_eq_sym; exact Hn_eq | apply ipv_weaken1; [exact HwE | exact Hcand_le_wv]].
Qed.

Lemma app_W2_B_nil_nd : forall G Delta u0 v,
  Forall (wf_fm G) Delta ->
  has_type G u0 TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmNil TyTwo) u0) ->
  muIPV_nd G Delta (FmEq TyW2 (TmAppW2B (TmPair u0 v) (TmNil TyTwo) v) v).
Proof.
  intros G Delta u0 v HDel Hu0 Hv Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hu0) as Hctx.
  assert (Hb : has_type G (TmPair u0 v) (TyProd TyW2 TyW2)) by (apply T_Pair; auto).
  assert (HwPhi : wf_fm (TyW2 :: G)
                    (FmSub TyN1 TyN1
                      (TmNorm (TmAppW2B (tm_shift (TmPair u0 v)) (TmVar 0) (tm_shift v)))
                      (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))).
  { apply WF_Sub;
      [ eapply T_Norm; eapply has_type_AppW2B;
          [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto | apply has_type_weaken; eauto]
      | apply T_Add;
          [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | eapply T_Norm; apply has_type_weaken; eauto] ]. }
  assert (Hinl : has_type G (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo)))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  pose proof (prop_3_7_c_cobham_unfold G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) TyW2
                u0 (app_W2_step v) (TmPair u0 v)
                (FmSub TyN1 TyN1
                  (TmNorm (TmAppW2B (tm_shift (TmPair u0 v)) (TmVar 0) (tm_shift v)))
                  (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))
                eq_refl eq_refl Hu0 (has_type_app_W2_step G v Hv) Hb HwPhi (D0_Sub _ _ _ _)
                (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) Hinl
                (app_W2_step_obligation_prv G u0 v Hu0 Hv)) as Hunf.
  assert (Heq1 : muIPV_nd G Delta
                   (FmEq TyW2 (TmAppW2B (TmPair u0 v) (TmNil TyTwo) v)
                     (iter_step_cand (FList TyTwo) TyW2
                       (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (app_W2_step v) (TmPair u0 v))))
    by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Hunf] | exact Hsub]).
  pose proof (app_W2_cand_nil_nd G Delta (TyProd TyW2 TyW2) (TmPair u0 v) v TmUnit HDel Hv Hb (T_Unit G Hctx)) as Heq2.
  eapply ipv_eq_trans; [exact Heq1 | exact Heq2].
Qed.

Lemma app_W2_B_cons_nd : forall G Delta u0 v d w,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G w TyW2 ->
  has_type G u0 TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 (TmCons TyTwo d w) u0) ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmAppW2B (TmPair u0 v) (TmCons TyTwo d w) v)
               (TmCons TyTwo d (TmAppW2B (TmPair u0 v) w v))).
Proof.
  intros G Delta u0 v d w HDel Hd Hw Hu0 Hv Hsub.
  assert (Hb : has_type G (TmPair u0 v) (TyProd TyW2 TyW2)) by (apply T_Pair; auto).
  assert (HwPhi : wf_fm (TyW2 :: G)
                    (FmSub TyN1 TyN1
                      (TmNorm (TmAppW2B (tm_shift (TmPair u0 v)) (TmVar 0) (tm_shift v)))
                      (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))).
  { apply WF_Sub;
      [ eapply T_Norm; eapply has_type_AppW2B;
          [apply T_Var; [apply wf_ctx_cons; [reflexivity | eapply has_type_wf_ctx; exact Hu0] | reflexivity] | apply has_type_weaken; auto | apply has_type_weaken; eauto]
      | apply T_Add;
          [eapply T_Norm; apply T_Var; [apply wf_ctx_cons; [reflexivity | eapply has_type_wf_ctx; exact Hu0] | reflexivity] | eapply T_Norm; apply has_type_weaken; eauto] ]. }
  assert (Hinr : has_type G (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d w)) (unfold_mu (FList TyTwo)))
    by (apply T_Inr; [reflexivity | apply T_Pair; auto]).
  pose proof (prop_3_7_c_cobham_unfold G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) TyW2
                u0 (app_W2_step v) (TmPair u0 v)
                (FmSub TyN1 TyN1
                  (TmNorm (TmAppW2B (tm_shift (TmPair u0 v)) (TmVar 0) (tm_shift v)))
                  (TmAdd (TmNorm (TmVar 0)) (TmNorm (tm_shift v))))
                eq_refl eq_refl Hu0 (has_type_app_W2_step G v Hv) Hb HwPhi (D0_Sub _ _ _ _)
                (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d w)) Hinr
                (app_W2_step_obligation_prv G u0 v Hu0 Hv)) as Hunf.
  assert (Heq1 : muIPV_nd G Delta
                   (FmEq TyW2 (TmAppW2B (TmPair u0 v) (TmCons TyTwo d w) v)
                     (iter_step_cand (FList TyTwo) TyW2
                       (TmInr TyOne (TyProd TyTwo TyW2) (TmPair d w)) (app_W2_step v) (TmPair u0 v))))
    by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Hunf] | exact Hsub]).
  pose proof (app_W2_cand_cons_nd G Delta (TyProd TyW2 TyW2) (TmPair u0 v) v d w HDel Hd Hw Hv Hb) as Heq2.
  eapply ipv_eq_trans; [exact Heq1 | exact Heq2].
Qed.

(** Two-bound agreement for [\mathsf{app}_{\mathsf{W}_2}^{\langle u_i, v \rangle}(w, v)] *)
Lemma app_W2_two_bounds_eq_nd : forall G Delta u1 u2 w v,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  has_type G u1 TyW2 ->
  has_type G u2 TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 w u1) ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 w u2) ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmAppW2B (TmPair u1 v) w v)
               (TmAppW2B (TmPair u2 v) w v)).
Proof.
  intros G Delta u1 u2 w v HDel Hw Hu1 Hu2 Hv Hsub1 Hsub2.
  pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  set (phi :=
    FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u1))
                 (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u2)))
          (FmEq TyW2
            (TmAppW2B (TmPair (tm_shift u1) (tm_shift v)) (TmVar 0) (tm_shift v))
            (TmAppW2B (TmPair (tm_shift u2) (tm_shift v)) (TmVar 0) (tm_shift v)))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi).
  { apply WF_Imp.
    - apply WF_And;
        (apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
    - apply WF_Eq;
        (eapply has_type_AppW2B;
          [ apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | apply has_type_weaken; auto
          | apply T_Pair; apply has_type_weaken; eauto ]). }
  assert (HD0phi : is_Delta0 phi)
    by (apply D0_Imp; [apply D0_And; apply D0_Sub | apply D0_Eq]).
  assert (Hind : muIPV_nd G Delta (list_ind_fm TyTwo phi))
    by (apply prv_to_ipv; [exact HDel | apply (lemma_3_8_b_list_ind G TyTwo phi eq_refl Hwphi HD0phi)]).
  assert (Hall : muIPV_nd G Delta (FmForall TyW2 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI.
    - (* Base case: x = nil *)
      assert (Hbase_eq :
        fm_subst0 (TmNil TyTwo) phi =
        FmImp (FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) u1)
                     (FmSub TyW2 TyW2 (TmNil TyTwo) u2))
              (FmEq TyW2 (TmAppW2B (TmPair u1 v) (TmNil TyTwo) v)
                         (TmAppW2B (TmPair u2 v) (TmNil TyTwo) v))).
      { unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_AppW2B; cbn [tm_subst scons].
        rewrite !tm_subst_scons_shift; reflexivity. }
      rewrite Hbase_eq.
      set (A0 := FmAnd (FmSub TyW2 TyW2 (TmNil TyTwo) u1)
                       (FmSub TyW2 TyW2 (TmNil TyTwo) u2)).
      assert (HwA0 : wf_fm G A0)
        by (apply WF_And; [apply WF_Sub; [apply has_type_Nil; auto | exact Hu1] | apply WF_Sub; [apply has_type_Nil; auto | exact Hu2]]).
      apply ND_ImpI; [exact HwA0 |].
      set (D0 := A0 :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; auto).
      assert (HA0 : muIPV_nd G D0 A0) by (apply nd_hyp0; auto).
      pose proof (app_W2_B_nil_nd G D0 u1 v HD0 Hu1 Hv (ND_AndE1 _ _ _ _ _ _ HA0)) as He1.
      pose proof (app_W2_B_nil_nd G D0 u2 v HD0 Hu2 Hv (ND_AndE2 _ _ _ _ _ _ HA0)) as He2.
      eapply ipv_eq_trans; [exact He1 | apply ipv_eq_sym; exact He2].
    - (* Step case: forall d l, phi(l) -> phi(d :: l) *)
      unfold list_ind_step_fm.
      apply ND_ForallI; [reflexivity | exact Hctx | exact HDel |].
      apply ND_ForallI; [reflexivity | apply wf_ctx_cons; auto | apply Forall_map_fm_shift; auto |].
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      assert (Hell : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hu1_2 : has_type G2 (tm_shift (tm_shift u1)) TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hu2_2 : has_type G2 (tm_shift (tm_shift u2)) TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hv_2 : has_type G2 (tm_shift (tm_shift v)) TyW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hcons : has_type G2 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
      assert (Hren_phi :
        fm_ren (up_ren S) phi =
        FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u1)))
                     (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u2))))
              (FmEq TyW2
                (TmAppW2B (TmPair (tm_shift (tm_shift u1)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v)))
                (TmAppW2B (TmPair (tm_shift (tm_shift u2)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v))))).
      { unfold phi; cbn [fm_ren]; rewrite !tm_ren_AppW2B; cbn [tm_ren up_ren].
        replace (tm_ren (up_ren S) (tm_shift u1)) with (tm_shift (tm_shift u1))
          by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        replace (tm_ren (up_ren S) (tm_shift u2)) with (tm_shift (tm_shift u2))
          by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        replace (tm_ren (up_ren S) (tm_shift v)) with (tm_shift (tm_shift v))
          by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity).
        reflexivity. }
      assert (Hsub_phi :
        fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
        FmImp (FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u1)))
                     (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u2))))
              (FmEq TyW2
                (TmAppW2B (TmPair (tm_shift (tm_shift u1)) (tm_shift (tm_shift v)))
                  (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift v)))
                (TmAppW2B (TmPair (tm_shift (tm_shift u2)) (tm_shift (tm_shift v)))
                  (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift v))))).
      { unfold phi; cbn [fm_subst]; rewrite !tm_subst_AppW2B; cbn [tm_subst scons].
        replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift u1))
          with (tm_shift (tm_shift u1))
          by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity).
        replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift u2))
          with (tm_shift (tm_shift u2))
          by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity).
        replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift v))
          with (tm_shift (tm_shift v))
          by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity).
        reflexivity. }
      rewrite Hren_phi, Hsub_phi.
      set (IHl := FmImp (FmAnd (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u1)))
                               (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u2))))
                        (FmEq TyW2
                          (TmAppW2B (TmPair (tm_shift (tm_shift u1)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v)))
                          (TmAppW2B (TmPair (tm_shift (tm_shift u2)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v))))).
      set (Ac := FmAnd (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u1)))
                       (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u2)))).
      assert (HwIHl : wf_fm G2 IHl)
        by (apply WF_Imp; [apply WF_And; apply WF_Sub; auto | apply WF_Eq; eapply has_type_AppW2B; eauto; apply T_Pair; eauto]).
      assert (HwAc : wf_fm G2 Ac)
        by (apply WF_And; apply WF_Sub; auto).
      apply ND_ImpI; [exact HwIHl |].
      apply ND_ImpI; [exact HwAc |].
      set (D2 := Ac :: IHl :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (unfold D2; constructor; [exact HwAc | constructor; [exact HwIHl | repeat (apply Forall_map_fm_shift; auto)]]).
      assert (HAc : muIPV_nd G2 D2 Ac)
        by (apply ND_Hyp; [exact Hctx2 | exact HD2 | left; reflexivity]).
      assert (Hcons1 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u1))))
        by (exact (ND_AndE1 _ _ _ _ _ _ HAc)).
      assert (Hcons2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmCons TyTwo (TmVar 1) (TmVar 0)) (tm_shift (tm_shift u2))))
        by (exact (ND_AndE2 _ _ _ _ _ _ HAc)).
      assert (Hell_cons : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (TmCons TyTwo (TmVar 1) (TmVar 0))))
        by (apply tl_sub_cons_nd; auto).
      assert (Hell1 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u1)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 TyW2 TyW2 TyW2 _ _ _ Hell Hcons Hu1_2)]
          | apply ND_AndI; [exact Hell_cons | exact Hcons1] ]. }
      assert (Hell2 : muIPV_nd G2 D2 (FmSub TyW2 TyW2 (TmVar 0) (tm_shift (tm_shift u2)))).
      { eapply ND_ImpE;
          [ apply ND_Ax; [exact HD2 | apply (Ax_S5_Trans Intuitionistic G2 TyW2 TyW2 TyW2 _ _ _ Hell Hcons Hu2_2)]
          | apply ND_AndI; [exact Hell_cons | exact Hcons2] ]. }
      assert (HIH_eq : muIPV_nd G2 D2
                         (FmEq TyW2
                           (TmAppW2B (TmPair (tm_shift (tm_shift u1)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v)))
                           (TmAppW2B (TmPair (tm_shift (tm_shift u2)) (tm_shift (tm_shift v))) (TmVar 0) (tm_shift (tm_shift v))))).
      { eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]
          | apply ND_AndI; [exact Hell1 | exact Hell2] ]. }
      pose proof (app_W2_B_cons_nd G2 D2 (tm_shift (tm_shift u1)) (tm_shift (tm_shift v)) (TmVar 1) (TmVar 0)
                    HD2 Hd Hell Hu1_2 Hv_2 Hcons1) as Hunf1.
      pose proof (app_W2_B_cons_nd G2 D2 (tm_shift (tm_shift u2)) (tm_shift (tm_shift v)) (TmVar 1) (TmVar 0)
                    HD2 Hd Hell Hu2_2 Hv_2 Hcons2) as Hunf2.
      pose proof (ipv_cons_cong_nd G2 D2 TyTwo (TmVar 1) (TmVar 1) _ _
                    (ND_EqI _ _ _ _ _ _ HD2 Hd) HIH_eq) as Hcons_eq.
      eapply ipv_eq_trans; [eapply ipv_eq_trans; [exact Hunf1 | exact Hcons_eq] | apply ipv_eq_sym; exact Hunf2]. }
  pose proof (ND_ForallE _ _ _ _ TyW2 phi w Hw Hall) as Hinst.
  assert (Hinst_eq :
    fm_subst0 w phi =
    FmImp (FmAnd (FmSub TyW2 TyW2 w u1) (FmSub TyW2 TyW2 w u2))
          (FmEq TyW2 (TmAppW2B (TmPair u1 v) w v) (TmAppW2B (TmPair u2 v) w v))).
  { unfold phi, fm_subst0; cbn [fm_subst]; rewrite !tm_subst_AppW2B; cbn [tm_subst scons].
    rewrite !tm_subst_scons_shift; reflexivity. }
  rewrite Hinst_eq in Hinst.
  eapply ND_ImpE; [exact Hinst | apply ND_AndI; [exact Hsub1 | exact Hsub2]].
Qed.

Lemma app_W2_bound_indep_nd : forall G Delta u0 w v,
  Forall (wf_fm G) Delta ->
  has_type G w TyW2 ->
  has_type G u0 TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 w u0) ->
  muIPV_nd G Delta (FmEq TyW2 (TmAppW2B (TmPair u0 v) w v) (TmAppW2 w v)).
Proof.
  intros G Delta u0 w v HDel Hw Hu0 Hv Hsub.
  unfold TmAppW2.
  eapply app_W2_two_bounds_eq_nd;
    [exact HDel | exact Hw | exact Hu0 | exact Hw | exact Hv | exact Hsub | apply sub_refl_nd; auto].
Qed.

Lemma app_W2_nil_nd : forall G Delta v,
  Forall (wf_fm G) Delta ->
  has_type G v TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (TmAppW2 (TmNil TyTwo) v) v).
Proof.
  intros G Delta v HDel Hv.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  unfold TmAppW2.
  apply app_W2_B_nil_nd; [exact HDel | exact Hnil | exact Hv | apply sub_refl_nd; auto].
Qed.

Lemma app_W2_cons_nd : forall G Delta d w v,
  Forall (wf_fm G) Delta ->
  has_type G d TyTwo ->
  has_type G w TyW2 ->
  has_type G v TyW2 ->
  muIPV_nd G Delta
    (FmEq TyW2 (TmAppW2 (TmCons TyTwo d w) v)
               (TmCons TyTwo d (TmAppW2 w v))).
Proof.
  intros G Delta d w v HDel Hd Hw Hv.
  assert (Hcons : has_type G (TmCons TyTwo d w) TyW2) by (apply has_type_Cons; auto).
  pose proof (app_W2_B_cons_nd G Delta (TmCons TyTwo d w) v d w
                HDel Hd Hw Hcons Hv (sub_refl_nd TyW2 G Delta _ eq_refl HDel Hcons)) as Hunf.
  pose proof (app_W2_bound_indep_nd G Delta (TmCons TyTwo d w) w v
                HDel Hw Hcons Hv (tl_sub_cons_nd G Delta TyTwo d w HDel Hd Hw)) as Hindep.
  pose proof (ipv_cons_cong_nd G Delta TyTwo d d _ _
                (ND_EqI _ _ _ _ _ _ HDel Hd) Hindep) as Hcons_eq.
  unfold TmAppW2 at 1.
  eapply ipv_eq_trans; [exact Hunf | exact Hcons_eq].
Qed.

Theorem app_W2_nil_prv :
  muIPV_prv []
    (FmForall TyW2
      (FmEq TyW2 (TmAppW2 (TmNil TyTwo) (TmVar 0)) (TmVar 0))).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply app_W2_nil_nd; [constructor | apply T_Var; reflexivity].
Qed.

Theorem app_W2_cons_prv :
  muIPV_prv []
    (FmForall TyTwo
      (FmForall TyW2
        (FmForall TyW2
          (FmEq TyW2
            (TmAppW2 (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0))
            (TmCons TyTwo (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 0))))))).
Proof.
  apply ipv_to_prv.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply app_W2_cons_nd; [constructor | apply T_Var; reflexivity | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.
(** ** Part 6: Proposition 3.9 — Sharpness of the [\Delta^{\sqsubset}_0] Restriction on Induction *)

Definition TyLW2 : ty := TyList TyW2.
Definition TmBit0 : tm := TmInl TyOne TyOne TmUnit.
Definition TmWord1 : tm := TmCons TyTwo TmBit0 (TmNil TyTwo).

Lemma has_type_Bit0 : forall G,
  wf_ctx G = true ->
  has_type G TmBit0 TyTwo.
Proof.
  intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Lemma has_type_Word1 : forall G,
  wf_ctx G = true ->
  has_type G TmWord1 TyW2.
Proof.
  intros G Hctx; apply has_type_Cons; [apply has_type_Bit0; exact Hctx | apply has_type_Nil; auto].
Qed.

Lemma tm_ren_Word1 : forall r, tm_ren r TmWord1 = TmWord1.
Proof. intro r; reflexivity. Qed.

Lemma tm_subst_Word1 : forall sub, tm_subst sub TmWord1 = TmWord1.
Proof. intro sub; reflexivity. Qed.

Lemma ipv_bexists_sub_intro : forall G Delta sigma tau s t phi,
  wf_fm (sigma :: G) phi ->
  has_type G s sigma ->
  has_type G t tau ->
  muIPV_nd G Delta (FmSub sigma tau s t) ->
  muIPV_nd G Delta (fm_subst0 s phi) ->
  muIPV_nd G Delta (FmBExistsSub sigma tau t phi).
Proof.
  intros G Delta sigma tau s t phi Hwphi Hs Ht Hsub Hphi.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  pose proof (has_type_closed _ _ _ Hs) as Hsig.
  apply ND_ExistsI with (t := s).
  - apply WF_And;
      [ apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]
      | exact Hwphi ].
  - exact Hs.
  - unfold fm_subst0 at 1; cbn [fm_subst]; rewrite tm_subst_scons_shift; cbn [tm_subst scons].
    apply ND_AndI; [exact Hsub | exact Hphi].
Qed.

Lemma ipv_app_W2_cong_nd : forall G Delta u1 u2 v1 v2,
  muIPV_nd G Delta (FmEq TyW2 u1 u2) ->
  muIPV_nd G Delta (FmEq TyW2 v1 v2) ->
  muIPV_nd G Delta (FmEq TyW2 (TmAppW2 u1 v1) (TmAppW2 u2 v2)).
Proof.
  intros G Delta u1 u2 v1 v2 Hu Hv.
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hu) as [Hctx [_ Hwfu]].
  destruct (nd_wf _ _ _ _ _ (muPV_axiom_wf Intuitionistic) Hv) as [_ [_ Hwfv]].
  inversion Hwfu; inversion Hwfv; subst.
  assert (Hf1 : has_type (TyW2 :: G) (TmAppW2 (TmVar 0) (tm_shift v1)) TyW2)
    by (apply has_type_AppW2; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
  pose proof (ipv_eq_cong G Delta TyW2 TyW2 (TmAppW2 (TmVar 0) (tm_shift v1)) u1 u2 Hf1 Hu) as Hc1.
  assert (He1 : forall x, tm_subst0 x (TmAppW2 (TmVar 0) (tm_shift v1)) = TmAppW2 x v1)
    by (intro x; unfold tm_subst0; rewrite tm_subst_AppW2; cbn [tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
  rewrite !He1 in Hc1.
  assert (Hf2 : has_type (TyW2 :: G) (TmAppW2 (tm_shift u2) (TmVar 0)) TyW2)
    by (apply has_type_AppW2; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]).
  pose proof (ipv_eq_cong G Delta TyW2 TyW2 (TmAppW2 (tm_shift u2) (TmVar 0)) v1 v2 Hf2 Hv) as Hc2.
  assert (He2 : forall y, tm_subst0 y (TmAppW2 (tm_shift u2) (TmVar 0)) = TmAppW2 u2 y)
    by (intro y; unfold tm_subst0; rewrite tm_subst_AppW2; cbn [tm_subst scons]; rewrite tm_subst_scons_shift; reflexivity).
  rewrite !He2 in Hc2.
  eapply ipv_eq_trans; [exact Hc1 | exact Hc2].
Qed.

(** *** Spine Substructure Characterization on [(\mathsf{W}_2)^*] inside [\mu\mathsf{IPV}] *)

Lemma not_sub_sigma_TyOne_nd : forall G Delta sigma x u,
  sigma <> TyOne ->
  Forall (wf_fm G) Delta ->
  has_type G x sigma ->
  has_type G u TyOne ->
  muIPV_nd G Delta (FmNot (FmSub sigma TyOne x u)).
Proof.
  intros G Delta sigma x u Hneq HDel Hx Hu.
  pose proof (has_type_wf_ctx _ _ _ Hx) as Hctx.
  apply nd_not_intro; [apply WF_Sub; auto |].
  set (D1 := FmSub sigma TyOne x u :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
  assert (Hu_eq : muIPV_nd G D1 (FmEq TyOne u TmUnit))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D1_One Intuitionistic G u Hu)]).
  assert (Hx_unit : muIPV_nd G D1 (FmSub sigma TyOne x TmUnit))
    by (eapply ipv_sub_eq_r; [exact Hu_eq | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]]).
  assert (HS1 : muIPV_nd G D1
                  (FmIff (FmSub sigma TyOne x TmUnit)
                         (FmGuardEq sigma TyOne (FmEq sigma x TmUnit))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_S1 Intuitionistic G sigma x Hx)]).
  rewrite FmGuardEq_diff in HS1 by exact Hneq.
  eapply (nd_iff_l _ _ _ _ _ _ HS1); exact Hx_unit.
Qed.

Lemma not_sub_LW2_TyTwo_nd : forall G Delta s d,
  Forall (wf_fm G) Delta ->
  has_type G s TyLW2 ->
  has_type G d TyTwo ->
  muIPV_nd G Delta (FmNot (FmSub TyLW2 TyTwo s d)).
Proof.
  intros G Delta s d HDel Hs Hd.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  apply nd_not_intro; [apply WF_Sub; auto |].
  set (D1 := FmSub TyLW2 TyTwo s d :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
  assert (Hexh : muIPV_nd G D1
                   (FmOr
                     (FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))))
                     (FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_D3_Exhaust Intuitionistic G TyOne TyOne d Hd)]).
  eapply ND_OrE; [exact Hexh | |].
  - set (ExL := FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0)))).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExL :: D1) TyOne TyTwo d
              (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0)))
              FmBot);
      [ apply WF_Bot; exact Hctx | exact Hd
      | apply nd_hyp0; [exact Hctx | eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]] | exact HD1] |].
    set (G2 := TyOne :: G).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    set (D2 := FmSub TyOne TyTwo (TmVar 0) (tm_shift d)
               :: FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))
               :: map fm_shift (ExL :: D1)).
    assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hs2 : has_type G2 (tm_shift s) TyLW2) by (apply has_type_weaken; auto).
    assert (Hd2 : has_type G2 (tm_shift d) TyTwo) by (apply has_type_weaken; auto).
    assert (HD2 : Forall (wf_fm G2) D2).
    { unfold D2; constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hd2 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]] | exact HD1]]]]. }
    assert (Hs_d : muIPV_nd G2 D2 (FmSub TyLW2 TyTwo (tm_shift s) (tm_shift d)))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
    assert (Hd_inl : muIPV_nd G2 D2 (FmEq TyTwo (tm_shift d) (TmInl TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
    assert (Hs_inl : muIPV_nd G2 D2 (FmSub TyLW2 TyTwo (tm_shift s) (TmInl TyOne TyOne (TmVar 0))))
      by (eapply ipv_sub_eq_r; [exact Hd_inl | exact Hs_d]).
    assert (HS3 : muIPV_nd G2 D2
                    (FmIff (FmSub TyLW2 TyTwo (tm_shift s) (TmInl TyOne TyOne (TmVar 0)))
                           (FmOr (FmGuardEq TyLW2 TyTwo (FmEq TyLW2 (tm_shift s) (TmInl TyOne TyOne (TmVar 0))))
                                 (FmSub TyLW2 TyOne (tm_shift s) (TmVar 0)))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_S3_L Intuitionistic G2 TyLW2 TyOne TyOne (tm_shift s) (TmVar 0) eq_refl Hs2 Hu0)]).
    rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
    pose proof (nd_iff_l _ _ _ _ _ _ HS3 Hs_inl) as Hor.
    eapply ND_OrE; [exact Hor | apply nd_hyp0; [exact Hctx2 | apply WF_Bot; exact Hctx2 | exact HD2] |].
    eapply nd_not_elim;
      [ apply not_sub_sigma_TyOne_nd with (sigma := TyLW2) (x := tm_shift s) (u := TmVar 0);
          [intro Heq; vm_compute in Heq; discriminate | constructor; [apply WF_Sub; auto | exact HD2] | exact Hs2 | exact Hu0]
      | apply nd_hyp0; [exact Hctx2 | apply WF_Sub; auto | exact HD2] ].
  - set (ExR := FmBExistsSub TyOne TyTwo d (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0)))).
    eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
              G (ExR :: D1) TyOne TyTwo d
              (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0)))
              FmBot);
      [ apply WF_Bot; exact Hctx | exact Hd
      | apply nd_hyp0; [exact Hctx | eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]] | exact HD1] |].
    set (G2 := TyOne :: G).
    assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    set (D2 := FmSub TyOne TyTwo (TmVar 0) (tm_shift d)
               :: FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))
               :: map fm_shift (ExR :: D1)).
    assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hs2 : has_type G2 (tm_shift s) TyLW2) by (apply has_type_weaken; auto).
    assert (Hd2 : has_type G2 (tm_shift d) TyTwo) by (apply has_type_weaken; auto).
    assert (HD2 : Forall (wf_fm G2) D2).
    { unfold D2; constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hd2 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hd | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]] | exact HD1]]]]. }
    assert (Hs_d : muIPV_nd G2 D2 (FmSub TyLW2 TyTwo (tm_shift s) (tm_shift d)))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
    assert (Hd_inr : muIPV_nd G2 D2 (FmEq TyTwo (tm_shift d) (TmInr TyOne TyOne (TmVar 0))))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
    assert (Hs_inr : muIPV_nd G2 D2 (FmSub TyLW2 TyTwo (tm_shift s) (TmInr TyOne TyOne (TmVar 0))))
      by (eapply ipv_sub_eq_r; [exact Hd_inr | exact Hs_d]).
    assert (HS3 : muIPV_nd G2 D2
                    (FmIff (FmSub TyLW2 TyTwo (tm_shift s) (TmInr TyOne TyOne (TmVar 0)))
                           (FmOr (FmGuardEq TyLW2 TyTwo (FmEq TyLW2 (tm_shift s) (TmInr TyOne TyOne (TmVar 0))))
                                 (FmSub TyLW2 TyOne (tm_shift s) (TmVar 0)))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_S3_R Intuitionistic G2 TyLW2 TyOne TyOne (tm_shift s) (TmVar 0) eq_refl Hs2 Hu0)]).
    rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
    pose proof (nd_iff_l _ _ _ _ _ _ HS3 Hs_inr) as Hor.
    eapply ND_OrE; [exact Hor | apply nd_hyp0; [exact Hctx2 | apply WF_Bot; exact Hctx2 | exact HD2] |].
    eapply nd_not_elim;
      [ apply not_sub_sigma_TyOne_nd with (sigma := TyLW2) (x := tm_shift s) (u := TmVar 0);
          [intro Heq; vm_compute in Heq; discriminate | constructor; [apply WF_Sub; auto | exact HD2] | exact Hs2 | exact Hu0]
      | apply nd_hyp0; [exact Hctx2 | apply WF_Sub; auto | exact HD2] ].
Qed.

(** No list of words [s : (\mathsf{W}_2)^*] can be a substructure of a single word [y : \mathsf{W}_2] *)
Lemma not_sub_LW2_W2_nd : forall G Delta s y,
  Forall (wf_fm G) Delta ->
  has_type G s TyLW2 ->
  has_type G y TyW2 ->
  muIPV_nd G Delta (FmNot (FmSub TyLW2 TyW2 s y)).
Proof.
  intros G Delta s y HDel Hs Hy.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  set (phi := FmNot (FmSub TyLW2 TyW2 (tm_shift s) (TmVar 0))).
  assert (Hwphi : wf_fm (TyW2 :: G) phi)
    by (apply WF_Imp; [apply WF_Sub; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] | apply WF_Bot, wf_ctx_cons; auto]).
  assert (HD0phi : is_Delta0 phi) by (apply D0_Imp; [apply D0_Sub | apply D0_Bot]).
  assert (Hind : muIPV_nd G Delta (list_ind_fm TyTwo phi))
    by (apply prv_to_ipv; [exact HDel | apply (lemma_3_8_b_list_ind G TyTwo phi eq_refl Hwphi HD0phi)]).
  assert (Hall : muIPV_nd G Delta (FmForall TyW2 phi)).
  { eapply ND_ImpE; [exact Hind |].
    apply ND_AndI.
    - (* Base: ~(s <= nil) *)
      assert (Hb_eq : fm_subst0 (TmNil TyTwo) phi = FmNot (FmSub TyLW2 TyW2 s (TmNil TyTwo)))
        by (unfold phi, fm_subst0; cbn [fm_subst FmNot]; rewrite tm_subst_scons_shift; reflexivity).
      rewrite Hb_eq.
      apply nd_not_intro; [apply WF_Sub; [exact Hs | apply has_type_Nil; auto] |].
      set (D0 := FmSub TyLW2 TyW2 s (TmNil TyTwo) :: Delta).
      assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply WF_Sub; [exact Hs | apply has_type_Nil; auto] | exact HDel]).
      assert (Hinl : has_type G (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) (unfold_mu (FList TyTwo)))
        by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
      assert (HS4 : muIPV_nd G D0
                      (FmIff (FmSub TyLW2 TyW2 s (TmNil TyTwo))
                             (FmOr (FmGuardEq TyLW2 TyW2 (FmEq TyLW2 s (TmNil TyTwo)))
                                   (FmSub TyLW2 (unfold_mu (FList TyTwo)) s (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))))
        by (apply ND_Ax; [exact HD0 | apply (Ax_S4 Intuitionistic G TyLW2 (FList TyTwo) s _ eq_refl Hs Hinl)]).
      rewrite FmGuardEq_diff in HS4 by (intro Heq; vm_compute in Heq; discriminate).
      pose proof (nd_iff_l _ _ _ _ _ _ HS4 (ND_Hyp _ _ _ _ _ Hctx HD0 (or_introl eq_refl))) as Hor1.
      eapply ND_OrE; [exact Hor1 | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | exact HD0] |].
      set (D0' := FmSub TyLW2 (unfold_mu (FList TyTwo)) s (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) :: D0).
      assert (HD0' : Forall (wf_fm G) D0') by (constructor; [apply WF_Sub; auto | exact HD0]).
      assert (HS3 : muIPV_nd G D0'
                      (FmIff (FmSub TyLW2 (TySum TyOne (TyProd TyTwo TyW2)) s (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))
                             (FmOr (FmGuardEq TyLW2 (TySum TyOne (TyProd TyTwo TyW2))
                                     (FmEq TyLW2 s (TmInl TyOne (TyProd TyTwo TyW2) TmUnit)))
                                   (FmSub TyLW2 TyOne s TmUnit))))
        by (apply ND_Ax; [exact HD0' | apply (Ax_S3_L Intuitionistic G TyLW2 TyOne (TyProd TyTwo TyW2) s TmUnit eq_refl Hs (T_Unit G Hctx))]).
      rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
      pose proof (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp _ _ _ _ _ Hctx HD0' (or_introl eq_refl))) as Hor2.
      eapply ND_OrE; [exact Hor2 | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | exact HD0'] |].
      eapply nd_not_elim;
        [ apply not_sub_sigma_TyOne_nd with (sigma := TyLW2) (x := s) (u := TmUnit);
            [intro Heq; vm_compute in Heq; discriminate | constructor; [apply WF_Sub; [exact Hs | apply T_Unit; exact Hctx] | exact HD0'] | exact Hs | apply T_Unit; exact Hctx]
        | apply nd_hyp0; [exact Hctx | apply WF_Sub; [exact Hs | apply T_Unit; exact Hctx] | exact HD0'] ].
    - (* Step: forall d l, ~(s <= l) -> ~(s <= d :: l) *)
      unfold list_ind_step_fm.
      apply ND_ForallI; [reflexivity | exact Hctx | exact HDel |].
      apply ND_ForallI; [reflexivity | apply wf_ctx_cons; auto | apply Forall_map_fm_shift; auto |].
      set (G2 := TyW2 :: TyTwo :: G).
      assert (Hctx2 : wf_ctx G2 = true) by (repeat (apply wf_ctx_cons; auto)).
      assert (Hell : has_type G2 (TmVar 0) TyW2) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hd : has_type G2 (TmVar 1) TyTwo) by (apply T_Var; [exact Hctx2 | reflexivity]).
      assert (Hs2 : has_type G2 (tm_shift (tm_shift s)) TyLW2) by (repeat (apply has_type_weaken; auto)).
      assert (Hren_phi : fm_ren (up_ren S) phi = FmNot (FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmVar 0)))
        by (unfold phi; cbn [fm_ren FmNot tm_ren]; replace (tm_ren (up_ren S) (tm_shift s)) with (tm_shift (tm_shift s)) by (unfold tm_shift; rewrite !tm_ren_comp; reflexivity); reflexivity).
      assert (Hsub_phi : fm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi =
                         FmNot (FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmCons TyTwo (TmVar 1) (TmVar 0))))
        by (unfold phi; cbn [fm_subst FmNot tm_subst scons]; replace (tm_subst (scons (TmCons TyTwo (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) (tm_shift s)) with (tm_shift (tm_shift s)) by (unfold tm_shift; rewrite tm_ren_comp, tm_subst_ren, tm_ren_as_subst; reflexivity); reflexivity).
      rewrite Hren_phi, Hsub_phi.
      set (IHl := FmNot (FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmVar 0))).
      assert (HwIHl : wf_fm G2 IHl) by (apply WF_Imp; [apply WF_Sub; auto | apply WF_Bot; exact Hctx2]).
      apply ND_ImpI; [exact HwIHl |].
      apply nd_not_intro; [apply WF_Sub; [exact Hs2 | apply has_type_Cons; auto] |].
      set (D2 := FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmCons TyTwo (TmVar 1) (TmVar 0))
                 :: IHl :: map fm_shift (map fm_shift Delta)).
      assert (HD2 : Forall (wf_fm G2) D2)
        by (unfold D2; constructor; [apply WF_Sub; [exact Hs2 | apply has_type_Cons; auto] | constructor; [exact HwIHl | repeat (apply Forall_map_fm_shift; auto)]]).
      assert (Hp : has_type G2 (TmPair (TmVar 1) (TmVar 0)) (TyProd TyTwo TyW2)) by (apply T_Pair; auto).
      assert (Hinr : has_type G2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) (unfold_mu (FList TyTwo)))
        by (apply T_Inr; [reflexivity | exact Hp]).
      assert (HS4 : muIPV_nd G2 D2
                      (FmIff (FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmCons TyTwo (TmVar 1) (TmVar 0)))
                             (FmOr (FmGuardEq TyLW2 TyW2 (FmEq TyLW2 (tm_shift (tm_shift s)) (TmCons TyTwo (TmVar 1) (TmVar 0))))
                                   (FmSub TyLW2 (unfold_mu (FList TyTwo)) (tm_shift (tm_shift s))
                                          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0)))))))
        by (apply ND_Ax; [exact HD2 | apply (Ax_S4 Intuitionistic G2 TyLW2 (FList TyTwo) _ _ eq_refl Hs2 Hinr)]).
      rewrite FmGuardEq_diff in HS4 by (intro Heq; vm_compute in Heq; discriminate).
      pose proof (nd_iff_l _ _ _ _ _ _ HS4 (ND_Hyp _ _ _ _ _ Hctx2 HD2 (or_introl eq_refl))) as Hor1.
      eapply ND_OrE; [exact Hor1 | apply nd_hyp0; [exact Hctx2 | apply WF_Bot; exact Hctx2 | exact HD2] |].
      set (D3 := FmSub TyLW2 (unfold_mu (FList TyTwo)) (tm_shift (tm_shift s))
                   (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))) :: D2).
      assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; auto | exact HD2]).
      assert (HS3 : muIPV_nd G2 D3
                      (FmIff (FmSub TyLW2 (TySum TyOne (TyProd TyTwo TyW2)) (tm_shift (tm_shift s))
                                    (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0))))
                             (FmOr (FmGuardEq TyLW2 (TySum TyOne (TyProd TyTwo TyW2))
                                     (FmEq TyLW2 (tm_shift (tm_shift s))
                                           (TmInr TyOne (TyProd TyTwo TyW2) (TmPair (TmVar 1) (TmVar 0)))))
                                   (FmSub TyLW2 (TyProd TyTwo TyW2) (tm_shift (tm_shift s))
                                          (TmPair (TmVar 1) (TmVar 0))))))
        by (apply ND_Ax; [exact HD3 | apply (Ax_S3_R Intuitionistic G2 TyLW2 TyOne (TyProd TyTwo TyW2) _ _ eq_refl Hs2 Hp)]).
      rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
      pose proof (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp _ _ _ _ _ Hctx2 HD3 (or_introl eq_refl))) as Hor2.
      eapply ND_OrE; [exact Hor2 | apply nd_hyp0; [exact Hctx2 | apply WF_Bot; exact Hctx2 | exact HD3] |].
      set (D4 := FmSub TyLW2 (TyProd TyTwo TyW2) (tm_shift (tm_shift s)) (TmPair (TmVar 1) (TmVar 0)) :: D3).
      assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Sub; auto | exact HD3]).
      assert (HS2 : muIPV_nd G2 D4
                      (FmIff (FmSub TyLW2 (TyProd TyTwo TyW2) (tm_shift (tm_shift s)) (TmPair (TmVar 1) (TmVar 0)))
                             (FmOr (FmOr (FmGuardEq TyLW2 (TyProd TyTwo TyW2)
                                           (FmEq TyLW2 (tm_shift (tm_shift s)) (TmPair (TmVar 1) (TmVar 0))))
                                         (FmSub TyLW2 TyTwo (tm_shift (tm_shift s)) (TmVar 1)))
                                   (FmSub TyLW2 TyW2 (tm_shift (tm_shift s)) (TmVar 0)))))
        by (apply ND_Ax; [exact HD4 | apply (Ax_S2 Intuitionistic G2 TyLW2 TyTwo TyW2 _ _ _ Hs2 Hd Hell)]).
      rewrite FmGuardEq_diff in HS2 by (intro Heq; vm_compute in Heq; discriminate).
      pose proof (nd_iff_l _ _ _ _ _ _ HS2 (ND_Hyp _ _ _ _ _ Hctx2 HD4 (or_introl eq_refl))) as Hor3.
      eapply ND_OrE; [exact Hor3 | |].
      + set (L1 := FmOr FmBot (FmSub TyLW2 TyTwo (tm_shift (tm_shift s)) (TmVar 1))).
        assert (HwL1 : wf_fm G2 L1) by (apply WF_Or; [apply WF_Bot; exact Hctx2 | apply WF_Sub; auto]).
        eapply ND_OrE; [apply nd_hyp0; [exact Hctx2 | exact HwL1 | exact HD4] | apply nd_hyp0; [exact Hctx2 | apply WF_Bot; exact Hctx2 | constructor; [exact HwL1 | exact HD4]] |].
        eapply nd_not_elim;
          [ apply not_sub_LW2_TyTwo_nd with (s := tm_shift (tm_shift s)) (d := TmVar 1);
              [constructor; [apply WF_Sub; auto | constructor; [exact HwL1 | exact HD4]] | exact Hs2 | exact Hd]
          | apply nd_hyp0; [exact Hctx2 | apply WF_Sub; auto | constructor; [exact HwL1 | exact HD4]] ].
      + eapply nd_not_elim;
          [ apply ND_Hyp; [exact Hctx2 | constructor; [apply WF_Sub; auto | exact HD4] | right; right; right; right; left; reflexivity]
          | apply nd_hyp0; [exact Hctx2 | apply WF_Sub; auto | exact HD4] ]. }
  pose proof (ND_ForallE _ _ _ _ TyW2 phi y Hy Hall) as Hinst.
  replace (fm_subst0 y phi) with (FmNot (FmSub TyLW2 TyW2 s y)) in Hinst; [exact Hinst |].
  symmetry; unfold phi, fm_subst0; cbn [fm_subst FmNot]; rewrite tm_subst_scons_shift; reflexivity.
Qed.

(** [s \sqsubseteq_{L, L} \varepsilon_L \to s =_L \varepsilon_L] *)
Lemma sub_LW2_nil_nd : forall G Delta s,
  Forall (wf_fm G) Delta ->
  has_type G s TyLW2 ->
  muIPV_nd G Delta (FmSub TyLW2 TyLW2 s (TmNil TyW2)) ->
  muIPV_nd G Delta (FmEq TyLW2 s (TmNil TyW2)).
Proof.
  intros G Delta s HDel Hs Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hinl : has_type G (TmInl TyOne (TyProd TyW2 TyLW2) TmUnit) (unfold_mu (FList TyW2)))
    by (apply T_Inl; [reflexivity | apply T_Unit; exact Hctx]).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub TyLW2 TyLW2 s (TmNil TyW2))
                         (FmOr (FmGuardEq TyLW2 TyLW2 (FmEq TyLW2 s (TmNil TyW2)))
                               (FmSub TyLW2 (unfold_mu (FList TyW2)) s (TmInl TyOne (TyProd TyW2 TyLW2) TmUnit)))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G TyLW2 (FList TyW2) s _ eq_refl Hs Hinl)]).
  rewrite FmGuardEq_same in HS4.
  pose proof (nd_iff_l _ _ _ _ _ _ HS4 Hsub) as Hor1.
  eapply ND_OrE;
    [ exact Hor1
    | apply nd_hyp0; [exact Hctx | apply WF_Eq; [exact Hs | apply has_type_Nil; auto] | exact HDel] |].
  set (D1 := FmSub TyLW2 (unfold_mu (FList TyW2)) s (TmInl TyOne (TyProd TyW2 TyLW2) TmUnit) :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
  assert (HS3 : muIPV_nd G D1
                  (FmIff (FmSub TyLW2 (TySum TyOne (TyProd TyW2 TyLW2)) s (TmInl TyOne (TyProd TyW2 TyLW2) TmUnit))
                         (FmOr (FmGuardEq TyLW2 (TySum TyOne (TyProd TyW2 TyLW2))
                                 (FmEq TyLW2 s (TmInl TyOne (TyProd TyW2 TyLW2) TmUnit)))
                               (FmSub TyLW2 TyOne s TmUnit))))
    by (apply ND_Ax; [exact HD1 | apply (Ax_S3_L Intuitionistic G TyLW2 TyOne (TyProd TyW2 TyLW2) s TmUnit eq_refl Hs (T_Unit G Hctx))]).
  rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
  pose proof (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hor2.
  apply ND_BotE; [apply WF_Eq; [exact Hs | apply has_type_Nil; auto] |].
  eapply ND_OrE; [exact Hor2 | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | exact HD1] |].
  eapply nd_not_elim;
    [ apply not_sub_sigma_TyOne_nd with (sigma := TyLW2) (x := s) (u := TmUnit);
        [intro Heq; vm_compute in Heq; discriminate | constructor; [apply WF_Sub; [exact Hs | apply T_Unit; exact Hctx] | exact HD1] | exact Hs | apply T_Unit; exact Hctx]
    | apply nd_hyp0; [exact Hctx | apply WF_Sub; [exact Hs | apply T_Unit; exact Hctx] | exact HD1] ].
Qed.

(** [s \sqsubseteq_{L, L} (y :: T') \to (s =_L (y :: T') \lor s \sqsubseteq_{L, L} T')] *)
Lemma sub_LW2_cons_elim_nd : forall G Delta s y t',
  Forall (wf_fm G) Delta ->
  has_type G s TyLW2 ->
  has_type G y TyW2 ->
  has_type G t' TyLW2 ->
  muIPV_nd G Delta (FmSub TyLW2 TyLW2 s (TmCons TyW2 y t')) ->
  muIPV_nd G Delta (FmOr (FmEq TyLW2 s (TmCons TyW2 y t'))
                         (FmSub TyLW2 TyLW2 s t')).
Proof.
  intros G Delta s y t' HDel Hs Hy Ht' Hsub.
  pose proof (has_type_wf_ctx _ _ _ Hs) as Hctx.
  assert (Hcons : has_type G (TmCons TyW2 y t') TyLW2) by (apply has_type_Cons; auto).
  assert (HwGoal : wf_fm G (FmOr (FmEq TyLW2 s (TmCons TyW2 y t')) (FmSub TyLW2 TyLW2 s t')))
    by (apply WF_Or; [apply WF_Eq; auto | apply WF_Sub; auto]).
  assert (Hp : has_type G (TmPair y t') (TyProd TyW2 TyLW2)) by (apply T_Pair; auto).
  assert (Hinr : has_type G (TmInr TyOne (TyProd TyW2 TyLW2) (TmPair y t')) (unfold_mu (FList TyW2)))
    by (apply T_Inr; [reflexivity | exact Hp]).
  assert (HS4 : muIPV_nd G Delta
                  (FmIff (FmSub TyLW2 TyLW2 s (TmCons TyW2 y t'))
                         (FmOr (FmGuardEq TyLW2 TyLW2 (FmEq TyLW2 s (TmCons TyW2 y t')))
                               (FmSub TyLW2 (unfold_mu (FList TyW2)) s (TmInr TyOne (TyProd TyW2 TyLW2) (TmPair y t'))))))
    by (apply ND_Ax; [exact HDel | apply (Ax_S4 Intuitionistic G TyLW2 (FList TyW2) s _ eq_refl Hs Hinr)]).
  rewrite FmGuardEq_same in HS4.
  pose proof (nd_iff_l _ _ _ _ _ _ HS4 Hsub) as Hor1.
  eapply ND_OrE; [exact Hor1 | |].
  - apply ND_OrI1; [apply WF_Sub; auto | apply nd_hyp0; [exact Hctx | apply WF_Eq; auto | exact HDel]].
  - set (D1 := FmSub TyLW2 (unfold_mu (FList TyW2)) s (TmInr TyOne (TyProd TyW2 TyLW2) (TmPair y t')) :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
    assert (HS3 : muIPV_nd G D1
                    (FmIff (FmSub TyLW2 (TySum TyOne (TyProd TyW2 TyLW2)) s (TmInr TyOne (TyProd TyW2 TyLW2) (TmPair y t')))
                           (FmOr (FmGuardEq TyLW2 (TySum TyOne (TyProd TyW2 TyLW2))
                                   (FmEq TyLW2 s (TmInr TyOne (TyProd TyW2 TyLW2) (TmPair y t'))))
                                 (FmSub TyLW2 (TyProd TyW2 TyLW2) s (TmPair y t')))))
      by (apply ND_Ax; [exact HD1 | apply (Ax_S3_R Intuitionistic G TyLW2 TyOne (TyProd TyW2 TyLW2) s _ eq_refl Hs Hp)]).
    rewrite FmGuardEq_diff in HS3 by (intro Heq; vm_compute in Heq; discriminate).
    pose proof (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp _ _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hor2.
    eapply ND_OrE;
      [ exact Hor2
      | apply ND_BotE; [exact HwGoal | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | exact HD1]] |].
    set (D2 := FmSub TyLW2 (TyProd TyW2 TyLW2) s (TmPair y t') :: D1).
    assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Sub; auto | exact HD1]).
    assert (HS2 : muIPV_nd G D2
                    (FmIff (FmSub TyLW2 (TyProd TyW2 TyLW2) s (TmPair y t'))
                           (FmOr (FmOr (FmGuardEq TyLW2 (TyProd TyW2 TyLW2) (FmEq TyLW2 s (TmPair y t')))
                                       (FmSub TyLW2 TyW2 s y))
                                 (FmSub TyLW2 TyLW2 s t'))))
      by (apply ND_Ax; [exact HD2 | apply (Ax_S2 Intuitionistic G TyLW2 TyW2 TyLW2 s y t' Hs Hy Ht')]).
    rewrite FmGuardEq_diff in HS2 by (intro Heq; vm_compute in Heq; discriminate).
    pose proof (nd_iff_l _ _ _ _ _ _ HS2 (ND_Hyp _ _ _ _ _ Hctx HD2 (or_introl eq_refl))) as Hor3.
    eapply ND_OrE; [exact Hor3 | |].
    + apply ND_BotE; [exact HwGoal |].
      set (L1 := FmOr FmBot (FmSub TyLW2 TyW2 s y)).
      assert (HwL1 : wf_fm G L1) by (apply WF_Or; [apply WF_Bot; exact Hctx | apply WF_Sub; auto]).
      eapply ND_OrE;
        [ apply nd_hyp0; [exact Hctx | exact HwL1 | exact HD2]
        | apply nd_hyp0; [exact Hctx | apply WF_Bot; exact Hctx | constructor; [exact HwL1 | exact HD2]] |].
      eapply nd_not_elim;
        [ apply not_sub_LW2_W2_nd with (s := s) (y := y);
            [constructor; [apply WF_Sub; auto | constructor; [exact HwL1 | exact HD2]] | exact Hs | exact Hy]
        | apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | constructor; [exact HwL1 | exact HD2]] ].
    + apply ND_OrI2; [apply WF_Eq; auto | apply nd_hyp0; [exact Hctx | apply WF_Sub; auto | exact HD2]].
Qed.

Lemma elem_sub_LW2_from_spine_nd : forall G Delta y r t,
  Forall (wf_fm G) Delta ->
  has_type G y TyW2 ->
  has_type G r TyLW2 ->
  has_type G t TyLW2 ->
  muIPV_nd G Delta (FmSub TyLW2 TyLW2 (TmCons TyW2 y r) t) ->
  muIPV_nd G Delta (FmSub TyW2 TyLW2 y t).
Proof.
  intros G Delta y r t HDel Hy Hr Ht Hsub.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G TyW2 TyLW2 TyLW2 y (TmCons TyW2 y r) t Hy (has_type_Cons _ _ _ _ Hy Hr) Ht)]
    | apply ND_AndI; [apply hd_sub_cons_nd; auto | exact Hsub] ].
Qed.

Lemma tail_sub_LW2_from_spine_nd : forall G Delta y r t,
  Forall (wf_fm G) Delta ->
  has_type G y TyW2 ->
  has_type G r TyLW2 ->
  has_type G t TyLW2 ->
  muIPV_nd G Delta (FmSub TyLW2 TyLW2 (TmCons TyW2 y r) t) ->
  muIPV_nd G Delta (FmSub TyLW2 TyLW2 r t).
Proof.
  intros G Delta y r t HDel Hy Hr Ht Hsub.
  eapply ND_ImpE;
    [ apply ND_Ax; [exact HDel | apply (Ax_S5_Trans Intuitionistic G TyLW2 TyLW2 TyLW2 r (TmCons TyW2 y r) t Hr (has_type_Cons _ _ _ _ Hy Hr) Ht)]
    | apply ND_AndI; [apply tl_sub_cons_nd; auto | exact Hsub] ].
Qed.

(** *** [\Delta^{\sqsubset}_0] Doubling-Trace Formula [\mathsf{Trace}(w, T)] and [\Theta(w)] *)

(** In context [[TyLW2; TyW2]]: [TmVar 0] is [T : (\mathsf{W}_2)^*], [TmVar 1] is [w : \mathsf{W}_2]. *)
Definition Trace_nonempty_fm : fm :=
  FmBExistsSub TyW2 TyLW2 (TmVar 0)
    (FmBExistsSub TyLW2 TyLW2 (TmVar 1)
      (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))).

Definition Trace_len_fm : fm :=
  FmEq TyN1 (TmListLen TyW2 (TmVar 0))
            (TmSucc (TmListLen TyTwo (TmVar 1))).

Definition Trace_base_fm : fm :=
  FmBForallSub TyW2 TyLW2 (TmVar 0)
    (FmImp (FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (TmVar 1))
           (FmEq TyW2 (TmVar 0) TmWord1)).

Definition Trace_step_fm : fm :=
  FmBForallSub TyW2 TyLW2 (TmVar 0)
    (FmBForallSub TyW2 TyLW2 (TmVar 1)
      (FmBForallSub TyLW2 TyLW2 (TmVar 2)
        (FmImp
          (FmSub TyLW2 TyLW2
            (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
            (TmVar 3))
          (FmEq TyW2 (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 1)))))).

Definition Trace_fm : fm :=
  FmAnd (FmAnd Trace_nonempty_fm Trace_len_fm)
        (FmAnd Trace_base_fm Trace_step_fm).

(** [\Theta(w) := \exists T^{(\mathsf{W}_2)^*}.\, \mathsf{Trace}(w, T)] in context [[TyW2]] *)
Definition Theta_fm : fm :=
  FmExists TyLW2 Trace_fm.

Lemma is_Delta0_Trace_fm : is_Delta0 Trace_fm.
Proof.
  unfold Trace_fm, Trace_nonempty_fm, Trace_len_fm, Trace_base_fm, Trace_step_fm.
  repeat (apply D0_And || apply D0_BExistsSub || apply D0_BForallSub
          || apply D0_Imp || apply D0_Eq || apply D0_Sub).
Qed.

Theorem is_Sigma1_Delta0_Theta_fm : is_Sigma1_Delta0 Theta_fm.
Proof.
  apply S1D0_Exists, S1D0_Base, is_Delta0_Trace_fm.
Qed.

Lemma wf_fm_Trace_fm : forall G,
  wf_ctx G = true ->
  wf_fm (TyLW2 :: TyW2 :: G) Trace_fm.
Proof.
  intros G Hctx.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hc2 : wf_ctx (TyLW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hc3 : wf_ctx (TyW2 :: TyLW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hc4 : wf_ctx (TyLW2 :: TyW2 :: TyLW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hc4w : wf_ctx (TyW2 :: TyW2 :: TyLW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  assert (Hc5 : wf_ctx (TyLW2 :: TyW2 :: TyW2 :: TyLW2 :: TyW2 :: G) = true) by (apply wf_ctx_cons; auto).
  apply WF_And; apply WF_And.
  - (* Trace_nonempty_fm *)
    eapply wf_fm_BExistsSub; [reflexivity | apply T_Var; [exact Hc2 | reflexivity] |].
    eapply wf_fm_BExistsSub; [reflexivity | apply T_Var; [exact Hc3 | reflexivity] |].
    apply WF_Eq; [apply T_Var; [exact Hc4 | reflexivity] | apply has_type_Cons; (apply T_Var; [exact Hc4 | reflexivity])].
  - (* Trace_len_fm *)
    apply WF_Eq;
      [ apply has_type_ListLen, T_Var; [exact Hc2 | reflexivity]
      | apply has_type_Succ, has_type_ListLen, T_Var; [exact Hc2 | reflexivity] ].
  - (* Trace_base_fm *)
    eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [exact Hc2 | reflexivity] |].
    apply WF_Imp.
    + apply WF_Sub;
        [ apply has_type_Cons; [apply T_Var; [exact Hc3 | reflexivity] | apply has_type_Nil; auto]
        | apply T_Var; [exact Hc3 | reflexivity] ].
    + apply WF_Eq; [apply T_Var; [exact Hc3 | reflexivity] | apply has_type_Word1; exact Hc3].
  - (* Trace_step_fm *)
    eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [exact Hc2 | reflexivity] |].
    eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [exact Hc3 | reflexivity] |].
    eapply wf_fm_BForallSub; [reflexivity | apply T_Var; [exact Hc4w | reflexivity] |].
    apply WF_Imp.
    + apply WF_Sub;
        [ apply has_type_Cons;
            [ apply T_Var; [exact Hc5 | reflexivity]
            | apply has_type_Cons; (apply T_Var; [exact Hc5 | reflexivity]) ]
        | apply T_Var; [exact Hc5 | reflexivity] ].
    + apply WF_Eq;
        [ apply T_Var; [exact Hc5 | reflexivity]
        | apply has_type_AppW2; (apply T_Var; [exact Hc5 | reflexivity]) ].
Qed.

Lemma wf_fm_Theta_fm : forall G,
  wf_ctx G = true ->
  wf_fm (TyW2 :: G) Theta_fm.
Proof.
  intros G Hctx; apply WF_Exists; [reflexivity | apply wf_fm_Trace_fm; exact Hctx].
Qed.

(** Explicit substitution formula for [\mathsf{Trace}(w_0, t_0)] in any context [G] *)
Definition Trace_at (w0 t0 : tm) : fm :=
  FmAnd
    (FmAnd
      (FmBExistsSub TyW2 TyLW2 t0
        (FmBExistsSub TyLW2 TyLW2 (tm_shift t0)
          (FmEq TyLW2 (tm_shift (tm_shift t0)) (TmCons TyW2 (TmVar 1) (TmVar 0)))))
      (FmEq TyN1 (TmListLen TyW2 t0) (TmSucc (TmListLen TyTwo w0))))
    (FmAnd
      (FmBForallSub TyW2 TyLW2 t0
        (FmImp (FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (tm_shift t0))
               (FmEq TyW2 (TmVar 0) TmWord1)))
      (FmBForallSub TyW2 TyLW2 t0
        (FmBForallSub TyW2 TyLW2 (tm_shift t0)
          (FmBForallSub TyLW2 TyLW2 (tm_shift (tm_shift t0))
            (FmImp
              (FmSub TyLW2 TyLW2
                (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                (tm_shift (tm_shift (tm_shift t0))))
              (FmEq TyW2 (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 1)))))))).

Lemma fm_subst_Trace_fm : forall w0 t0 tail,
  fm_subst (scons t0 (scons w0 tail)) Trace_fm = Trace_at w0 t0.
Proof.
  intros w0 t0 tail.
  unfold Trace_fm, Trace_nonempty_fm, Trace_len_fm, Trace_base_fm, Trace_step_fm, Trace_at.
  cbn [fm_subst FmBExistsSub FmBForallSub].
  repeat f_equal;
    try (rewrite !up_tm_tm_shift; reflexivity);
    try (rewrite !tm_subst_ListLen; reflexivity);
    try (rewrite !tm_subst_AppW2; reflexivity).
Qed.

Lemma fm_ren_Trace_fm_eq : forall r,
  fm_ren (up_ren (up_ren r)) Trace_fm = Trace_fm.
Proof.
  intro r.
  rewrite fm_ren_as_subst.
  transitivity (fm_subst (scons (TmVar 0) (scons (TmVar 1) (fun x => TmVar (S (S (r x)))))) Trace_fm).
  - apply fm_subst_ext; intros [| [|k]]; reflexivity.
  - rewrite fm_subst_Trace_fm.
    symmetry; transitivity (fm_subst (scons (TmVar 0) (scons (TmVar 1) (fun x => TmVar (S (S x))))) Trace_fm).
    + transitivity (fm_subst TmVar Trace_fm);
        [symmetry; apply fm_subst_id | apply fm_subst_ext; intros [| [|k]]; reflexivity].
    + apply fm_subst_Trace_fm.
Qed.

Lemma fm_ren_Theta_fm_eq : forall r,
  fm_ren (up_ren r) Theta_fm = Theta_fm.
Proof.
  intro r; unfold Theta_fm; simpl; f_equal; apply fm_ren_Trace_fm_eq.
Qed.

Lemma fm_subst_Theta_fm : forall w0 tail,
  fm_subst (scons w0 tail) Theta_fm =
  FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0)).
Proof.
  intros w0 tail; reflexivity.
Qed.

Lemma fm_subst0_Trace_at_Var0 : forall w0 t0,
  fm_subst0 t0 (Trace_at (tm_shift w0) (TmVar 0)) = Trace_at w0 t0.
Proof.
  intros w0 t0.
  change (Trace_at (tm_shift w0) (TmVar 0))
    with (fm_subst (up_tm (scons w0 TmVar)) Trace_fm).
  unfold fm_subst0; rewrite fm_subst_comp.
  transitivity (fm_subst (scons t0 (scons w0 TmVar)) Trace_fm).
  - apply fm_subst_ext; intros [|k]; simpl; [reflexivity | apply tm_subst0_shift].
  - apply fm_subst_Trace_fm.
Qed.

Lemma fm_shift_Trace_at : forall w0 t0,
  fm_shift (Trace_at w0 t0) = Trace_at (tm_shift w0) (tm_shift t0).
Proof.
  intros w0 t0.
  rewrite <- (fm_subst_Trace_fm w0 t0 TmVar).
  unfold fm_shift; rewrite fm_ren_subst.
  transitivity (fm_subst (scons (tm_shift t0) (scons (tm_shift w0) TmVar))
                  (fm_ren (up_ren (up_ren S)) Trace_fm)).
  - rewrite fm_subst_ren; apply fm_subst_ext; intros [| [|k]]; reflexivity.
  - rewrite fm_ren_Trace_fm_eq; apply fm_subst_Trace_fm.
Qed.

Lemma fm_shift_Theta_at : forall w0,
  fm_shift (FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0))) =
  FmExists TyLW2 (Trace_at (tm_shift (tm_shift w0)) (TmVar 0)).
Proof.
  intro w0.
  change (FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0))) with (fm_subst0 w0 Theta_fm).
  change (FmExists TyLW2 (Trace_at (tm_shift (tm_shift w0)) (TmVar 0))) with (fm_subst0 (tm_shift w0) Theta_fm).
  unfold fm_shift, fm_subst0; rewrite fm_ren_subst.
  transitivity (fm_subst (scons (tm_shift w0) TmVar) (fm_ren (up_ren S) Theta_fm)).
  - rewrite fm_subst_ren; apply fm_subst_ext; intros [|k]; reflexivity.
  - rewrite fm_ren_Theta_fm_eq; apply fm_subst_Theta_fm.
Qed.

Lemma wf_fm_Trace_at : forall G w0 t0,
  has_type G w0 TyW2 ->
  has_type G t0 TyLW2 ->
  wf_fm G (Trace_at w0 t0).
Proof.
  intros G w0 t0 Hw0 Ht0.
  pose proof (has_type_wf_ctx _ _ _ Hw0) as Hctx.
  rewrite <- (fm_subst_Trace_fm w0 t0 TmVar).
  apply (wf_fm_subst (TyLW2 :: TyW2 :: G) G (scons t0 (scons w0 TmVar)) Trace_fm
           (wf_fm_Trace_fm G Hctx) Hctx).
  intros [| [|k]] a Hk; simpl in *.
  - inversion Hk; subst; exact Ht0.
  - inversion Hk; subst; exact Hw0.
  - apply T_Var; [exact Hctx | exact Hk].
Qed.

Lemma theta_at_intro_nd : forall G Delta w0 t0,
  has_type G w0 TyW2 ->
  has_type G t0 TyLW2 ->
  muIPV_nd G Delta (Trace_at w0 t0) ->
  muIPV_nd G Delta (FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0))).
Proof.
  intros G Delta w0 t0 Hw0 Ht0 Htr.
  assert (HwTheta : wf_fm G (FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0)))).
  { change (FmExists TyLW2 (Trace_at (tm_shift w0) (TmVar 0))) with (fm_subst0 w0 Theta_fm).
    eapply wf_fm_subst0; [apply wf_fm_Theta_fm; eapply has_type_wf_ctx; exact Hw0 | exact Hw0]. }
  destruct (wf_fm_exists_inv _ _ _ HwTheta) as [_ HwBody].
  apply ND_ExistsI with (t := t0); [exact HwBody | exact Ht0 |].
  rewrite fm_subst0_Trace_at_Var0; exact Htr.
Qed.

(** Helper to construct [Trace_nonempty] for any concrete cons list [y :: r] *)
Lemma trace_nonempty_cons_nd : forall G Delta y r,
  Forall (wf_fm G) Delta ->
  has_type G y TyW2 ->
  has_type G r TyLW2 ->
  muIPV_nd G Delta
    (FmBExistsSub TyW2 TyLW2 (TmCons TyW2 y r)
      (FmBExistsSub TyLW2 TyLW2 (tm_shift (TmCons TyW2 y r))
        (FmEq TyLW2 (tm_shift (tm_shift (TmCons TyW2 y r)))
                    (TmCons TyW2 (TmVar 1) (TmVar 0))))).
Proof.
  intros G Delta y r HDel Hy Hr.
  pose proof (has_type_wf_ctx _ _ _ Hy) as Hctx.
  set (t0 := TmCons TyW2 y r).
  assert (Ht0 : has_type G t0 TyLW2) by (apply has_type_Cons; auto).
  assert (HwInner : wf_fm (TyW2 :: G)
                      (FmBExistsSub TyLW2 TyLW2 (tm_shift t0)
                        (FmEq TyLW2 (tm_shift (tm_shift t0)) (TmCons TyW2 (TmVar 1) (TmVar 0))))).
  { eapply wf_fm_BExistsSub; [reflexivity | apply has_type_weaken; auto |].
    apply WF_Eq;
      [ repeat (apply has_type_weaken; auto)
      | apply has_type_Cons; (apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]) ]. }
  eapply ipv_bexists_sub_intro with (s := y);
    [exact HwInner | exact Hy | exact Ht0 | apply hd_sub_cons_nd; auto |].
  assert (Heq1 :
    fm_subst0 y
      (FmBExistsSub TyLW2 TyLW2 (tm_shift t0)
        (FmEq TyLW2 (tm_shift (tm_shift t0)) (TmCons TyW2 (TmVar 1) (TmVar 0)))) =
    FmBExistsSub TyLW2 TyLW2 t0
      (FmEq TyLW2 (tm_shift t0) (TmCons TyW2 (tm_shift y) (TmVar 0)))).
  { unfold fm_subst0; cbn [fm_subst FmBExistsSub tm_subst scons].
    rewrite !up_tm_tm_shift, !tm_subst_scons_shift; reflexivity. }
  rewrite Heq1.
  assert (HwEq : wf_fm (TyLW2 :: G) (FmEq TyLW2 (tm_shift t0) (TmCons TyW2 (tm_shift y) (TmVar 0)))).
  { apply WF_Eq;
      [ apply has_type_weaken; auto
      | apply has_type_Cons; [apply has_type_weaken; auto | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]] ]. }
  eapply ipv_bexists_sub_intro with (s := r);
    [exact HwEq | exact Hr | exact Ht0 | apply tl_sub_cons_nd; auto |].
  assert (Heq2 :
    fm_subst0 r (FmEq TyLW2 (tm_shift t0) (TmCons TyW2 (tm_shift y) (TmVar 0))) =
    FmEq TyLW2 t0 (TmCons TyW2 y r)).
  { unfold fm_subst0; cbn [fm_subst]; replace (tm_subst (scons r TmVar) (TmCons TyW2 (tm_shift y) (TmVar 0))) with (TmCons TyW2 y r);
      [rewrite tm_subst_scons_shift; reflexivity |].
    unfold TmCons; simpl; rewrite tm_subst_scons_shift; reflexivity. }
  rewrite Heq2; apply ND_EqI; auto.
Qed.

(** *** Base Case [\mu\mathsf{IPV} \vdash \Theta(\varepsilon_{\mathsf{W}_2})] *)

Lemma theta_base_prv :
  muIPV_prv [] (fm_subst0 (TmNil TyTwo) Theta_fm).
Proof.
  apply ipv_to_prv.
  unfold fm_subst0; rewrite fm_subst_Theta_fm.
  set (T0 := TmCons TyW2 TmWord1 (TmNil TyW2)).
  assert (Hnil2 : has_type [] (TmNil TyTwo) TyW2) by (apply has_type_Nil; auto).
  assert (Hw1 : has_type [] TmWord1 TyW2) by (apply has_type_Word1; reflexivity).
  assert (HnilL : has_type [] (TmNil TyW2) TyLW2) by (apply has_type_Nil; auto).
  assert (HT0 : has_type [] T0 TyLW2) by (apply has_type_Cons; auto).
  apply theta_at_intro_nd with (t0 := T0); [exact Hnil2 | exact HT0 |].
  apply ND_AndI; apply ND_AndI.
  - (* 1. Non-empty *)
    apply trace_nonempty_cons_nd; [constructor | exact Hw1 | exact HnilL].
  - (* 2. Length: len(T0) = S(len(nil)) *)
    pose proof (list_len_cons_nd [] [] TyW2 TmWord1 (TmNil TyW2) (Forall_nil _) Hw1 HnilL) as Hc.
    pose proof (list_len_nil_nd [] [] TyW2 eq_refl eq_refl (Forall_nil _)) as HnL.
    pose proof (list_len_nil_nd [] [] TyTwo eq_refl eq_refl (Forall_nil _)) as Hn2.
    assert (Hf_s : has_type [TyN1] (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (ipv_eq_cong [] [] TyN1 TyN1 (TmSucc (TmVar 0)) _ _ Hf_s
                  (ipv_eq_trans _ _ _ _ _ _ HnL (ipv_eq_sym _ _ _ _ _ Hn2))) as Hs_eq.
    unfold tm_subst0 in Hs_eq; simpl in Hs_eq.
    eapply ipv_eq_trans; [exact Hc | exact Hs_eq].
  - (* 3. Base clause: forall y0 <= T0, (y0 :: nil) <= T0 -> y0 = TmWord1 *)
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact HT0 | constructor |].
    set (G1 := [TyW2]).
    assert (Hy0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (Hw1_1 : has_type G1 TmWord1 TyW2) by (apply has_type_Word1; reflexivity).
    assert (HnilL_1 : has_type G1 (TmNil TyW2) TyLW2) by (apply has_type_Nil; auto).
    assert (HT0_1 : has_type G1 (tm_shift T0) TyLW2) by (apply has_type_weaken; [reflexivity | exact HT0]).
    assert (Hy0_nil : has_type G1 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) TyLW2) by (apply has_type_Cons; auto).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := [FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (tm_shift T0);
                FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T0)]).
    assert (HD1 : Forall (wf_fm G1) D1)
      by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Sub; auto | constructor]]).
    change (tm_shift T0) with (TmCons TyW2 TmWord1 (TmNil TyW2)) in *.
    pose proof (sub_LW2_cons_elim_nd G1 D1 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) TmWord1 (TmNil TyW2)
                  HD1 Hy0_nil Hw1_1 HnilL_1
                  (ND_Hyp _ _ G1 D1 _ eq_refl HD1 (or_introl eq_refl))) as Hor.
    eapply ND_OrE; [exact Hor | |].
    + set (EqC := FmEq TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (TmCons TyW2 TmWord1 (TmNil TyW2))).
      assert (HD1a : Forall (wf_fm G1) (EqC :: D1)) by (constructor; [apply WF_Eq; [exact Hy0_nil | apply has_type_Cons; auto] | exact HD1]).
      eapply cons_inj_hd_nd with (ell1 := TmNil TyW2) (ell2 := TmNil TyW2);
        [exact HD1a | exact Hy0 | exact HnilL_1 | exact Hw1_1 | exact HnilL_1 | apply ND_Hyp; [reflexivity | exact HD1a | left; reflexivity]].
    + set (SubN := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (TmNil TyW2)).
      assert (HD1b : Forall (wf_fm G1) (SubN :: D1)) by (constructor; [apply WF_Sub; auto | exact HD1]).
      pose proof (sub_LW2_nil_nd G1 (SubN :: D1) (TmCons TyW2 (TmVar 0) (TmNil TyW2)) HD1b Hy0_nil
                    (ND_Hyp _ _ G1 (SubN :: D1) _ eq_refl HD1b (or_introl eq_refl))) as Heq_nil.
      apply ND_BotE; [apply WF_Eq; auto |].
      eapply nd_not_elim;
        [ apply nil_neq_cons_nd with (tau := TyW2) (a := TmVar 0) (ell := TmNil TyW2); [exact HD1b | exact Hy0 | exact HnilL_1]
        | apply ipv_eq_sym; exact Heq_nil ].
  - (* 4. Step clause: vacuously true on length-1 trace T0 *)
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact HT0 | constructor |].
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_weaken; [reflexivity | exact HT0] | constructor; [apply WF_Sub; [apply T_Var; reflexivity | apply has_type_weaken; [reflexivity | exact HT0]] | constructor] |].
    set (G2 := [TyW2; TyW2]).
    assert (HD2_pre : Forall (wf_fm G2)
                        (FmSub TyW2 TyLW2 (TmVar 0) (tm_shift (tm_shift T0))
                         :: map fm_shift [FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T0)])).
    { constructor; [apply WF_Sub; [apply T_Var; reflexivity | repeat (apply has_type_weaken; auto)] |].
      apply Forall_map_fm_shift; [reflexivity | constructor; [apply WF_Sub; [apply T_Var; reflexivity | apply has_type_weaken; auto] | constructor]]. }
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | repeat (apply has_type_weaken; auto) | exact HD2_pre |].
    set (G3 := [TyLW2; TyW2; TyW2]).
    assert (Hs : has_type G3 (TmVar 0) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy2 : has_type G3 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hy1 : has_type G3 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    assert (Hw1_3 : has_type G3 TmWord1 TyW2) by (apply has_type_Word1; reflexivity).
    assert (HnilL_3 : has_type G3 (TmNil TyW2) TyLW2) by (apply has_type_Nil; auto).
    assert (Hy2s : has_type G3 (TmCons TyW2 (TmVar 1) (TmVar 0)) TyLW2) by (apply has_type_Cons; auto).
    assert (Hy1y2s : has_type G3 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) TyLW2) by (apply has_type_Cons; auto).
    change (tm_shift (tm_shift (tm_shift T0))) with (TmCons TyW2 TmWord1 (TmNil TyW2)).
    assert (HD3_pre : Forall (wf_fm G3)
                        (FmSub TyLW2 TyLW2 (TmVar 0) (TmCons TyW2 TmWord1 (TmNil TyW2))
                         :: map fm_shift
                              (FmSub TyW2 TyLW2 (TmVar 0) (tm_shift (tm_shift T0))
                               :: map fm_shift [FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T0)]))).
    { constructor; [apply WF_Sub; [exact Hs | apply has_type_Cons; auto] | apply Forall_map_fm_shift; [reflexivity | exact HD2_pre]]. }
    apply ND_ImpI; [apply WF_Sub; [exact Hy1y2s | apply has_type_Cons; auto] |].
    set (D3 := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) (TmCons TyW2 TmWord1 (TmNil TyW2))
               :: FmSub TyLW2 TyLW2 (TmVar 0) (TmCons TyW2 TmWord1 (TmNil TyW2))
               :: map fm_shift
                    (FmSub TyW2 TyLW2 (TmVar 0) (tm_shift (tm_shift T0))
                     :: map fm_shift [FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T0)])).
    assert (HD3 : Forall (wf_fm G3) D3) by (constructor; [apply WF_Sub; [exact Hy1y2s | apply has_type_Cons; auto] | exact HD3_pre]).
    assert (HwGoal3 : wf_fm G3 (FmEq TyW2 (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 1))))
      by (apply WF_Eq; [exact Hy1 | apply has_type_AppW2; exact Hy2]).
    pose proof (sub_LW2_cons_elim_nd G3 D3 _ TmWord1 (TmNil TyW2) HD3 Hy1y2s Hw1_3 HnilL_3
                  (ND_Hyp _ _ G3 D3 _ eq_refl HD3 (or_introl eq_refl))) as Hor.
    eapply ND_OrE; [exact Hor | |].
    + set (EqC := FmEq TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) (TmCons TyW2 TmWord1 (TmNil TyW2))).
      assert (HD3a : Forall (wf_fm G3) (EqC :: D3)) by (constructor; [apply WF_Eq; [exact Hy1y2s | apply has_type_Cons; auto] | exact HD3]).
      pose proof (cons_inj_tl_nd G3 (EqC :: D3) TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)) TmWord1 (TmNil TyW2)
                    HD3a Hy1 Hy2s Hw1_3 HnilL_3
                    (ND_Hyp _ _ G3 (EqC :: D3) _ eq_refl HD3a (or_introl eq_refl))) as Htl_eq.
      apply ND_BotE; [exact HwGoal3 |].
      eapply nd_not_elim;
        [ apply nil_neq_cons_nd with (tau := TyW2) (a := TmVar 1) (ell := TmVar 0); [exact HD3a | exact Hy2 | exact Hs]
        | apply ipv_eq_sym; exact Htl_eq ].
    + set (SubN := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) (TmNil TyW2)).
      assert (HD3b : Forall (wf_fm G3) (SubN :: D3)) by (constructor; [apply WF_Sub; auto | exact HD3]).
      pose proof (sub_LW2_nil_nd G3 (SubN :: D3) _ HD3b Hy1y2s
                    (ND_Hyp _ _ G3 (SubN :: D3) _ eq_refl HD3b (or_introl eq_refl))) as Heq_nil.
      apply ND_BotE; [exact HwGoal3 |].
      eapply nd_not_elim;
        [ apply nil_neq_cons_nd with (tau := TyW2) (a := TmVar 2) (ell := TmCons TyW2 (TmVar 1) (TmVar 0)); [exact HD3b | exact Hy1 | exact Hy2s]
        | apply ipv_eq_sym; exact Heq_nil ].
Qed.

(** *** Inductive Step [\mu\mathsf{IPV} \vdash \forall d^{\mathsf{2}}\,\forall w'^{\mathsf{W}_2}.\, (\Theta(w') \to \Theta(d :: w'))] *)

Lemma theta_step_prv :
  muIPV_prv [] (list_ind_step_fm TyTwo Theta_fm).
Proof.
  apply ipv_to_prv.
  unfold list_ind_step_fm.
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  apply ND_ForallI; [reflexivity | reflexivity | constructor |].
  rewrite fm_ren_Theta_fm_eq, fm_subst_Theta_fm.
  set (G0 := [TyW2; TyTwo]).
  assert (Hw'_0 : has_type G0 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (Hd_0 : has_type G0 (TmVar 1) TyTwo) by (apply T_Var; reflexivity).
  assert (Hdw_0 : has_type G0 (TmCons TyTwo (TmVar 1) (TmVar 0)) TyW2) by (apply has_type_Cons; auto).
  assert (HwTh0 : wf_fm G0 Theta_fm) by (apply wf_fm_Theta_fm; reflexivity).
  assert (HwGoal0 : wf_fm G0 (FmExists TyLW2 (Trace_at (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 0)))).
  { change (FmExists TyLW2 (Trace_at (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0))) (TmVar 0)))
      with (fm_subst0 (TmCons TyTwo (TmVar 1) (TmVar 0)) Theta_fm).
    eapply wf_fm_subst0; [apply wf_fm_Theta_fm; reflexivity | exact Hdw_0]. }
  apply ND_ImpI; [exact HwTh0 |].
  (* Eliminate Exists T' : TyLW2. Trace_fm *)
  eapply ND_ExistsE;
    [ exact HwGoal0
    | apply ND_Hyp; [reflexivity | constructor; [exact HwTh0 | constructor] | left; reflexivity] |].
  rewrite fm_shift_Theta_at.
  set (G1 := [TyLW2; TyW2; TyTwo]).
  change (Trace_fm) with (Trace_at (TmVar 1) (TmVar 0)).
  set (D1 := Trace_at (TmVar 1) (TmVar 0) :: map fm_shift [Theta_fm]).
  assert (HT'_1 : has_type G1 (TmVar 0) TyLW2) by (apply T_Var; reflexivity).
  assert (Hw'_1 : has_type G1 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (Hd_1 : has_type G1 (TmVar 2) TyTwo) by (apply T_Var; reflexivity).
  assert (Hdw_1 : has_type G1 (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0))) TyW2)
    by (apply has_type_weaken; [reflexivity | exact Hdw_0]).
  assert (HD1 : Forall (wf_fm G1) D1)
    by (unfold D1; constructor; [apply wf_fm_Trace_at; auto | apply Forall_map_fm_shift; [reflexivity | constructor; [exact HwTh0 | constructor]]]).
  assert (Htr1 : muIPV_nd G1 D1 (Trace_at (TmVar 1) (TmVar 0)))
    by (apply ND_Hyp; [reflexivity | exact HD1 | left; reflexivity]).
  pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Htr1)) as Hne1.
  (* Eliminate Exists y' <= T' *)
  assert (HwGoal1 : wf_fm G1 (FmExists TyLW2 (Trace_at (tm_shift (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0)))) (TmVar 0)))).
  { rewrite <- fm_shift_Theta_at; apply wf_fm_weaken; [reflexivity | exact HwGoal0]. }
  eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
            G1 D1 TyW2 TyLW2 (TmVar 0)
            (FmBExistsSub TyLW2 TyLW2 (TmVar 1)
              (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))))
            _ HwGoal1 HT'_1 Hne1).
  rewrite fm_shift_Theta_at.
  set (G2 := [TyW2; TyLW2; TyW2; TyTwo]).
  set (InnerEx := FmBExistsSub TyLW2 TyLW2 (TmVar 1)
                    (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))).
  set (D2 := FmSub TyW2 TyLW2 (TmVar 0) (TmVar 1) :: InnerEx :: map fm_shift D1).
  assert (Hy'_2 : has_type G2 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
  assert (HT'_2 : has_type G2 (TmVar 1) TyLW2) by (apply T_Var; reflexivity).
  assert (HwInnerEx : wf_fm G2 InnerEx).
  { eapply wf_fm_BExistsSub; [reflexivity | exact HT'_2 |].
    apply WF_Eq; [apply T_Var; reflexivity | apply has_type_Cons; (apply T_Var; reflexivity)]. }
  assert (HD2 : Forall (wf_fm G2) D2)
    by (unfold D2; constructor; [apply WF_Sub; auto | constructor; [exact HwInnerEx | apply Forall_map_fm_shift; auto]]).
  assert (HwGoal2 : wf_fm G2 (FmExists TyLW2 (Trace_at (tm_shift (tm_shift (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0))))) (TmVar 0)))).
  { rewrite <- fm_shift_Theta_at; apply wf_fm_weaken; [reflexivity | exact HwGoal1]. }
  (* Eliminate Exists T'' <= T' *)
  eapply (nd_bexists_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
            G2 D2 TyLW2 TyLW2 (TmVar 1)
            (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
            _ HwGoal2 HT'_2
            (ND_Hyp _ _ G2 D2 _ eq_refl HD2 (or_intror (or_introl eq_refl)))).
  rewrite fm_shift_Theta_at.
  (* Context G3 = [TyLW2; TyW2; TyLW2; TyW2; TyTwo]:
     TmVar 0 = T'', TmVar 1 = y', TmVar 2 = T', TmVar 3 = w', TmVar 4 = d *)
  set (G3 := [TyLW2; TyW2; TyLW2; TyW2; TyTwo]).
  set (D3 := FmSub TyLW2 TyLW2 (TmVar 0) (TmVar 2)
             :: FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))
             :: map fm_shift D2).
  assert (HT''_3 : has_type G3 (TmVar 0) TyLW2) by (apply T_Var; reflexivity).
  assert (Hy'_3 : has_type G3 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
  assert (HT'_3 : has_type G3 (TmVar 2) TyLW2) by (apply T_Var; reflexivity).
  assert (Hw'_3 : has_type G3 (TmVar 3) TyW2) by (apply T_Var; reflexivity).
  assert (Hd_3 : has_type G3 (TmVar 4) TyTwo) by (apply T_Var; reflexivity).
  assert (HD3 : Forall (wf_fm G3) D3).
  { unfold D3; constructor; [apply WF_Sub; auto |].
    constructor; [apply WF_Eq; [exact HT'_3 | apply has_type_Cons; auto] |].
    apply Forall_map_fm_shift; [reflexivity | exact HD2]. }
  assert (HT'_eq : muIPV_nd G3 D3 (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))))
    by (apply ND_Hyp; [reflexivity | exact HD3 | right; left; reflexivity]).
  assert (Htr3 : muIPV_nd G3 D3 (Trace_at (TmVar 3) (TmVar 2))).
  { change (TmVar 3) with (tm_shift (tm_shift (TmVar 1))).
    change (TmVar 2) with (tm_shift (tm_shift (TmVar 0))).
    rewrite <- !fm_shift_Trace_at.
    apply ND_Hyp; [reflexivity | exact HD3 | right; right; right; right; left; reflexivity]. }
  pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Htr3)) as Hlen'.
  pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Htr3)) as Hbase'.
  pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Htr3)) as Hstep'.
  (* Witness T_new := app(y', y') :: T' for w_new := d :: w' *)
  change (tm_shift (tm_shift (tm_shift (TmCons TyTwo (TmVar 1) (TmVar 0)))))
    with (TmCons TyTwo (TmVar 4) (TmVar 3)).
  set (y_new := TmAppW2 (TmVar 1) (TmVar 1)).
  set (T_new := TmCons TyW2 y_new (TmVar 2)).
  assert (Hy_new : has_type G3 y_new TyW2) by (apply has_type_AppW2; exact Hy'_3).
  assert (HT_new : has_type G3 T_new TyLW2) by (apply has_type_Cons; auto).
  assert (Hw_new : has_type G3 (TmCons TyTwo (TmVar 4) (TmVar 3)) TyW2) by (apply has_type_Cons; auto).
  apply theta_at_intro_nd with (t0 := T_new); [exact Hw_new | exact HT_new |].
  apply ND_AndI; apply ND_AndI.
  - (* 1. Non-empty *)
    apply trace_nonempty_cons_nd; [exact HD3 | exact Hy_new | exact HT'_3].
  - (* 2. Length: len(y_new :: T') = S(len(T')) = S(S(len(w'))) = S(len(d :: w')) *)
    pose proof (list_len_cons_nd G3 D3 TyW2 y_new (TmVar 2) HD3 Hy_new HT'_3) as HcT.
    pose proof (list_len_cons_nd G3 D3 TyTwo (TmVar 4) (TmVar 3) HD3 Hd_3 Hw'_3) as Hcw.
    assert (Hf_s : has_type (TyN1 :: G3) (TmSucc (TmVar 0)) TyN1)
      by (apply has_type_Succ, T_Var; reflexivity).
    pose proof (ipv_eq_cong G3 D3 TyN1 TyN1 (TmSucc (TmVar 0)) _ _ Hf_s
                  (ipv_eq_trans _ _ _ _ _ _ Hlen' (ipv_eq_sym _ _ _ _ _ Hcw))) as Hs_eq.
    unfold tm_subst0 in Hs_eq; simpl in Hs_eq.
    eapply ipv_eq_trans; [exact HcT | exact Hs_eq].
  - (* 3. Base clause: forall y0 <= T_new, (y0 :: nil) <= T_new -> y0 = TmWord1 *)
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact HT_new | exact HD3 |].
    set (G4 := TyW2 :: G3).
    assert (Hy0 : has_type G4 (TmVar 0) TyW2) by (apply T_Var; reflexivity).
    assert (HT''_4 : has_type G4 (TmVar 1) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy'_4 : has_type G4 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    assert (HT'_4 : has_type G4 (TmVar 3) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy_new4 : has_type G4 (tm_shift y_new) TyW2) by (apply has_type_weaken; auto).
    assert (HT_new4 : has_type G4 (tm_shift T_new) TyLW2) by (apply has_type_weaken; auto).
    assert (HnilL_4 : has_type G4 (TmNil TyW2) TyLW2) by (apply has_type_Nil; auto).
    assert (Hy0_nil : has_type G4 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) TyLW2) by (apply has_type_Cons; auto).
    assert (HD4_pre : Forall (wf_fm G4) (FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T_new) :: map fm_shift D3))
      by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D4 := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (tm_shift T_new)
               :: FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T_new)
               :: map fm_shift D3).
    assert (HD4 : Forall (wf_fm G4) D4) by (constructor; [apply WF_Sub; auto | exact HD4_pre]).
    assert (HT_new4_eq : tm_shift T_new = TmCons TyW2 (tm_shift y_new) (TmVar 3))
      by reflexivity.
    assert (Hsub_cons : muIPV_nd G4 D4
                          (FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2))
                                             (TmCons TyW2 (tm_shift y_new) (TmVar 3)))).
    { rewrite <- HT_new4_eq; apply ND_Hyp; [reflexivity | exact HD4 | left; reflexivity]. }
    pose proof (sub_LW2_cons_elim_nd G4 D4 _ (tm_shift y_new) (TmVar 3) HD4 Hy0_nil Hy_new4 HT'_4 Hsub_cons) as Hor.
    eapply ND_OrE; [exact Hor | |].
    + (* Impossible: (y0 :: nil) = (y_new :: T') -> nil = T' = (y' :: T'') *)
      set (EqC := FmEq TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (TmCons TyW2 (tm_shift y_new) (TmVar 3))).
      assert (HD4a : Forall (wf_fm G4) (EqC :: D4))
        by (constructor; [apply WF_Eq; [exact Hy0_nil | apply has_type_Cons; auto] | exact HD4]).
      pose proof (cons_inj_tl_nd G4 (EqC :: D4) TyW2 (TmVar 0) (TmNil TyW2) (tm_shift y_new) (TmVar 3)
                    HD4a Hy0 HnilL_4 Hy_new4 HT'_4
                    (ND_Hyp _ _ G4 (EqC :: D4) _ eq_refl HD4a (or_introl eq_refl))) as Hnil_T'.
      assert (HT'_eq4 : muIPV_nd G4 (EqC :: D4) (FmEq TyLW2 (TmVar 3) (TmCons TyW2 (TmVar 2) (TmVar 1)))).
      { change (FmEq TyLW2 (TmVar 3) (TmCons TyW2 (TmVar 2) (TmVar 1)))
          with (fm_shift (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))).
        apply ND_Hyp; [reflexivity | exact HD4a | right; right; right; right; left; reflexivity]. }
      apply ND_BotE; [apply WF_Eq; [exact Hy0 | apply has_type_Word1; reflexivity] |].
      eapply nd_not_elim;
        [ apply nil_neq_cons_nd with (tau := TyW2) (a := TmVar 2) (ell := TmVar 1); [exact HD4a | exact Hy'_4 | exact HT''_4]
        | eapply ipv_eq_trans; [exact Hnil_T' | exact HT'_eq4] ].
    + (* Spine tail: (y0 :: nil) <= T' -> y0 <= T' -> Hbase' gives y0 = TmWord1 *)
      set (SubT' := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 0) (TmNil TyW2)) (TmVar 3)).
      assert (HD4b : Forall (wf_fm G4) (SubT' :: D4))
        by (constructor; [apply WF_Sub; auto | exact HD4]).
      assert (HsubT' : muIPV_nd G4 (SubT' :: D4) SubT')
        by (apply ND_Hyp; [reflexivity | exact HD4b | left; reflexivity]).
      pose proof (elem_sub_LW2_from_spine_nd G4 (SubT' :: D4) (TmVar 0) (TmNil TyW2) (TmVar 3)
                    HD4b Hy0 HnilL_4 HT'_4 HsubT') as Hy0_T'.
      assert (Htr4 : muIPV_nd G4 (SubT' :: D4) (Trace_at (TmVar 4) (TmVar 3))).
      { change (TmVar 4) with (tm_shift (tm_shift (tm_shift (TmVar 1)))).
        change (TmVar 3) with (tm_shift (tm_shift (tm_shift (TmVar 0)))).
        rewrite <- !fm_shift_Trace_at.
        apply ND_Hyp; [reflexivity | exact HD4b | right; right; right; right; right; right; right; left; reflexivity]. }
      pose proof (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Htr4)) as Hbase4.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G4 (SubT' :: D4) TyW2 TyLW2 (TmVar 0) (TmVar 3) _
                    Hy0 HT'_4 Hbase4 Hy0_T') as Himp4.
      unfold fm_subst0 in Himp4; cbn [fm_subst tm_subst scons] in Himp4.
      eapply ND_ImpE; [exact Himp4 | exact HsubT'].
  - (* 4. Step clause: forall y1 y2 <= T_new, S <= T_new, (y1 :: (y2 :: S)) <= T_new -> y1 = app(y2, y2) *)
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | exact HT_new | exact HD3 |].
    set (G4 := TyW2 :: G3).
    set (D4_list := FmSub TyW2 TyLW2 (TmVar 0) (tm_shift T_new) :: map fm_shift D3).
    assert (HD4 : Forall (wf_fm G4) D4_list)
      by (constructor; [apply WF_Sub; [apply T_Var; reflexivity | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | apply has_type_weaken; [reflexivity | exact HT_new] | exact HD4 |].
    set (G5 := TyW2 :: G4).
    set (D5_list := FmSub TyW2 TyLW2 (TmVar 0) (tm_shift (tm_shift T_new)) :: map fm_shift D4_list).
    assert (HD5 : Forall (wf_fm G5) D5_list)
      by (constructor; [apply WF_Sub; [apply T_Var; reflexivity | repeat (apply has_type_weaken; auto)] | apply Forall_map_fm_shift; auto]).
    apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [reflexivity | repeat (apply has_type_weaken; auto) | exact HD5 |].
    (* Context G6 = [TyLW2; TyW2; TyW2; TyLW2; TyW2; TyLW2; TyW2; TyTwo]:
       0 = S, 1 = y2, 2 = y1, 3 = T'', 4 = y', 5 = T', 6 = w', 7 = d *)
    set (G6 := TyLW2 :: G5).
    assert (Hs : has_type G6 (TmVar 0) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy2 : has_type G6 (TmVar 1) TyW2) by (apply T_Var; reflexivity).
    assert (Hy1 : has_type G6 (TmVar 2) TyW2) by (apply T_Var; reflexivity).
    assert (HT''_6 : has_type G6 (TmVar 3) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy'_6 : has_type G6 (TmVar 4) TyW2) by (apply T_Var; reflexivity).
    assert (HT'_6 : has_type G6 (TmVar 5) TyLW2) by (apply T_Var; reflexivity).
    assert (Hy2s : has_type G6 (TmCons TyW2 (TmVar 1) (TmVar 0)) TyLW2) by (apply has_type_Cons; auto).
    assert (Hy1y2s : has_type G6 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) TyLW2) by (apply has_type_Cons; auto).
    assert (Hy_new6 : has_type G6 (tm_shift (tm_shift (tm_shift y_new))) TyW2)
      by (repeat (apply has_type_weaken; auto)).
    assert (HT_new6 : has_type G6 (tm_shift (tm_shift (tm_shift T_new))) TyLW2)
      by (repeat (apply has_type_weaken; auto)).
    set (D6_pre_list := FmSub TyLW2 TyLW2 (TmVar 0) (tm_shift (tm_shift (tm_shift T_new))) :: map fm_shift D5_list).
    assert (HD6_pre : Forall (wf_fm G6) D6_pre_list)
      by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D6 := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                 (tm_shift (tm_shift (tm_shift T_new))) :: D6_pre_list).
    assert (HD6 : Forall (wf_fm G6) D6) by (constructor; [apply WF_Sub; auto | exact HD6_pre]).
    assert (HT_new6_eq : tm_shift (tm_shift (tm_shift T_new)) =
                         TmCons TyW2 (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5))
      by reflexivity.
    assert (Hy_new6_eq : tm_shift (tm_shift (tm_shift y_new)) = TmAppW2 (TmVar 4) (TmVar 4))
      by (unfold y_new, tm_shift; rewrite !tm_ren_AppW2; reflexivity).
    assert (Hsub_cons : muIPV_nd G6 D6
                          (FmSub TyLW2 TyLW2
                            (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                            (TmCons TyW2 (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5)))).
    { rewrite <- HT_new6_eq; apply ND_Hyp; [reflexivity | exact HD6 | left; reflexivity]. }
    pose proof (sub_LW2_cons_elim_nd G6 D6 _ (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5)
                  HD6 Hy1y2s Hy_new6 HT'_6 Hsub_cons) as Hor.
    eapply ND_OrE; [exact Hor | |].
    + (* Head match: (y1 :: (y2 :: S)) = (app(y', y') :: T') *)
      set (EqC := FmEq TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                             (TmCons TyW2 (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5))).
      assert (HD6a : Forall (wf_fm G6) (EqC :: D6))
        by (constructor; [apply WF_Eq; [exact Hy1y2s | apply has_type_Cons; auto] | exact HD6]).
      assert (HEqC : muIPV_nd G6 (EqC :: D6) EqC)
        by (apply ND_Hyp; [reflexivity | exact HD6a | left; reflexivity]).
      pose proof (cons_inj_hd_nd G6 (EqC :: D6) TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))
                    (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5)
                    HD6a Hy1 Hy2s Hy_new6 HT'_6 HEqC) as Hy1_eq.
      rewrite Hy_new6_eq in Hy1_eq.
      pose proof (cons_inj_tl_nd G6 (EqC :: D6) TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))
                    (tm_shift (tm_shift (tm_shift y_new))) (TmVar 5)
                    HD6a Hy1 Hy2s Hy_new6 HT'_6 HEqC) as Htl_eq.
      assert (HT'_eq6 : muIPV_nd G6 (EqC :: D6) (FmEq TyLW2 (TmVar 5) (TmCons TyW2 (TmVar 4) (TmVar 3)))).
      { change (FmEq TyLW2 (TmVar 5) (TmCons TyW2 (TmVar 4) (TmVar 3)))
          with (fm_shift (fm_shift (fm_shift (FmEq TyLW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))))).
        apply ND_Hyp; [reflexivity | exact HD6a | right; right; right; right; right; right; left; reflexivity]. }
      assert (Hy2s_eq : muIPV_nd G6 (EqC :: D6)
                          (FmEq TyLW2 (TmCons TyW2 (TmVar 1) (TmVar 0)) (TmCons TyW2 (TmVar 4) (TmVar 3))))
        by (eapply ipv_eq_trans; [exact Htl_eq | exact HT'_eq6]).
      pose proof (cons_inj_hd_nd G6 (EqC :: D6) TyW2 (TmVar 1) (TmVar 0) (TmVar 4) (TmVar 3)
                    HD6a Hy2 Hs Hy'_6 HT''_6 Hy2s_eq) as Hy2_eq.
      pose proof (ipv_app_W2_cong_nd G6 (EqC :: D6) (TmVar 1) (TmVar 4) (TmVar 1) (TmVar 4)
                    Hy2_eq Hy2_eq) as Happ_eq.
      eapply ipv_eq_trans; [exact Hy1_eq | apply ipv_eq_sym; exact Happ_eq].
    + (* Spine tail: (y1 :: (y2 :: S)) <= T' -> Hstep' gives y1 = app(y2, y2) *)
      set (SubT' := FmSub TyLW2 TyLW2 (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0))) (TmVar 5)).
      assert (HD6b : Forall (wf_fm G6) (SubT' :: D6))
        by (constructor; [apply WF_Sub; auto | exact HD6]).
      assert (HsubT' : muIPV_nd G6 (SubT' :: D6) SubT')
        by (apply ND_Hyp; [reflexivity | exact HD6b | left; reflexivity]).
      pose proof (elem_sub_LW2_from_spine_nd G6 (SubT' :: D6) (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)) (TmVar 5)
                    HD6b Hy1 Hy2s HT'_6 HsubT') as Hy1_T'.
      pose proof (tail_sub_LW2_from_spine_nd G6 (SubT' :: D6) (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)) (TmVar 5)
                    HD6b Hy1 Hy2s HT'_6 HsubT') as Hy2s_T'.
      pose proof (elem_sub_LW2_from_spine_nd G6 (SubT' :: D6) (TmVar 1) (TmVar 0) (TmVar 5)
                    HD6b Hy2 Hs HT'_6 Hy2s_T') as Hy2_T'.
      pose proof (tail_sub_LW2_from_spine_nd G6 (SubT' :: D6) (TmVar 1) (TmVar 0) (TmVar 5)
                    HD6b Hy2 Hs HT'_6 Hy2s_T') as Hs_T'.
      assert (Htr6 : muIPV_nd G6 (SubT' :: D6) (Trace_at (TmVar 6) (TmVar 5))).
      { change (TmVar 6) with (tm_shift (tm_shift (tm_shift (tm_shift (tm_shift (TmVar 1)))))).
        change (TmVar 5) with (tm_shift (tm_shift (tm_shift (tm_shift (tm_shift (TmVar 0)))))).
        rewrite <- !fm_shift_Trace_at.
        apply ND_Hyp; [reflexivity | exact HD6b | do 9 right; left; reflexivity]. }
      pose proof (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Htr6)) as Hstep6.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G6 (SubT' :: D6) TyW2 TyLW2 (TmVar 2) (TmVar 5) _
                    Hy1 HT'_6 Hstep6 Hy1_T') as Hstep6_1.
      change (muIPV_nd G6 (SubT' :: D6)
                (FmBForallSub TyW2 TyLW2 (TmVar 5)
                  (FmBForallSub TyLW2 TyLW2 (TmVar 6)
                    (FmImp
                      (FmSub TyLW2 TyLW2
                        (TmCons TyW2 (TmVar 4) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                        (TmVar 7))
                      (FmEq TyW2 (TmVar 4) (TmAppW2 (TmVar 1) (TmVar 1))))))) in Hstep6_1.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G6 (SubT' :: D6) TyW2 TyLW2 (TmVar 1) (TmVar 5) _
                    Hy2 HT'_6 Hstep6_1 Hy2_T') as Hstep6_2.
      change (muIPV_nd G6 (SubT' :: D6)
                (FmBForallSub TyLW2 TyLW2 (TmVar 5)
                  (FmImp
                    (FmSub TyLW2 TyLW2
                      (TmCons TyW2 (TmVar 3) (TmCons TyW2 (TmVar 2) (TmVar 0)))
                      (TmVar 6))
                    (FmEq TyW2 (TmVar 3) (TmAppW2 (TmVar 2) (TmVar 2)))))) in Hstep6_2.
      pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                    G6 (SubT' :: D6) TyLW2 TyLW2 (TmVar 0) (TmVar 5) _
                    Hs HT'_6 Hstep6_2 Hs_T') as Hstep6_3.
      change (muIPV_nd G6 (SubT' :: D6)
                (FmImp
                  (FmSub TyLW2 TyLW2
                    (TmCons TyW2 (TmVar 2) (TmCons TyW2 (TmVar 1) (TmVar 0)))
                    (TmVar 5))
                  (FmEq TyW2 (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 1))))) in Hstep6_3.
      eapply ND_ImpE; [exact Hstep6_3 | exact HsubT'].
Qed.

(** *** Intuitionistic [\mu\mathsf{IPV} + \Sigma_1(\Delta^{\sqsubset}_0)\text{-}\mathsf{IND}] Proves [\forall w^{\mathsf{W}_2}.\, \Theta(w)] *)

Inductive muIPV_Sigma1Ind_axiom : ctx -> fm -> Prop :=
| Ax_S1I_Base : forall G phi,
    muPV_axiom Intuitionistic G phi ->
    muIPV_Sigma1Ind_axiom G phi
| Ax_S1I_SubInd : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    is_Sigma1_Delta0 phi ->
    muIPV_Sigma1Ind_axiom G (SubInd_fm Intuitionistic tau rho u phi).

Definition muIPV_Sigma1Ind_prv : ctx -> fm -> Prop :=
  hilbert_prv Intuitionistic muIPV_Sigma1Ind_axiom.

Lemma muIPV_Sigma1Ind_axiom_wf : forall G phi,
  muIPV_Sigma1Ind_axiom G phi ->
  wf_fm G phi.
Proof.
  intros G phi Hax; destruct Hax.
  - apply (muPV_axiom_wf Intuitionistic); exact H.
  - apply wf_fm_SubInd; auto.
Qed.

Lemma is_Sigma1_Delta0_ren : forall phi xi,
  is_Sigma1_Delta0 phi ->
  is_Sigma1_Delta0 (fm_ren xi phi).
Proof.
  intros phi xi H; revert xi; induction H; intro xi; simpl.
  - apply S1D0_Base, is_Delta0_ren; exact H.
  - apply S1D0_Exists, IHis_Sigma1_Delta0.
Qed.

Lemma hilbert_lift_ax : forall m (Ax1 Ax2 : ctx -> fm -> Prop) G phi,
  (forall G0 psi, Ax1 G0 psi -> Ax2 G0 psi) ->
  hilbert_prv m Ax1 G phi ->
  hilbert_prv m Ax2 G phi.
Proof.
  exact hilbert_ax_mono.
Qed.

Theorem prop_3_9_provable_totality :
  muIPV_Sigma1Ind_prv [] (FmForall TyW2 Theta_fm).
Proof.
  pose proof (gen_list_ind_nd muIPV_Sigma1Ind_axiom [] TyTwo Theta_fm
                muIPV_Sigma1Ind_axiom_wf
                Ax_S1I_Base
                eq_refl
                (wf_fm_Theta_fm [] eq_refl)) as Hind_gen.
  assert (Hax_inst :
    muIPV_Sigma1Ind_axiom [TyW2]
      (SubInd_fm Intuitionistic TyW2 TyW2 (TmVar 0) (fm_ren (up_ren S) Theta_fm))).
  { apply Ax_S1I_SubInd.
    - reflexivity.
    - apply T_Var; reflexivity.
    - apply (wf_fm_ren [TyW2] [TyW2; TyW2] (up_ren S) Theta_fm (wf_fm_Theta_fm [] eq_refl));
        [reflexivity | intros [|k] a Hk; exact Hk].
    - apply is_Sigma1_Delta0_ren, is_Sigma1_Delta0_Theta_fm. }
  specialize (Hind_gen Hax_inst).
  apply (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic muIPV_Sigma1Ind_axiom
                  muIPV_Sigma1Ind_axiom_wf [] (FmForall TyW2 Theta_fm))).
  assert (Hbase_nd : nd_prv Intuitionistic muIPV_Sigma1Ind_axiom [] [] (fm_subst0 (TmNil TyTwo) Theta_fm)).
  { apply (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic muIPV_Sigma1Ind_axiom
                    muIPV_Sigma1Ind_axiom_wf [] _)).
    eapply hilbert_lift_ax; [exact Ax_S1I_Base | exact theta_base_prv]. }
  assert (Hstep_nd : nd_prv Intuitionistic muIPV_Sigma1Ind_axiom [] [] (list_ind_step_fm TyTwo Theta_fm)).
  { apply (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic muIPV_Sigma1Ind_axiom
                    muIPV_Sigma1Ind_axiom_wf [] _)).
    eapply hilbert_lift_ax; [exact Ax_S1I_Base | exact theta_step_prv]. }
  eapply ND_ImpE; [exact Hind_gen | apply ND_AndI; [exact Hbase_nd | exact Hstep_nd]].
Qed.

(** *** Semantic Exponential Lower Bound and Polynomial Non-Witnessability (Proposition 3.9) *)

Fixpoint val_list_len (v : val) : nat :=
  match v with
  | VFold (VInr (VPair _ tl)) => S (val_list_len tl)
  | _ => 0
  end.

Lemma val_list_len_le_size : forall v : val,
  val_list_len v <= val_size v.
Proof.
  assert (Hgen : forall n v, val_depth v <= n -> val_list_len v <= val_size v).
  { induction n as [|n IH]; intros v Hn.
    - destruct v; simpl in Hn |- *; lia.
    - destruct v as [| | | | w]; try (simpl; lia).
      destruct w as [| | p | |]; try (simpl; lia).
      destruct p as [| | | a tl |]; try (simpl; lia).
      simpl in Hn |- *; pose proof (IH tl ltac:(lia)); lia. }
  intro v; apply (Hgen (val_depth v) v (Nat.le_refl _)).
Qed.

Lemma wf_val_TyList_inv : forall tau v,
  is_closed tau = true ->
  wf_val v (TyList tau) = true ->
  v = VFold (VInl VUnit) \/
  exists a tl,
    v = VFold (VInr (VPair a tl)) /\
    wf_val a tau = true /\
    wf_val tl (TyList tau) = true.
Proof.
  intros tau v Htau Hwf.
  destruct v as [| | | | w]; [discriminate | discriminate | discriminate | discriminate |].
  change (wf_val (VFold w) (TyList tau)) with (wf_val w (unfold_mu (FList tau))) in Hwf.
  rewrite (unfold_mu_FList tau) in Hwf.
  destruct w as [| u | p | |]; simpl in Hwf; try discriminate.
  - destruct u; simpl in Hwf; try discriminate; left; reflexivity.
  - destruct p as [| | | a tl |]; simpl in Hwf; try discriminate.
    apply andb_true_iff in Hwf as [Ha Htl].
    right; exists a, tl; auto.
Qed.

Lemma eval_ListLen_Var0_ext : forall tau v eta1 eta2,
  eval_tm (scons v eta1) (TmListLen tau (TmVar 0)) =
  eval_tm (scons v eta2) (TmListLen tau (TmVar 0)).
Proof.
  intros tau v eta1 eta2.
  assert (Hren : tm_ren (fun _ => 0) (TmListLen tau (TmVar 0)) = TmListLen tau (TmVar 0))
    by reflexivity.
  transitivity (eval_tm (fun _ => v) (TmListLen tau (TmVar 0))).
  - rewrite <- Hren at 1; rewrite eval_tm_ren; reflexivity.
  - symmetry; rewrite <- Hren at 1; rewrite eval_tm_ren; reflexivity.
Qed.

Lemma eval_ListLen_Var0 : forall tau v eta,
  is_closed tau = true ->
  wf_val v (TyList tau) = true ->
  eval_tm (scons v eta) (TmListLen tau (TmVar 0)) = nat_to_tally (val_list_len v).
Proof.
  intros tau v eta Htau.
  rewrite (eval_ListLen_Var0_ext tau v eta (fun _ => VUnit)).
  set (eta0 := fun _ : nat => VUnit).
  assert (Hgen : forall n u,
    val_depth u <= n ->
    wf_val u (TyList tau) = true ->
    eval_tm (scons u eta0) (TmListLen tau (TmVar 0)) = nat_to_tally (val_list_len u)).
  { induction n as [|n IH]; intros u Hn Hu.
    - destruct u; simpl in Hn; try lia; simpl in Hu; discriminate.
    - destruct (wf_val_TyList_inv tau u Htau Hu) as [-> | [a [tl [-> [Ha Htl]]]]].
      + pose proof (muIPV_sound [] _ eta0 (list_len_nil_prv tau Htau) (wf_env_nil eta0)) as Hnil.
        cbn [sat_fm] in Hnil.
        assert (Hsub : tm_subst0 (TmNil tau) (TmListLen tau (TmVar 0)) = TmListLen tau (TmNil tau))
          by (unfold tm_subst0; rewrite tm_subst_ListLen; reflexivity).
        rewrite <- Hsub, eval_tm_subst0 in Hnil.
        exact Hnil.
      + pose proof (muIPV_sound [] _ eta0 (list_len_cons_prv tau Htau) (wf_env_nil eta0)) as Hcons.
        cbn [sat_fm] in Hcons.
        specialize (Hcons a Ha tl Htl); cbn [sat_fm] in Hcons.
        set (eta2 := scons tl (scons a eta0)) in Hcons.
        assert (HsubL :
          tm_subst0 (TmCons tau (TmVar 1) (TmVar 0)) (TmListLen tau (TmVar 0)) =
          TmListLen tau (TmCons tau (TmVar 1) (TmVar 0)))
          by (unfold tm_subst0; rewrite tm_subst_ListLen; reflexivity).
        rewrite <- HsubL, eval_tm_subst0 in Hcons.
        change (eval_tm eta2 (TmCons tau (TmVar 1) (TmVar 0)))
          with (VFold (VInr (VPair a tl))) in Hcons.
        rewrite (eval_ListLen_Var0_ext tau (VFold (VInr (VPair a tl))) eta2 eta0) in Hcons.
        change (eval_tm eta2 (TmSucc (TmListLen tau (TmVar 0))))
          with (VFold (VInr (eval_tm eta2 (TmListLen tau (TmVar 0))))) in Hcons.
        unfold eta2 in Hcons; rewrite (eval_ListLen_Var0_ext tau tl (scons a eta0) eta0) in Hcons.
        rewrite (IH tl ltac:(simpl in Hn; lia) Htl) in Hcons.
        exact Hcons. }
  intro Hv; apply (Hgen (val_depth v) v (Nat.le_refl _) Hv).
Qed.

Lemma eval_AppW2_Var1_Var0_ext : forall u v eta1 eta2,
  eval_tm (scons v (scons u eta1)) (TmAppW2 (TmVar 1) (TmVar 0)) =
  eval_tm (scons v (scons u eta2)) (TmAppW2 (TmVar 1) (TmVar 0)).
Proof.
  intros u v eta1 eta2.
  set (r0 := scons 0 (scons 1 (fun _ : nat => 0))).
  assert (Hren : tm_ren r0 (TmAppW2 (TmVar 1) (TmVar 0)) = TmAppW2 (TmVar 1) (TmVar 0))
    by (rewrite tm_ren_AppW2; reflexivity).
  rewrite <- Hren at 1; rewrite eval_tm_ren.
  symmetry; rewrite <- Hren at 1; rewrite eval_tm_ren.
  apply eval_tm_ext; intros [| [|k]]; reflexivity.
Qed.

Lemma eval_AppW2_len : forall u v eta,
  wf_val u TyW2 = true ->
  wf_val v TyW2 = true ->
  val_list_len (eval_tm (scons v (scons u eta)) (TmAppW2 (TmVar 1) (TmVar 0))) =
  val_list_len u + val_list_len v.
Proof.
  intros u v eta Hu Hv.
  rewrite (eval_AppW2_Var1_Var0_ext u v eta (fun _ => VUnit)).
  set (eta0 := fun _ : nat => VUnit).
  assert (Hgen : forall n w,
    val_depth w <= n ->
    wf_val w TyW2 = true ->
    val_list_len (eval_tm (scons v (scons w eta0)) (TmAppW2 (TmVar 1) (TmVar 0))) =
    val_list_len w + val_list_len v).
  { induction n as [|n IH]; intros w Hn Hw.
    - destruct w; simpl in Hn; try lia; simpl in Hw; discriminate.
    - destruct (wf_val_TyList_inv TyTwo w eq_refl Hw) as [-> | [d [tl [-> [Hd Htl]]]]].
      + pose proof (muIPV_sound [] _ eta0 app_W2_nil_prv (wf_env_nil eta0)) as Hnil.
        cbn [sat_fm] in Hnil; specialize (Hnil v Hv); cbn [sat_fm] in Hnil.
        assert (Hsub :
          tm_subst (scons (TmVar 0) (scons (TmNil TyTwo) TmVar)) (TmAppW2 (TmVar 1) (TmVar 0)) =
          TmAppW2 (TmNil TyTwo) (TmVar 0))
          by (rewrite tm_subst_AppW2; reflexivity).
        rewrite <- Hsub, eval_tm_subst in Hnil.
        assert (Heq :
          eval_tm (fun x => eval_tm (scons v eta0) (scons (TmVar 0) (scons (TmNil TyTwo) TmVar) x))
                  (TmAppW2 (TmVar 1) (TmVar 0)) =
          eval_tm (scons v (scons (VFold (VInl VUnit)) eta0)) (TmAppW2 (TmVar 1) (TmVar 0))).
        { transitivity (eval_tm (scons v (scons (VFold (VInl VUnit)) (scons v eta0)))
                                (TmAppW2 (TmVar 1) (TmVar 0))).
          - apply eval_tm_ext; intros [| [|k]]; reflexivity.
          - apply eval_AppW2_Var1_Var0_ext. }
        rewrite Heq in Hnil; change (eval_tm (scons v eta0) (TmVar 0)) with v in Hnil.
        rewrite Hnil; reflexivity.
      + pose proof (muIPV_sound [] _ eta0 app_W2_cons_prv (wf_env_nil eta0)) as Hcons.
        cbn [sat_fm] in Hcons; specialize (Hcons d Hd tl Htl v Hv); cbn [sat_fm] in Hcons.
        set (eta3 := scons v (scons tl (scons d eta0))) in Hcons.
        assert (HsubL :
          tm_subst (scons (TmVar 0) (scons (TmCons TyTwo (TmVar 2) (TmVar 1)) TmVar))
                   (TmAppW2 (TmVar 1) (TmVar 0)) =
          TmAppW2 (TmCons TyTwo (TmVar 2) (TmVar 1)) (TmVar 0))
          by (rewrite tm_subst_AppW2; reflexivity).
        rewrite <- HsubL, eval_tm_subst in Hcons.
        assert (HeqL :
          eval_tm (fun x => eval_tm eta3 (scons (TmVar 0) (scons (TmCons TyTwo (TmVar 2) (TmVar 1)) TmVar) x))
                  (TmAppW2 (TmVar 1) (TmVar 0)) =
          eval_tm (scons v (scons (VFold (VInr (VPair d tl))) eta0)) (TmAppW2 (TmVar 1) (TmVar 0))).
        { transitivity (eval_tm (scons v (scons (VFold (VInr (VPair d tl))) eta3))
                                (TmAppW2 (TmVar 1) (TmVar 0))).
          - apply eval_tm_ext; intros [| [|k]]; reflexivity.
          - apply eval_AppW2_Var1_Var0_ext. }
        rewrite HeqL in Hcons.
        change (eval_tm eta3 (TmCons TyTwo (TmVar 2) (TmAppW2 (TmVar 1) (TmVar 0))))
          with (VFold (VInr (VPair d (eval_tm eta3 (TmAppW2 (TmVar 1) (TmVar 0)))))) in Hcons.
        unfold eta3 in Hcons; rewrite (eval_AppW2_Var1_Var0_ext tl v (scons d eta0) eta0) in Hcons.
        rewrite Hcons; cbn [val_list_len].
        rewrite (IH tl ltac:(simpl in Hn; lia) Htl); reflexivity. }
  apply (Hgen (val_depth u) u (Nat.le_refl _) Hu).
Qed.

Lemma sem_sub_LW2_hd : forall y r,
  sem_sub TyW2 y TyLW2 (VFold (VInr (VPair y r))) = true.
Proof.
  intros y r.
  change (sem_sub TyW2 y TyLW2 (VFold (VInr (VPair y r))))
    with ((ty_eqb TyW2 TyLW2 && val_eqb y (VFold (VInr (VPair y r)))) ||
          ((ty_eqb TyW2 (unfold_mu (FList TyW2)) && val_eqb y (VInr (VPair y r))) ||
           ((ty_eqb TyW2 (TyProd TyW2 TyLW2) && val_eqb y (VPair y r)) ||
            (sem_sub TyW2 y TyW2 y || sem_sub TyW2 y TyLW2 r)))).
  rewrite (sem_sub_refl TyW2 y), !orb_true_r; reflexivity.
Qed.

Lemma sem_sub_LW2_tl : forall y r,
  sem_sub TyLW2 r TyLW2 (VFold (VInr (VPair y r))) = true.
Proof.
  intros y r.
  change (sem_sub TyLW2 r TyLW2 (VFold (VInr (VPair y r))))
    with ((ty_eqb TyLW2 TyLW2 && val_eqb r (VFold (VInr (VPair y r)))) ||
          ((ty_eqb TyLW2 (unfold_mu (FList TyW2)) && val_eqb r (VInr (VPair y r))) ||
           ((ty_eqb TyLW2 (TyProd TyW2 TyLW2) && val_eqb r (VPair y r)) ||
            (sem_sub TyLW2 r TyW2 y || sem_sub TyLW2 r TyLW2 r)))).
  rewrite (sem_sub_refl TyLW2 r), !orb_true_r; reflexivity.
Qed.

(** Proposition 3.9 (Semantic Exponential Growth in [\mathfrak{M}]):
    Whenever [\mathfrak{M} \models \mathsf{Trace}(w, T)], the trace [T] is
    non-empty with head word [y_{\mathrm{hd}}] of length [2^{|w|}] and
    constructor size [|T| > 2^{|w|}]. *)
Theorem prop_3_9_semantic_exp : forall v_w v_T eta,
  wf_val v_w TyW2 = true ->
  wf_val v_T TyLW2 = true ->
  sat_fm (scons v_T (scons v_w eta)) Trace_fm ->
  exists y_hd v_tl,
    v_T = VFold (VInr (VPair y_hd v_tl)) /\
    val_list_len y_hd = Nat.pow 2 (val_list_len v_w) /\
    Nat.pow 2 (val_list_len v_w) < val_size v_T.
Proof.
  intros v_w v_T eta Hvw HvT Hsat.
  set (eta0 := scons v_T (scons v_w eta)) in *.
  destruct Hsat as [[_ Hlen] [Hbase Hstep]].
  (* 1. Extract val_list_len v_T = S (val_list_len v_w) *)
  assert (Hlen_eq : val_list_len v_T = S (val_list_len v_w)).
  { cbn [sat_fm Trace_len_fm] in Hlen.
    unfold eta0 in Hlen at 1.
    rewrite (eval_ListLen_Var0 TyW2 v_T (scons v_w eta) eq_refl HvT) in Hlen.
    change (eval_tm eta0 (TmSucc (TmListLen TyTwo (TmVar 1))))
      with (VFold (VInr (eval_tm eta0 (TmListLen TyTwo (TmVar 1))))) in Hlen.
    assert (Hsh : TmListLen TyTwo (TmVar 1) = tm_ren S (TmListLen TyTwo (TmVar 0)))
      by reflexivity.
    rewrite Hsh, eval_tm_ren in Hlen.
    change (fun x => eta0 (S x)) with (scons v_w eta) in Hlen.
    rewrite (eval_ListLen_Var0 TyTwo v_w eta eq_refl Hvw) in Hlen.
    change (VFold (VInr (nat_to_tally (val_list_len v_w))))
      with (nat_to_tally (S (val_list_len v_w))) in Hlen.
    apply (f_equal tally_to_nat) in Hlen.
    rewrite !tally_to_nat_of_nat in Hlen; exact Hlen. }
  (* 2. Spine induction over all non-empty suffixes S_sub <= v_T *)
  assert (Hspine : forall k S_sub,
    wf_val S_sub TyLW2 = true ->
    sem_sub TyLW2 S_sub TyLW2 v_T = true ->
    val_list_len S_sub = S k ->
    exists y_hd v_tl,
      S_sub = VFold (VInr (VPair y_hd v_tl)) /\
      val_list_len y_hd = Nat.pow 2 k).
  { induction k as [|k IH]; intros S_sub HwfS HsubS HlenS.
    - destruct (wf_val_TyList_inv TyW2 S_sub eq_refl HwfS) as [-> | [y0 [tl [-> [Hy0 Htl]]]]];
        [simpl in HlenS; discriminate |].
      simpl in HlenS; injection HlenS as Hlen_tl.
      destruct (wf_val_TyList_inv TyW2 tl eq_refl Htl) as [-> | [a2 [tl2 [-> _]]]];
        [| simpl in Hlen_tl; discriminate].
      assert (Hy0_T : sem_sub TyW2 y0 TyLW2 v_T = true)
        by (eapply sem_sub_trans; [apply sem_sub_LW2_hd | exact HsubS]).
      cbn [sat_fm Trace_base_fm FmBForallSub] in Hbase.
      pose proof (Hbase y0 Hy0 Hy0_T HsubS) as Hy0_eq.
      change (eval_tm (scons y0 eta0) (TmVar 0)) with y0 in Hy0_eq.
      change (eval_tm (scons y0 eta0) TmWord1)
        with (VFold (VInr (VPair (VInl VUnit) (VFold (VInl VUnit))))) in Hy0_eq.
      exists y0, (VFold (VInl VUnit)); split; [reflexivity | subst y0; reflexivity].
    - destruct (wf_val_TyList_inv TyW2 S_sub eq_refl HwfS) as [-> | [y1 [tl [-> [Hy1 Htl]]]]];
        [simpl in HlenS; discriminate |].
      simpl in HlenS; injection HlenS as Hlen_tl.
      assert (Hy1_T : sem_sub TyW2 y1 TyLW2 v_T = true)
        by (eapply sem_sub_trans; [apply sem_sub_LW2_hd | exact HsubS]).
      assert (Htl_T : sem_sub TyLW2 tl TyLW2 v_T = true)
        by (eapply sem_sub_trans; [apply sem_sub_LW2_tl | exact HsubS]).
      destruct (IH tl Htl Htl_T Hlen_tl) as [y2 [s [Htl_eq Hy2_len]]].
      subst tl.
      assert (Hy2_s : wf_val y2 TyW2 = true /\ wf_val s TyLW2 = true).
      { destruct (wf_val_TyList_inv TyW2 (VFold (VInr (VPair y2 s))) eq_refl Htl)
          as [Hbad | [a [b [Heq [Ha Hb]]]]]; [discriminate |].
        inversion Heq; subst; auto. }
      destruct Hy2_s as [Hy2 Hs].
      assert (Hy2_T : sem_sub TyW2 y2 TyLW2 v_T = true)
        by (eapply sem_sub_trans; [apply sem_sub_LW2_hd | exact Htl_T]).
      assert (Hs_T : sem_sub TyLW2 s TyLW2 v_T = true)
        by (eapply sem_sub_trans; [apply sem_sub_LW2_tl | exact Htl_T]).
      cbn [sat_fm Trace_step_fm FmBForallSub] in Hstep.
      pose proof (Hstep y1 Hy1 Hy1_T y2 Hy2 Hy2_T s Hs Hs_T HsubS) as Hy1_eq.
      set (eta3 := scons s (scons y2 (scons y1 eta0))) in Hy1_eq.
      change (eval_tm eta3 (TmVar 2)) with y1 in Hy1_eq.
      assert (HsubA :
        tm_subst (scons (TmVar 1) (scons (TmVar 1) TmVar)) (TmAppW2 (TmVar 1) (TmVar 0)) =
        TmAppW2 (TmVar 1) (TmVar 1))
        by (rewrite tm_subst_AppW2; reflexivity).
      rewrite <- HsubA, eval_tm_subst in Hy1_eq.
      assert (HeqA :
        eval_tm (fun x => eval_tm eta3 (scons (TmVar 1) (scons (TmVar 1) TmVar) x))
                (TmAppW2 (TmVar 1) (TmVar 0)) =
        eval_tm (scons y2 (scons y2 eta0)) (TmAppW2 (TmVar 1) (TmVar 0))).
      { transitivity (eval_tm (scons y2 (scons y2 eta3))
                              (TmAppW2 (TmVar 1) (TmVar 0))).
        - apply eval_tm_ext; intros [| [|m]]; reflexivity.
        - apply eval_AppW2_Var1_Var0_ext. }
      rewrite HeqA in Hy1_eq.
      exists y1, (VFold (VInr (VPair y2 s))); split; [reflexivity |].
      rewrite Hy1_eq, (eval_AppW2_len y2 y2 eta0 Hy2 Hy2), Hy2_len; simpl; lia. }
  destruct (Hspine (val_list_len v_w) v_T HvT (sem_sub_refl TyLW2 v_T) Hlen_eq)
    as [y_hd [v_tl [HvT_eq Hy_len]]].
  exists y_hd, v_tl; split; [exact HvT_eq | split; [exact Hy_len |]].
  subst v_T; simpl.
  pose proof (val_list_len_le_size y_hd); pose proof (val_size_pos v_tl); lia.
Qed.

(** *** Univariate Polynomial Majorant and Asymptotic Exponential Separation *)

Fixpoint mpoly_coeff (p : mpoly) : nat :=
  match p with
  | MPConst c => S c
  | MPVar _ => 1
  | MPAdd p1 p2 => mpoly_coeff p1 + mpoly_coeff p2
  | MPMul p1 p2 => mpoly_coeff p1 * mpoly_coeff p2
  end.

Fixpoint mpoly_deg (p : mpoly) : nat :=
  match p with
  | MPConst _ => 0
  | MPVar _ => 1
  | MPAdd p1 p2 => mpoly_deg p1 + mpoly_deg p2
  | MPMul p1 p2 => mpoly_deg p1 + mpoly_deg p2
  end.

Local Lemma pow_pos_local : forall M a,
  1 <= M ->
  1 <= Nat.pow M a.
Proof.
  intros M a HM; induction a; simpl; [lia | nia].
Qed.

Local Lemma pow_add_r_local : forall a b c,
  Nat.pow a (b + c) = Nat.pow a b * Nat.pow a c.
Proof.
  intros a b c; induction b as [|b IH]; simpl; [lia | rewrite IH; nia].
Qed.

Local Lemma pow_mul_r_local : forall a b c,
  Nat.pow (Nat.pow a b) c = Nat.pow a (b * c).
Proof.
  intros a b c; induction c as [|c IH]; simpl.
  - replace (b * 0) with 0 by lia; reflexivity.
  - rewrite IH, <- pow_add_r_local; f_equal; lia.
Qed.

Local Lemma pow_mono_exp_local : forall M a b,
  1 <= M ->
  a <= b ->
  Nat.pow M a <= Nat.pow M b.
Proof.
  intros M a b HM Hle; induction Hle as [|b Hle IH]; [lia |].
  simpl; pose proof (pow_pos_local M b HM); nia.
Qed.

Lemma mpoly_univar_bound : forall p xs M,
  1 <= M ->
  (forall x, xs x <= M) ->
  eval_mpoly xs p <= mpoly_coeff p * Nat.pow M (mpoly_deg p).
Proof.
  induction p as [c | i | p1 IH1 p2 IH2 | p1 IH1 p2 IH2]; intros xs M HM Hxs; simpl.
  - lia.
  - specialize (Hxs i); lia.
  - pose proof (IH1 xs M HM Hxs) as H1.
    pose proof (IH2 xs M HM Hxs) as H2.
    pose proof (pow_mono_exp_local M (mpoly_deg p1) (mpoly_deg p1 + mpoly_deg p2) HM ltac:(lia)).
    pose proof (pow_mono_exp_local M (mpoly_deg p2) (mpoly_deg p1 + mpoly_deg p2) HM ltac:(lia)).
    nia.
  - pose proof (IH1 xs M HM Hxs) as H1.
    pose proof (IH2 xs M HM Hxs) as H2.
    rewrite pow_add_r_local; nia.
Qed.

Local Lemma x_le_pow2 : forall x : nat,
  x <= Nat.pow 2 x.
Proof.
  induction x as [|x IH]; simpl; [lia |].
  pose proof (pow_pos_local 2 x ltac:(lia)); lia.
Qed.

Local Lemma pow2_strict_mono : forall a b : nat,
  a < b ->
  Nat.pow 2 a < Nat.pow 2 b.
Proof.
  intros a b Hab; induction Hab as [|b Hab IH]; simpl.
  - pose proof (pow_pos_local 2 a ltac:(lia)); lia.
  - lia.
Qed.

Local Lemma two_r_plus_1_le_pow2 : forall r : nat,
  3 <= r ->
  2 * r + 1 <= Nat.pow 2 r.
Proof.
  intros r Hr; induction Hr as [|r Hr IH]; simpl in *; lia.
Qed.

Local Lemma sq_le_pow2 : forall r : nat,
  4 <= r ->
  r * r <= Nat.pow 2 r.
Proof.
  intros r Hr; induction Hr as [|r Hr IH]; [simpl; lia |].
  pose proof (two_r_plus_1_le_pow2 r ltac:(lia)); simpl in *; nia.
Qed.

Fixpoint zero_word (n : nat) : val :=
  match n with
  | 0 => VFold (VInl VUnit)
  | S n' => VFold (VInr (VPair (VInl VUnit) (zero_word n')))
  end.

Lemma wf_val_zero_word : forall n : nat,
  wf_val (zero_word n) TyW2 = true.
Proof.
  induction n; simpl; auto.
Qed.

Lemma val_list_len_zero_word : forall n : nat,
  val_list_len (zero_word n) = n.
Proof.
  induction n; simpl; auto.
Qed.

Lemma val_size_zero_word : forall n : nat,
  val_size (zero_word n) = 5 * n + 3.
Proof.
  induction n; simpl; lia.
Qed.

Lemma pow_base_mono_local : forall a b k,
  a <= b ->
  Nat.pow a k <= Nat.pow b k.
Proof.
  intros a b k Hab; induction k; simpl; [lia | nia].
Qed.

(** Proposition 3.9 (Non-Witnessability by Any [\mu\mathsf{PV}]-Term in [\mathfrak{M}]):
    No Cobham-bounded [\mu\mathsf{PV}]-term [t_{\mathrm{wit}} : [\mathsf{W}_2] \to (\mathsf{W}_2)^*]
    can witness [\Theta(w)] across all binary words in the standard model [\mathfrak{M}]. *)
Theorem prop_3_9_no_muPV_witness : forall t_wit,
  has_type [TyW2] t_wit TyLW2 ->
  ~ (forall eta, wf_env [TyW2] eta -> sat_fm eta (fm_subst0 t_wit Trace_fm)).
Proof.
  intros t_wit Ht Hwit.
  set (C := mpoly_coeff (size_poly t_wit)).
  set (D := mpoly_deg (size_poly t_wit)).
  set (m := 4 + C + 4 * D).
  set (n := Nat.pow 2 m).
  set (eta_n := fun _ : nat => zero_word n).
  assert (Henv : wf_env [TyW2] eta_n).
  { intros [| [|x]] s Hnth; simpl in Hnth; try discriminate.
    inversion Hnth; subst; apply wf_val_zero_word. }
  pose proof (eval_tm_wf [TyW2] t_wit TyLW2 eta_n Ht Henv) as Hwf_out.
  pose proof (Hwit eta_n Henv) as Hsat0.
  unfold fm_subst0 in Hsat0; rewrite sat_fm_subst in Hsat0.
  assert (Hsat : sat_fm (scons (eval_tm eta_n t_wit) (scons (zero_word n) eta_n)) Trace_fm).
  { eapply sat_fm_ext; [| exact Hsat0].
    intros [| [|x]]; reflexivity. }
  destruct (prop_3_9_semantic_exp (zero_word n) (eval_tm eta_n t_wit) eta_n
              (wf_val_zero_word n) Hwf_out Hsat)
    as [y_hd [v_tl [_ [_ Hexp_lb]]]].
  rewrite val_list_len_zero_word in Hexp_lb.
  (* Upper bound via Theorem 2.11(a) (poly_size_soundness) *)
  pose proof (poly_size_soundness t_wit eta_n) as Hpoly.
  assert (Hn_pos : 1 <= n) by (unfold n; apply pow_pos_local; lia).
  set (M := Nat.pow 2 (3 + m)).
  assert (HM_eq : M = 8 * n) by (unfold M, n; simpl; lia).
  assert (HM_pos : 1 <= M) by lia.
  assert (Hxs_le : forall x, val_size (eta_n x) <= M).
  { intro x; unfold eta_n; rewrite val_size_zero_word; lia. }
  pose proof (mpoly_univar_bound (size_poly t_wit) (fun x => val_size (eta_n x)) M HM_pos Hxs_le) as Huniv.
  fold C D in Huniv.
  assert (HMD : Nat.pow M D = Nat.pow 2 ((3 + m) * D))
    by (unfold M; apply pow_mul_r_local).
  pose proof (x_le_pow2 C) as HC_pow2.
  assert (Hub1 : C * Nat.pow M D <= Nat.pow 2 (C + (3 + m) * D)).
  { rewrite HMD, pow_add_r_local; nia. }
  assert (Hexp_lt : C + (3 + m) * D < n).
  { assert (Hsq : C + (3 + m) * D < m * m) by (unfold m; nia).
    pose proof (sq_le_pow2 m ltac:(unfold m; lia)) as Hpow.
    unfold n; lia. }
  pose proof (pow2_strict_mono (C + (3 + m) * D) n Hexp_lt) as Hpow_lt.
  lia.
Qed.

Lemma is_Delta0_Trace_at : forall w0 t0,
  is_Delta0 (Trace_at w0 t0).
Proof.
  intros w0 t0; unfold Trace_at.
  repeat (apply D0_And || apply D0_BExistsSub || apply D0_BForallSub
          || apply D0_Imp || apply D0_Eq || apply D0_Sub).
Qed.

Lemma is_Delta0_subst0_Trace_fm : forall t_wit,
  is_Delta0 (fm_subst0 t_wit Trace_fm).
Proof.
  intro t_wit.
  assert (Heq : fm_subst0 t_wit Trace_fm = Trace_at (TmVar 0) t_wit).
  { unfold fm_subst0.
    transitivity (fm_subst (scons t_wit (scons (TmVar 0) (fun k => TmVar (S k)))) Trace_fm).
    - apply fm_subst_ext; intros [| [|k]]; reflexivity.
    - apply fm_subst_Trace_fm. }
  rewrite Heq; apply is_Delta0_Trace_at.
Qed.

(** Proposition 3.9 (Unprovability of Any Witnessing [\mu\mathsf{PV}]-Term in
    [\mu\mathsf{IPV}], [\mu\mathsf{PV}], and every level [\mu S^i_2]): *)
Corollary prop_3_9_unprovable_witness_in_muIPV : forall t_wit,
  has_type [TyW2] t_wit TyLW2 ->
  ~ muIPV_prv [TyW2] (fm_subst0 t_wit Trace_fm).
Proof.
  intros t_wit Ht Hprv.
  apply (prop_3_9_no_muPV_witness t_wit Ht).
  intros eta Henv; exact (muIPV_sound [TyW2] _ eta Hprv Henv).
Qed.

Corollary prop_3_9_unprovable_witness_in_muPV : forall t_wit,
  has_type [TyW2] t_wit TyLW2 ->
  ~ muPV_prv [TyW2] (fm_subst0 t_wit Trace_fm).
Proof.
  intros t_wit Ht Hprv.
  apply (prop_3_9_no_muPV_witness t_wit Ht).
  intros eta Henv.
  exact (muPV_sound_Delta0 [TyW2] _ eta (is_Delta0_subst0_Trace_fm t_wit) Hprv Henv).
Qed.

Corollary prop_3_9_unprovable_witness_in_muSi2 : forall i t_wit,
  has_type [TyW2] t_wit TyLW2 ->
  ~ muSi2_prv i [TyW2] (fm_subst0 t_wit Trace_fm).
Proof.
  intros i t_wit Ht Hprv.
  apply (prop_3_9_no_muPV_witness t_wit Ht).
  intros eta Henv.
  exact (muSi2_sound_Delta0 i [TyW2] _ eta (is_Delta0_subst0_Trace_fm t_wit) Hprv Henv).
Qed.


