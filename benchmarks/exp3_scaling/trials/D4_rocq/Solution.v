From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

(* ========================================================================= *)
(* 1. Natural deduction & substitution helpers                               *)
(* ========================================================================= *)

Definition ipv_wf := muPV_axiom_wf Intuitionistic.

Definition ipv_ax G Delta phi HDelta Hax :=
  ND_Ax Intuitionistic (muPV_axiom Intuitionistic) G Delta phi HDelta Hax.

Definition ipv_hyp G Delta phi Hwf HDelta Hin :=
  ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) G Delta phi Hwf HDelta Hin.

Definition ipv_weak G Delta rho phi Hc H :=
  ND_Weak Intuitionistic (muPV_axiom Intuitionistic) G Delta rho phi Hc H.

Definition ipv_eq_refl G Delta sig t HDelta Ht :=
  ND_EqI Intuitionistic (muPV_axiom Intuitionistic) G Delta sig t HDelta Ht.

Definition ipv_eq_sym G Delta sig s t Hs Ht H :=
  nd_eq_sym Intuitionistic (muPV_axiom Intuitionistic) ipv_wf G Delta sig s t Hs Ht H.

Definition ipv_eq_e G Delta sig s t phi Hwf Heq Hp :=
  ND_EqE Intuitionistic (muPV_axiom Intuitionistic) G Delta sig s t phi Hwf Heq Hp.

Definition ipv_from_nil G Delta phi Hwf H :=
  nd_from_nil Intuitionistic (muPV_axiom Intuitionistic) ipv_wf G Delta phi Hwf H.

Definition ipv_weaken1 G Delta chi phi Hwf H :=
  nd_weaken1 Intuitionistic (muPV_axiom Intuitionistic) ipv_wf G Delta chi phi Hwf H.

Definition ipv_imp_i G Delta phi psi Hwf H :=
  ND_ImpI Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi Hwf H.

Definition ipv_imp_e G Delta phi psi H1 H2 :=
  ND_ImpE Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi H1 H2.

Definition ipv_and_i G Delta phi psi H1 H2 :=
  ND_AndI Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi H1 H2.

Definition ipv_and_e1 G Delta phi psi H :=
  ND_AndE1 Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi H.

Definition ipv_and_e2 G Delta phi psi H :=
  ND_AndE2 Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi H.

Definition ipv_or_i1 G Delta phi psi Hwf H :=
  ND_OrI1 Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi Hwf H.

Definition ipv_or_i2 G Delta phi psi Hwf H :=
  ND_OrI2 Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi Hwf H.

Definition ipv_or_e G Delta phi psi chi H0 H1 H2 :=
  ND_OrE Intuitionistic (muPV_axiom Intuitionistic) G Delta phi psi chi H0 H1 H2.

Definition ipv_forall_i G Delta sig phi Hc Hwfc HDelta H :=
  ND_ForallI Intuitionistic (muPV_axiom Intuitionistic) G Delta sig phi Hc Hwfc HDelta H.

Definition ipv_forall_e G Delta sig phi t Ht H :=
  ND_ForallE Intuitionistic (muPV_axiom Intuitionistic) G Delta sig phi t Ht H.

Definition ipv_exists_e G Delta sig phi psi Hwf H1 H2 :=
  ND_ExistsE Intuitionistic (muPV_axiom Intuitionistic) G Delta sig phi psi Hwf H1 H2.

Lemma up_ren_ext : forall f g, (forall i, f i = g i) -> forall i, up_ren f i = up_ren g i.
Proof.
  intros f g H [|i]; simpl; [reflexivity | f_equal; apply H].
Qed.

Lemma tm_ren_ext : forall f g, (forall i, f i = g i) -> forall t, tm_ren f t = tm_ren g t.
Proof.
  fix IHt 4.
  intros f g H [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; try reflexivity;
    try (f_equal; apply IHt; assumption).
  - f_equal; apply H.
  - f_equal; [apply IHt; assumption | apply IHt; apply up_ren_ext; assumption | apply IHt; apply up_ren_ext; assumption].
  - f_equal; [apply IHt; assumption |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [apply IHt; apply up_ren_ext; assumption | exact IHb].
  - f_equal; [apply IHt; assumption | apply IHt; apply up_ren_ext; assumption | apply IHt; assumption].
Qed.

Lemma fm_ren_ext : forall f g, (forall i, f i = g i) -> forall phi, fm_ren f phi = fm_ren g phi.
Proof.
  intros f g H phi; revert f g H.
  induction phi; intros f g H; simpl; try reflexivity;
    try (f_equal; try apply (tm_ren_ext f g H);
         [apply IHphi1 | apply IHphi2]; assumption).
  - f_equal; [apply (tm_ren_ext f g H) | apply (tm_ren_ext f g H)].
  - f_equal; [apply (tm_ren_ext f g H) | apply (tm_ren_ext f g H)].
  - f_equal; apply IHphi; apply up_ren_ext; assumption.
  - f_equal; apply IHphi; apply up_ren_ext; assumption.
Qed.

Lemma tm_ren_ren : forall xi1 xi2 t,
  tm_ren xi1 (tm_ren xi2 t) = tm_ren (fun i => xi1 (xi2 i)) t.
Proof.
  fix IHt 3.
  intros xi1 xi2 [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; try reflexivity;
    try (f_equal; apply IHt).
  - f_equal; [apply IHt | |];
      rewrite IHt; apply tm_ren_ext; intros [|i]; simpl; reflexivity.
  - f_equal; [apply IHt |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [rewrite IHt; apply tm_ren_ext; intros [|i]; simpl; reflexivity | exact IHb].
  - f_equal; [apply IHt | rewrite IHt; apply tm_ren_ext; intros [|i]; simpl; reflexivity | apply IHt].
Qed.

Lemma up_subst_ext : forall f g, (forall i, f i = g i) -> forall i,
  up_tm f i = up_tm g i.
Proof.
  intros f g H [|i]; unfold up_tm; simpl; [reflexivity | f_equal; apply H].
Qed.

Lemma tm_subst_ext : forall f g, (forall i, f i = g i) -> forall t, tm_subst f t = tm_subst g t.
Proof.
  fix IHt 4.
  intros f g H [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; [apply H | ..];
    try reflexivity;
    try (f_equal; apply IHt; assumption).
  - f_equal; [apply IHt; assumption | apply IHt; apply up_subst_ext; assumption | apply IHt; apply up_subst_ext; assumption].
  - f_equal; [apply IHt; assumption |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [apply IHt; apply up_subst_ext; assumption | exact IHb].
  - f_equal; [apply IHt; assumption | apply IHt; apply up_subst_ext; assumption | apply IHt; assumption].
Qed.

Lemma fm_subst_ext : forall f g, (forall i, f i = g i) -> forall phi, fm_subst f phi = fm_subst g phi.
Proof.
  intros f g H phi; revert f g H.
  induction phi; intros f g H; simpl; try reflexivity;
    try (f_equal; try apply (tm_subst_ext f g H);
         [apply IHphi1 | apply IHphi2]; assumption).
  - f_equal; [apply (tm_subst_ext f g H) | apply (tm_subst_ext f g H)].
  - f_equal; [apply (tm_subst_ext f g H) | apply (tm_subst_ext f g H)].
  - f_equal; apply IHphi; apply up_subst_ext; assumption.
  - f_equal; apply IHphi; apply up_subst_ext; assumption.
Qed.

Lemma tm_subst_ren : forall sigma xi t,
  tm_subst sigma (tm_ren xi t) = tm_subst (fun i => sigma (xi i)) t.
Proof.
  fix IHt 3.
  intros sigma xi [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; [reflexivity | ..];
    try reflexivity;
    try (f_equal; apply IHt).
  - f_equal; [apply IHt | |];
      rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity.
  - f_equal; [apply IHt |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | exact IHb].
  - f_equal; [apply IHt | rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | apply IHt].
Qed.

Lemma fm_subst_ren : forall sigma xi phi,
  fm_subst sigma (fm_ren xi phi) = fm_subst (fun i => sigma (xi i)) phi.
Proof.
  intros sigma xi phi; revert sigma xi.
  induction phi; intros sigma xi; simpl; try reflexivity;
    try (f_equal; try apply tm_subst_ren; try apply IHphi1; try apply IHphi2).
  - rewrite IHphi. apply fm_subst_ext. intros [|i]; unfold up_tm; simpl; reflexivity.
  - rewrite IHphi. apply fm_subst_ext. intros [|i]; unfold up_tm; simpl; reflexivity.
Qed.

Lemma tm_ren_subst : forall xi sigma t,
  tm_ren xi (tm_subst sigma t) = tm_subst (fun i => tm_ren xi (sigma i)) t.
Proof.
  fix IHt 3.
  intros xi sigma [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; [reflexivity | ..];
    try reflexivity;
    try (f_equal; apply IHt).
  - f_equal; [apply IHt
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite !tm_ren_ren; apply tm_ren_ext; intros k; reflexivity])
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite !tm_ren_ren; apply tm_ren_ext; intros k; reflexivity])].
  - f_equal; [apply IHt |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [(rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite !tm_ren_ren; apply tm_ren_ext; intros k; reflexivity]) | exact IHb].
  - f_equal; [apply IHt
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite !tm_ren_ren; apply tm_ren_ext; intros k; reflexivity])
             | apply IHt].
Qed.

Lemma tm_subst_id : forall t, tm_subst TmVar t = t.
Proof.
  fix IHt 1.
  intros [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; [reflexivity | ..];
    try reflexivity;
    try (f_equal; apply IHt).
  - f_equal; [apply IHt
             | etransitivity; [apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | apply IHt]
             | etransitivity; [apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | apply IHt]].
  - f_equal; [apply IHt |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [etransitivity; [apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | apply IHt] | exact IHb].
  - f_equal; [apply IHt | (etransitivity; [apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | apply IHt]) | apply IHt].
Qed.

Lemma tm_subst_scons_shift : forall arg t, tm_subst (scons arg TmVar) (tm_shift t) = t.
Proof. exact tm_subst0_shift. Qed.

Lemma tm_subst_scons_renS : forall arg t, tm_subst (scons arg TmVar) (tm_ren S t) = t.
Proof. exact tm_subst0_shift. Qed.

Lemma iter_br_subst0 : forall F sig step b t,
  tm_subst (up_tm (scons t TmVar)) (tm_ren (up_ren S) step) = step ->
  tm_subst0 t (TmIter F sig (TmVar 0) (tm_ren (up_ren S) step) (tm_shift b)) =
  TmIter F sig t step b.
Proof.
  intros F sig step b t Hstep.
  unfold tm_subst0; simpl.
  rewrite Hstep.
  f_equal.
  exact (tm_subst0_shift t b).
Qed.

Lemma fm_subst_id : forall phi, fm_subst TmVar phi = phi.
Proof.
  induction phi; simpl; try reflexivity;
    try (f_equal; try apply tm_subst_id; assumption).
  - f_equal; etransitivity; [apply fm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | exact IHphi].
  - f_equal; etransitivity; [apply fm_subst_ext; intros [|i]; unfold up_tm; simpl; reflexivity | exact IHphi].
Qed.

Lemma tm_subst_comp : forall s1 s2 t,
  tm_subst s1 (tm_subst s2 t) = tm_subst (fun i => tm_subst s1 (s2 i)) t.
Proof.
  fix IHt 3.
  intros s1 s2 [n|s r| |a b|r|r|a b r|a b r|r u v|F r|r|F v bs|r|m n|m n|F sig u step b];
    simpl; [reflexivity | ..];
    try reflexivity;
    try (f_equal; apply IHt).
  - f_equal; [apply IHt
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intros k; reflexivity])
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intros k; reflexivity])].
  - f_equal; [apply IHt |].
    induction bs as [|s rest IHb]; simpl; [reflexivity |].
    f_equal; [(rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intros k; reflexivity]) | exact IHb].
  - f_equal; [apply IHt
             | (rewrite IHt; apply tm_subst_ext; intros [|i]; unfold up_tm; simpl; [reflexivity | unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; apply tm_subst_ext; intros k; reflexivity])
             | apply IHt].
Qed.

Lemma fm_subst_comp : forall s1 s2 phi,
  fm_subst s1 (fm_subst s2 phi) = fm_subst (fun i => tm_subst s1 (s2 i)) phi.
Proof.
  intros s1 s2 phi; revert s1 s2.
  induction phi; intros s1 s2; simpl; try reflexivity;
    try (f_equal; try apply tm_subst_comp; try apply IHphi1; try apply IHphi2).
  - rewrite IHphi. apply fm_subst_ext. intros [|i]; unfold up_tm; simpl; [reflexivity |].
    unfold tm_shift. rewrite tm_subst_ren, tm_ren_subst. apply tm_subst_ext. intros k; reflexivity.
  - rewrite IHphi. apply fm_subst_ext. intros [|i]; unfold up_tm; simpl; [reflexivity |].
    unfold tm_shift. rewrite tm_subst_ren, tm_ren_subst. apply tm_subst_ext. intros k; reflexivity.
Qed.

Lemma has_type_wf_ctx : forall G t sig, has_type G t sig -> wf_ctx G = true.
Proof.
  fix IH 4.
  intros G t sig H. destruct H; try assumption; eapply IH; eassumption.
Qed.

Lemma has_type_ren : forall G t sig, has_type G t sig ->
  forall G' xi,
    wf_ctx G' = true ->
    (forall x s, nth_error G x = Some s -> nth_error G' (xi x) = Some s) ->
    has_type G' (tm_ren xi t) sig.
Proof.
  refine ((fix IH G t sig (H : has_type G t sig) {struct H} :
             forall G' xi, wf_ctx G' = true ->
             (forall x s, nth_error G x = Some s -> nth_error G' (xi x) = Some s) ->
             has_type G' (tm_ren xi t) sig := _
           with IHb G alphas betas bs (Hb : has_type_branches G alphas betas bs) {struct Hb} :
             forall G' xi, wf_ctx G' = true ->
             (forall x s, nth_error G x = Some s -> nth_error G' (xi x) = Some s) ->
             has_type_branches G' alphas betas (map (tm_ren (up_ren xi)) bs) := _
           for IH)).
  - destruct H; intros G' xi HG' Hnth; simpl.
    + apply T_Var; [exact HG' | apply Hnth; assumption].
    + apply T_Absurd; [assumption | apply (IH _ _ _ H); assumption].
    + apply T_Unit; exact HG'.
    + apply T_Pair; [apply (IH _ _ _ H) | apply (IH _ _ _ H0)]; assumption.
    + eapply T_Fst; apply (IH _ _ _ H); assumption.
    + eapply T_Snd; apply (IH _ _ _ H); assumption.
    + apply T_Inl; [assumption | apply (IH _ _ _ H0); assumption].
    + apply T_Inr; [assumption | apply (IH _ _ _ H0); assumption].
    + assert (Hwfs : wf_ctx (sigma :: G) = true) by (eapply has_type_wf_ctx; eassumption).
      assert (Hwft : wf_ctx (tau :: G) = true) by (eapply has_type_wf_ctx; eassumption).
      simpl in Hwfs, Hwft.
      apply andb_prop in Hwfs as [Hs _]. apply andb_prop in Hwft as [Htau _].
      eapply T_Case.
      * apply (IH _ _ _ H); assumption.
      * apply (IH _ _ _ H0); [simpl; rewrite Hs, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]].
      * apply (IH _ _ _ H1); [simpl; rewrite Htau, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]].
    + apply T_In; [assumption | apply (IH _ _ _ H0); assumption].
    + apply T_Out; apply (IH _ _ _ H); assumption.
    + eapply (T_Map G' F alphas betas _ _ HG' H0 H1 H2 H3).
      * apply (IH _ _ _ H4); assumption.
      * apply (IHb _ _ _ _ H5); assumption.
    + eapply T_Norm; apply (IH _ _ _ H); assumption.
    + apply T_Add; [apply (IH _ _ _ H) | apply (IH _ _ _ H0)]; assumption.
    + apply T_Mul; [apply (IH _ _ _ H) | apply (IH _ _ _ H0)]; assumption.
    + assert (Hwfstep : wf_ctx (ty_subst0 sigma F :: G) = true) by (eapply has_type_wf_ctx; eassumption).
      simpl in Hwfstep. apply andb_prop in Hwfstep as [Hsf _].
      eapply (T_Iter G' F sigma tau _ _ _ H).
      * apply (IH _ _ _ H0); assumption.
      * apply (IH _ _ _ H1); [simpl; rewrite Hsf, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]].
      * apply (IH _ _ _ H2); assumption.
  - destruct Hb; intros G' xi HG' Hnth; simpl.
    + apply TB_Nil.
    + assert (Hwf_a : wf_ctx (a :: G) = true) by (eapply has_type_wf_ctx; eassumption).
      simpl in Hwf_a. apply andb_prop in Hwf_a as [Ha _].
      apply TB_Cons.
      * apply (IH _ _ _ H); [simpl; rewrite Ha, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]].
      * apply (IHb _ _ _ _ Hb); assumption.
Qed.

Lemma has_type_shift : forall G rho t sig,
  is_closed rho = true -> has_type G t sig -> has_type (rho :: G) (tm_shift t) sig.
Proof.
  intros G rho t sig Hrho Ht.
  apply (has_type_ren G t sig Ht (rho :: G) S).
  - simpl. rewrite Hrho, (has_type_wf_ctx _ _ _ Ht). reflexivity.
  - intros x s Hx. exact Hx.
Qed.

Lemma wf_fm_ren : forall G phi, wf_fm G phi ->
  forall G' xi,
    wf_ctx G' = true ->
    (forall x s, nth_error G x = Some s -> nth_error G' (xi x) = Some s) ->
    wf_fm G' (fm_ren xi phi).
Proof.
  intros G phi H. induction H; intros G' xi HG' Hnth; simpl.
  - apply WF_Bot; exact HG'.
  - apply WF_Top; exact HG'.
  - apply WF_Eq; eapply has_type_ren; eassumption.
  - apply WF_Sub; eapply has_type_ren; eassumption.
  - apply WF_And; [apply IHwf_fm1 | apply IHwf_fm2]; assumption.
  - apply WF_Or; [apply IHwf_fm1 | apply IHwf_fm2]; assumption.
  - apply WF_Imp; [apply IHwf_fm1 | apply IHwf_fm2]; assumption.
  - apply WF_Forall; [assumption | apply IHwf_fm; [simpl; rewrite H, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]]].
  - apply WF_Exists; [assumption | apply IHwf_fm; [simpl; rewrite H, HG'; reflexivity | intros [|k] s0 Hk; simpl in *; [exact Hk | apply Hnth; exact Hk]]].
Qed.

Lemma wf_fm_shift : forall G rho phi,
  is_closed rho = true -> wf_fm G phi -> wf_fm (rho :: G) (fm_shift phi).
Proof.
  intros G rho phi Hrho Hwf.
  apply (wf_fm_ren G phi Hwf (rho :: G) S).
  - simpl. rewrite Hrho.
    assert (HG : wf_ctx G = true).
    { induction Hwf; try assumption; try (eapply has_type_wf_ctx; eassumption).
      simpl in IHHwf. apply andb_prop in IHHwf as [_ HG]; exact HG.
      simpl in IHHwf. apply andb_prop in IHHwf as [_ HG]; exact HG. }
    rewrite HG. reflexivity.
  - intros x s Hx. exact Hx.
Qed.

Lemma ipv_weak_closed_ctx :
  forall G psi,
    wf_ctx G = true ->
    fm_shift psi = psi ->
    muIPV_nd [] [] psi ->
    muIPV_nd G [] psi.
Proof.
  intros G psi HG Hsh H.
  induction G as [|rho G' IH].
  - exact H.
  - simpl in HG. apply andb_prop in HG as [Hrho HG'].
    rewrite <- Hsh. change [] with (map fm_shift []).
    exact (ipv_weak G' [] rho psi Hrho (IH HG')).
Qed.

(* ========================================================================= *)
(* 2. Equality, arithmetic, substructure, and induction combinators          *)
(* ========================================================================= *)

Lemma ipv_sub_refl : forall G Delta sig t,
  is_closed sig = true -> Forall (wf_fm G) Delta -> has_type G t sig ->
  muIPV_nd G Delta (FmSub sig sig t t).
Proof.
  intros G Delta sig t Hc HD Ht. exact (sub_refl_nd sig G Delta t Hc HD Ht).
Qed.

Lemma ipv_sub_trans : forall G Delta sig rho tau x y z,
  Forall (wf_fm G) Delta ->
  has_type G x sig -> has_type G y rho -> has_type G z tau ->
  muIPV_nd G Delta (FmSub sig rho x y) ->
  muIPV_nd G Delta (FmSub rho tau y z) ->
  muIPV_nd G Delta (FmSub sig tau x z).
Proof.
  intros G Delta sig rho tau x y z HD Hx Hy Hz H1 H2.
  eapply ipv_imp_e.
  - apply ipv_ax; [exact HD | apply Ax_S5_Trans; eassumption].
  - apply ipv_and_i; assumption.
Qed.

Lemma ipv_norm_mono : forall G Delta sig tau x y,
  Forall (wf_fm G) Delta ->
  has_type G x sig -> has_type G y tau ->
  muIPV_nd G Delta (FmSub sig tau x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)).
Proof.
  intros G Delta sig tau x y HD Hx Hy H.
  eapply ipv_imp_e; [| exact H].
  apply ipv_ax; [exact HD | apply Ax_S5_NormMono; assumption].
Qed.

Lemma ipv_sub_eq_l : forall G Delta sig tau x x' y,
  is_closed sig = true ->
  has_type G x sig -> has_type G x' sig -> has_type G y tau ->
  muIPV_nd G Delta (FmEq sig x x') ->
  muIPV_nd G Delta (FmSub sig tau x y) ->
  muIPV_nd G Delta (FmSub sig tau x' y).
Proof.
  intros G Delta sig tau x x' y Hc Hx Hx' Hy Heq Hsub.
  pose (phi := FmSub sig tau (TmVar 0) (tm_shift y)).
  assert (Hwf : wf_fm (sig :: G) phi).
  { apply WF_Sub; [apply T_Var; [simpl; rewrite Hc, (has_type_wf_ctx _ _ _ Hx); reflexivity | reflexivity] | apply has_type_shift; assumption]. }
  assert (Hbase : muIPV_nd G Delta (fm_subst0 x phi)).
  { unfold phi; simpl. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS. exact Hsub. }
  pose proof (ipv_eq_e G Delta sig x x' phi Hwf Heq Hbase) as Hres.
  unfold phi in Hres; simpl in Hres. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hres. exact Hres.
Qed.

Lemma ipv_sub_eq_r : forall G Delta sig tau x y y',
  is_closed tau = true ->
  has_type G x sig -> has_type G y tau -> has_type G y' tau ->
  muIPV_nd G Delta (FmEq tau y y') ->
  muIPV_nd G Delta (FmSub sig tau x y) ->
  muIPV_nd G Delta (FmSub sig tau x y').
Proof.
  intros G Delta sig tau x y y' Hc Hx Hy Hy' Heq Hsub.
  pose (phi := FmSub sig tau (tm_shift x) (TmVar 0)).
  assert (Hwf : wf_fm (tau :: G) phi).
  { apply WF_Sub; [apply has_type_shift; assumption | apply T_Var; [simpl; rewrite Hc, (has_type_wf_ctx _ _ _ Hx); reflexivity | reflexivity]]. }
  assert (Hbase : muIPV_nd G Delta (fm_subst0 y phi)).
  { unfold phi; simpl. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS. exact Hsub. }
  pose proof (ipv_eq_e G Delta tau y y' phi Hwf Heq Hbase) as Hres.
  unfold phi in Hres; simpl in Hres. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hres. exact Hres.
Qed.

Lemma ipv_succ_cong : forall G Delta m1 m2,
  has_type G m1 TyN1 -> has_type G m2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmSucc m1) (TmSucc m2)).
Proof.
  intros G Delta m1 m2 Hm1 Hm2 Heq.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta TyN1 TyN1 (TmSucc (TmVar 0)) m1 m2); [| exact Heq].
  apply T_In; [reflexivity | apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HwfG | reflexivity]]].
Qed.

Lemma ipv_norm_cong : forall G Delta sig t1 t2,
  is_closed sig = true ->
  has_type G t1 sig -> has_type G t2 sig ->
  muIPV_nd G Delta (FmEq sig t1 t2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm t1) (TmNorm t2)).
Proof.
  intros G Delta sig t1 t2 Hc Ht1 Ht2 Heq.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta sig TyN1 (TmNorm (TmVar 0)) t1 t2); [| exact Heq].
  eapply T_Norm. apply T_Var; [simpl; rewrite Hc, HwfG; reflexivity | reflexivity].
Qed.

Lemma ipv_add_cong : forall G Delta m1 m2 n1 n2,
  has_type G m1 TyN1 -> has_type G m2 TyN1 ->
  has_type G n1 TyN1 -> has_type G n2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 m1 m2) ->
  muIPV_nd G Delta (FmEq TyN1 n1 n2) ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m1 n1) (TmAdd m2 n2)).
Proof.
  intros G Delta m1 m2 n1 n2 Hm1 Hm2 Hn1 Hn2 Hm Hn.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd m1 n1) (TmAdd m2 n1))).
  { pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (TmVar 0) (tm_shift n1)) m1 m2) as Hc.
    simpl in Hc. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hc. apply Hc; [| exact Hm].
    apply T_Add; [apply T_Var; [simpl; exact HwfG | reflexivity] | apply has_type_shift; [reflexivity | exact Hn1]]. }
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd m2 n1) (TmAdd m2 n2))).
  { pose proof (ipv_eq_cong G Delta TyN1 TyN1 (TmAdd (tm_shift m2) (TmVar 0)) n1 n2) as Hc.
    simpl in Hc. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hc. apply Hc; [| exact Hn].
    apply T_Add; [apply has_type_shift; [reflexivity | exact Hm2] | apply T_Var; [simpl; exact HwfG | reflexivity]]. }
  exact (ipv_eq_trans G Delta TyN1 _ _ _ H1 H2).
Qed.

Lemma ipv_pair_cong : forall G Delta s1 s2 a1 a2 b1 b2,
  is_closed s1 = true -> is_closed s2 = true ->
  has_type G a1 s1 -> has_type G a2 s1 ->
  has_type G b1 s2 -> has_type G b2 s2 ->
  muIPV_nd G Delta (FmEq s1 a1 a2) ->
  muIPV_nd G Delta (FmEq s2 b1 b2) ->
  muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b2)).
Proof.
  intros G Delta s1 s2 a1 a2 b1 b2 Hs1 Hs2 Ha1 Ha2 Hb1 Hb2 Ha Hb.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (H1 : muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a1 b1) (TmPair a2 b1))).
  { pose proof (ipv_eq_cong G Delta s1 (TyProd s1 s2) (TmPair (TmVar 0) (tm_shift b1)) a1 a2) as Hc.
    simpl in Hc. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hc. apply Hc; [| exact Ha].
    apply T_Pair; [apply T_Var; [simpl; rewrite Hs1, HwfG; reflexivity | reflexivity] | apply has_type_shift; assumption]. }
  assert (H2 : muIPV_nd G Delta (FmEq (TyProd s1 s2) (TmPair a2 b1) (TmPair a2 b2))).
  { pose proof (ipv_eq_cong G Delta s2 (TyProd s1 s2) (TmPair (tm_shift a2) (TmVar 0)) b1 b2) as Hc.
    simpl in Hc. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hc. apply Hc; [| exact Hb].
    apply T_Pair; [apply has_type_shift; assumption | apply T_Var; [simpl; rewrite Hs2, HwfG; reflexivity | reflexivity]]. }
  exact (ipv_eq_trans G Delta (TyProd s1 s2) _ _ _ H1 H2).
Qed.

Lemma ipv_case_scrut_cong : forall G Delta s1 s2 rho r1 r2 u v,
  is_closed s1 = true -> is_closed s2 = true ->
  has_type G r1 (TySum s1 s2) -> has_type G r2 (TySum s1 s2) ->
  has_type (s1 :: G) u rho -> has_type (s2 :: G) v rho ->
  muIPV_nd G Delta (FmEq (TySum s1 s2) r1 r2) ->
  muIPV_nd G Delta (FmEq rho (TmCase r1 u v) (TmCase r2 u v)).
Proof.
  intros G Delta s1 s2 rho r1 r2 u v Hs1 Hs2 Hr1 Hr2 Hu Hv Heq.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hcs : is_closed (TySum s1 s2) = true) by (simpl; rewrite Hs1, Hs2; reflexivity).
  pose (f := TmCase (TmVar 0) (tm_ren (up_ren S) u) (tm_ren (up_ren S) v)).
  assert (Hf : has_type (TySum s1 s2 :: G) f rho).
  { unfold f. eapply T_Case.
    - apply T_Var; [simpl; rewrite Hcs, HwfG; reflexivity | reflexivity].
    - apply (has_type_ren (s1 :: G) u rho Hu (s1 :: TySum s1 s2 :: G) (up_ren S)).
      + simpl; rewrite Hs1, Hcs, HwfG; reflexivity.
      + intros [|k] s Hk; simpl in *; exact Hk.
    - apply (has_type_ren (s2 :: G) v rho Hv (s2 :: TySum s1 s2 :: G) (up_ren S)).
      + simpl; rewrite Hs2, Hcs, HwfG; reflexivity.
      + intros [|k] s Hk; simpl in *; exact Hk. }
  pose proof (ipv_eq_cong G Delta (TySum s1 s2) rho f r1 r2 Hf Heq) as Hc.
  assert (Hsub : forall r, tm_subst0 r f = TmCase r u v).
  { intros r. unfold f, tm_subst0; simpl; f_equal;
      (rewrite tm_subst_ren;
       etransitivity; [apply tm_subst_ext; intros [|k]; unfold up_tm; simpl; reflexivity | apply tm_subst_id]). }
  rewrite !Hsub in Hc. exact Hc.
Qed.

Lemma inst1_prv : forall sig phi,
  is_closed sig = true ->
  fm_shift (FmForall sig phi) = FmForall sig phi ->
  muIPV_prv [sig] phi ->
  forall G Delta t,
    wf_ctx G = true -> Forall (wf_fm G) Delta -> has_type G t sig ->
    muIPV_nd G Delta (fm_subst0 t phi).
Proof.
  intros sig phi Hsig Hsh Hprv G Delta t HG HD Ht.
  pose proof (prv_to_ipv [sig] [] phi (Forall_nil _) Hprv) as Hnd.
  pose proof (ipv_forall_i [] [] sig phi Hsig eq_refl (Forall_nil _) Hnd) as Hfa.
  pose proof (ipv_weak_closed_ctx G _ HG Hsh Hfa) as Hw.
  pose proof (ipv_from_nil G Delta _ HD Hw) as Hd.
  exact (ipv_forall_e G Delta sig phi t Ht Hd).
Qed.

Lemma inst2_prv : forall s0 s1 phi,
  is_closed s0 = true -> is_closed s1 = true ->
  fm_shift (FmForall s1 (FmForall s0 phi)) = FmForall s1 (FmForall s0 phi) ->
  muIPV_prv [s0; s1] phi ->
  forall G Delta t0 t1,
    wf_ctx G = true -> Forall (wf_fm G) Delta -> has_type G t0 s0 -> has_type G t1 s1 ->
    muIPV_nd G Delta (fm_subst (scons t0 (scons t1 TmVar)) phi).
Proof.
  intros s0 s1 phi Hs0 Hs1 Hsh Hprv G Delta t0 t1 HG HD Ht0 Ht1.
  pose proof (prv_to_ipv [s0; s1] [] phi (Forall_nil _) Hprv) as Hnd.
  assert (Hw1 : wf_ctx [s1] = true) by (simpl; rewrite Hs1; reflexivity).
  pose proof (ipv_forall_i [s1] [] s0 phi Hs0 Hw1 (Forall_nil _) Hnd) as Hfa1.
  pose proof (ipv_forall_i [] [] s1 (FmForall s0 phi) Hs1 eq_refl (Forall_nil _) Hfa1) as Hfa2.
  pose proof (ipv_weak_closed_ctx G _ HG Hsh Hfa2) as Hw.
  pose proof (ipv_from_nil G Delta _ HD Hw) as Hd.
  pose proof (ipv_forall_e G Delta s1 (FmForall s0 phi) t1 Ht1 Hd) as He1.
  simpl in He1.
  pose proof (ipv_forall_e G Delta s0 _ t0 Ht0 He1) as He2.
  unfold fm_subst0 in He2. rewrite fm_subst_comp in He2.
  erewrite fm_subst_ext in He2; [exact He2 |].
  intros [|[|k]]; unfold up_tm; simpl; [reflexivity | apply tm_subst0_shift | reflexivity].
Qed.

Lemma inst3_prv : forall s0 s1 s2 phi,
  is_closed s0 = true -> is_closed s1 = true -> is_closed s2 = true ->
  fm_shift (FmForall s2 (FmForall s1 (FmForall s0 phi))) = FmForall s2 (FmForall s1 (FmForall s0 phi)) ->
  muIPV_prv [s0; s1; s2] phi ->
  forall G Delta t0 t1 t2,
    wf_ctx G = true -> Forall (wf_fm G) Delta ->
    has_type G t0 s0 -> has_type G t1 s1 -> has_type G t2 s2 ->
    muIPV_nd G Delta (fm_subst (scons t0 (scons t1 (scons t2 TmVar))) phi).
Proof.
  intros s0 s1 s2 phi Hs0 Hs1 Hs2 Hsh Hprv G Delta t0 t1 t2 HG HD Ht0 Ht1 Ht2.
  pose proof (prv_to_ipv [s0; s1; s2] [] phi (Forall_nil _) Hprv) as Hnd.
  assert (Hw2 : wf_ctx [s2] = true) by (simpl; rewrite Hs2; reflexivity).
  assert (Hw12 : wf_ctx [s1; s2] = true) by (simpl; rewrite Hs1, Hs2; reflexivity).
  pose proof (ipv_forall_i [s1; s2] [] s0 phi Hs0 Hw12 (Forall_nil _) Hnd) as Hf1.
  pose proof (ipv_forall_i [s2] [] s1 (FmForall s0 phi) Hs1 Hw2 (Forall_nil _) Hf1) as Hf2.
  pose proof (ipv_forall_i [] [] s2 _ Hs2 eq_refl (Forall_nil _) Hf2) as Hf3.
  pose proof (ipv_weak_closed_ctx G _ HG Hsh Hf3) as Hw.
  pose proof (ipv_from_nil G Delta _ HD Hw) as Hd.
  pose proof (ipv_forall_e G Delta s2 _ t2 Ht2 Hd) as He1.
  pose proof (ipv_forall_e G Delta s1 _ t1 Ht1 He1) as He2.
  pose proof (ipv_forall_e G Delta s0 _ t0 Ht0 He2) as He3.
  unfold fm_subst0 in He3. rewrite !fm_subst_comp in He3.
  erewrite fm_subst_ext in He3; [exact He3 |].
  intros [|[|[|k]]]; unfold up_tm; simpl.
  - reflexivity.
  - apply tm_subst0_shift.
  - unfold tm_shift. rewrite tm_subst_ren, tm_subst_ren.
    etransitivity; [apply tm_subst_ext; intros j; unfold up_tm; simpl; reflexivity | apply tm_subst_id].
  - reflexivity.
Qed.

Lemma add_zero_r_nd : forall G Delta t,
  Forall (wf_fm G) Delta -> has_type G t TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd t TmZeroN1) t).
Proof.
  intros G Delta t HD Ht.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  exact (inst1_prv TyN1 _ eq_refl eq_refl add_zero_r_prv G Delta t HG HD Ht).
Qed.

Lemma add_succ_r_nd : forall G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m (TmSucc n)) (TmSucc (TmAdd m n))).
Proof.
  intros G Delta m n HD Hm Hn.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  exact (inst2_prv TyN1 TyN1 _ eq_refl eq_refl eq_refl add_succ_r_prv G Delta m n HG HD Hm Hn).
Qed.

Lemma le_add_l_nd : forall G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 n (TmAdd m n)).
Proof.
  intros G Delta m n HD Hm Hn.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  exact (inst2_prv TyN1 TyN1 _ eq_refl eq_refl eq_refl le_add_l_prv G Delta m n HG HD Hm Hn).
Qed.

Lemma le_add_r_nd : forall G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 m (TmAdd m n)).
Proof.
  intros G Delta m n HD Hm Hn.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  exact (inst2_prv TyN1 TyN1 _ eq_refl eq_refl eq_refl le_add_r_prv G Delta m n HG HD Hm Hn).
Qed.

Lemma add_le_mono_l_nd : forall G Delta a b c,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 -> has_type G c TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b c) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a b) (TmAdd a c)).
Proof.
  intros G Delta a b c HD Ha Hb Hc Hbc.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyN1 TyN1 TyN1 _ eq_refl eq_refl eq_refl eq_refl add_le_mono_l_prv G Delta a b c HG HD Ha Hb Hc) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hbc).
Qed.

Lemma add_le_mono_r_nd : forall G Delta a b c,
  Forall (wf_fm G) Delta ->
  has_type G a TyN1 -> has_type G b TyN1 -> has_type G c TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a b) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a c) (TmAdd b c)).
Proof.
  intros G Delta a b c HD Ha Hb Hc Hab.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyN1 TyN1 TyN1 _ eq_refl eq_refl eq_refl eq_refl add_le_mono_r_prv G Delta a b c HG HD Ha Hb Hc) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hab).
Qed.

Lemma add_le_mono_nd : forall G Delta a1 a2 b1 b2,
  Forall (wf_fm G) Delta ->
  has_type G a1 TyN1 -> has_type G a2 TyN1 ->
  has_type G b1 TyN1 -> has_type G b2 TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 a1 a2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 b1 b2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd a1 b1) (TmAdd a2 b2)).
Proof.
  intros G Delta a1 a2 b1 b2 HD Ha1 Ha2 Hb1 Hb2 Ha Hb.
  eapply ipv_sub_trans; [exact HD | apply T_Add; eassumption | apply T_Add; eassumption | apply T_Add; eassumption | |].
  - apply add_le_mono_r_nd; assumption.
  - apply add_le_mono_l_nd; assumption.
Qed.

Lemma list_ind_apply :
  forall G tau phi,
    is_closed tau = true ->
    is_closed (TyList tau) = true ->
    wf_ctx G = true ->
    wf_fm (TyList tau :: G) phi ->
    is_Delta0 phi ->
    muIPV_nd G [] (fm_subst0 (TmNil tau) phi) ->
    muIPV_nd (TyList tau :: tau :: G)
      [fm_ren (up_ren S) phi]
      (fm_subst (scons (TmCons tau (TmVar 1) (TmVar 0)) (fun i => TmVar (S (S i)))) phi) ->
    muIPV_prv (TyList tau :: G) phi.
Proof.
  intros G tau phi Htau Hltau HG Hwf Hd0 Hbase Hstep.
  pose proof (lemma_3_8_b_list_ind G tau phi Htau Hwf Hd0) as Hind.
  pose proof (prv_to_ipv G [] _ (Forall_nil _) Hind) as Hind_nd.
  unfold list_ind_fm, list_ind_step_fm in Hind_nd.
  assert (HwftauG : wf_ctx (tau :: G) = true) by (simpl; rewrite Htau, HG; reflexivity).
  assert (Hwfant : wf_fm (TyList tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (TyList tau :: G) phi Hwf).
    - simpl; rewrite Hltau, HwftauG; reflexivity.
    - intros [|k] s Hk; simpl in *; exact Hk. }
  assert (Hstep_nd : muIPV_nd G [] (list_ind_step_fm tau phi)).
  { unfold list_ind_step_fm.
    apply ipv_forall_i; [exact Htau | exact HG | apply Forall_nil |].
    apply ipv_forall_i; [exact Hltau | exact HwftauG | apply Forall_nil |].
    apply ipv_imp_i; [exact Hwfant | exact Hstep]. }
  pose proof (ipv_imp_e G [] _ _ Hind_nd (ipv_and_i G [] _ _ Hbase Hstep_nd)) as Hfa.
  pose proof (ipv_weak G [] (TyList tau) _ Hltau Hfa) as Hw.
  simpl in Hw.
  assert (Hvar0 : has_type (TyList tau :: G) (TmVar 0) (TyList tau)).
  { apply T_Var; [simpl; rewrite Hltau, HG; reflexivity | reflexivity]. }
  pose proof (ipv_forall_e (TyList tau :: G) [] (TyList tau) (fm_ren (up_ren S) phi) (TmVar 0) Hvar0 Hw) as He.
  unfold fm_subst0 in He. rewrite fm_subst_ren in He.
  erewrite fm_subst_ext in He; [| intros [|k]; simpl; reflexivity].
  rewrite fm_subst_id in He.
  exact (ipv_to_prv (TyList tau :: G) phi He).
Qed.

(* ========================================================================= *)
(* 3. Typing helpers and TyTwo / norm / substructure lemmas                  *)
(* ========================================================================= *)

Lemma ht_ff : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
Proof. intros G HG. apply T_Inl; [reflexivity | apply T_Unit; exact HG]. Qed.

Lemma ht_tt : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
Proof. intros G HG. apply T_Inr; [reflexivity | apply T_Unit; exact HG]. Qed.

Lemma ht_zero : forall G, wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof. intros G HG. apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact HG]]. Qed.

Lemma ht_succ : forall G n, has_type G n TyN1 -> has_type G (TmSucc n) TyN1.
Proof. intros G n Hn. apply T_In; [reflexivity | apply T_Inr; [reflexivity | exact Hn]]. Qed.

Lemma ht_nil : forall G, wf_ctx G = true -> has_type G (TmNil TyTwo) TyW2.
Proof. intros G HG. apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Unit; exact HG]]. Qed.

Lemma ht_cons : forall G a w, has_type G a TyTwo -> has_type G w TyW2 -> has_type G (TmCons TyTwo a w) TyW2.
Proof. intros G a w Ha Hw. apply T_In; [reflexivity | apply T_Inr; [reflexivity | apply T_Pair; assumption]]. Qed.

Lemma sub_tail_list_nd : forall G Delta a w,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyW2 TyW2 w (TmCons TyTwo a w)).
Proof.
  intros G Delta a w HD Ha Hw.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hww : muIPV_nd G Delta (FmSub TyW2 TyW2 w w)) by (apply ipv_sub_refl; [reflexivity | exact HD | exact Hw]).
  assert (Hpair : muIPV_nd G Delta (FmSub TyW2 (TyProd TyTwo TyW2) w (TmPair a w))).
  { eapply ipv_imp_e.
    - eapply ipv_and_e2. apply ipv_ax; [exact HD | apply (Ax_S2 Intuitionistic G TyW2 TyTwo TyW2 w a w Hw Ha Hw)].
    - apply ipv_or_i2; [apply WF_Or; [apply WF_Bot; exact HG | apply WF_Sub; assumption] | exact Hww]. }
  assert (Hinr : muIPV_nd G Delta (FmSub TyW2 (unfold_mu (FList TyTwo)) w (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)))).
  { eapply ipv_imp_e.
    - eapply ipv_and_e2. apply ipv_ax; [exact HD | apply (Ax_S3_R Intuitionistic G TyW2 TyOne (TyProd TyTwo TyW2) w (TmPair a w) eq_refl Hw (T_Pair _ _ _ _ _ Ha Hw))].
    - apply ipv_or_i2; [apply WF_Bot; exact HG | exact Hpair]. }
  eapply ipv_imp_e.
  - eapply ipv_and_e2. apply ipv_ax; [exact HD | apply (Ax_S4 Intuitionistic G TyW2 (FList TyTwo) w (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a w)) eq_refl Hw (T_Inr _ _ _ _ eq_refl (T_Pair _ _ _ _ _ Ha Hw)))].
  - apply ipv_or_i2; [apply WF_Eq; [exact Hw | apply ht_cons; assumption] | exact Hinr].
Qed.

Lemma two_cases_nd : forall G Delta r,
  Forall (wf_fm G) Delta -> has_type G r TyTwo ->
  muIPV_nd G Delta (FmOr (FmEq TyTwo r TmFF) (FmEq TyTwo r TmTT)).
Proof.
  intros G Delta r HD Hr.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hex : muIPV_nd G Delta
    (FmOr (FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInl TyOne TyOne (TmVar 0))))
          (FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInr TyOne TyOne (TmVar 0)))))).
  { apply ipv_ax; [exact HD | apply Ax_D3_Exhaust; exact Hr]. }
  assert (Hr1 : has_type (TyOne :: G) (tm_shift r) TyTwo) by (apply has_type_shift; [reflexivity | exact Hr]).
  assert (Hv0 : has_type (TyOne :: G) (TmVar 0) TyOne) by (apply T_Var; [simpl; exact HwfG | reflexivity]).
  assert (Hgoal_wf : wf_fm G (FmOr (FmEq TyTwo r TmFF) (FmEq TyTwo r TmTT))).
  { apply WF_Or; apply WF_Eq; try assumption; [apply ht_ff | apply ht_tt]; exact HwfG. }
  assert (Hwfl : wf_fm G (FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInl TyOne TyOne (TmVar 0))))).
  { apply WF_Exists; [reflexivity | apply WF_And; [apply WF_Sub; [exact Hv0 | exact Hr1] | apply WF_Eq; [exact Hr1 | apply T_Inl; [reflexivity | exact Hv0]]]]. }
  assert (Hwfr : wf_fm G (FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInr TyOne TyOne (TmVar 0))))).
  { apply WF_Exists; [reflexivity | apply WF_And; [apply WF_Sub; [exact Hv0 | exact Hr1] | apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hv0]]]]. }
  set (Dl := FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInl TyOne TyOne (TmVar 0))) :: Delta).
  set (Dr := FmBExistsSub TyOne TyTwo r (FmEq TyTwo (tm_shift r) (TmInr TyOne TyOne (TmVar 0))) :: Delta).
  assert (HDl : Forall (wf_fm G) Dl) by (constructor; [exact Hwfl | exact HD]).
  assert (HDr : Forall (wf_fm G) Dr) by (constructor; [exact Hwfr | exact HD]).
  assert (HD1 : Forall (wf_fm (TyOne :: G)) (FmAnd (FmSub TyOne TyTwo (TmVar 0) (tm_shift r)) (FmEq TyTwo (tm_shift r) (TmInl TyOne TyOne (TmVar 0))) :: map fm_shift Dl)).
  { constructor.
    - apply WF_And; [apply WF_Sub; [exact Hv0 | exact Hr1] | apply WF_Eq; [exact Hr1 | apply T_Inl; [reflexivity | exact Hv0]]].
    - induction HDl; constructor; [apply wf_fm_shift; [reflexivity | assumption] | exact IHHDl]. }
  assert (HD2 : Forall (wf_fm (TyOne :: G)) (FmAnd (FmSub TyOne TyTwo (TmVar 0) (tm_shift r)) (FmEq TyTwo (tm_shift r) (TmInr TyOne TyOne (TmVar 0))) :: map fm_shift Dr)).
  { constructor.
    - apply WF_And; [apply WF_Sub; [exact Hv0 | exact Hr1] | apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hv0]]].
    - induction HDr; constructor; [apply wf_fm_shift; [reflexivity | assumption] | exact IHHDr]. }
  eapply ipv_or_e; [exact Hex | |].
  - eapply ipv_exists_e; [exact Hgoal_wf | apply ipv_hyp; [exact HwfG | exact HDl | left; reflexivity] |].
    assert (Hone : muIPV_nd (TyOne :: G) _ (FmEq TyOne (TmVar 0) TmUnit)) by (apply ipv_ax; [exact HD1 | apply Ax_D1_One; exact Hv0]).
    assert (Heql : muIPV_nd (TyOne :: G) _ (FmEq TyTwo (tm_shift r) (TmInl TyOne TyOne (TmVar 0)))).
    { eapply ipv_and_e2. apply ipv_hyp; [simpl; exact HwfG | exact HD1 | left; reflexivity]. }
    pose (phi := FmEq TyTwo (tm_shift (tm_shift r)) (TmInl TyOne TyOne (TmVar 0))).
    assert (Hwfphi : wf_fm (TyOne :: TyOne :: G) phi).
    { apply WF_Eq; [apply has_type_shift; [reflexivity | exact Hr1] | apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HwfG | reflexivity]]]. }
    pose proof (ipv_eq_e (TyOne :: G) _ TyOne (TmVar 0) TmUnit phi Hwfphi Hone) as Hrep.
    unfold phi in Hrep; simpl in Hrep. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hrep.
    pose proof (Hrep Heql) as Hff.
    apply ipv_or_i1; [apply wf_fm_shift; [reflexivity | apply WF_Eq; [exact Hr | apply ht_tt; exact HwfG]] | exact Hff].
  - eapply ipv_exists_e; [exact Hgoal_wf | apply ipv_hyp; [exact HwfG | exact HDr | left; reflexivity] |].
    assert (Hone : muIPV_nd (TyOne :: G) _ (FmEq TyOne (TmVar 0) TmUnit)) by (apply ipv_ax; [exact HD2 | apply Ax_D1_One; exact Hv0]).
    assert (Heqr : muIPV_nd (TyOne :: G) _ (FmEq TyTwo (tm_shift r) (TmInr TyOne TyOne (TmVar 0)))).
    { eapply ipv_and_e2. apply ipv_hyp; [simpl; exact HwfG | exact HD2 | left; reflexivity]. }
    pose (phi := FmEq TyTwo (tm_shift (tm_shift r)) (TmInr TyOne TyOne (TmVar 0))).
    assert (Hwfphi : wf_fm (TyOne :: TyOne :: G) phi).
    { apply WF_Eq; [apply has_type_shift; [reflexivity | exact Hr1] | apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HwfG | reflexivity]]]. }
    pose proof (ipv_eq_e (TyOne :: G) _ TyOne (TmVar 0) TmUnit phi Hwfphi Hone) as Hrep.
    unfold phi in Hrep; simpl in Hrep. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in Hrep.
    pose proof (Hrep Heqr) as Htt.
    apply ipv_or_i2; [apply wf_fm_shift; [reflexivity | apply WF_Eq; [exact Hr | apply ht_ff; exact HwfG]] | exact Htt].
Qed.

Lemma two_norm_eq_nd : forall G Delta r,
  Forall (wf_fm G) Delta -> has_type G r TyTwo ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm r) (TmSucc (TmSucc TmZeroN1))).
Proof.
  intros G Delta r HD Hr.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (two_cases_nd G Delta r HD Hr) as Hc.
  assert (Hwfl : wf_fm G (FmEq TyTwo r TmFF)) by (apply WF_Eq; [exact Hr | apply ht_ff; exact HwfG]).
  assert (Hwfr : wf_fm G (FmEq TyTwo r TmTT)) by (apply WF_Eq; [exact Hr | apply ht_tt; exact HwfG]).
  assert (Hunit : muIPV_nd G (FmEq TyTwo r TmFF :: Delta) (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
  { apply ipv_ax; [constructor; assumption | apply Ax_N2_Unit; exact HwfG]. }
  assert (Hunit2 : muIPV_nd G (FmEq TyTwo r TmTT :: Delta) (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))).
  { apply ipv_ax; [constructor; assumption | apply Ax_N2_Unit; exact HwfG]. }
  eapply ipv_or_e; [exact Hc | |].
  - assert (H1 : muIPV_nd G (FmEq TyTwo r TmFF :: Delta) (FmEq TyN1 (TmNorm r) (TmNorm TmFF))).
    { apply ipv_norm_cong; [reflexivity | exact Hr | apply ht_ff; exact HwfG | apply ipv_hyp; [exact Hwfl | constructor; assumption | left; reflexivity]]. }
    assert (H2 : muIPV_nd G (FmEq TyTwo r TmFF :: Delta) (FmEq TyN1 (TmNorm TmFF) (TmSucc (TmNorm TmUnit)))).
    { apply ipv_ax; [constructor; assumption | apply Ax_N2_Inl; [reflexivity | apply T_Unit; exact HwfG]]. }
    assert (H3 : muIPV_nd G (FmEq TyTwo r TmFF :: Delta) (FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmSucc TmZeroN1)))).
    { apply ipv_succ_cong; [eapply T_Norm; apply T_Unit; exact HwfG | apply ht_succ; apply ht_zero; exact HwfG | exact Hunit]. }
    exact (ipv_eq_trans G _ TyN1 _ _ _ H1 (ipv_eq_trans G _ TyN1 _ _ _ H2 H3)).
  - assert (H1 : muIPV_nd G (FmEq TyTwo r TmTT :: Delta) (FmEq TyN1 (TmNorm r) (TmNorm TmTT))).
    { apply ipv_norm_cong; [reflexivity | exact Hr | apply ht_tt; exact HwfG | apply ipv_hyp; [exact Hwfr | constructor; assumption | left; reflexivity]]. }
    assert (H2 : muIPV_nd G (FmEq TyTwo r TmTT :: Delta) (FmEq TyN1 (TmNorm TmTT) (TmSucc (TmNorm TmUnit)))).
    { apply ipv_ax; [constructor; assumption | apply Ax_N2_Inr; [reflexivity | apply T_Unit; exact HwfG]]. }
    assert (H3 : muIPV_nd G (FmEq TyTwo r TmTT :: Delta) (FmEq TyN1 (TmSucc (TmNorm TmUnit)) (TmSucc (TmSucc TmZeroN1)))).
    { apply ipv_succ_cong; [eapply T_Norm; apply T_Unit; exact HwfG | apply ht_succ; apply ht_zero; exact HwfG | exact Hunit2]. }
    exact (ipv_eq_trans G _ TyN1 _ _ _ H1 (ipv_eq_trans G _ TyN1 _ _ _ H2 H3)).
Qed.

Lemma norm_cons_two_nd : forall G Delta a w,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a w)) (TmSucc (TmSucc (TmSucc (TmSucc (TmSucc (TmNorm w))))))).
Proof.
  intros G Delta a w HD Ha Hw.
  assert (HwfG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (norm_Cons_eq_nd G Delta TyTwo a w HD Ha Hw) as Hcons.
  pose proof (two_norm_eq_nd G Delta a HD Ha) as Ha2.
  assert (Hna : has_type G (TmNorm a) TyN1) by (eapply T_Norm; exact Ha).
  assert (Hnw : has_type G (TmNorm w) TyN1) by (eapply T_Norm; exact Hw).
  assert (Hz : has_type G TmZeroN1 TyN1) by (apply ht_zero; exact HwfG).
  assert (H1z : has_type G (TmSucc TmZeroN1) TyN1) by (apply ht_succ; exact Hz).
  assert (H2z : has_type G (TmSucc (TmSucc TmZeroN1)) TyN1) by (apply ht_succ; exact H1z).
  assert (Hadd1 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNorm a) (TmNorm w)) (TmAdd (TmSucc (TmSucc TmZeroN1)) (TmNorm w)))).
  { apply ipv_add_cong; try assumption; [exact Ha2 | apply ipv_eq_refl; assumption]. }
  assert (Hadd2 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc (TmSucc TmZeroN1)) (TmNorm w)) (TmSucc (TmAdd (TmSucc TmZeroN1) (TmNorm w))))).
  { apply ipv_ax; [exact HD | apply Ax_N1_AddSucc; assumption]. }
  assert (Hadd3 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmSucc TmZeroN1) (TmNorm w)) (TmSucc (TmAdd TmZeroN1 (TmNorm w))))).
  { apply ipv_ax; [exact HD | apply Ax_N1_AddSucc; assumption]. }
  assert (Hadd4 : muIPV_nd G Delta (FmEq TyN1 (TmAdd TmZeroN1 (TmNorm w)) (TmNorm w))).
  { apply ipv_ax; [exact HD | apply Ax_N1_AddZero; assumption]. }
  assert (Hadd_all : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNorm a) (TmNorm w)) (TmSucc (TmSucc (TmNorm w))))).
  { eapply ipv_eq_trans; [exact Hadd1 |].
    eapply ipv_eq_trans; [exact Hadd2 |].
    apply ipv_succ_cong; [apply T_Add; assumption | apply ht_succ; exact Hnw |].
    eapply ipv_eq_trans; [exact Hadd3 |].
    apply ipv_succ_cong; [apply T_Add; assumption | exact Hnw | exact Hadd4]. }
  eapply ipv_eq_trans; [exact Hcons |].
  apply ipv_succ_cong; [apply ht_succ; apply ht_succ; apply T_Add; assumption | apply ht_succ; apply ht_succ; apply ht_succ; apply ht_succ; exact Hnw |].
  apply ipv_succ_cong; [apply ht_succ; apply T_Add; assumption | apply ht_succ; apply ht_succ; apply ht_succ; exact Hnw |].
  apply ipv_succ_cong; [apply T_Add; assumption | apply ht_succ; apply ht_succ; exact Hnw | exact Hadd_all].
Qed.

Lemma norm_pair_eq_nd : forall G Delta s1 s2 x y,
  Forall (wf_fm G) Delta -> has_type G x s1 -> has_type G y s2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair x y)) (TmSucc (TmAdd (TmNorm x) (TmNorm y)))).
Proof.
  intros G Delta s1 s2 x y HD Hx Hy.
  apply ipv_ax; [exact HD | apply (Ax_N2_Pair Intuitionistic G s1 s2 x y Hx Hy)].
Qed.

Lemma le_pair_l_nd : forall G Delta s1 s2 x y,
  Forall (wf_fm G) Delta -> has_type G x s1 -> has_type G y s2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmNorm (TmPair x y))).
Proof.
  intros G Delta s1 s2 x y HD Hx Hy.
  assert (Hnx : has_type G (TmNorm x) TyN1) by (eapply T_Norm; exact Hx).
  assert (Hny : has_type G (TmNorm y) TyN1) by (eapply T_Norm; exact Hy).
  assert (H1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmAdd (TmNorm x) (TmNorm y)))) by (apply le_add_r_nd; assumption).
  assert (H2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm x) (TmNorm y)) (TmSucc (TmAdd (TmNorm x) (TmNorm y))))).
  { apply n_sub_succ_n_nd; [exact HD | apply T_Add; assumption]. }
  assert (H3 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm x) (TmSucc (TmAdd (TmNorm x) (TmNorm y))))).
  { eapply ipv_sub_trans; [exact HD | exact Hnx | apply T_Add; assumption | apply ht_succ; apply T_Add; assumption | exact H1 | exact H2]. }
  eapply ipv_sub_eq_r; [reflexivity | exact Hnx | apply ht_succ; apply T_Add; assumption | eapply T_Norm; apply T_Pair; eassumption | | exact H3].
  apply ipv_eq_sym; [eapply T_Norm; apply T_Pair; eassumption | apply ht_succ; apply T_Add; assumption | apply norm_pair_eq_nd; assumption].
Qed.

Lemma le_succ_step_nd : forall G Delta x y,
  Forall (wf_fm G) Delta -> has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x (TmSucc y)).
Proof.
  intros G Delta x y HD Hx Hy Hxy.
  eapply ipv_sub_trans; [exact HD | exact Hx | exact Hy | apply ht_succ; exact Hy | exact Hxy | apply n_sub_succ_n_nd; assumption].
Qed.

Lemma succ_mono_k_nd : forall k G Delta x y,
  Forall (wf_fm G) Delta -> has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 x y) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter k TmSucc x) (Nat.iter k TmSucc y)).
Proof.
  induction k as [|k IH]; intros G Delta x y HD Hx Hy Hxy; simpl.
  - exact Hxy.
  - apply succ_sub_mono_nd; [exact HD | | | apply IH; assumption];
      clear IH; induction k; simpl; try assumption; apply ht_succ; assumption.
Qed.

Lemma ht_iter_succ : forall k G x, has_type G x TyN1 -> has_type G (Nat.iter k TmSucc x) TyN1.
Proof. induction k; intros G x Hx; simpl; [exact Hx | apply ht_succ; apply IHk; exact Hx]. Qed.

Lemma succ_cong_k_nd : forall k G Delta x y,
  has_type G x TyN1 -> has_type G y TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 x y) ->
  muIPV_nd G Delta (FmEq TyN1 (Nat.iter k TmSucc x) (Nat.iter k TmSucc y)).
Proof.
  induction k as [|k IH]; intros G Delta x y Hx Hy Hxy; simpl.
  - exact Hxy.
  - apply ipv_succ_cong; [apply ht_iter_succ; exact Hx | apply ht_iter_succ; exact Hy | apply IH; assumption].
Qed.

Lemma add_succ_l_k_nd : forall k G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd (Nat.iter k TmSucc m) n) (Nat.iter k TmSucc (TmAdd m n))).
Proof.
  induction k as [|k IH]; intros G Delta m n HD Hm Hn; simpl.
  - apply ipv_eq_refl; [exact HD | apply T_Add; assumption].
  - eapply ipv_eq_trans.
    + apply ipv_ax; [exact HD | apply Ax_N1_AddSucc; [apply ht_iter_succ; exact Hm | exact Hn]].
    + apply ipv_succ_cong; [apply T_Add; [apply ht_iter_succ; exact Hm | exact Hn] | apply ht_iter_succ; apply T_Add; assumption | apply IH; assumption].
Qed.

Lemma add_succ_r_k_nd : forall k G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmAdd m (Nat.iter k TmSucc n)) (Nat.iter k TmSucc (TmAdd m n))).
Proof.
  induction k as [|k IH]; intros G Delta m n HD Hm Hn; simpl.
  - apply ipv_eq_refl; [exact HD | apply T_Add; assumption].
  - eapply ipv_eq_trans.
    + apply add_succ_r_nd; [exact HD | exact Hm | apply ht_iter_succ; exact Hn].
    + apply ipv_succ_cong; [apply T_Add; [exact Hm | apply ht_iter_succ; exact Hn] | apply ht_iter_succ; apply T_Add; assumption | apply IH; assumption].
Qed.

(* ========================================================================= *)
(* 4. Stage 1: neg_bits                                                      *)
(* ========================================================================= *)

Definition neg_bits_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))).

Definition neg_bits_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w neg_bits_step b.

Definition neg_bits (w : tm) : tm :=
  neg_bits_B w w.

Lemma ht_neg_bits_step : forall G, wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) neg_bits_step TyW2.
Proof.
  intros G HG. unfold neg_bits_step, ty_subst0; simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact HG | reflexivity].
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons.
    + eapply T_Case.
      * eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity].
      * apply ht_tt; simpl; exact HG.
      * apply ht_ff; simpl; exact HG.
    + eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma ht_neg_bits_B : forall G rho b w,
  has_type G w TyW2 -> has_type G b rho -> has_type G (neg_bits_B b w) TyW2.
Proof.
  intros G rho b w Hw Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply T_Iter; [reflexivity | exact Hw | apply ht_neg_bits_step; exact HG | exact Hb].
Qed.

Lemma ht_neg_bits : forall G w, has_type G w TyW2 -> has_type G (neg_bits w) TyW2.
Proof.
  intros G w Hw. eapply ht_neg_bits_B; eassumption.
Qed.

Lemma ht_neg_bits_cand : forall G rho v b,
  has_type G v (unfold_mu (FList TyTwo)) -> has_type G b rho ->
  has_type G (iter_step_cand (FList TyTwo) TyW2 v neg_bits_step b) TyW2.
Proof.
  intros G rho v b Hv Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand, tm_subst0; simpl.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) neg_bits_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. eapply ht_neg_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Hm : has_type G (TmMap (FList TyTwo) v [br]) (TySum TyOne (TyProd TyTwo TyW2))).
  { change (TySum TyOne (TyProd TyTwo TyW2)) with (ty_inst [TyW2] (FList TyTwo)).
    eapply T_Map; try reflexivity; try exact HG; try exact Hv.
    apply TB_Cons; [exact Hbr | apply TB_Nil]. }
  eapply T_Case.
  - exact Hm.
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons.
    + eapply T_Case; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | apply ht_tt; simpl; exact HG | apply ht_ff; simpl; exact HG].
    + eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma neg_bits_cand_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmEq TyW2
    (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step b)
    (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) neg_bits_step) with neg_bits_step.
    eapply ht_neg_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit)).
  { apply ipv_ax; [exact HD | apply (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [br] HG eq_refl eq_refl eq_refl Htb)]. }
  assert (Hsuml : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] TmUnit
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)). }
  assert (Hcong1 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br]))
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply (ipv_eq_cong G Delta TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact Hone. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { exact (ipv_eq_trans G Delta _ _ _ _ Hsuml Hcong1). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br]) neg_bits_step)
          (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 neg_bits_step);
      [exact (ht_neg_bits_step G HG) | exact Hmap]. }
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) neg_bits_step)
          (TmNil TyTwo))).
  { unfold neg_bits_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 TmUnit (TmNil TyTwo)
              (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))) eq_refl (T_Unit G HG)).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [eapply T_Case; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | apply ht_tt; simpl; exact HG | apply ht_ff; simpl; exact HG] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase Hbeta).
Qed.

Lemma neg_bits_cand_cons_nd : forall G Delta rho b a t,
  Forall (wf_fm G) Delta -> has_type G b rho -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmEq TyW2
    (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) neg_bits_step b)
    (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t))).
Proof.
  intros G Delta rho b a t HD Hb Ha Ht.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) neg_bits_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) neg_bits_step) with neg_bits_step.
    eapply ht_neg_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hsumr : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair a t)
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair _ _ _ _ _ Ha Ht)). }
  assert (Hprod : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])
          (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] a t
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Ha Ht). }
  assert (Htwo : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo a [br]) a)).
  { apply (map_TyTwo_id_nd G Delta TyW2 TyW2 br a eq_refl eq_refl HD Htb Ha). }
  assert (Hvar : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (neg_bits_B b t))).
  { assert (Hv : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (tm_subst0 t br))).
    { apply ipv_ax; [exact HD |].
      apply (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br t
               HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Ht). }
    assert (Heqbr : tm_subst0 t br = neg_bits_B b t).
    { unfold br, neg_bits_B. apply iter_br_subst0; reflexivity. }
    rewrite Heqbr in Hv. exact Hv. }
  assert (Hpair : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
          (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br]))
          (TmPair a (neg_bits_B b t)))).
  { apply ipv_pair_cong; try reflexivity; try assumption;
      [eapply T_Map; try reflexivity; try exact HG; try exact Ha; exact Htb
      | eapply T_Map; try reflexivity; try exact HG; try exact Ht; exact Htb
      | eapply ht_neg_bits_B; eassumption]. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (neg_bits_B b t))))).
  { eapply ipv_eq_trans; [exact Hsumr |].
    eapply (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2))
              (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact (ipv_eq_trans G Delta _ _ _ _ Hprod Hpair). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br]) neg_bits_step)
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (neg_bits_B b t))) neg_bits_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 neg_bits_step);
      [apply ht_neg_bits_step; exact HG | exact Hmap]. }
  assert (Hnb : has_type G (neg_bits_B b t) TyW2) by (eapply ht_neg_bits_B; eassumption).
  assert (Hp : has_type G (TmPair a (neg_bits_B b t)) (TyProd TyTwo TyW2)) by (apply T_Pair; assumption).
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (neg_bits_B b t))) neg_bits_step)
          (TmCons TyTwo (TmCase (TmFst (TmPair a (neg_bits_B b t))) TmTT TmFF) (TmSnd (TmPair a (neg_bits_B b t)))))).
  { unfold neg_bits_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 (TmPair a (neg_bits_B b t)) (TmNil TyTwo)
              (TmCons TyTwo (TmCase (TmFst (TmVar 0)) TmTT TmFF) (TmSnd (TmVar 0))) eq_refl Hp).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [eapply T_Case; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | apply ht_tt; simpl; exact HG | apply ht_ff; simpl; exact HG] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]. }
  assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair a (neg_bits_B b t))) a)).
  { apply ipv_ax; [exact HD | apply Ax_D2_Fst; assumption]. }
  assert (Hsnd : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair a (neg_bits_B b t))) (neg_bits_B b t))).
  { apply ipv_ax; [exact HD | apply Ax_D2_Snd; assumption]. }
  assert (Hcase2 : muIPV_nd G Delta (FmEq TyTwo (TmCase (TmFst (TmPair a (neg_bits_B b t))) TmTT TmFF) (TmCase a TmTT TmFF))).
  { apply (ipv_case_scrut_cong G Delta TyOne TyOne TyTwo _ a TmTT TmFF eq_refl eq_refl);
      try (eapply T_Fst; exact Hp); try assumption; try (apply ht_tt; simpl; exact HG); try (apply ht_ff; simpl; exact HG); exact Hfst. }
  assert (Hcons : muIPV_nd G Delta
    (FmEq TyW2
          (TmCons TyTwo (TmCase (TmFst (TmPair a (neg_bits_B b t))) TmTT TmFF) (TmSnd (TmPair a (neg_bits_B b t))))
          (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t)))).
  { apply ipv_cons_cong_nd; assumption. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase (ipv_eq_trans G Delta TyW2 _ _ _ Hbeta Hcons)).
Qed.

Lemma neg_bits_B_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  set (v := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v neg_bits_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inl; [reflexivity | apply T_Unit; exact HG]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_neg_bits_cand with rho; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmNil TyTwo))) by (apply neg_bits_cand_nil_nd; assumption).
  assert (Hnorm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmNorm (TmNil TyTwo)))).
  { apply ipv_norm_cong; [reflexivity | exact Hcand_ty | apply ht_nil; exact HG | exact Hcand_eq]. }
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; apply ht_nil; exact HG | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hb | | exact Hle].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | eapply T_Norm; apply ht_nil; exact HG | exact Hnorm_eq]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b (TmNil TyTwo)) cand)).
  { unfold neg_bits_B, TmNil. eapply ipv_imp_e; [| exact Hcand_le].
    apply ipv_ax; [exact HD |].
    apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 rho v neg_bits_step b eq_refl eq_refl Hv (ht_neg_bits_step G HG) Hb). }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma neg_bits_B_bound_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (neg_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                     (FmSub TyN1 TyN1 (TmNorm (neg_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
  assert (Hwf : wf_fm [TyW2; TyW2] phi).
  { unfold phi. apply WF_Imp; apply WF_Sub; apply T_Norm;
      try (apply T_Var; [reflexivity | reflexivity]);
      eapply ht_neg_bits_B; apply T_Var; [reflexivity | reflexivity | reflexivity | reflexivity]. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (b := TmVar 0 : tm).
    assert (Hb : has_type [TyW2] b TyW2) by (apply T_Var; [reflexivity | reflexivity]).
    assert (Hnil : has_type [TyW2] (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm [TyW2] (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant |].
    assert (HD : Forall (wf_fm [TyW2]) [FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)]) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hle : muIPV_nd [TyW2] _ (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Heq : muIPV_nd [TyW2] _ (FmEq TyW2 (neg_bits_B b (TmNil TyTwo)) (TmNil TyTwo))) by (apply neg_bits_B_nil_nd with TyW2; assumption).
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hnil | eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hnil | |].
    + apply ipv_eq_sym; [eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hnil | apply ipv_norm_cong; [reflexivity | eapply ht_neg_bits_B; eassumption | exact Hnil | exact Heq]].
    + apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hnil].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b := TmVar 2 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; [reflexivity | reflexivity]).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; [reflexivity | reflexivity]).
    assert (Hb : has_type G b TyW2) by (apply T_Var; [reflexivity | reflexivity]).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b t)) (TmNorm t)))).
    { apply WF_Imp; apply WF_Sub; apply T_Norm; try assumption; eapply ht_neg_bits_B; eassumption. }
    assert (Hant_wf : wf_fm G (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b);
                   FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b t)) (TmNorm t))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hle_c_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b))).
    { apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]. }
    assert (Hih : muIPV_nd G Delta (FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b t)) (TmNorm t)))).
    { apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]. }
    assert (Hle_t_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_t_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_t_c | exact Hle_c_b]. }
    assert (Hle_nbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b t)) (TmNorm t))) by (exact (ipv_imp_e G Delta _ _ Hih Hle_t_b)).
    set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
    set (cand := iter_step_cand (FList TyTwo) TyW2 v neg_bits_step b).
    assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
    assert (Hcand_ty : has_type G cand TyW2) by (apply ht_neg_bits_cand with TyW2; assumption).
    assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t)))).
    { apply neg_bits_cand_cons_nd with TyW2; assumption. }
    assert (Hca_ty : has_type G (TmCase a TmTT TmFF) TyTwo) by (eapply T_Case; [exact Ha | apply ht_tt; reflexivity | apply ht_ff; reflexivity]).
    assert (Hrhs_ty : has_type G (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t)) TyW2) by (apply ht_cons; [exact Hca_ty | eapply ht_neg_bits_B; eassumption]).
    assert (Hnorm_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t))) (Nat.iter 5 TmSucc (TmNorm (neg_bits_B b t))))).
    { apply norm_cons_two_nd; [exact HD | exact Hca_ty | eapply ht_neg_bits_B; eassumption]. }
    assert (Hnorm_c : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a t)) (Nat.iter 5 TmSucc (TmNorm t)))).
    { apply norm_cons_two_nd; assumption. }
    assert (Hle_5 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (neg_bits_B b t))) (Nat.iter 5 TmSucc (TmNorm t)))).
    { apply succ_mono_k_nd; [exact HD | eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Ht | exact Hle_nbt]. }
    assert (Hle_cand_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmCons TyTwo a t)))).
    { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | |].
      - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption |].
        eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | exact Hnorm_rhs].
      - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption | apply ht_iter_succ; eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | | exact Hle_5].
        apply ipv_eq_sym; [eapply T_Norm; exact Hc | apply ht_iter_succ; eapply T_Norm; exact Ht | exact Hnorm_c]. }
    assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_cand_c | exact Hle_c_b]. }
    assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b (TmCons TyTwo a t)) cand)).
    { unfold neg_bits_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
      apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 v neg_bits_step b eq_refl eq_refl Hv (ht_neg_bits_step G eq_refl) Hb)]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hcand_ty | eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hc | | exact Hle_cand_c].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hcand_ty |].
    apply ipv_norm_cong; [reflexivity | eapply ht_neg_bits_B; eassumption | exact Hcand_ty | exact Hi1].
Qed.

Lemma neg_bits_B_bound_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyW2 -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b w)) (TmNorm w)).
Proof.
  intros G Delta b w HD Hb Hw Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst2_prv TyW2 TyW2 _ eq_refl eq_refl eq_refl neg_bits_B_bound_prv G Delta w b HG HD Hw Hb) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hle).
Qed.

Lemma neg_bits_B_cons_nd : forall G Delta b a t,
  Forall (wf_fm G) Delta -> has_type G b TyW2 -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b (TmCons TyTwo a t)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t))).
Proof.
  intros G Delta b a t HD Hb Ha Ht Hle_cb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
  assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_tb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_tc | exact Hle_cb]. }
  assert (Hle_nbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (neg_bits_B b t)) (TmNorm t))).
  { apply neg_bits_B_bound_nd; assumption. }
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v neg_bits_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_neg_bits_cand with TyW2; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t)))).
  { apply neg_bits_cand_cons_nd with TyW2; assumption. }
  assert (Hca_ty : has_type G (TmCase a TmTT TmFF) TyTwo) by (eapply T_Case; [exact Ha | apply ht_tt; exact HG | apply ht_ff; exact HG]).
  assert (Hrhs_ty : has_type G (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t)) TyW2) by (apply ht_cons; [exact Hca_ty | eapply ht_neg_bits_B; eassumption]).
  assert (Hnorm_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b t))) (Nat.iter 5 TmSucc (TmNorm (neg_bits_B b t))))).
  { apply norm_cons_two_nd; [exact HD | exact Hca_ty | eapply ht_neg_bits_B; eassumption]. }
  assert (Hnorm_c : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a t)) (Nat.iter 5 TmSucc (TmNorm t)))).
  { apply norm_cons_two_nd; assumption. }
  assert (Hle_5 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (neg_bits_B b t))) (Nat.iter 5 TmSucc (TmNorm t)))).
  { apply succ_mono_k_nd; [exact HD | eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Ht | exact Hle_nbt]. }
  assert (Hle_cand_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmCons TyTwo a t)))).
  { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | |].
    - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption |].
      eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | exact Hnorm_rhs].
    - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; eapply ht_neg_bits_B; eassumption | apply ht_iter_succ; eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | | exact Hle_5].
      apply ipv_eq_sym; [eapply T_Norm; exact Hc | apply ht_iter_succ; eapply T_Norm; exact Ht | exact Hnorm_c]. }
  assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_cand_c | exact Hle_cb]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b (TmCons TyTwo a t)) cand)).
  { unfold neg_bits_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 v neg_bits_step b eq_refl eq_refl Hv (ht_neg_bits_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma neg_bits_B_irr_prv :
  muIPV_prv [TyW2; TyW2; TyW2]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
           (FmEq TyW2 (neg_bits_B (TmVar 1) (TmVar 0)) (neg_bits_B (TmVar 2) (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
                     (FmEq TyW2 (neg_bits_B (TmVar 1) (TmVar 0)) (neg_bits_B (TmVar 2) (TmVar 0)))).
  assert (Hwf : wf_fm [TyW2; TyW2; TyW2] phi).
  { unfold phi. apply WF_Imp.
    - apply WF_And; apply WF_Sub; apply T_Norm; apply T_Var; reflexivity.
    - apply WF_Eq; eapply ht_neg_bits_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyW2; TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [TyW2; TyW2]). set (b1 := TmVar 0 : tm). set (b2 := TmVar 1 : tm).
    assert (Hb1 : has_type G b1 TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hand : muIPV_nd G Delta (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2)))).
    { apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]. }
    assert (H1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b1 (TmNil TyTwo)) (TmNil TyTwo))).
    { apply neg_bits_B_nil_nd with TyW2; [exact HD | exact Hb1 | exact (ipv_and_e1 G Delta _ _ Hand)]. }
    assert (H2 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b2 (TmNil TyTwo)) (TmNil TyTwo))).
    { apply neg_bits_B_nil_nd with TyW2; [exact HD | exact Hb2 | exact (ipv_and_e2 G Delta _ _ Hand)]. }
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; [eapply ht_neg_bits_B; eassumption | exact Hnil | exact H2]].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyW2; TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b1 := TmVar 2 : tm). set (b2 := TmVar 3 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; reflexivity).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
    assert (Hb1 : has_type G b1 TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 TyW2) by (apply T_Var; reflexivity).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2)))
                                    (FmEq TyW2 (neg_bits_B b1 t) (neg_bits_B b2 t)))).
    { apply WF_Imp; [apply WF_And; apply WF_Sub; apply T_Norm; assumption | apply WF_Eq; eapply ht_neg_bits_B; eassumption]. }
    assert (Hant_wf : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1))
                                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2));
                   FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2)))
                         (FmEq TyW2 (neg_bits_B b1 t) (neg_bits_B b2 t))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_c1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1))) by (exact (ipv_and_e1 G Delta _ _ Hand)).
    assert (Hle_c2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2))) by (exact (ipv_and_e2 G Delta _ _ Hand)).
    assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_t1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb1 | exact Hle_tc | exact Hle_c1]).
    assert (Hle_t2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb2 | exact Hle_tc | exact Hle_c2]).
    assert (Heq_t : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b1 t) (neg_bits_B b2 t))) by (exact (ipv_imp_e G Delta _ _ Hih (ipv_and_i G Delta _ _ Hle_t1 Hle_t2))).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b1 (TmCons TyTwo a t)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b1 t)))) by (apply neg_bits_B_cons_nd; assumption).
    assert (Hu2 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b2 (TmCons TyTwo a t)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b2 t)))) by (apply neg_bits_B_cons_nd; assumption).
    assert (Hca_ty : has_type G (TmCase a TmTT TmFF) TyTwo) by (eapply T_Case; [exact Ha | apply ht_tt; reflexivity | apply ht_ff; reflexivity]).
    assert (Hcong : muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b1 t)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B b2 t)))).
    { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Hca_ty] | exact Heq_t]. }
    eapply ipv_eq_trans; [exact Hu1 |].
    eapply ipv_eq_trans; [exact Hcong |].
    apply ipv_eq_sym; [eapply ht_neg_bits_B; eassumption | apply ht_cons; [exact Hca_ty | eapply ht_neg_bits_B; eassumption] | exact Hu2].
Qed.

Lemma neg_bits_B_irr_nd : forall G Delta w b1 b2,
  Forall (wf_fm G) Delta -> has_type G w TyW2 -> has_type G b1 TyW2 -> has_type G b2 TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b2)) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits_B b1 w) (neg_bits_B b2 w)).
Proof.
  intros G Delta w b1 b2 HD Hw Hb1 Hb2 H1 H2.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyW2 TyW2 TyW2 _ eq_refl eq_refl eq_refl eq_refl neg_bits_B_irr_prv G Delta w b1 b2 HG HD Hw Hb1 Hb2) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp (ipv_and_i G Delta _ _ H1 H2)).
Qed.

Lemma neg_bits_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta HG HD. unfold neg_bits.
  apply neg_bits_B_nil_nd with TyW2; [exact HD | apply ht_nil; exact HG |].
  apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; apply ht_nil; exact HG].
Qed.

Lemma neg_bits_nil :
  fp_prv __fp [] (FmEq TyW2 (neg_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv. apply neg_bits_nil_nd; [reflexivity | apply Forall_nil].
Qed.

Lemma neg_bits_cons_nd : forall G Delta a w,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits (TmCons TyTwo a w)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits w))).
Proof.
  intros G Delta a w HD Ha Hw.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a w) TyW2) by (apply ht_cons; assumption).
  unfold neg_bits.
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B (TmCons TyTwo a w) (TmCons TyTwo a w)) (TmCons TyTwo (TmCase a TmTT TmFF) (neg_bits_B (TmCons TyTwo a w) w)))).
  { apply neg_bits_B_cons_nd; try assumption. apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hc]. }
  assert (Hle_wc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm (TmCons TyTwo a w)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Hw | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_ww : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm w))).
  { apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hw]. }
  assert (Hirr : muIPV_nd G Delta (FmEq TyW2 (neg_bits_B (TmCons TyTwo a w) w) (neg_bits_B w w))).
  { apply neg_bits_B_irr_nd; assumption. }
  assert (Hca_ty : has_type G (TmCase a TmTT TmFF) TyTwo) by (eapply T_Case; [exact Ha | apply ht_tt; exact HG | apply ht_ff; exact HG]).
  eapply ipv_eq_trans; [exact H1 |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Hca_ty] | exact Hirr].
Qed.

Lemma neg_bits_cons :
  fp_prv __fp [TyTwo; TyW2]
    (FmEq TyW2 (neg_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCons TyTwo (TmCase (TmVar 0) TmTT TmFF) (neg_bits (TmVar 1)))).
Proof.
  apply ipv_to_prv. apply neg_bits_cons_nd; [apply Forall_nil | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

(* ========================================================================= *)
(* 5. Stage 2: dup_bits                                                      *)
(* ========================================================================= *)

Definition dup_bits_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))).

Definition dup_bits_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w dup_bits_step b.

Definition dup_bits (w : tm) : tm :=
  dup_bits_B (TmPair w w) w.

Lemma ht_dup_bits_step : forall G, wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) dup_bits_step TyW2.
Proof.
  intros G HG. unfold dup_bits_step, ty_subst0; simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact HG | reflexivity].
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] |].
    apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ht_dup_bits_B : forall G rho b w,
  has_type G w TyW2 -> has_type G b rho -> has_type G (dup_bits_B b w) TyW2.
Proof.
  intros G rho b w Hw Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply T_Iter; [reflexivity | exact Hw | apply ht_dup_bits_step; exact HG | exact Hb].
Qed.

Lemma ht_dup_bits : forall G w, has_type G w TyW2 -> has_type G (dup_bits w) TyW2.
Proof.
  intros G w Hw. eapply ht_dup_bits_B; [exact Hw | apply T_Pair; assumption].
Qed.

Lemma ht_dup_bits_cand : forall G rho v b,
  has_type G v (unfold_mu (FList TyTwo)) -> has_type G b rho ->
  has_type G (iter_step_cand (FList TyTwo) TyW2 v dup_bits_step b) TyW2.
Proof.
  intros G rho v b Hv Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand, tm_subst0; simpl.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) dup_bits_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. eapply ht_dup_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Hm : has_type G (TmMap (FList TyTwo) v [br]) (TySum TyOne (TyProd TyTwo TyW2))).
  { change (TySum TyOne (TyProd TyTwo TyW2)) with (ty_inst [TyW2] (FList TyTwo)).
    eapply T_Map; try reflexivity; try exact HG; try exact Hv.
    apply TB_Cons; [exact Hbr | apply TB_Nil]. }
  eapply T_Case.
  - exact Hm.
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] |].
    apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma dup_bits_cand_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmEq TyW2
    (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step b)
    (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) dup_bits_step) with dup_bits_step.
    eapply ht_dup_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit)).
  { apply ipv_ax; [exact HD | apply (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [br] HG eq_refl eq_refl eq_refl Htb)]. }
  assert (Hsuml : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] TmUnit
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)). }
  assert (Hcong1 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br]))
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply (ipv_eq_cong G Delta TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact Hone. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { exact (ipv_eq_trans G Delta _ _ _ _ Hsuml Hcong1). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br]) dup_bits_step)
          (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 dup_bits_step); [exact (ht_dup_bits_step G HG) | exact Hmap]. }
  assert (Hbeta : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) dup_bits_step) (TmNil TyTwo))).
  { unfold dup_bits_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 TmUnit (TmNil TyTwo)
              (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) eq_refl (T_Unit G HG)).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] |].
      apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase Hbeta).
Qed.

Lemma dup_bits_cand_cons_nd : forall G Delta rho b a t,
  Forall (wf_fm G) Delta -> has_type G b rho -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmEq TyW2
    (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) dup_bits_step b)
    (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t)))).
Proof.
  intros G Delta rho b a t HD Hb Ha Ht.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) dup_bits_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) dup_bits_step) with dup_bits_step.
    eapply ht_dup_bits_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hsumr : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair a t)
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair _ _ _ _ _ Ha Ht)). }
  assert (Hprod : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])
          (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] a t
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Ha Ht). }
  assert (Htwo : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo a [br]) a)) by (apply (map_TyTwo_id_nd G Delta TyW2 TyW2 br a eq_refl eq_refl HD Htb Ha)).
  assert (Hvar : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (dup_bits_B b t))).
  { assert (Hv : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (tm_subst0 t br))).
    { apply ipv_ax; [exact HD | apply (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br t HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Ht)]. }
    assert (Heqbr : tm_subst0 t br = dup_bits_B b t) by (unfold br, dup_bits_B; apply iter_br_subst0; reflexivity).
    rewrite Heqbr in Hv. exact Hv. }
  assert (Hpair : muIPV_nd G Delta (FmEq (TyProd TyTwo TyW2) (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br])) (TmPair a (dup_bits_B b t)))).
  { apply ipv_pair_cong; try reflexivity; try assumption;
      [eapply T_Map; try reflexivity; try exact HG; try exact Ha; exact Htb
      | eapply T_Map; try reflexivity; try exact HG; try exact Ht; exact Htb
      | eapply ht_dup_bits_B; eassumption]. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (dup_bits_B b t))))).
  { eapply ipv_eq_trans; [exact Hsumr |].
    eapply (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact (ipv_eq_trans G Delta _ _ _ _ Hprod Hpair). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br]) dup_bits_step)
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (dup_bits_B b t))) dup_bits_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 dup_bits_step); [apply ht_dup_bits_step; exact HG | exact Hmap]. }
  assert (Hdb : has_type G (dup_bits_B b t) TyW2) by (eapply ht_dup_bits_B; eassumption).
  assert (Hp : has_type G (TmPair a (dup_bits_B b t)) (TyProd TyTwo TyW2)) by (apply T_Pair; assumption).
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (dup_bits_B b t))) dup_bits_step)
          (TmCons TyTwo (TmFst (TmPair a (dup_bits_B b t))) (TmCons TyTwo (TmFst (TmPair a (dup_bits_B b t))) (TmSnd (TmPair a (dup_bits_B b t))))))).
  { unfold dup_bits_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 (TmPair a (dup_bits_B b t)) (TmNil TyTwo)
              (TmCons TyTwo (TmFst (TmVar 0)) (TmCons TyTwo (TmFst (TmVar 0)) (TmSnd (TmVar 0)))) eq_refl Hp).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] |].
      apply ht_cons; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]. }
  assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst (TmPair a (dup_bits_B b t))) a)) by (apply ipv_ax; [exact HD | apply Ax_D2_Fst; assumption]).
  assert (Hsnd : muIPV_nd G Delta (FmEq TyW2 (TmSnd (TmPair a (dup_bits_B b t))) (dup_bits_B b t))) by (apply ipv_ax; [exact HD | apply Ax_D2_Snd; assumption]).
  assert (Hcons : muIPV_nd G Delta
    (FmEq TyW2
          (TmCons TyTwo (TmFst (TmPair a (dup_bits_B b t))) (TmCons TyTwo (TmFst (TmPair a (dup_bits_B b t))) (TmSnd (TmPair a (dup_bits_B b t)))))
          (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t))))).
  { apply ipv_cons_cong_nd; [exact Hfst | apply ipv_cons_cong_nd; assumption]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase (ipv_eq_trans G Delta TyW2 _ _ _ Hbeta Hcons)).
Qed.

Lemma dup_bits_B_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  set (v := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v dup_bits_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inl; [reflexivity | apply T_Unit; exact HG]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_dup_bits_cand with rho; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmNil TyTwo))) by (apply dup_bits_cand_nil_nd; assumption).
  assert (Hnorm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmNorm (TmNil TyTwo)))).
  { apply ipv_norm_cong; [reflexivity | exact Hcand_ty | apply ht_nil; exact HG | exact Hcand_eq]. }
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; apply ht_nil; exact HG | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hb | | exact Hle].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | eapply T_Norm; apply ht_nil; exact HG | exact Hnorm_eq]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmNil TyTwo)) cand)).
  { unfold dup_bits_B, TmNil. eapply ipv_imp_e; [| exact Hcand_le].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 rho v dup_bits_step b eq_refl eq_refl Hv (ht_dup_bits_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma norm_pair_cons_two_nd : forall G Delta a t,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t)))).
Proof.
  intros G Delta a t HD Ha Ht.
  assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
  assert (Hnc : has_type G (TmNorm (TmCons TyTwo a t)) TyN1) by (eapply T_Norm; exact Hc).
  assert (Hnt : has_type G (TmNorm t) TyN1) by (eapply T_Norm; exact Ht).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmSucc (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t)))))).
  { apply norm_pair_eq_nd; assumption. }
  assert (Hct : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a t)) (Nat.iter 5 TmSucc (TmNorm t)))) by (apply norm_cons_two_nd; assumption).
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t)))) (TmSucc (TmAdd (Nat.iter 5 TmSucc (TmNorm t)) (Nat.iter 5 TmSucc (TmNorm t)))))).
  { apply ipv_succ_cong; [apply T_Add; assumption | apply T_Add; apply ht_iter_succ; exact Hnt | apply ipv_add_cong; try assumption; try (apply ht_iter_succ; exact Hnt); exact Hct]. }
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (Nat.iter 5 TmSucc (TmNorm t)) (Nat.iter 5 TmSucc (TmNorm t))) (Nat.iter 5 TmSucc (TmAdd (TmNorm t) (Nat.iter 5 TmSucc (TmNorm t)))))).
  { apply add_succ_l_k_nd; [exact HD | exact Hnt | apply ht_iter_succ; exact Hnt]. }
  assert (H4 : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNorm t) (Nat.iter 5 TmSucc (TmNorm t))) (Nat.iter 5 TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
  { apply add_succ_r_k_nd; assumption. }
  assert (H5 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd (Nat.iter 5 TmSucc (TmNorm t)) (Nat.iter 5 TmSucc (TmNorm t)))) (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
  { change (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))) with (TmSucc (Nat.iter 5 TmSucc (Nat.iter 5 TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
    apply ipv_succ_cong; [apply T_Add; apply ht_iter_succ; exact Hnt | apply ht_iter_succ; apply ht_iter_succ; apply T_Add; assumption |].
    eapply ipv_eq_trans; [exact H3 |].
    apply succ_cong_k_nd; [apply T_Add; [exact Hnt | apply ht_iter_succ; exact Hnt] | apply ht_iter_succ; apply T_Add; assumption | exact H4]. }
  exact (ipv_eq_trans G Delta TyN1 _ _ _ H1 (ipv_eq_trans G Delta TyN1 _ _ _ H2 H5)).
Qed.

Lemma dup_bits_B_bound_prv :
  muIPV_prv [TyW2; TyProd TyW2 TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (dup_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmPair (TmVar 0) (TmVar 0))))).
Proof.
  pose (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 1)))
                     (FmSub TyN1 TyN1 (TmNorm (dup_bits_B (TmVar 1) (TmVar 0))) (TmNorm (TmPair (TmVar 0) (TmVar 0))))).
  assert (Hwf : wf_fm [TyW2; TyProd TyW2 TyW2] phi).
  { unfold phi. apply WF_Imp; apply WF_Sub; apply T_Norm;
      try (apply T_Pair; apply T_Var; reflexivity);
      try (apply T_Var; reflexivity);
      eapply ht_dup_bits_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyProd TyW2 TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [TyProd TyW2 TyW2]). set (b := TmVar 0 : tm).
    assert (Hb : has_type G b (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hp : has_type G (TmPair (TmNil TyTwo) (TmNil TyTwo)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hant : wf_fm G (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b)]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hle_pb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hle_np : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))))) by (apply le_pair_l_nd with TyW2 TyW2; assumption).
    assert (Hle_nb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hnil | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb | exact Hle_np | exact Hle_pb]).
    assert (Heq : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmNil TyTwo)) (TmNil TyTwo))) by (apply dup_bits_B_nil_nd with (TyProd TyW2 TyW2); assumption).
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hnil | eapply T_Norm; eapply ht_dup_bits_B; eassumption | eapply T_Norm; exact Hp | | exact Hle_np].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_dup_bits_B; eassumption | eapply T_Norm; exact Hnil | apply ipv_norm_cong; [reflexivity | eapply ht_dup_bits_B; eassumption | exact Hnil | exact Heq]].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyProd TyW2 TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b := TmVar 2 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; reflexivity).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
    assert (Hb : has_type G b (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hpt : has_type G (TmPair t t) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hpc : has_type G (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmNorm (TmPair t t))))).
    { apply WF_Imp; apply WF_Sub; apply T_Norm; try assumption; eapply ht_dup_bits_B; eassumption. }
    assert (Hant_wf : wf_fm G (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b);
                   FmImp (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmNorm (TmPair t t)))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hle_pcb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta (FmImp (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmNorm (TmPair t t))))) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_pt_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))))).
    { assert (Hadd : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm t) (TmNorm t)) (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t))))).
      { apply add_le_mono_nd; try assumption; eapply T_Norm; assumption. }
      assert (Hs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm t) (TmNorm t))) (TmSucc (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t)))))).
      { apply succ_sub_mono_nd; [exact HD | apply T_Add; eapply T_Norm; assumption | apply T_Add; eapply T_Norm; assumption | exact Hadd]. }
      eapply ipv_sub_eq_l; [reflexivity | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | |].
      - apply ipv_eq_sym; [eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption].
      - eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hs].
        apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption]. }
    assert (Hle_pt_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpt | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb | exact Hle_pt_pc | exact Hle_pcb]. }
    assert (Hle_dbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmNorm (TmPair t t)))) by (exact (ipv_imp_e G Delta _ _ Hih Hle_pt_b)).
    set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
    set (cand := iter_step_cand (FList TyTwo) TyW2 v dup_bits_step b).
    assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
    assert (Hcand_ty : has_type G cand TyW2) by (apply ht_dup_bits_cand with (TyProd TyW2 TyW2); assumption).
    assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t))))) by (apply dup_bits_cand_cons_nd with (TyProd TyW2 TyW2); assumption).
    assert (Hdb_ty : has_type G (dup_bits_B b t) TyW2) by (eapply ht_dup_bits_B; eassumption).
    assert (Hrhs_ty : has_type G (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t))) TyW2) by (apply ht_cons; [exact Ha | apply ht_cons; assumption]).
    assert (Hnorm_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t)))) (Nat.iter 10 TmSucc (TmNorm (dup_bits_B b t))))).
    { eapply ipv_eq_trans; [apply norm_cons_two_nd; [exact HD | exact Ha | apply ht_cons; assumption] |].
      apply succ_cong_k_nd with (k := 5); [eapply T_Norm; apply ht_cons; assumption | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | apply norm_cons_two_nd; assumption]. }
    assert (Hle_pt_s : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
    { eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hdb_ty | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption | exact Hle_dbt]. }
    assert (Hle_10 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 10 TmSucc (TmNorm (dup_bits_B b t))) (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
    { change (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))) with (Nat.iter 10 TmSucc (TmSucc (TmAdd (TmNorm t) (TmNorm t)))).
      apply succ_mono_k_nd; [exact HD | eapply T_Norm; exact Hdb_ty | apply ht_succ; apply T_Add; eapply T_Norm; assumption | exact Hle_pt_s]. }
    assert (Hle_cand_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))))).
    { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpc | |].
      - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty |].
        eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | exact Hnorm_rhs].
      - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | apply ht_iter_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hle_10].
        apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_iter_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_cons_two_nd; assumption]. }
    assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb | exact Hle_cand_pc | exact Hle_pcb]. }
    assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmCons TyTwo a t)) cand)).
    { unfold dup_bits_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
      apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) v dup_bits_step b eq_refl eq_refl Hv (ht_dup_bits_step G eq_refl) Hb)]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hcand_ty | eapply T_Norm; eapply ht_dup_bits_B; eassumption | eapply T_Norm; exact Hpc | | exact Hle_cand_pc].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_dup_bits_B; eassumption | eapply T_Norm; exact Hcand_ty |].
    apply ipv_norm_cong; [reflexivity | eapply ht_dup_bits_B; eassumption | exact Hcand_ty | exact Hi1].
Qed.

Lemma dup_bits_B_bound_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b (TyProd TyW2 TyW2) -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b w)) (TmNorm (TmPair w w))).
Proof.
  intros G Delta b w HD Hb Hw Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst2_prv TyW2 (TyProd TyW2 TyW2) _ eq_refl eq_refl eq_refl dup_bits_B_bound_prv G Delta w b HG HD Hw Hb) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hle).
Qed.

Lemma dup_bits_B_cons_nd : forall G Delta b a t,
  Forall (wf_fm G) Delta -> has_type G b (TyProd TyW2 TyW2) -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmCons TyTwo a t)) (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t)))).
Proof.
  intros G Delta b a t HD Hb Ha Ht Hle_pcb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
  assert (Hpt : has_type G (TmPair t t) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
  assert (Hpc : has_type G (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
  assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_pt_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))))).
  { assert (Hadd : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm t) (TmNorm t)) (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t))))).
    { apply add_le_mono_nd; try assumption; eapply T_Norm; assumption. }
    assert (Hs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm t) (TmNorm t))) (TmSucc (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t)))))).
    { apply succ_sub_mono_nd; [exact HD | apply T_Add; eapply T_Norm; assumption | apply T_Add; eapply T_Norm; assumption | exact Hadd]. }
    eapply ipv_sub_eq_l; [reflexivity | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | |].
    - apply ipv_eq_sym; [eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption].
    - eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hs].
      apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption]. }
  assert (Hle_pt_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpt | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb | exact Hle_pt_pc | exact Hle_pcb]. }
  assert (Hle_dbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmNorm (TmPair t t)))).
  { apply dup_bits_B_bound_nd; assumption. }
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v dup_bits_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_dup_bits_cand with (TyProd TyW2 TyW2); assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t))))).
  { apply dup_bits_cand_cons_nd with (TyProd TyW2 TyW2); assumption. }
  assert (Hdb_ty : has_type G (dup_bits_B b t) TyW2) by (eapply ht_dup_bits_B; eassumption).
  assert (Hrhs_ty : has_type G (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t))) TyW2) by (apply ht_cons; [exact Ha | apply ht_cons; assumption]).
  assert (Hnorm_rhs : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b t)))) (Nat.iter 10 TmSucc (TmNorm (dup_bits_B b t))))).
  { eapply ipv_eq_trans; [apply norm_cons_two_nd; [exact HD | exact Ha | apply ht_cons; assumption] |].
    apply succ_cong_k_nd with (k := 5); [eapply T_Norm; apply ht_cons; assumption | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | apply norm_cons_two_nd; assumption]. }
  assert (Hle_pt_s : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (dup_bits_B b t)) (TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
  { eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hdb_ty | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption | exact Hle_dbt]. }
  assert (Hle_10 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 10 TmSucc (TmNorm (dup_bits_B b t))) (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))))).
  { change (Nat.iter 11 TmSucc (TmAdd (TmNorm t) (TmNorm t))) with (Nat.iter 10 TmSucc (TmSucc (TmAdd (TmNorm t) (TmNorm t)))).
    apply succ_mono_k_nd; [exact HD | eapply T_Norm; exact Hdb_ty | apply ht_succ; apply T_Add; eapply T_Norm; assumption | exact Hle_pt_s]. }
  assert (Hle_cand_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))))).
  { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpc | |].
    - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty |].
      eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | exact Hnorm_rhs].
    - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hdb_ty | apply ht_iter_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hle_10].
      apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_iter_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_cons_two_nd; assumption]. }
  assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb | exact Hle_cand_pc | exact Hle_pcb]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b (TmCons TyTwo a t)) cand)).
  { unfold dup_bits_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 (TyProd TyW2 TyW2) v dup_bits_step b eq_refl eq_refl Hv (ht_dup_bits_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma dup_bits_B_irr_prv :
  muIPV_prv [TyW2; TyProd TyW2 TyW2; TyProd TyW2 TyW2]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 2))))
           (FmEq TyW2 (dup_bits_B (TmVar 1) (TmVar 0)) (dup_bits_B (TmVar 2) (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 1)))
                            (FmSub TyN1 TyN1 (TmNorm (TmPair (TmVar 0) (TmVar 0))) (TmNorm (TmVar 2))))
                     (FmEq TyW2 (dup_bits_B (TmVar 1) (TmVar 0)) (dup_bits_B (TmVar 2) (TmVar 0)))).
  assert (Hwf : wf_fm [TyW2; TyProd TyW2 TyW2; TyProd TyW2 TyW2] phi).
  { unfold phi. apply WF_Imp.
    - apply WF_And; apply WF_Sub; apply T_Norm; try (apply T_Pair); apply T_Var; reflexivity.
    - apply WF_Eq; eapply ht_dup_bits_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyProd TyW2 TyW2; TyProd TyW2 TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [TyProd TyW2 TyW2; TyProd TyW2 TyW2]). set (b1 := TmVar 0 : tm). set (b2 := TmVar 1 : tm).
    assert (Hb1 : has_type G b1 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hp : has_type G (TmPair (TmNil TyTwo) (TmNil TyTwo)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hant : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b1))
                                  (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b1))
                         (FmSub TyN1 TyN1 (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))) (TmNorm b2))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hnp : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm (TmPair (TmNil TyTwo) (TmNil TyTwo))))) by (apply le_pair_l_nd with TyW2 TyW2; assumption).
    assert (H1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b1 (TmNil TyTwo)) (TmNil TyTwo))).
    { apply dup_bits_B_nil_nd with (TyProd TyW2 TyW2); [exact HD | exact Hb1 |].
      eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hnil | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb1 | exact Hnp | exact (ipv_and_e1 G Delta _ _ Hand)]. }
    assert (H2 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b2 (TmNil TyTwo)) (TmNil TyTwo))).
    { apply dup_bits_B_nil_nd with (TyProd TyW2 TyW2); [exact HD | exact Hb2 |].
      eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hnil | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb2 | exact Hnp | exact (ipv_and_e2 G Delta _ _ Hand)]. }
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; [eapply ht_dup_bits_B; eassumption | exact Hnil | exact H2]].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyProd TyW2 TyW2; TyProd TyW2 TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b1 := TmVar 2 : tm). set (b2 := TmVar 3 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; reflexivity).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
    assert (Hb1 : has_type G b1 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 (TyProd TyW2 TyW2)) by (apply T_Var; reflexivity).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hpt : has_type G (TmPair t t) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hpc : has_type G (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b2)))
                                    (FmEq TyW2 (dup_bits_B b1 t) (dup_bits_B b2 t)))).
    { apply WF_Imp; [apply WF_And; apply WF_Sub; apply T_Norm; assumption | apply WF_Eq; eapply ht_dup_bits_B; eassumption]. }
    assert (Hant_wf : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b1))
                                     (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b1))
                         (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b2));
                   FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b2)))
                         (FmEq TyW2 (dup_bits_B b1 t) (dup_bits_B b2 t))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_c1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b1))) by (exact (ipv_and_e1 G Delta _ _ Hand)).
    assert (Hle_c2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))) (TmNorm b2))) by (exact (ipv_and_e2 G Delta _ _ Hand)).
    assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_pt_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm (TmPair (TmCons TyTwo a t) (TmCons TyTwo a t))))).
    { assert (Hadd : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm t) (TmNorm t)) (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t))))).
      { apply add_le_mono_nd; try assumption; eapply T_Norm; assumption. }
      assert (Hs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm t) (TmNorm t))) (TmSucc (TmAdd (TmNorm (TmCons TyTwo a t)) (TmNorm (TmCons TyTwo a t)))))).
      { apply succ_sub_mono_nd; [exact HD | apply T_Add; eapply T_Norm; assumption | apply T_Add; eapply T_Norm; assumption | exact Hadd]. }
      eapply ipv_sub_eq_l; [reflexivity | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | |].
      - apply ipv_eq_sym; [eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption].
      - eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hs].
        apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption]. }
    assert (Hle_t1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b1))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpt | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb1 | exact Hle_pt_pc | exact Hle_c1]).
    assert (Hle_t2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair t t)) (TmNorm b2))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpt | eapply T_Norm; exact Hpc | eapply T_Norm; exact Hb2 | exact Hle_pt_pc | exact Hle_c2]).
    assert (Heq_t : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b1 t) (dup_bits_B b2 t))) by (exact (ipv_imp_e G Delta _ _ Hih (ipv_and_i G Delta _ _ Hle_t1 Hle_t2))).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b1 (TmCons TyTwo a t)) (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b1 t))))) by (apply dup_bits_B_cons_nd; assumption).
    assert (Hu2 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b2 (TmCons TyTwo a t)) (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b2 t))))) by (apply dup_bits_B_cons_nd; assumption).
    assert (Hcong : muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b1 t))) (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B b2 t))))).
    { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] | apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] | exact Heq_t]]. }
    eapply ipv_eq_trans; [exact Hu1 |].
    eapply ipv_eq_trans; [exact Hcong |].
    apply ipv_eq_sym; [eapply ht_dup_bits_B; eassumption | apply ht_cons; [exact Ha | apply ht_cons; [exact Ha | eapply ht_dup_bits_B; eassumption]] | exact Hu2].
Qed.

Lemma dup_bits_B_irr_nd : forall G Delta w b1 b2,
  Forall (wf_fm G) Delta -> has_type G w TyW2 ->
  has_type G b1 (TyProd TyW2 TyW2) -> has_type G b2 (TyProd TyW2 TyW2) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm b2)) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits_B b1 w) (dup_bits_B b2 w)).
Proof.
  intros G Delta w b1 b2 HD Hw Hb1 Hb2 H1 H2.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyW2 (TyProd TyW2 TyW2) (TyProd TyW2 TyW2) _ eq_refl eq_refl eq_refl eq_refl dup_bits_B_irr_prv G Delta w b1 b2 HG HD Hw Hb1 Hb2) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp (ipv_and_i G Delta _ _ H1 H2)).
Qed.

Lemma dup_bits_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta HG HD. unfold dup_bits.
  assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; exact HG).
  apply dup_bits_B_nil_nd with (TyProd TyW2 TyW2); [exact HD | apply T_Pair; assumption | apply le_pair_l_nd with TyW2 TyW2; assumption].
Qed.

Lemma dup_bits_nil :
  fp_prv __fp [] (FmEq TyW2 (dup_bits (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv. apply dup_bits_nil_nd; [reflexivity | apply Forall_nil].
Qed.

Lemma dup_bits_cons_nd : forall G Delta a w,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits (TmCons TyTwo a w)) (TmCons TyTwo a (TmCons TyTwo a (dup_bits w)))).
Proof.
  intros G Delta a w HD Ha Hw.
  assert (Hc : has_type G (TmCons TyTwo a w) TyW2) by (apply ht_cons; assumption).
  assert (Hpt : has_type G (TmPair w w) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
  assert (Hpc : has_type G (TmPair (TmCons TyTwo a w) (TmCons TyTwo a w)) (TyProd TyW2 TyW2)) by (apply T_Pair; assumption).
  unfold dup_bits.
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B (TmPair (TmCons TyTwo a w) (TmCons TyTwo a w)) (TmCons TyTwo a w))
                                          (TmCons TyTwo a (TmCons TyTwo a (dup_bits_B (TmPair (TmCons TyTwo a w) (TmCons TyTwo a w)) w))))).
  { apply dup_bits_B_cons_nd; try assumption. apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hpc]. }
  assert (Hle_wc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm (TmCons TyTwo a w)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Hw | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_pt_pc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm (TmPair (TmCons TyTwo a w) (TmCons TyTwo a w))))).
  { assert (Hadd : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm w) (TmNorm w)) (TmAdd (TmNorm (TmCons TyTwo a w)) (TmNorm (TmCons TyTwo a w))))).
    { apply add_le_mono_nd; try assumption; eapply T_Norm; assumption. }
    assert (Hs : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmSucc (TmAdd (TmNorm w) (TmNorm w))) (TmSucc (TmAdd (TmNorm (TmCons TyTwo a w)) (TmNorm (TmCons TyTwo a w)))))).
    { apply succ_sub_mono_nd; [exact HD | apply T_Add; eapply T_Norm; assumption | apply T_Add; eapply T_Norm; assumption | exact Hadd]. }
    eapply ipv_sub_eq_l; [reflexivity | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | |].
    - apply ipv_eq_sym; [eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption].
    - eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hpt | apply ht_succ; apply T_Add; eapply T_Norm; assumption | eapply T_Norm; exact Hpc | | exact Hs].
      apply ipv_eq_sym; [eapply T_Norm; exact Hpc | apply ht_succ; apply T_Add; eapply T_Norm; assumption | apply norm_pair_eq_nd; assumption]. }
  assert (Hle_pt_pt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmPair w w)) (TmNorm (TmPair w w)))).
  { apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hpt]. }
  assert (Hirr : muIPV_nd G Delta (FmEq TyW2 (dup_bits_B (TmPair (TmCons TyTwo a w) (TmCons TyTwo a w)) w) (dup_bits_B (TmPair w w) w))).
  { apply dup_bits_B_irr_nd; assumption. }
  eapply ipv_eq_trans; [exact H1 |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] | apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Ha] | exact Hirr]].
Qed.

Lemma dup_bits_cons :
  fp_prv __fp [TyTwo; TyW2]
    (FmEq TyW2 (dup_bits (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCons TyTwo (TmVar 0) (TmCons TyTwo (TmVar 0) (dup_bits (TmVar 1))))).
Proof.
  apply ipv_to_prv. apply dup_bits_cons_nd; [apply Forall_nil | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

(* ========================================================================= *)
(* 6. Stage 3: false_run                                                     *)
(* ========================================================================= *)

Definition false_run_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCons TyTwo TmFF (TmVar 0)).

Definition false_run_B (b n : tm) : tm :=
  TmIter FN1 TyW2 n false_run_step b.

Definition false_run_bound (n : tm) : tm :=
  TmPair n (TmPair n n).

Definition false_run (n : tm) : tm :=
  false_run_B (false_run_bound n) n.

Definition ty_frb : ty := TyProd TyN1 (TyProd TyN1 TyN1).

Lemma ht_false_run_bound : forall G n, has_type G n TyN1 -> has_type G (false_run_bound n) ty_frb.
Proof. intros G n Hn. unfold false_run_bound, ty_frb. apply T_Pair; [exact Hn | apply T_Pair; assumption]. Qed.

Lemma ht_false_run_step : forall G, wf_ctx G = true ->
  has_type (ty_subst0 TyW2 FN1 :: G) false_run_step TyW2.
Proof.
  intros G HG. unfold false_run_step, ty_subst0; simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact HG | reflexivity].
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons; [apply ht_ff; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ht_false_run_B : forall G rho b n,
  has_type G n TyN1 -> has_type G b rho -> has_type G (false_run_B b n) TyW2.
Proof.
  intros G rho b n Hn Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply T_Iter; [reflexivity | exact Hn | apply ht_false_run_step; exact HG | exact Hb].
Qed.

Lemma ht_false_run : forall G n, has_type G n TyN1 -> has_type G (false_run n) TyW2.
Proof. intros G n Hn. eapply ht_false_run_B; [exact Hn | apply ht_false_run_bound; exact Hn]. Qed.

Lemma ht_false_run_cand : forall G rho v b,
  has_type G v (unfold_mu FN1) -> has_type G b rho ->
  has_type G (iter_step_cand FN1 TyW2 v false_run_step b) TyW2.
Proof.
  intros G rho v b Hv Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand, tm_subst0; simpl.
  set (br := TmIter FN1 TyW2 (TmVar 0) false_run_step (tm_shift b)).
  assert (Hbr : has_type (TyN1 :: G) br TyW2).
  { unfold br. eapply ht_false_run_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Hm : has_type G (TmMap FN1 v [br]) (TySum TyOne TyW2)).
  { change (TySum TyOne TyW2) with (ty_inst [TyW2] FN1).
    eapply T_Map; try reflexivity; try exact HG; try exact Hv.
    apply TB_Cons; [exact Hbr | apply TB_Nil]. }
  eapply T_Case.
  - exact Hm.
  - apply ht_nil; simpl; exact HG.
  - apply ht_cons; [apply ht_ff; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma false_run_cand_zero_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInl TyOne TyN1 TmUnit) false_run_step b) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)).
  assert (Hbr : has_type (TyN1 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) false_run_step) with false_run_step.
    eapply ht_false_run_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyN1] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit)).
  { apply ipv_ax; [exact HD | apply (Ax_D5_One Intuitionistic G [TyN1] [TyW2] [br] HG eq_refl eq_refl eq_refl Htb)]. }
  assert (Hsuml : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br]) (TmInl TyOne TyW2 (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [exact HD | apply (Ax_D5_SumL Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [br] TmUnit HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG))]. }
  assert (Hcong1 : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmInl TyOne TyW2 (TmMap TyOne TmUnit [br])) (TmInl TyOne TyW2 TmUnit))).
  { eapply (ipv_eq_cong G Delta TyOne (TySum TyOne TyW2) (TmInl TyOne TyW2 (TmVar 0))); [apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]] | exact Hone]. }
  assert (Hmap : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br]) (TmInl TyOne TyW2 TmUnit))).
  { exact (ipv_eq_trans G Delta _ _ _ _ Hsuml Hcong1). }
  assert (Hcase : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmMap FN1 (TmInl TyOne TyN1 TmUnit) [br]) false_run_step) (tm_subst0 (TmInl TyOne TyW2 TmUnit) false_run_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne TyW2) TyW2 false_run_step); [exact (ht_false_run_step G HG) | exact Hmap]. }
  assert (Hbeta : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmInl TyOne TyW2 TmUnit) false_run_step) (TmNil TyTwo))).
  { unfold false_run_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne TyW2 TyW2 TmUnit (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)) eq_refl (T_Unit G HG)).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [apply ht_ff; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase Hbeta).
Qed.

Lemma false_run_cand_succ_nd : forall G Delta rho b m,
  Forall (wf_fm G) Delta -> has_type G b rho -> has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (iter_step_cand FN1 TyW2 (TmInr TyOne TyN1 m) false_run_step b) (TmCons TyTwo TmFF (false_run_B b m))).
Proof.
  intros G Delta rho b m HD Hb Hm.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter FN1 TyW2 (TmVar 0) (tm_ren (up_ren S) false_run_step) (tm_shift b)).
  assert (Hbr : has_type (TyN1 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) false_run_step) with false_run_step.
    eapply ht_false_run_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyN1] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hsumr : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInr TyOne TyN1 m) [br]) (TmInr TyOne TyW2 (TmMap (TyVar 0) m [br])))).
  { apply ipv_ax; [exact HD | apply (Ax_D5_SumR Intuitionistic G TyOne (TyVar 0) [TyN1] [TyW2] [br] m HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Hm)]. }
  assert (Hvar : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) m [br]) (false_run_B b m))).
  { assert (Hv : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) m [br]) (tm_subst0 m br))).
    { apply ipv_ax; [exact HD | apply (Ax_D5_Var Intuitionistic G [TyN1] [TyW2] [br] 0 TyN1 TyW2 br m HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Hm)]. }
    assert (Heqbr : tm_subst0 m br = false_run_B b m) by (unfold br, false_run_B; apply iter_br_subst0; reflexivity).
    rewrite Heqbr in Hv. exact Hv. }
  assert (Hmap : muIPV_nd G Delta (FmEq (TySum TyOne TyW2) (TmMap FN1 (TmInr TyOne TyN1 m) [br]) (TmInr TyOne TyW2 (false_run_B b m)))).
  { eapply ipv_eq_trans; [exact Hsumr |].
    eapply (ipv_eq_cong G Delta TyW2 (TySum TyOne TyW2) (TmInr TyOne TyW2 (TmVar 0)));
      [apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]] | exact Hvar]. }
  assert (Hcase : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmMap FN1 (TmInr TyOne TyN1 m) [br]) false_run_step) (tm_subst0 (TmInr TyOne TyW2 (false_run_B b m)) false_run_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne TyW2) TyW2 false_run_step); [apply ht_false_run_step; exact HG | exact Hmap]. }
  assert (Hfb : has_type G (false_run_B b m) TyW2) by (eapply ht_false_run_B; eassumption).
  assert (Hbeta : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmInr TyOne TyW2 (false_run_B b m)) false_run_step) (TmCons TyTwo TmFF (false_run_B b m)))).
  { unfold false_run_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaR Intuitionistic G TyOne TyW2 TyW2 (false_run_B b m) (TmNil TyTwo) (TmCons TyTwo TmFF (TmVar 0)) eq_refl Hfb).
    - apply ht_nil; simpl; exact HG.
    - apply ht_cons; [apply ht_ff; simpl; exact HG | apply T_Var; [simpl; exact HG | reflexivity]]. }
  assert (Heq : tm_subst0 (false_run_B b m) (TmCons TyTwo TmFF (TmVar 0)) = TmCons TyTwo TmFF (false_run_B b m)) by reflexivity.
  rewrite Heq in Hbeta.
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase Hbeta).
Qed.

Lemma norm_false_run_bound_nd : forall G Delta m,
  Forall (wf_fm G) Delta -> has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (false_run_bound m)) (Nat.iter 2 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))))).
Proof.
  intros G Delta m HD Hm.
  assert (Hnm : has_type G (TmNorm m) TyN1) by (eapply T_Norm; exact Hm).
  assert (Hp : has_type G (TmPair m m) (TyProd TyN1 TyN1)) by (apply T_Pair; assumption).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair m (TmPair m m))) (TmSucc (TmAdd (TmNorm m) (TmNorm (TmPair m m)))))).
  { apply norm_pair_eq_nd; assumption. }
  assert (H2 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmPair m m)) (TmSucc (TmAdd (TmNorm m) (TmNorm m))))) by (apply norm_pair_eq_nd; assumption).
  assert (H3 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd (TmNorm m) (TmNorm (TmPair m m)))) (TmSucc (TmAdd (TmNorm m) (TmSucc (TmAdd (TmNorm m) (TmNorm m))))))).
  { apply ipv_succ_cong; [apply T_Add; [exact Hnm | eapply T_Norm; exact Hp] | apply T_Add; [exact Hnm | apply ht_succ; apply T_Add; assumption] |].
    apply ipv_add_cong; try assumption; try (eapply T_Norm; exact Hp); try (apply ht_succ; apply T_Add; assumption); [apply ipv_eq_refl; assumption | exact H2]. }
  assert (H4 : muIPV_nd G Delta (FmEq TyN1 (TmSucc (TmAdd (TmNorm m) (TmSucc (TmAdd (TmNorm m) (TmNorm m))))) (Nat.iter 2 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
  { apply ipv_succ_cong; [apply T_Add; [exact Hnm | apply ht_succ; apply T_Add; assumption] | apply ht_succ; apply T_Add; [exact Hnm | apply T_Add; assumption] |].
    apply add_succ_r_nd; [exact HD | exact Hnm | apply T_Add; assumption]. }
  exact (ipv_eq_trans G Delta TyN1 _ _ _ H1 (ipv_eq_trans G Delta TyN1 _ _ _ H3 H4)).
Qed.

Lemma norm_false_run_bound_succ_nd : forall G Delta m,
  Forall (wf_fm G) Delta -> has_type G m TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 (TmNorm (false_run_bound (TmSucc m))) (Nat.iter 8 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))))).
Proof.
  intros G Delta m HD Hm.
  assert (Hnm : has_type G (TmNorm m) TyN1) by (eapply T_Norm; exact Hm).
  assert (Hsm : has_type G (TmSucc m) TyN1) by (apply ht_succ; exact Hm).
  assert (Hnsm : has_type G (TmNorm (TmSucc m)) TyN1) by (eapply T_Norm; exact Hsm).
  assert (Hns : muIPV_nd G Delta (FmEq TyN1 (TmNorm (TmSucc m)) (Nat.iter 2 TmSucc (TmNorm m)))) by (apply norm_Succ_eq_nd; assumption).
  assert (H1 : muIPV_nd G Delta (FmEq TyN1 (TmNorm (false_run_bound (TmSucc m))) (Nat.iter 2 TmSucc (TmAdd (TmNorm (TmSucc m)) (TmAdd (TmNorm (TmSucc m)) (TmNorm (TmSucc m))))))).
  { apply norm_false_run_bound_nd; assumption. }
  assert (Hadd_in : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNorm (TmSucc m)) (TmNorm (TmSucc m))) (Nat.iter 4 TmSucc (TmAdd (TmNorm m) (TmNorm m))))).
  { eapply ipv_eq_trans.
    - apply ipv_add_cong; try assumption; apply ht_iter_succ; exact Hnm.
    - exact (ipv_eq_trans G Delta TyN1 _ _ _ (add_succ_l_k_nd 2 G Delta _ _ HD Hnm (ht_iter_succ 2 G _ Hnm))
               (succ_cong_k_nd 2 G Delta _ _ (T_Add _ _ _ Hnm (ht_iter_succ 2 G _ Hnm)) (ht_iter_succ 2 G _ (T_Add _ _ _ Hnm Hnm))
                  (add_succ_r_k_nd 2 G Delta _ _ HD Hnm Hnm))). }
  assert (Hadd_out : muIPV_nd G Delta (FmEq TyN1 (TmAdd (TmNorm (TmSucc m)) (TmAdd (TmNorm (TmSucc m)) (TmNorm (TmSucc m))))
                                               (Nat.iter 6 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
  { eapply ipv_eq_trans.
    - apply ipv_add_cong; try assumption; [apply ht_iter_succ; exact Hnm | apply T_Add; assumption | apply ht_iter_succ; apply T_Add; assumption | exact Hns | exact Hadd_in].
    - eapply ipv_eq_trans; [apply add_succ_l_k_nd; [exact HD | exact Hnm | apply ht_iter_succ; apply T_Add; assumption] |].
      apply succ_cong_k_nd with (k := 2); [apply T_Add; [exact Hnm | apply ht_iter_succ; apply T_Add; assumption] | apply ht_iter_succ; apply T_Add; [exact Hnm | apply T_Add; assumption] |].
      apply add_succ_r_k_nd; [exact HD | exact Hnm | apply T_Add; assumption]. }
  eapply ipv_eq_trans; [exact H1 |].
  apply succ_cong_k_nd with (k := 2); [apply T_Add; [exact Hnsm | apply T_Add; assumption] | apply ht_iter_succ; apply T_Add; [exact Hnm | apply T_Add; assumption] | exact Hadd_out].
Qed.

Lemma false_run_bound_mono_nd : forall G Delta m n,
  Forall (wf_fm G) Delta -> has_type G m TyN1 -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm m) (TmNorm n)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm (false_run_bound n))).
Proof.
  intros G Delta m n HD Hm Hn Hle.
  assert (Hnm : has_type G (TmNorm m) TyN1) by (eapply T_Norm; exact Hm).
  assert (Hnn : has_type G (TmNorm n) TyN1) by (eapply T_Norm; exact Hn).
  assert (H2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))) (TmAdd (TmNorm n) (TmAdd (TmNorm n) (TmNorm n))))).
  { apply add_le_mono_nd; try assumption; [apply T_Add; assumption | apply T_Add; assumption | apply add_le_mono_nd; assumption]. }
  assert (Hs : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 2 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))) (Nat.iter 2 TmSucc (TmAdd (TmNorm n) (TmAdd (TmNorm n) (TmNorm n)))))).
  { apply succ_mono_k_nd; [exact HD | apply T_Add; [exact Hnm | apply T_Add; assumption] | apply T_Add; [exact Hnn | apply T_Add; assumption] | exact H2]. }
  eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; apply T_Add; [exact Hnm | apply T_Add; assumption] | eapply T_Norm; apply ht_false_run_bound; exact Hm | apply ht_iter_succ; apply T_Add; [exact Hnn | apply T_Add; assumption] | |].
  - apply ipv_eq_sym; [eapply T_Norm; apply ht_false_run_bound; exact Hm | apply ht_iter_succ; apply T_Add; [exact Hnm | apply T_Add; assumption] | apply norm_false_run_bound_nd; assumption].
  - eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; apply ht_false_run_bound; exact Hm | apply ht_iter_succ; apply T_Add; [exact Hnn | apply T_Add; assumption] | eapply T_Norm; apply ht_false_run_bound; exact Hn | | exact Hs].
    apply ipv_eq_sym; [eapply T_Norm; apply ht_false_run_bound; exact Hn | apply ht_iter_succ; apply T_Add; [exact Hnn | apply T_Add; assumption] | apply norm_false_run_bound_nd; assumption].
Qed.

Lemma false_run_B_zero_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (false_run_B b TmZeroN1) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  set (v := TmInl TyOne TyN1 TmUnit).
  set (cand := iter_step_cand FN1 TyW2 v false_run_step b).
  assert (Hv : has_type G v (unfold_mu FN1)) by (apply T_Inl; [reflexivity | apply T_Unit; exact HG]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_false_run_cand with rho; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmNil TyTwo))) by (apply false_run_cand_zero_nd; assumption).
  assert (Hnorm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmNorm TmZeroN1))).
  { eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | apply ht_nil; exact HG | exact Hcand_eq] |].
    apply ipv_eq_sym; [eapply T_Norm; apply ht_zero; exact HG | eapply T_Norm; apply ht_nil; exact HG | apply norm_ZeroN1_eq_Nil_nd; [reflexivity | exact HG | exact HD]]. }
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; apply ht_zero; exact HG | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hb | | exact Hle].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | eapply T_Norm; apply ht_zero; exact HG | exact Hnorm_eq]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b TmZeroN1) cand)).
  { unfold false_run_B, TmZeroN1. eapply ipv_imp_e; [| exact Hcand_le].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G FN1 TyW2 rho v false_run_step b eq_refl eq_refl Hv (ht_false_run_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma false_run_B_bound_prv :
  muIPV_prv [TyN1; ty_frb]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (false_run_B (TmVar 1) (TmVar 0))) (TmNorm (false_run_bound (TmVar 0))))).
Proof.
  pose (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 1)))
                     (FmSub TyN1 TyN1 (TmNorm (false_run_B (TmVar 1) (TmVar 0))) (TmNorm (false_run_bound (TmVar 0))))).
  assert (Hwf : wf_fm [TyN1; ty_frb] phi).
  { unfold phi. apply WF_Imp; apply WF_Sub; apply T_Norm;
      [apply ht_false_run_bound; apply T_Var; reflexivity | apply T_Var; reflexivity | eapply ht_false_run_B; apply T_Var; reflexivity | apply ht_false_run_bound; apply T_Var; reflexivity]. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (n1_ind_apply [ty_frb] phi Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [ty_frb]). set (b := TmVar 0 : tm).
    assert (Hb : has_type G b ty_frb) by (apply T_Var; reflexivity).
    assert (Hz : has_type G TmZeroN1 TyN1) by (apply ht_zero; reflexivity).
    assert (Hp : has_type G (false_run_bound TmZeroN1) ty_frb) by (apply ht_false_run_bound; exact Hz).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm G (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b)]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hle_pb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hle_zp : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm (false_run_bound TmZeroN1)))).
    { apply le_pair_l_nd with TyN1 (TyProd TyN1 TyN1); [exact HD | exact Hz | apply T_Pair; assumption]. }
    assert (Hle_zb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hz | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb | exact Hle_zp | exact Hle_pb]).
    assert (Heq : muIPV_nd G Delta (FmEq TyW2 (false_run_B b TmZeroN1) (TmNil TyTwo))) by (apply false_run_B_zero_nd with ty_frb; assumption).
    assert (Heqn : muIPV_nd G Delta (FmEq TyN1 (TmNorm (false_run_B b TmZeroN1)) (TmNorm TmZeroN1))).
    { eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | eapply ht_false_run_B; eassumption | exact Hnil | exact Heq] |].
      apply ipv_eq_sym; [eapply T_Norm; exact Hz | eapply T_Norm; exact Hnil | apply norm_ZeroN1_eq_Nil_nd; [reflexivity | reflexivity | exact HD]]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hz | eapply T_Norm; eapply ht_false_run_B; eassumption | eapply T_Norm; exact Hp | | exact Hle_zp].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_false_run_B; eassumption | eapply T_Norm; exact Hz | exact Heqn].
  - unfold phi; simpl.
    set (G := [TyN1; ty_frb]). set (m := TmVar 0 : tm). set (b := TmVar 1 : tm).
    assert (Hm : has_type G m TyN1) by (apply T_Var; reflexivity).
    assert (Hb : has_type G b ty_frb) by (apply T_Var; reflexivity).
    assert (Hsm : has_type G (TmSucc m) TyN1) by (apply ht_succ; exact Hm).
    assert (Hpm : has_type G (false_run_bound m) ty_frb) by (apply ht_false_run_bound; exact Hm).
    assert (Hpsm : has_type G (false_run_bound (TmSucc m)) ty_frb) by (apply ht_false_run_bound; exact Hsm).
    assert (Hih_wf : wf_fm G (FmImp (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (false_run_B b m)) (TmNorm (false_run_bound m))))).
    { apply WF_Imp; apply WF_Sub; apply T_Norm; try assumption; eapply ht_false_run_B; eassumption. }
    assert (Hant_wf : wf_fm G (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b);
                   FmImp (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (false_run_B b m)) (TmNorm (false_run_bound m)))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hle_psb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta (FmImp (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (false_run_B b m)) (TmNorm (false_run_bound m))))) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_m_sm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm m) (TmNorm (TmSucc m)))).
    { apply ipv_norm_mono with TyN1 TyN1; [exact HD | exact Hm | exact Hsm | apply n_sub_succ_n_nd; assumption]. }
    assert (Hle_pm_psm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm (false_run_bound (TmSucc m))))).
    { apply false_run_bound_mono_nd; assumption. }
    assert (Hle_pm_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpm | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb | exact Hle_pm_psm | exact Hle_psb]. }
    assert (Hle_fbm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_B b m)) (TmNorm (false_run_bound m)))) by (exact (ipv_imp_e G Delta _ _ Hih Hle_pm_b)).
    set (v := TmInr TyOne TyN1 m).
    set (cand := iter_step_cand FN1 TyW2 v false_run_step b).
    assert (Hv : has_type G v (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
    assert (Hcand_ty : has_type G cand TyW2) by (apply ht_false_run_cand with ty_frb; assumption).
    assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo TmFF (false_run_B b m)))) by (apply false_run_cand_succ_nd with ty_frb; assumption).
    assert (Hfb_ty : has_type G (false_run_B b m) TyW2) by (eapply ht_false_run_B; eassumption).
    assert (Hrhs_ty : has_type G (TmCons TyTwo TmFF (false_run_B b m)) TyW2) by (apply ht_cons; [apply ht_ff; reflexivity | exact Hfb_ty]).
    assert (Hnm : has_type G (TmNorm m) TyN1) by (eapply T_Norm; exact Hm).
    assert (Hsum_ty : has_type G (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))) TyN1) by (apply T_Add; [exact Hnm | apply T_Add; assumption]).
    assert (Hle_7 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (false_run_B b m))) (Nat.iter 7 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
    { change (Nat.iter 7 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))) with (Nat.iter 5 TmSucc (Nat.iter 2 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))))).
      apply succ_mono_k_nd; [exact HD | eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty |].
      eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hfb_ty | eapply T_Norm; exact Hpm | apply ht_iter_succ; exact Hsum_ty | apply norm_false_run_bound_nd; assumption | exact Hle_fbm]. }
    assert (Hle_78 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (false_run_B b m))) (Nat.iter 8 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
    { apply le_succ_step_nd; [exact HD | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty | exact Hle_7]. }
    assert (Hle_cand_psm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (false_run_bound (TmSucc m))))).
    { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpsm | |].
      - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty |].
        eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | apply norm_cons_two_nd; [exact HD | apply ht_ff; reflexivity | exact Hfb_ty]].
      - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty | eapply T_Norm; exact Hpsm | | exact Hle_78].
        apply ipv_eq_sym; [eapply T_Norm; exact Hpsm | apply ht_iter_succ; exact Hsum_ty | apply norm_false_run_bound_succ_nd; assumption]. }
    assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
    { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb | exact Hle_cand_psm | exact Hle_psb]. }
    assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b (TmSucc m)) cand)).
    { unfold false_run_B, TmSucc. eapply ipv_imp_e; [| exact Hle_cand_b].
      apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G FN1 TyW2 ty_frb v false_run_step b eq_refl eq_refl Hv (ht_false_run_step G eq_refl) Hb)]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hcand_ty | eapply T_Norm; eapply ht_false_run_B; eassumption | eapply T_Norm; exact Hpsm | | exact Hle_cand_psm].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_false_run_B; eassumption | eapply T_Norm; exact Hcand_ty |].
    apply ipv_norm_cong; [reflexivity | eapply ht_false_run_B; eassumption | exact Hcand_ty | exact Hi1].
Qed.

Lemma false_run_B_bound_nd : forall G Delta b n,
  Forall (wf_fm G) Delta -> has_type G b ty_frb -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound n)) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_B b n)) (TmNorm (false_run_bound n))).
Proof.
  intros G Delta b n HD Hb Hn Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst2_prv TyN1 ty_frb _ eq_refl eq_refl eq_refl false_run_B_bound_prv G Delta n b HG HD Hn Hb) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hle).
Qed.

Lemma false_run_B_succ_nd : forall G Delta b m,
  Forall (wf_fm G) Delta -> has_type G b ty_frb -> has_type G m TyN1 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (false_run_B b (TmSucc m)) (TmCons TyTwo TmFF (false_run_B b m))).
Proof.
  intros G Delta b m HD Hb Hm Hle_psb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hsm : has_type G (TmSucc m) TyN1) by (apply ht_succ; exact Hm).
  assert (Hpm : has_type G (false_run_bound m) ty_frb) by (apply ht_false_run_bound; exact Hm).
  assert (Hpsm : has_type G (false_run_bound (TmSucc m)) ty_frb) by (apply ht_false_run_bound; exact Hsm).
  assert (Hle_m_sm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm m) (TmNorm (TmSucc m)))).
  { apply ipv_norm_mono with TyN1 TyN1; [exact HD | exact Hm | exact Hsm | apply n_sub_succ_n_nd; assumption]. }
  assert (Hle_pm_psm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm (false_run_bound (TmSucc m))))).
  { apply false_run_bound_mono_nd; assumption. }
  assert (Hle_pm_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpm | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb | exact Hle_pm_psm | exact Hle_psb]. }
  assert (Hle_fbm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_B b m)) (TmNorm (false_run_bound m)))).
  { apply false_run_B_bound_nd; assumption. }
  set (v := TmInr TyOne TyN1 m).
  set (cand := iter_step_cand FN1 TyW2 v false_run_step b).
  assert (Hv : has_type G v (unfold_mu FN1)) by (apply T_Inr; [reflexivity | exact Hm]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_false_run_cand with ty_frb; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCons TyTwo TmFF (false_run_B b m)))) by (apply false_run_cand_succ_nd with ty_frb; assumption).
  assert (Hfb_ty : has_type G (false_run_B b m) TyW2) by (eapply ht_false_run_B; eassumption).
  assert (Hrhs_ty : has_type G (TmCons TyTwo TmFF (false_run_B b m)) TyW2) by (apply ht_cons; [apply ht_ff; exact HG | exact Hfb_ty]).
  assert (Hnm : has_type G (TmNorm m) TyN1) by (eapply T_Norm; exact Hm).
  assert (Hsum_ty : has_type G (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))) TyN1) by (apply T_Add; [exact Hnm | apply T_Add; assumption]).
  assert (Hle_7 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (false_run_B b m))) (Nat.iter 7 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
  { change (Nat.iter 7 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))) with (Nat.iter 5 TmSucc (Nat.iter 2 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m))))).
    apply succ_mono_k_nd; [exact HD | eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty |].
    eapply ipv_sub_eq_r; [reflexivity | eapply T_Norm; exact Hfb_ty | eapply T_Norm; exact Hpm | apply ht_iter_succ; exact Hsum_ty | apply norm_false_run_bound_nd; assumption | exact Hle_fbm]. }
  assert (Hle_78 : muIPV_nd G Delta (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (false_run_B b m))) (Nat.iter 8 TmSucc (TmAdd (TmNorm m) (TmAdd (TmNorm m) (TmNorm m)))))).
  { apply le_succ_step_nd; [exact HD | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty | exact Hle_7]. }
  assert (Hle_cand_psm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (false_run_bound (TmSucc m))))).
  { eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpsm | |].
    - apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty |].
      eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hcand_eq] | apply norm_cons_two_nd; [exact HD | apply ht_ff; exact HG | exact Hfb_ty]].
    - eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hfb_ty | apply ht_iter_succ; exact Hsum_ty | eapply T_Norm; exact Hpsm | | exact Hle_78].
      apply ipv_eq_sym; [eapply T_Norm; exact Hpsm | apply ht_iter_succ; exact Hsum_ty | apply norm_false_run_bound_succ_nd; assumption]. }
  assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb | exact Hle_cand_psm | exact Hle_psb]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b (TmSucc m)) cand)).
  { unfold false_run_B, TmSucc. eapply ipv_imp_e; [| exact Hle_cand_b].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G FN1 TyW2 ty_frb v false_run_step b eq_refl eq_refl Hv (ht_false_run_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma false_run_B_irr_prv :
  muIPV_prv [TyN1; ty_frb; ty_frb]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 2))))
           (FmEq TyW2 (false_run_B (TmVar 1) (TmVar 0)) (false_run_B (TmVar 2) (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 1)))
                            (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmVar 0))) (TmNorm (TmVar 2))))
                     (FmEq TyW2 (false_run_B (TmVar 1) (TmVar 0)) (false_run_B (TmVar 2) (TmVar 0)))).
  assert (Hwf : wf_fm [TyN1; ty_frb; ty_frb] phi).
  { unfold phi. apply WF_Imp.
    - apply WF_And; apply WF_Sub; apply T_Norm; try (apply ht_false_run_bound); apply T_Var; reflexivity.
    - apply WF_Eq; eapply ht_false_run_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (n1_ind_apply [ty_frb; ty_frb] phi Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [ty_frb; ty_frb]). set (b1 := TmVar 0 : tm). set (b2 := TmVar 1 : tm).
    assert (Hb1 : has_type G b1 ty_frb) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 ty_frb) by (apply T_Var; reflexivity).
    assert (Hz : has_type G TmZeroN1 TyN1) by (apply ht_zero; reflexivity).
    assert (Hp : has_type G (false_run_bound TmZeroN1) ty_frb) by (apply ht_false_run_bound; exact Hz).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b1))
                                  (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b1))
                         (FmSub TyN1 TyN1 (TmNorm (false_run_bound TmZeroN1)) (TmNorm b2))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hnp : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm TmZeroN1) (TmNorm (false_run_bound TmZeroN1)))).
    { apply le_pair_l_nd with TyN1 (TyProd TyN1 TyN1); [exact HD | exact Hz | apply T_Pair; assumption]. }
    assert (H1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b1 TmZeroN1) (TmNil TyTwo))).
    { apply false_run_B_zero_nd with ty_frb; [exact HD | exact Hb1 |].
      eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hz | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb1 | exact Hnp | exact (ipv_and_e1 G Delta _ _ Hand)]. }
    assert (H2 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b2 TmZeroN1) (TmNil TyTwo))).
    { apply false_run_B_zero_nd with ty_frb; [exact HD | exact Hb2 |].
      eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hz | eapply T_Norm; exact Hp | eapply T_Norm; exact Hb2 | exact Hnp | exact (ipv_and_e2 G Delta _ _ Hand)]. }
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; [eapply ht_false_run_B; eassumption | exact Hnil | exact H2]].
  - unfold phi; simpl.
    set (G := [TyN1; ty_frb; ty_frb]). set (m := TmVar 0 : tm). set (b1 := TmVar 1 : tm). set (b2 := TmVar 2 : tm).
    assert (Hm : has_type G m TyN1) by (apply T_Var; reflexivity).
    assert (Hb1 : has_type G b1 ty_frb) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 ty_frb) by (apply T_Var; reflexivity).
    assert (Hsm : has_type G (TmSucc m) TyN1) by (apply ht_succ; exact Hm).
    assert (Hpm : has_type G (false_run_bound m) ty_frb) by (apply ht_false_run_bound; exact Hm).
    assert (Hpsm : has_type G (false_run_bound (TmSucc m)) ty_frb) by (apply ht_false_run_bound; exact Hsm).
    assert (Hih_wf : wf_fm G (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b2)))
                                    (FmEq TyW2 (false_run_B b1 m) (false_run_B b2 m)))).
    { apply WF_Imp; [apply WF_And; apply WF_Sub; apply T_Norm; assumption | apply WF_Eq; eapply ht_false_run_B; eassumption]. }
    assert (Hant_wf : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b1))
                                     (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b2));
                   FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b2)))
                         (FmEq TyW2 (false_run_B b1 m) (false_run_B b2 m))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_c1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b1))) by (exact (ipv_and_e1 G Delta _ _ Hand)).
    assert (Hle_c2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound (TmSucc m))) (TmNorm b2))) by (exact (ipv_and_e2 G Delta _ _ Hand)).
    assert (Hle_m_sm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm m) (TmNorm (TmSucc m)))).
    { apply ipv_norm_mono with TyN1 TyN1; [exact HD | exact Hm | exact Hsm | apply n_sub_succ_n_nd; assumption]. }
    assert (Hle_pm_psm : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm (false_run_bound (TmSucc m))))) by (apply false_run_bound_mono_nd; assumption).
    assert (Hle_t1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b1))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpm | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb1 | exact Hle_pm_psm | exact Hle_c1]).
    assert (Hle_t2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound m)) (TmNorm b2))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hpm | eapply T_Norm; exact Hpsm | eapply T_Norm; exact Hb2 | exact Hle_pm_psm | exact Hle_c2]).
    assert (Heq_m : muIPV_nd G Delta (FmEq TyW2 (false_run_B b1 m) (false_run_B b2 m))) by (exact (ipv_imp_e G Delta _ _ Hih (ipv_and_i G Delta _ _ Hle_t1 Hle_t2))).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b1 (TmSucc m)) (TmCons TyTwo TmFF (false_run_B b1 m)))) by (apply false_run_B_succ_nd; assumption).
    assert (Hu2 : muIPV_nd G Delta (FmEq TyW2 (false_run_B b2 (TmSucc m)) (TmCons TyTwo TmFF (false_run_B b2 m)))) by (apply false_run_B_succ_nd; assumption).
    assert (Hcong : muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo TmFF (false_run_B b1 m)) (TmCons TyTwo TmFF (false_run_B b2 m)))).
    { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_ff; reflexivity] | exact Heq_m]. }
    eapply ipv_eq_trans; [exact Hu1 |].
    eapply ipv_eq_trans; [exact Hcong |].
    apply ipv_eq_sym; [eapply ht_false_run_B; eassumption | apply ht_cons; [apply ht_ff; reflexivity | eapply ht_false_run_B; eassumption] | exact Hu2].
Qed.

Lemma false_run_B_irr_nd : forall G Delta n b1 b2,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  has_type G b1 ty_frb -> has_type G b2 ty_frb ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound n)) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound n)) (TmNorm b2)) ->
  muIPV_nd G Delta (FmEq TyW2 (false_run_B b1 n) (false_run_B b2 n)).
Proof.
  intros G Delta n b1 b2 HD Hn Hb1 Hb2 H1 H2.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyN1 ty_frb ty_frb _ eq_refl eq_refl eq_refl eq_refl false_run_B_irr_prv G Delta n b1 b2 HG HD Hn Hb1 Hb2) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp (ipv_and_i G Delta _ _ H1 H2)).
Qed.

Lemma false_run_zero_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo)).
Proof.
  intros G Delta HG HD. unfold false_run.
  assert (Hz : has_type G TmZeroN1 TyN1) by (apply ht_zero; exact HG).
  apply false_run_B_zero_nd with ty_frb; [exact HD | apply ht_false_run_bound; exact Hz | apply le_pair_l_nd with TyN1 (TyProd TyN1 TyN1); [exact HD | exact Hz | apply T_Pair; assumption]].
Qed.

Lemma false_run_zero :
  fp_prv __fp [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv. apply false_run_zero_nd; [reflexivity | apply Forall_nil].
Qed.

Lemma false_run_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (false_run (TmSucc n)) (TmCons TyTwo TmFF (false_run n))).
Proof.
  intros G Delta n HD Hn.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hsn : has_type G (TmSucc n) TyN1) by (apply ht_succ; exact Hn).
  assert (Hpn : has_type G (false_run_bound n) ty_frb) by (apply ht_false_run_bound; exact Hn).
  assert (Hpsn : has_type G (false_run_bound (TmSucc n)) ty_frb) by (apply ht_false_run_bound; exact Hsn).
  unfold false_run.
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (false_run_B (false_run_bound (TmSucc n)) (TmSucc n))
                                          (TmCons TyTwo TmFF (false_run_B (false_run_bound (TmSucc n)) n)))).
  { apply false_run_B_succ_nd; try assumption. apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hpsn]. }
  assert (Hle_n_sn : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm n) (TmNorm (TmSucc n)))).
  { apply ipv_norm_mono with TyN1 TyN1; [exact HD | exact Hn | exact Hsn | apply n_sub_succ_n_nd; assumption]. }
  assert (Hle_pn_psn : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound n)) (TmNorm (false_run_bound (TmSucc n))))) by (apply false_run_bound_mono_nd; assumption).
  assert (Hle_pn_pn : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (false_run_bound n)) (TmNorm (false_run_bound n)))).
  { apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hpn]. }
  assert (Hirr : muIPV_nd G Delta (FmEq TyW2 (false_run_B (false_run_bound (TmSucc n)) n) (false_run_B (false_run_bound n) n))).
  { apply false_run_B_irr_nd; assumption. }
  eapply ipv_eq_trans; [exact H1 |].
  apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | apply ht_ff; exact HG] | exact Hirr].
Qed.

Lemma false_run_succ :
  fp_prv __fp [TyN1] (FmEq TyW2 (false_run (TmSucc (TmVar 0))) (TmCons TyTwo TmFF (false_run (TmVar 0)))).
Proof.
  apply ipv_to_prv. apply false_run_succ_nd; [apply Forall_nil | apply T_Var; reflexivity].
Qed.

(* ========================================================================= *)
(* 7. Stage 4: keep_tt                                                       *)
(* ========================================================================= *)

Definition keep_tt_step : tm :=
  TmCase (TmVar 0)
    (TmNil TyTwo)
    (TmCase (TmFst (TmVar 0))
      (TmSnd (TmVar 1))
      (TmCons TyTwo TmTT (TmSnd (TmVar 1)))).

Definition keep_tt_B (b w : tm) : tm :=
  TmIter (FList TyTwo) TyW2 w keep_tt_step b.

Definition keep_tt (w : tm) : tm :=
  keep_tt_B w w.

Lemma ht_keep_tt_step : forall G, wf_ctx G = true ->
  has_type (ty_subst0 TyW2 (FList TyTwo) :: G) keep_tt_step TyW2.
Proof.
  intros G HG. unfold keep_tt_step, ty_subst0; simpl.
  eapply T_Case.
  - apply T_Var; [simpl; exact HG | reflexivity].
  - apply ht_nil; simpl; exact HG.
  - eapply T_Case.
    + eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity].
    + eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity].
    + apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma ht_keep_tt_B : forall G rho b w,
  has_type G w TyW2 -> has_type G b rho -> has_type G (keep_tt_B b w) TyW2.
Proof.
  intros G rho b w Hw Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply T_Iter; [reflexivity | exact Hw | apply ht_keep_tt_step; exact HG | exact Hb].
Qed.

Lemma ht_keep_tt : forall G w, has_type G w TyW2 -> has_type G (keep_tt w) TyW2.
Proof. intros G w Hw. eapply ht_keep_tt_B; eassumption. Qed.

Lemma ht_keep_tt_cand : forall G rho v b,
  has_type G v (unfold_mu (FList TyTwo)) -> has_type G b rho ->
  has_type G (iter_step_cand (FList TyTwo) TyW2 v keep_tt_step b) TyW2.
Proof.
  intros G rho v b Hv Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand, tm_subst0; simpl.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) keep_tt_step (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. eapply ht_keep_tt_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Hm : has_type G (TmMap (FList TyTwo) v [br]) (TySum TyOne (TyProd TyTwo TyW2))).
  { change (TySum TyOne (TyProd TyTwo TyW2)) with (ty_inst [TyW2] (FList TyTwo)).
    eapply T_Map; try reflexivity; try exact HG; try exact Hv.
    apply TB_Cons; [exact Hbr | apply TB_Nil]. }
  eapply T_Case.
  - exact Hm.
  - apply ht_nil; simpl; exact HG.
  - eapply T_Case.
    + eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity].
    + eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity].
    + apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]].
Qed.

Lemma keep_tt_cand_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmEq TyW2 (iter_step_cand (FList TyTwo) TyW2 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) keep_tt_step b) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) keep_tt_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) keep_tt_step) with keep_tt_step.
    eapply ht_keep_tt_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hone : muIPV_nd G Delta (FmEq TyOne (TmMap TyOne TmUnit [br]) TmUnit)).
  { apply ipv_ax; [exact HD | apply (Ax_D5_One Intuitionistic G [TyW2] [TyW2] [br] HG eq_refl eq_refl eq_refl Htb)]. }
  assert (Hsuml : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumL Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] TmUnit
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Unit G HG)). }
  assert (Hcong1 : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmInl TyOne (TyProd TyTwo TyW2) (TmMap TyOne TmUnit [br]))
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { eapply (ipv_eq_cong G Delta TyOne (TySum TyOne (TyProd TyTwo TyW2)) (TmInl TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inl; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact Hone. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br])
          (TmInl TyOne (TyProd TyTwo TyW2) TmUnit))).
  { exact (ipv_eq_trans G Delta _ _ _ _ Hsuml Hcong1). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) [br]) keep_tt_step)
          (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) keep_tt_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 keep_tt_step); [exact (ht_keep_tt_step G HG) | exact Hmap]. }
  assert (Hbeta : muIPV_nd G Delta (FmEq TyW2 (tm_subst0 (TmInl TyOne (TyProd TyTwo TyW2) TmUnit) keep_tt_step) (TmNil TyTwo))).
  { unfold keep_tt_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaL Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 TmUnit (TmNil TyTwo)
              (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmCons TyTwo TmTT (TmSnd (TmVar 1)))) eq_refl (T_Unit G HG)).
    - apply ht_nil; simpl; exact HG.
    - eapply T_Case; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity] | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase Hbeta).
Qed.

Lemma keep_tt_cand_cons_nd : forall G Delta rho b a t,
  Forall (wf_fm G) Delta -> has_type G b rho -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmEq TyW2
    (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) keep_tt_step b)
    (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t))))).
Proof.
  intros G Delta rho b a t HD Hb Ha Ht.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  unfold iter_step_cand.
  set (br := TmIter (FList TyTwo) TyW2 (TmVar 0) (tm_ren (up_ren S) keep_tt_step) (tm_shift b)).
  assert (Hbr : has_type (TyW2 :: G) br TyW2).
  { unfold br. change (tm_ren (up_ren S) keep_tt_step) with keep_tt_step.
    eapply ht_keep_tt_B; [apply T_Var; [simpl; exact HG | reflexivity] | apply has_type_shift; [reflexivity | exact Hb]]. }
  assert (Htb : has_type_branches G [TyW2] [TyW2] [br]) by (apply TB_Cons; [exact Hbr | apply TB_Nil]).
  assert (Hsumr : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_SumR Intuitionistic G TyOne (TyProd (ty_shift TyTwo) (TyVar 0)) [TyW2] [TyW2] [br] (TmPair a t)
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb (T_Pair _ _ _ _ _ Ha Ht)). }
  assert (Hprod : muIPV_nd G Delta
    (FmEq (TyProd TyTwo TyW2)
          (TmMap (TyProd (ty_shift TyTwo) (TyVar 0)) (TmPair a t) [br])
          (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br])))).
  { apply ipv_ax; [exact HD |].
    apply (Ax_D5_Prod Intuitionistic G (ty_shift TyTwo) (TyVar 0) [TyW2] [TyW2] [br] a t
             HG eq_refl eq_refl eq_refl eq_refl eq_refl Htb Ha Ht). }
  assert (Htwo : muIPV_nd G Delta (FmEq TyTwo (TmMap TyTwo a [br]) a)) by (apply (map_TyTwo_id_nd G Delta TyW2 TyW2 br a eq_refl eq_refl HD Htb Ha)).
  assert (Hvar : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (keep_tt_B b t))).
  { assert (Hv : muIPV_nd G Delta (FmEq TyW2 (TmMap (TyVar 0) t [br]) (tm_subst0 t br))).
    { apply ipv_ax; [exact HD | apply (Ax_D5_Var Intuitionistic G [TyW2] [TyW2] [br] 0 TyW2 TyW2 br t HG eq_refl eq_refl eq_refl Htb eq_refl eq_refl eq_refl Ht)]. }
    assert (Heqbr : tm_subst0 t br = keep_tt_B b t) by (unfold br, keep_tt_B; apply iter_br_subst0; reflexivity).
    rewrite Heqbr in Hv. exact Hv. }
  assert (Hpair : muIPV_nd G Delta (FmEq (TyProd TyTwo TyW2) (TmPair (TmMap TyTwo a [br]) (TmMap (TyVar 0) t [br])) (TmPair a (keep_tt_B b t)))).
  { apply ipv_pair_cong; try reflexivity; try assumption;
      [eapply T_Map; try reflexivity; try exact HG; try exact Ha; exact Htb
      | eapply T_Map; try reflexivity; try exact HG; try exact Ht; exact Htb
      | eapply ht_keep_tt_B; eassumption]. }
  assert (Hmap : muIPV_nd G Delta
    (FmEq (TySum TyOne (TyProd TyTwo TyW2))
          (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br])
          (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (keep_tt_B b t))))).
  { eapply ipv_eq_trans; [exact Hsumr |].
    eapply (ipv_eq_cong G Delta (TyProd TyTwo TyW2) (TySum TyOne (TyProd TyTwo TyW2)) (TmInr TyOne (TyProd TyTwo TyW2) (TmVar 0))).
    - apply T_Inr; [reflexivity | apply T_Var; [simpl; exact HG | reflexivity]].
    - exact (ipv_eq_trans G Delta _ _ _ _ Hprod Hpair). }
  assert (Hcase : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmMap (FList TyTwo) (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) [br]) keep_tt_step)
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a (keep_tt_B b t))) keep_tt_step))).
  { eapply (ipv_eq_cong G Delta (TySum TyOne (TyProd TyTwo TyW2)) TyW2 keep_tt_step); [apply ht_keep_tt_step; exact HG | exact Hmap]. }
  assert (Hkb : has_type G (keep_tt_B b t) TyW2) by (eapply ht_keep_tt_B; eassumption).
  assert (Hp : has_type G (TmPair a (keep_tt_B b t)) (TyProd TyTwo TyW2)) by (apply T_Pair; assumption).
  set (p := TmPair a (keep_tt_B b t)).
  assert (Hbeta : muIPV_nd G Delta
    (FmEq TyW2
          (tm_subst0 (TmInr TyOne (TyProd TyTwo TyW2) p) keep_tt_step)
          (TmCase (TmFst p) (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))))).
  { unfold keep_tt_step, tm_subst0; simpl.
    apply ipv_ax; [exact HD |].
    eapply (Ax_D3_BetaR Intuitionistic G TyOne (TyProd TyTwo TyW2) TyW2 p (TmNil TyTwo)
              (TmCase (TmFst (TmVar 0)) (TmSnd (TmVar 1)) (TmCons TyTwo TmTT (TmSnd (TmVar 1)))) eq_refl Hp).
    - apply ht_nil; simpl; exact HG.
    - eapply T_Case; [eapply T_Fst; apply T_Var; [simpl; exact HG | reflexivity] | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity] | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; apply T_Var; [simpl; exact HG | reflexivity]]]. }
  assert (Hkb1 : has_type (TyOne :: G) (tm_shift (keep_tt_B b t)) TyW2) by (apply has_type_shift; [reflexivity | exact Hkb]).
  assert (Hp1 : has_type (TyOne :: G) (tm_shift p) (TyProd TyTwo TyW2)) by (apply has_type_shift; [reflexivity | exact Hp]).
  assert (Hmid_to_rhs : muIPV_nd G Delta
    (FmEq TyW2
          (TmCase (TmFst p) (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p))))
          (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))).
  { assert (Hfst : muIPV_nd G Delta (FmEq TyTwo (TmFst p) a)) by (apply ipv_ax; [exact HD | unfold p; apply Ax_D2_Fst; assumption]).
    assert (Hsnd : muIPV_nd G Delta (FmEq TyW2 (TmSnd p) (keep_tt_B b t))) by (apply ipv_ax; [exact HD | unfold p; apply Ax_D2_Snd; assumption]).
    assert (Hmid_a : muIPV_nd G Delta
      (FmEq TyW2
            (TmCase (TmFst p) (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p))))
            (TmCase a (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))))).
    { apply (ipv_case_scrut_cong G Delta TyOne TyOne TyW2 _ a _ _ eq_refl eq_refl);
        try (eapply T_Fst; exact Hp); try assumption;
        [eapply T_Snd; exact Hp1 | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; exact Hp1] | exact Hfst]. }
    assert (Htwoc : muIPV_nd G Delta (FmOr (FmEq TyTwo a TmFF) (FmEq TyTwo a TmTT))) by (apply two_cases_nd; assumption).
    assert (Hwfl : wf_fm G (FmEq TyTwo a TmFF)) by (apply WF_Eq; [exact Ha | apply ht_ff; exact HG]).
    assert (Hwfr : wf_fm G (FmEq TyTwo a TmTT)) by (apply WF_Eq; [exact Ha | apply ht_tt; exact HG]).
    assert (Hbranch : muIPV_nd G Delta
      (FmEq TyW2
            (TmCase a (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p))))
            (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))).
    { eapply ipv_or_e; [exact Htwoc | |].
      - set (D1 := FmEq TyTwo a TmFF :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; assumption).
        assert (Ha_ff : muIPV_nd G D1 (FmEq TyTwo a TmFF)) by (apply ipv_hyp; [exact HG | exact HD1 | left; reflexivity]).
        assert (Hsnd1 : muIPV_nd G D1 (FmEq TyW2 (TmSnd p) (keep_tt_B b t))) by (apply ipv_weaken1; [exact Hwfl | exact Hsnd]).
        assert (HL1 : muIPV_nd G D1 (FmEq TyW2 (TmCase a (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p))))
                                              (TmCase TmFF (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))))).
        { apply (ipv_case_scrut_cong G D1 TyOne TyOne TyW2 a TmFF _ _ eq_refl eq_refl Ha (ht_ff G HG));
            [eapply T_Snd; exact Hp1 | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; exact Hp1] | exact Ha_ff]. }
        assert (HL2 : muIPV_nd G D1 (FmEq TyW2 (TmCase TmFF (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))) (TmSnd p))).
        { assert (HbL : muIPV_nd G D1 (FmEq TyW2 (TmCase TmFF (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))) (tm_subst0 TmUnit (TmSnd (tm_shift p))))).
          { apply ipv_ax; [exact HD1 | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG));
              [eapply T_Snd; exact Hp1 | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; exact Hp1]]]. }
          simpl in HbL. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbL. exact HbL. }
        assert (HR1 : muIPV_nd G D1 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t))))
                                              (TmCase TmFF (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))).
        { apply (ipv_case_scrut_cong G D1 TyOne TyOne TyW2 a TmFF _ _ eq_refl eq_refl Ha (ht_ff G HG));
            [exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1] | exact Ha_ff]. }
        assert (HR2 : muIPV_nd G D1 (FmEq TyW2 (TmCase TmFF (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))) (keep_tt_B b t))).
        { assert (HbL : muIPV_nd G D1 (FmEq TyW2 (TmCase TmFF (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))) (tm_subst0 TmUnit (tm_shift (keep_tt_B b t))))).
          { apply ipv_ax; [exact HD1 | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG));
              [exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1]]]. }
          rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbL. exact HbL. }
        eapply ipv_eq_trans; [exact HL1 |].
        eapply ipv_eq_trans; [exact HL2 |].
        eapply ipv_eq_trans; [exact Hsnd1 |].
        apply ipv_eq_sym; [eapply T_Case; [exact Ha | exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1]] | exact Hkb |].
        exact (ipv_eq_trans G D1 TyW2 _ _ _ HR1 HR2).
      - set (D2 := FmEq TyTwo a TmTT :: Delta).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; assumption).
        assert (Ha_tt : muIPV_nd G D2 (FmEq TyTwo a TmTT)) by (apply ipv_hyp; [exact HG | exact HD2 | left; reflexivity]).
        assert (Hsnd2 : muIPV_nd G D2 (FmEq TyW2 (TmSnd p) (keep_tt_B b t))) by (apply ipv_weaken1; [exact Hwfr | exact Hsnd]).
        assert (HL1 : muIPV_nd G D2 (FmEq TyW2 (TmCase a (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p))))
                                              (TmCase TmTT (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))))).
        { apply (ipv_case_scrut_cong G D2 TyOne TyOne TyW2 a TmTT _ _ eq_refl eq_refl Ha (ht_tt G HG));
            [eapply T_Snd; exact Hp1 | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; exact Hp1] | exact Ha_tt]. }
        assert (HL2 : muIPV_nd G D2 (FmEq TyW2 (TmCase TmTT (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))) (TmCons TyTwo TmTT (TmSnd p)))).
        { assert (HbR : muIPV_nd G D2 (FmEq TyW2 (TmCase TmTT (TmSnd (tm_shift p)) (TmCons TyTwo TmTT (TmSnd (tm_shift p)))) (tm_subst0 TmUnit (TmCons TyTwo TmTT (TmSnd (tm_shift p)))))).
          { apply ipv_ax; [exact HD2 | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG));
              [eapply T_Snd; exact Hp1 | apply ht_cons; [apply ht_tt; simpl; exact HG | eapply T_Snd; exact Hp1]]]. }
          simpl in HbR. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbR. exact HbR. }
        assert (Hmid_eq : muIPV_nd G D2 (FmEq TyW2 (TmCons TyTwo TmTT (TmSnd p)) (TmCons TyTwo TmTT (keep_tt_B b t)))).
        { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD2 | apply ht_tt; exact HG] | exact Hsnd2]. }
        assert (HR1 : muIPV_nd G D2 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t))))
                                              (TmCase TmTT (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))).
        { apply (ipv_case_scrut_cong G D2 TyOne TyOne TyW2 a TmTT _ _ eq_refl eq_refl Ha (ht_tt G HG));
            [exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1] | exact Ha_tt]. }
        assert (HR2 : muIPV_nd G D2 (FmEq TyW2 (TmCase TmTT (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))) (TmCons TyTwo TmTT (keep_tt_B b t)))).
        { assert (HbR : muIPV_nd G D2 (FmEq TyW2 (TmCase TmTT (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))) (tm_subst0 TmUnit (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))).
          { apply ipv_ax; [exact HD2 | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG));
              [exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1]]]. }
          simpl in HbR. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbR. exact HbR. }
        eapply ipv_eq_trans; [exact HL1 |].
        eapply ipv_eq_trans; [exact HL2 |].
        eapply ipv_eq_trans; [exact Hmid_eq |].
        apply ipv_eq_sym; [eapply T_Case; [exact Ha | exact Hkb1 | apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hkb1]] | apply ht_cons; [apply ht_tt; exact HG | exact Hkb] |].
        exact (ipv_eq_trans G D2 TyW2 _ _ _ HR1 HR2). }
    exact (ipv_eq_trans G Delta TyW2 _ _ _ Hmid_a Hbranch). }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hcase (ipv_eq_trans G Delta TyW2 _ _ _ Hbeta Hmid_to_rhs)).
Qed.

Lemma keep_tt_B_nil_nd : forall G Delta rho b,
  Forall (wf_fm G) Delta -> has_type G b rho ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta rho b HD Hb Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  set (v := TmInl TyOne (TyProd TyTwo TyW2) TmUnit).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v keep_tt_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inl; [reflexivity | apply T_Unit; exact HG]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_keep_tt_cand with rho; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmNil TyTwo))) by (apply keep_tt_cand_nil_nd; assumption).
  assert (Hnorm_eq : muIPV_nd G Delta (FmEq TyN1 (TmNorm cand) (TmNorm (TmNil TyTwo)))).
  { apply ipv_norm_cong; [reflexivity | exact Hcand_ty | apply ht_nil; exact HG | exact Hcand_eq]. }
  assert (Hcand_le : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))).
  { eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; apply ht_nil; exact HG | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hb | | exact Hle].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | eapply T_Norm; apply ht_nil; exact HG | exact Hnorm_eq]. }
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b (TmNil TyTwo)) cand)).
  { unfold keep_tt_B, TmNil. eapply ipv_imp_e; [| exact Hcand_le].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 rho v keep_tt_step b eq_refl eq_refl Hv (ht_keep_tt_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma keep_tt_case_eq_ff_nd : forall G Delta a x y,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G x TyW2 -> has_type G y TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo a TmFF) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCase a (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) x).
Proof.
  intros G Delta a x y HD Ha Hx Hy Ha_ff.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hx1 : has_type (TyOne :: G) (tm_shift x) TyW2) by (apply has_type_shift; [reflexivity | exact Hx]).
  assert (Hy1 : has_type (TyOne :: G) (tm_shift y) TyW2) by (apply has_type_shift; [reflexivity | exact Hy]).
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (TmCase a (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (TmCase TmFF (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))))).
  { apply (ipv_case_scrut_cong G Delta TyOne TyOne TyW2 a TmFF _ _ eq_refl eq_refl Ha (ht_ff G HG) Hx1);
      [apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hy1] | exact Ha_ff]. }
  assert (H2 : muIPV_nd G Delta (FmEq TyW2 (TmCase TmFF (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) x)).
  { assert (HbL : muIPV_nd G Delta (FmEq TyW2 (TmCase TmFF (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (tm_subst0 TmUnit (tm_shift x)))).
    { apply ipv_ax; [exact HD | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG) Hx1); apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hy1]]. }
    rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbL. exact HbL. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ H1 H2).
Qed.

Lemma keep_tt_case_eq_tt_nd : forall G Delta a x y,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G x TyW2 -> has_type G y TyW2 ->
  muIPV_nd G Delta (FmEq TyTwo a TmTT) ->
  muIPV_nd G Delta (FmEq TyW2 (TmCase a (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (TmCons TyTwo TmTT y)).
Proof.
  intros G Delta a x y HD Ha Hx Hy Ha_tt.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hx1 : has_type (TyOne :: G) (tm_shift x) TyW2) by (apply has_type_shift; [reflexivity | exact Hx]).
  assert (Hy1 : has_type (TyOne :: G) (tm_shift y) TyW2) by (apply has_type_shift; [reflexivity | exact Hy]).
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (TmCase a (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (TmCase TmTT (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))))).
  { apply (ipv_case_scrut_cong G Delta TyOne TyOne TyW2 a TmTT _ _ eq_refl eq_refl Ha (ht_tt G HG) Hx1);
      [apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hy1] | exact Ha_tt]. }
  assert (H2 : muIPV_nd G Delta (FmEq TyW2 (TmCase TmTT (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (TmCons TyTwo TmTT y))).
  { assert (HbR : muIPV_nd G Delta (FmEq TyW2 (TmCase TmTT (tm_shift x) (TmCons TyTwo TmTT (tm_shift y))) (tm_subst0 TmUnit (TmCons TyTwo TmTT (tm_shift y))))).
    { apply ipv_ax; [exact HD | apply (Ax_D3_BetaR Intuitionistic G TyOne TyOne TyW2 TmUnit _ _ eq_refl (T_Unit G HG) Hx1); apply ht_cons; [apply ht_tt; simpl; exact HG | exact Hy1]]. }
    simpl in HbR. rewrite ?tm_subst0_shift, ?tm_subst_scons_shift, ?tm_subst_scons_renS in HbR. exact HbR. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ H1 H2).
Qed.

Lemma keep_tt_B_cand_le_nd : forall G Delta b a t,
  Forall (wf_fm G) Delta -> has_type G b TyW2 -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (iter_step_cand (FList TyTwo) TyW2 (TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)) keep_tt_step b)) (TmNorm (TmCons TyTwo a t))).
Proof.
  intros G Delta b a t HD Hb Ha Ht Hle_kbt.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
  assert (Hkb_ty : has_type G (keep_tt_B b t) TyW2) by (eapply ht_keep_tt_B; eassumption).
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v keep_tt_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_keep_tt_cand with TyW2; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))) by (apply keep_tt_cand_cons_nd with TyW2; assumption).
  assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Htwoc : muIPV_nd G Delta (FmOr (FmEq TyTwo a TmFF) (FmEq TyTwo a TmTT))) by (apply two_cases_nd; assumption).
  assert (Hwfl : wf_fm G (FmEq TyTwo a TmFF)) by (apply WF_Eq; [exact Ha | apply ht_ff; exact HG]).
  assert (Hwfr : wf_fm G (FmEq TyTwo a TmTT)) by (apply WF_Eq; [exact Ha | apply ht_tt; exact HG]).
  eapply ipv_or_e; [exact Htwoc | |].
  - set (D1 := FmEq TyTwo a TmFF :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; assumption).
    assert (Ha_ff : muIPV_nd G D1 (FmEq TyTwo a TmFF)) by (apply ipv_hyp; [exact HG | exact HD1 | left; reflexivity]).
    assert (Hce1 : muIPV_nd G D1 (FmEq TyW2 cand (keep_tt_B b t))).
    { eapply ipv_eq_trans; [apply ipv_weaken1; [exact Hwfl | exact Hcand_eq] | apply keep_tt_case_eq_ff_nd; assumption]. }
    assert (Hle1 : muIPV_nd G D1 (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm (TmCons TyTwo a t)))).
    { eapply ipv_sub_trans; [exact HD1 | eapply T_Norm; exact Hkb_ty | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | apply ipv_weaken1; [exact Hwfl | exact Hle_kbt] | apply ipv_weaken1; [exact Hwfl | exact Hle_tc]]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hkb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | | exact Hle1].
    apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hkb_ty | apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hkb_ty | exact Hce1]].
  - set (D2 := FmEq TyTwo a TmTT :: Delta).
    assert (HD2 : Forall (wf_fm G) D2) by (constructor; assumption).
    assert (Ha_tt : muIPV_nd G D2 (FmEq TyTwo a TmTT)) by (apply ipv_hyp; [exact HG | exact HD2 | left; reflexivity]).
    assert (Hrhs_ty : has_type G (TmCons TyTwo TmTT (keep_tt_B b t)) TyW2) by (apply ht_cons; [apply ht_tt; exact HG | exact Hkb_ty]).
    assert (Hce2 : muIPV_nd G D2 (FmEq TyW2 cand (TmCons TyTwo TmTT (keep_tt_B b t)))).
    { eapply ipv_eq_trans; [apply ipv_weaken1; [exact Hwfr | exact Hcand_eq] | apply keep_tt_case_eq_tt_nd; assumption]. }
    assert (Hle_5 : muIPV_nd G D2 (FmSub TyN1 TyN1 (Nat.iter 5 TmSucc (TmNorm (keep_tt_B b t))) (Nat.iter 5 TmSucc (TmNorm t)))).
    { apply succ_mono_k_nd; [exact HD2 | eapply T_Norm; exact Hkb_ty | eapply T_Norm; exact Ht | apply ipv_weaken1; [exact Hwfr | exact Hle_kbt]]. }
    eapply ipv_sub_eq_l; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hkb_ty | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | |].
    + apply ipv_eq_sym; [eapply T_Norm; exact Hcand_ty | apply ht_iter_succ; eapply T_Norm; exact Hkb_ty |].
      eapply ipv_eq_trans; [apply ipv_norm_cong; [reflexivity | exact Hcand_ty | exact Hrhs_ty | exact Hce2] | apply norm_cons_two_nd; [exact HD2 | apply ht_tt; exact HG | exact Hkb_ty]].
    + eapply ipv_sub_eq_r; [reflexivity | apply ht_iter_succ; eapply T_Norm; exact Hkb_ty | apply ht_iter_succ; eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | | exact Hle_5].
      apply ipv_eq_sym; [eapply T_Norm; exact Hc | apply ht_iter_succ; eapply T_Norm; exact Ht | apply norm_cons_two_nd; assumption].
Qed.

Lemma keep_tt_B_bound_prv :
  muIPV_prv [TyW2; TyW2]
    (FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
           (FmSub TyN1 TyN1 (TmNorm (keep_tt_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                     (FmSub TyN1 TyN1 (TmNorm (keep_tt_B (TmVar 1) (TmVar 0))) (TmNorm (TmVar 0)))).
  assert (Hwf : wf_fm [TyW2; TyW2] phi).
  { unfold phi. apply WF_Imp; apply WF_Sub; apply T_Norm; try (apply T_Var; reflexivity); eapply ht_keep_tt_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (b := TmVar 0 : tm).
    assert (Hb : has_type [TyW2] b TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type [TyW2] (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm [TyW2] (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant |].
    assert (HD : Forall (wf_fm [TyW2]) [FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b)]) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hle : muIPV_nd [TyW2] _ (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Heq : muIPV_nd [TyW2] _ (FmEq TyW2 (keep_tt_B b (TmNil TyTwo)) (TmNil TyTwo))) by (apply keep_tt_B_nil_nd with TyW2; assumption).
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hnil | eapply T_Norm; eapply ht_keep_tt_B; eassumption | eapply T_Norm; exact Hnil | |].
    + apply ipv_eq_sym; [eapply T_Norm; eapply ht_keep_tt_B; eassumption | eapply T_Norm; exact Hnil | apply ipv_norm_cong; [reflexivity | eapply ht_keep_tt_B; eassumption | exact Hnil | exact Heq]].
    + apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hnil].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b := TmVar 2 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; reflexivity).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
    assert (Hb : has_type G b TyW2) by (apply T_Var; reflexivity).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t)))).
    { apply WF_Imp; apply WF_Sub; apply T_Norm; try assumption; eapply ht_keep_tt_B; eassumption. }
    assert (Hant_wf : wf_fm G (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b))) by (apply WF_Sub; apply T_Norm; assumption).
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b);
                   FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hle_c_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b))) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta (FmImp (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b)) (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t)))) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_t_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_t_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_t_c | exact Hle_c_b]).
    assert (Hle_kbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t))) by (exact (ipv_imp_e G Delta _ _ Hih Hle_t_b)).
    set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
    set (cand := iter_step_cand (FList TyTwo) TyW2 v keep_tt_step b).
    assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
    assert (Hcand_ty : has_type G cand TyW2) by (apply ht_keep_tt_cand with TyW2; assumption).
    assert (Hle_cand_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmCons TyTwo a t)))) by (apply keep_tt_B_cand_le_nd; assumption).
    assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_cand_c | exact Hle_c_b]).
    assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b (TmCons TyTwo a t)) cand)).
    { unfold keep_tt_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
      apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 v keep_tt_step b eq_refl eq_refl Hv (ht_keep_tt_step G eq_refl) Hb)]. }
    eapply ipv_sub_eq_l; [reflexivity | eapply T_Norm; exact Hcand_ty | eapply T_Norm; eapply ht_keep_tt_B; eassumption | eapply T_Norm; exact Hc | | exact Hle_cand_c].
    apply ipv_eq_sym; [eapply T_Norm; eapply ht_keep_tt_B; eassumption | eapply T_Norm; exact Hcand_ty |].
    apply ipv_norm_cong; [reflexivity | eapply ht_keep_tt_B; eassumption | exact Hcand_ty | exact Hi1].
Qed.

Lemma keep_tt_B_bound_nd : forall G Delta b w,
  Forall (wf_fm G) Delta -> has_type G b TyW2 -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b w)) (TmNorm w)).
Proof.
  intros G Delta b w HD Hb Hw Hle.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst2_prv TyW2 TyW2 _ eq_refl eq_refl eq_refl keep_tt_B_bound_prv G Delta w b HG HD Hw Hb) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp Hle).
Qed.

Lemma keep_tt_B_cons_nd : forall G Delta b a t,
  Forall (wf_fm G) Delta -> has_type G b TyW2 -> has_type G a TyTwo -> has_type G t TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b)) ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b (TmCons TyTwo a t))
                               (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t))))).
Proof.
  intros G Delta b a t HD Hb Ha Ht Hle_cb.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
  assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_tb : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_tc | exact Hle_cb]).
  assert (Hle_kbt : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (keep_tt_B b t)) (TmNorm t))) by (apply keep_tt_B_bound_nd; assumption).
  set (v := TmInr TyOne (TyProd TyTwo TyW2) (TmPair a t)).
  set (cand := iter_step_cand (FList TyTwo) TyW2 v keep_tt_step b).
  assert (Hv : has_type G v (unfold_mu (FList TyTwo))) by (apply T_Inr; [reflexivity | apply T_Pair; assumption]).
  assert (Hcand_ty : has_type G cand TyW2) by (apply ht_keep_tt_cand with TyW2; assumption).
  assert (Hcand_eq : muIPV_nd G Delta (FmEq TyW2 cand (TmCase a (tm_shift (keep_tt_B b t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b t)))))) by (apply keep_tt_cand_cons_nd with TyW2; assumption).
  assert (Hle_cand_c : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm (TmCons TyTwo a t)))) by (apply keep_tt_B_cand_le_nd; assumption).
  assert (Hle_cand_b : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm b))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Hcand_ty | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb | exact Hle_cand_c | exact Hle_cb]).
  assert (Hi1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b (TmCons TyTwo a t)) cand)).
  { unfold keep_tt_B, TmCons. eapply ipv_imp_e; [| exact Hle_cand_b].
    apply ipv_ax; [exact HD | apply (Ax_I1 Intuitionistic G (FList TyTwo) TyW2 TyW2 v keep_tt_step b eq_refl eq_refl Hv (ht_keep_tt_step G HG) Hb)]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ Hi1 Hcand_eq).
Qed.

Lemma keep_tt_B_irr_prv :
  muIPV_prv [TyW2; TyW2; TyW2]
    (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                  (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
           (FmEq TyW2 (keep_tt_B (TmVar 1) (TmVar 0)) (keep_tt_B (TmVar 2) (TmVar 0)))).
Proof.
  pose (phi := FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 1)))
                            (FmSub TyN1 TyN1 (TmNorm (TmVar 0)) (TmNorm (TmVar 2))))
                     (FmEq TyW2 (keep_tt_B (TmVar 1) (TmVar 0)) (keep_tt_B (TmVar 2) (TmVar 0)))).
  assert (Hwf : wf_fm [TyW2; TyW2; TyW2] phi).
  { unfold phi. apply WF_Imp.
    - apply WF_And; apply WF_Sub; apply T_Norm; apply T_Var; reflexivity.
    - apply WF_Eq; eapply ht_keep_tt_B; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; repeat constructor).
  apply (list_ind_apply [TyW2; TyW2] TyTwo phi eq_refl eq_refl eq_refl Hwf Hd0).
  - unfold fm_subst0, phi; simpl.
    set (G := [TyW2; TyW2]). set (b1 := TmVar 0 : tm). set (b2 := TmVar 1 : tm).
    assert (Hb1 : has_type G b1 TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 TyW2) by (apply T_Var; reflexivity).
    assert (Hnil : has_type G (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (Hant : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmNil TyTwo)) (TmNorm b2))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant | apply Forall_nil]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (H1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b1 (TmNil TyTwo)) (TmNil TyTwo))) by (apply keep_tt_B_nil_nd with TyW2; [exact HD | exact Hb1 | exact (ipv_and_e1 G Delta _ _ Hand)]).
    assert (H2 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b2 (TmNil TyTwo)) (TmNil TyTwo))) by (apply keep_tt_B_nil_nd with TyW2; [exact HD | exact Hb2 | exact (ipv_and_e2 G Delta _ _ Hand)]).
    eapply ipv_eq_trans; [exact H1 | apply ipv_eq_sym; [eapply ht_keep_tt_B; eassumption | exact Hnil | exact H2]].
  - unfold phi; simpl.
    set (G := [TyW2; TyTwo; TyW2; TyW2]).
    set (t := TmVar 0 : tm). set (a := TmVar 1 : tm). set (b1 := TmVar 2 : tm). set (b2 := TmVar 3 : tm).
    assert (Ht : has_type G t TyW2) by (apply T_Var; reflexivity).
    assert (Ha : has_type G a TyTwo) by (apply T_Var; reflexivity).
    assert (Hb1 : has_type G b1 TyW2) by (apply T_Var; reflexivity).
    assert (Hb2 : has_type G b2 TyW2) by (apply T_Var; reflexivity).
    assert (Hc : has_type G (TmCons TyTwo a t) TyW2) by (apply ht_cons; assumption).
    assert (Hih_wf : wf_fm G (FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2)))
                                    (FmEq TyW2 (keep_tt_B b1 t) (keep_tt_B b2 t)))).
    { apply WF_Imp; [apply WF_And; apply WF_Sub; apply T_Norm; assumption | apply WF_Eq; eapply ht_keep_tt_B; eassumption]. }
    assert (Hant_wf : wf_fm G (FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1))
                                     (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2)))).
    { apply WF_And; apply WF_Sub; apply T_Norm; assumption. }
    apply ipv_imp_i; [exact Hant_wf |].
    set (Delta := [FmAnd (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2));
                   FmImp (FmAnd (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1)) (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2)))
                         (FmEq TyW2 (keep_tt_B b1 t) (keep_tt_B b2 t))]).
    assert (HD : Forall (wf_fm G) Delta) by (constructor; [exact Hant_wf | constructor; [exact Hih_wf | apply Forall_nil]]).
    assert (Hand : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]).
    assert (Hih : muIPV_nd G Delta _ ) by (apply ipv_hyp; [reflexivity | exact HD | right; left; reflexivity]).
    assert (Hle_c1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b1))) by (exact (ipv_and_e1 G Delta _ _ Hand)).
    assert (Hle_c2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm (TmCons TyTwo a t)) (TmNorm b2))) by (exact (ipv_and_e2 G Delta _ _ Hand)).
    assert (Hle_tc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm (TmCons TyTwo a t)))).
    { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Ht | exact Hc | apply sub_tail_list_nd; assumption]. }
    assert (Hle_t1 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b1))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb1 | exact Hle_tc | exact Hle_c1]).
    assert (Hle_t2 : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm t) (TmNorm b2))) by (eapply ipv_sub_trans; [exact HD | eapply T_Norm; exact Ht | eapply T_Norm; exact Hc | eapply T_Norm; exact Hb2 | exact Hle_tc | exact Hle_c2]).
    assert (Heq_t : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b1 t) (keep_tt_B b2 t))) by (exact (ipv_imp_e G Delta _ _ Hih (ipv_and_i G Delta _ _ Hle_t1 Hle_t2))).
    assert (Hu1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b1 (TmCons TyTwo a t)) (TmCase a (tm_shift (keep_tt_B b1 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b1 t)))))) by (apply keep_tt_B_cons_nd; assumption).
    assert (Hu2 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b2 (TmCons TyTwo a t)) (TmCase a (tm_shift (keep_tt_B b2 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b2 t)))))) by (apply keep_tt_B_cons_nd; assumption).
    assert (Hkb1_ty : has_type G (keep_tt_B b1 t) TyW2) by (eapply ht_keep_tt_B; eassumption).
    assert (Hkb2_ty : has_type G (keep_tt_B b2 t) TyW2) by (eapply ht_keep_tt_B; eassumption).
    assert (Htwoc : muIPV_nd G Delta (FmOr (FmEq TyTwo a TmFF) (FmEq TyTwo a TmTT))) by (apply two_cases_nd; assumption).
    assert (Hwfl : wf_fm G (FmEq TyTwo a TmFF)) by (apply WF_Eq; [exact Ha | apply ht_ff; reflexivity]).
    assert (Hwfr : wf_fm G (FmEq TyTwo a TmTT)) by (apply WF_Eq; [exact Ha | apply ht_tt; reflexivity]).
    assert (Hcase_eq : muIPV_nd G Delta
      (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b1 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b1 t))))
                 (TmCase a (tm_shift (keep_tt_B b2 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b2 t)))))).
    { eapply ipv_or_e; [exact Htwoc | |].
      - set (D1 := FmEq TyTwo a TmFF :: Delta).
        assert (HD1 : Forall (wf_fm G) D1) by (constructor; assumption).
        assert (Ha_ff : muIPV_nd G D1 (FmEq TyTwo a TmFF)) by (apply ipv_hyp; [reflexivity | exact HD1 | left; reflexivity]).
        assert (HL : muIPV_nd G D1 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b1 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b1 t)))) (keep_tt_B b1 t))).
        { apply keep_tt_case_eq_ff_nd; assumption. }
        assert (HR : muIPV_nd G D1 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b2 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b2 t)))) (keep_tt_B b2 t))).
        { apply keep_tt_case_eq_ff_nd; assumption. }
        eapply ipv_eq_trans; [exact HL |].
        eapply ipv_eq_trans; [apply ipv_weaken1; [exact Hwfl | exact Heq_t] |].
        apply ipv_eq_sym; [eapply T_Case; [exact Ha | apply has_type_shift; [reflexivity | exact Hkb2_ty] | apply ht_cons; [apply ht_tt; reflexivity | apply has_type_shift; [reflexivity | exact Hkb2_ty]]] | exact Hkb2_ty | exact HR].
      - set (D2 := FmEq TyTwo a TmTT :: Delta).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; assumption).
        assert (Ha_tt : muIPV_nd G D2 (FmEq TyTwo a TmTT)) by (apply ipv_hyp; [reflexivity | exact HD2 | left; reflexivity]).
        assert (HL : muIPV_nd G D2 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b1 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b1 t)))) (TmCons TyTwo TmTT (keep_tt_B b1 t)))).
        { apply keep_tt_case_eq_tt_nd; assumption. }
        assert (HR : muIPV_nd G D2 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B b2 t)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B b2 t)))) (TmCons TyTwo TmTT (keep_tt_B b2 t)))).
        { apply keep_tt_case_eq_tt_nd; assumption. }
        assert (Hcc : muIPV_nd G D2 (FmEq TyW2 (TmCons TyTwo TmTT (keep_tt_B b1 t)) (TmCons TyTwo TmTT (keep_tt_B b2 t)))).
        { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD2 | apply ht_tt; reflexivity] | apply ipv_weaken1; [exact Hwfr | exact Heq_t]]. }
        eapply ipv_eq_trans; [exact HL |].
        eapply ipv_eq_trans; [exact Hcc |].
        apply ipv_eq_sym; [eapply T_Case; [exact Ha | apply has_type_shift; [reflexivity | exact Hkb2_ty] | apply ht_cons; [apply ht_tt; reflexivity | apply has_type_shift; [reflexivity | exact Hkb2_ty]]] | apply ht_cons; [apply ht_tt; reflexivity | exact Hkb2_ty] | exact HR]. }
    eapply ipv_eq_trans; [exact Hu1 |].
    eapply ipv_eq_trans; [exact Hcase_eq |].
    apply ipv_eq_sym; [eapply ht_keep_tt_B; eassumption | eapply T_Case; [exact Ha | apply has_type_shift; [reflexivity | exact Hkb2_ty] | apply ht_cons; [apply ht_tt; reflexivity | apply has_type_shift; [reflexivity | exact Hkb2_ty]]] | exact Hu2].
Qed.

Lemma keep_tt_B_irr_nd : forall G Delta w b1 b2,
  Forall (wf_fm G) Delta -> has_type G w TyW2 -> has_type G b1 TyW2 -> has_type G b2 TyW2 ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b1)) ->
  muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm b2)) ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt_B b1 w) (keep_tt_B b2 w)).
Proof.
  intros G Delta w b1 b2 HD Hw Hb1 Hb2 H1 H2.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  pose proof (inst3_prv TyW2 TyW2 TyW2 _ eq_refl eq_refl eq_refl eq_refl keep_tt_B_irr_prv G Delta w b1 b2 HG HD Hw Hb1 Hb2) as Himp.
  simpl in Himp. exact (ipv_imp_e G Delta _ _ Himp (ipv_and_i G Delta _ _ H1 H2)).
Qed.

Lemma keep_tt_nil_nd : forall G Delta,
  wf_ctx G = true -> Forall (wf_fm G) Delta ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  intros G Delta HG HD. unfold keep_tt.
  apply keep_tt_B_nil_nd with TyW2; [exact HD | apply ht_nil; exact HG |].
  apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; apply ht_nil; exact HG].
Qed.

Lemma keep_tt_nil :
  fp_prv __fp [] (FmEq TyW2 (keep_tt (TmNil TyTwo)) (TmNil TyTwo)).
Proof.
  apply ipv_to_prv. apply keep_tt_nil_nd; [reflexivity | apply Forall_nil].
Qed.

Lemma keep_tt_cons_nd : forall G Delta a w,
  Forall (wf_fm G) Delta -> has_type G a TyTwo -> has_type G w TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt (TmCons TyTwo a w))
                               (TmCase a (tm_shift (keep_tt w)) (TmCons TyTwo TmTT (tm_shift (keep_tt w))))).
Proof.
  intros G Delta a w HD Ha Hw.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hc : has_type G (TmCons TyTwo a w) TyW2) by (apply ht_cons; assumption).
  unfold keep_tt.
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B (TmCons TyTwo a w) (TmCons TyTwo a w))
                                          (TmCase a (tm_shift (keep_tt_B (TmCons TyTwo a w) w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B (TmCons TyTwo a w) w)))))).
  { apply keep_tt_B_cons_nd; try assumption. apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hc]. }
  assert (Hle_wc : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm (TmCons TyTwo a w)))).
  { apply ipv_norm_mono with TyW2 TyW2; [exact HD | exact Hw | exact Hc | apply sub_tail_list_nd; assumption]. }
  assert (Hle_ww : muIPV_nd G Delta (FmSub TyN1 TyN1 (TmNorm w) (TmNorm w))) by (apply ipv_sub_refl; [reflexivity | exact HD | eapply T_Norm; exact Hw]).
  assert (Hirr : muIPV_nd G Delta (FmEq TyW2 (keep_tt_B (TmCons TyTwo a w) w) (keep_tt_B w w))) by (apply keep_tt_B_irr_nd; assumption).
  assert (Hkb1_ty : has_type G (keep_tt_B (TmCons TyTwo a w) w) TyW2) by (eapply ht_keep_tt_B; eassumption).
  assert (Hkb2_ty : has_type G (keep_tt_B w w) TyW2) by (eapply ht_keep_tt_B; eassumption).
  assert (Htwoc : muIPV_nd G Delta (FmOr (FmEq TyTwo a TmFF) (FmEq TyTwo a TmTT))) by (apply two_cases_nd; assumption).
  assert (Hwfl : wf_fm G (FmEq TyTwo a TmFF)) by (apply WF_Eq; [exact Ha | apply ht_ff; exact HG]).
  assert (Hwfr : wf_fm G (FmEq TyTwo a TmTT)) by (apply WF_Eq; [exact Ha | apply ht_tt; exact HG]).
  assert (Hcase_eq : muIPV_nd G Delta
    (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B (TmCons TyTwo a w) w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B (TmCons TyTwo a w) w))))
               (TmCase a (tm_shift (keep_tt_B w w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B w w)))))).
  { eapply ipv_or_e; [exact Htwoc | |].
    - set (D1 := FmEq TyTwo a TmFF :: Delta).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; assumption).
      assert (Ha_ff : muIPV_nd G D1 (FmEq TyTwo a TmFF)) by (apply ipv_hyp; [exact HG | exact HD1 | left; reflexivity]).
      assert (HL : muIPV_nd G D1 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B (TmCons TyTwo a w) w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B (TmCons TyTwo a w) w)))) (keep_tt_B (TmCons TyTwo a w) w))).
      { apply keep_tt_case_eq_ff_nd; assumption. }
      assert (HR : muIPV_nd G D1 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B w w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B w w)))) (keep_tt_B w w))).
      { apply keep_tt_case_eq_ff_nd; assumption. }
      eapply ipv_eq_trans; [exact HL |].
      eapply ipv_eq_trans; [apply ipv_weaken1; [exact Hwfl | exact Hirr] |].
      apply ipv_eq_sym; [eapply T_Case; [exact Ha | apply has_type_shift; [reflexivity | exact Hkb2_ty] | apply ht_cons; [apply ht_tt; exact HG | apply has_type_shift; [reflexivity | exact Hkb2_ty]]] | exact Hkb2_ty | exact HR].
    - set (D2 := FmEq TyTwo a TmTT :: Delta).
      assert (HD2 : Forall (wf_fm G) D2) by (constructor; assumption).
      assert (Ha_tt : muIPV_nd G D2 (FmEq TyTwo a TmTT)) by (apply ipv_hyp; [exact HG | exact HD2 | left; reflexivity]).
      assert (HL : muIPV_nd G D2 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B (TmCons TyTwo a w) w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B (TmCons TyTwo a w) w)))) (TmCons TyTwo TmTT (keep_tt_B (TmCons TyTwo a w) w)))).
      { apply keep_tt_case_eq_tt_nd; assumption. }
      assert (HR : muIPV_nd G D2 (FmEq TyW2 (TmCase a (tm_shift (keep_tt_B w w)) (TmCons TyTwo TmTT (tm_shift (keep_tt_B w w)))) (TmCons TyTwo TmTT (keep_tt_B w w)))).
      { apply keep_tt_case_eq_tt_nd; assumption. }
      assert (Hcc : muIPV_nd G D2 (FmEq TyW2 (TmCons TyTwo TmTT (keep_tt_B (TmCons TyTwo a w) w)) (TmCons TyTwo TmTT (keep_tt_B w w)))).
      { apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD2 | apply ht_tt; exact HG] | apply ipv_weaken1; [exact Hwfr | exact Hirr]]. }
      eapply ipv_eq_trans; [exact HL |].
      eapply ipv_eq_trans; [exact Hcc |].
      apply ipv_eq_sym; [eapply T_Case; [exact Ha | apply has_type_shift; [reflexivity | exact Hkb2_ty] | apply ht_cons; [apply ht_tt; exact HG | apply has_type_shift; [reflexivity | exact Hkb2_ty]]] | apply ht_cons; [apply ht_tt; exact HG | exact Hkb2_ty] | exact HR]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ H1 Hcase_eq).
Qed.

Lemma keep_tt_cons :
  fp_prv __fp [TyTwo; TyW2]
    (FmEq TyW2 (keep_tt (TmCons TyTwo (TmVar 0) (TmVar 1)))
               (TmCase (TmVar 0) (tm_shift (keep_tt (TmVar 1))) (TmCons TyTwo TmTT (tm_shift (keep_tt (TmVar 1)))))).
Proof.
  apply ipv_to_prv. apply keep_tt_cons_nd; [apply Forall_nil | apply T_Var; reflexivity | apply T_Var; reflexivity].
Qed.

(* ========================================================================= *)
(* 8. Congruence helpers & Target Composition Theorem d4_comp                *)
(* ========================================================================= *)

Lemma neg_bits_cong_nd : forall G Delta w1 w2,
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits w1) (neg_bits w2)).
Proof.
  intros G Delta w1 w2 Hw1 Hw2 Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta TyW2 TyW2 (neg_bits (TmVar 0)) w1 w2); [| exact Heq].
  apply ht_neg_bits. apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma dup_bits_cong_nd : forall G Delta w1 w2,
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (dup_bits w1) (dup_bits w2)).
Proof.
  intros G Delta w1 w2 Hw1 Hw2 Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta TyW2 TyW2 (dup_bits (TmVar 0)) w1 w2); [| exact Heq].
  apply ht_dup_bits. apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma false_run_cong_nd : forall G Delta n1 n2,
  has_type G n1 TyN1 -> has_type G n2 TyN1 ->
  muIPV_nd G Delta (FmEq TyN1 n1 n2) ->
  muIPV_nd G Delta (FmEq TyW2 (false_run n1) (false_run n2)).
Proof.
  intros G Delta n1 n2 Hn1 Hn2 Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta TyN1 TyW2 (false_run (TmVar 0)) n1 n2); [| exact Heq].
  apply ht_false_run. apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma keep_tt_cong_nd : forall G Delta w1 w2,
  has_type G w1 TyW2 -> has_type G w2 TyW2 ->
  muIPV_nd G Delta (FmEq TyW2 w1 w2) ->
  muIPV_nd G Delta (FmEq TyW2 (keep_tt w1) (keep_tt w2)).
Proof.
  intros G Delta w1 w2 Hw1 Hw2 Heq.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  eapply (ipv_eq_cong G Delta TyW2 TyW2 (keep_tt (TmVar 0)) w1 w2); [| exact Heq].
  apply ht_keep_tt. apply T_Var; [simpl; exact HG | reflexivity].
Qed.

Lemma neg_bits_false_run_succ_nd : forall G Delta n,
  Forall (wf_fm G) Delta -> has_type G n TyN1 ->
  muIPV_nd G Delta (FmEq TyW2 (neg_bits (false_run (TmSucc n))) (TmCons TyTwo TmTT (neg_bits (false_run n)))).
Proof.
  intros G Delta n HD Hn.
  assert (HG : wf_ctx G = true) by (eapply has_type_wf_ctx; eassumption).
  assert (Hfr : has_type G (false_run n) TyW2) by (apply ht_false_run; exact Hn).
  assert (Hfr_s : has_type G (false_run (TmSucc n)) TyW2) by (apply ht_false_run; apply ht_succ; exact Hn).
  assert (Hff : has_type G TmFF TyTwo) by (apply ht_ff; exact HG).
  assert (Htt : has_type G TmTT TyTwo) by (apply ht_tt; exact HG).
  assert (H1 : muIPV_nd G Delta (FmEq TyW2 (neg_bits (false_run (TmSucc n))) (neg_bits (TmCons TyTwo TmFF (false_run n))))).
  { apply neg_bits_cong_nd; [exact Hfr_s | apply ht_cons; assumption | apply false_run_succ_nd; assumption]. }
  assert (H2 : muIPV_nd G Delta (FmEq TyW2 (neg_bits (TmCons TyTwo TmFF (false_run n))) (TmCons TyTwo (TmCase TmFF TmTT TmFF) (neg_bits (false_run n))))).
  { apply neg_bits_cons_nd; assumption. }
  assert (H3 : muIPV_nd G Delta (FmEq TyTwo (TmCase TmFF TmTT TmFF) TmTT)).
  { apply ipv_ax; [exact HD | apply (Ax_D3_BetaL Intuitionistic G TyOne TyOne TyTwo TmUnit TmTT TmFF eq_refl (T_Unit G HG) (ht_tt _ HG) (ht_ff _ HG))]. }
  assert (H4 : muIPV_nd G Delta (FmEq TyW2 (TmCons TyTwo (TmCase TmFF TmTT TmFF) (neg_bits (false_run n))) (TmCons TyTwo TmTT (neg_bits (false_run n))))).
  { apply ipv_cons_cong_nd; [exact H3 | apply ipv_eq_refl; [exact HD | apply ht_neg_bits; exact Hfr]]. }
  exact (ipv_eq_trans G Delta TyW2 _ _ _ H1 (ipv_eq_trans G Delta TyW2 _ _ _ H2 H4)).
Qed.

Theorem d4_comp :
  fp_prv __fp [TyN1]
    (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run (TmVar 0)))))
               (neg_bits (false_run (TmAdd (TmVar 0) (TmVar 0))))).
Proof.
  pose (phi := FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run (TmVar 0)))))
                         (neg_bits (false_run (TmAdd (TmVar 0) (TmVar 0))))).
  assert (Hwf : wf_fm [TyN1] phi).
  { unfold phi. apply WF_Eq.
    - apply ht_keep_tt, ht_dup_bits, ht_neg_bits, ht_false_run. apply T_Var; reflexivity.
    - apply ht_neg_bits, ht_false_run. apply T_Add; apply T_Var; reflexivity. }
  assert (Hd0 : is_Delta0 phi) by (unfold phi; constructor).
  apply (n1_ind_apply [] phi Hwf Hd0).
  - (* Base case *)
    unfold fm_subst0, phi; simpl.
    assert (HD : Forall (wf_fm []) []) by apply Forall_nil.
    assert (Hz : has_type [] TmZeroN1 TyN1) by (apply ht_zero; reflexivity).
    assert (Hnil : has_type [] (TmNil TyTwo) TyW2) by (apply ht_nil; reflexivity).
    assert (HL1 : muIPV_nd [] [] (FmEq TyW2 (false_run TmZeroN1) (TmNil TyTwo))) by (apply false_run_zero_nd; [reflexivity | exact HD]).
    assert (HL2 : muIPV_nd [] [] (FmEq TyW2 (neg_bits (false_run TmZeroN1)) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [apply neg_bits_cong_nd; [apply ht_false_run; exact Hz | exact Hnil | exact HL1] | apply neg_bits_nil_nd; [reflexivity | exact HD]]. }
    assert (HL3 : muIPV_nd [] [] (FmEq TyW2 (dup_bits (neg_bits (false_run TmZeroN1))) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [apply dup_bits_cong_nd; [apply ht_neg_bits, ht_false_run; exact Hz | exact Hnil | exact HL2] | apply dup_bits_nil_nd; [reflexivity | exact HD]]. }
    assert (HL4 : muIPV_nd [] [] (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run TmZeroN1)))) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [apply keep_tt_cong_nd; [apply ht_dup_bits, ht_neg_bits, ht_false_run; exact Hz | exact Hnil | exact HL3] | apply keep_tt_nil_nd; [reflexivity | exact HD]]. }
    assert (HR1 : muIPV_nd [] [] (FmEq TyN1 (TmAdd TmZeroN1 TmZeroN1) TmZeroN1)) by (apply ipv_ax; [exact HD | apply Ax_N1_AddZero; exact Hz]).
    assert (HR2 : muIPV_nd [] [] (FmEq TyW2 (false_run (TmAdd TmZeroN1 TmZeroN1)) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [apply false_run_cong_nd; [apply T_Add; assumption | exact Hz | exact HR1] | exact HL1]. }
    assert (HR3 : muIPV_nd [] [] (FmEq TyW2 (neg_bits (false_run (TmAdd TmZeroN1 TmZeroN1))) (TmNil TyTwo))).
    { eapply ipv_eq_trans; [apply neg_bits_cong_nd; [apply ht_false_run, T_Add; assumption | exact Hnil | exact HR2] | apply neg_bits_nil_nd; [reflexivity | exact HD]]. }
    eapply ipv_eq_trans; [exact HL4 | apply ipv_eq_sym; [apply ht_neg_bits, ht_false_run, T_Add; assumption | exact Hnil | exact HR3]].
  - (* Step case *)
    unfold phi; simpl.
    set (n := TmVar 0 : tm).
    assert (Hn : has_type [TyN1] n TyN1) by (apply T_Var; reflexivity).
    assert (Hsn : has_type [TyN1] (TmSucc n) TyN1) by (apply ht_succ; exact Hn).
    assert (Hih_wf : wf_fm [TyN1] (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run n)))) (neg_bits (false_run (TmAdd n n))))).
    { apply WF_Eq; [apply ht_keep_tt, ht_dup_bits, ht_neg_bits, ht_false_run; exact Hn | apply ht_neg_bits, ht_false_run, T_Add; assumption]. }
    set (Delta := [FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run n)))) (neg_bits (false_run (TmAdd n n)))]).
    assert (HD : Forall (wf_fm [TyN1]) Delta) by (constructor; [exact Hih_wf | apply Forall_nil]).
    assert (Hih : muIPV_nd [TyN1] Delta (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run n)))) (neg_bits (false_run (TmAdd n n))))).
    { apply ipv_hyp; [reflexivity | exact HD | left; reflexivity]. }
    assert (Htt : has_type [TyN1] TmTT TyTwo) by (apply ht_tt; reflexivity).
    assert (Hnfr : has_type [TyN1] (neg_bits (false_run n)) TyW2) by (apply ht_neg_bits, ht_false_run; exact Hn).
    assert (Hdnfr : has_type [TyN1] (dup_bits (neg_bits (false_run n))) TyW2) by (apply ht_dup_bits; exact Hnfr).
    assert (HL1 : muIPV_nd [TyN1] Delta (FmEq TyW2 (neg_bits (false_run (TmSucc n))) (TmCons TyTwo TmTT (neg_bits (false_run n))))).
    { apply neg_bits_false_run_succ_nd; assumption. }
    assert (HL2 : muIPV_nd [TyN1] Delta (FmEq TyW2 (dup_bits (neg_bits (false_run (TmSucc n)))) (TmCons TyTwo TmTT (TmCons TyTwo TmTT (dup_bits (neg_bits (false_run n))))))).
    { eapply ipv_eq_trans.
      - apply dup_bits_cong_nd; [apply ht_neg_bits, ht_false_run; exact Hsn | apply ht_cons; assumption | exact HL1].
      - apply dup_bits_cons_nd; assumption. }
    assert (Hkeep_tt_step : forall X, has_type [TyN1] X TyW2 ->
      muIPV_nd [TyN1] Delta (FmEq TyW2 (keep_tt (TmCons TyTwo TmTT X)) (TmCons TyTwo TmTT (keep_tt X)))).
    { intros X HX.
      eapply ipv_eq_trans; [apply keep_tt_cons_nd; assumption |].
      apply keep_tt_case_eq_tt_nd; [exact HD | exact Htt | apply ht_keep_tt; exact HX | apply ht_keep_tt; exact HX | apply ipv_eq_refl; [exact HD | exact Htt]]. }
    assert (HL3 : muIPV_nd [TyN1] Delta (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run (TmSucc n))))) (TmCons TyTwo TmTT (TmCons TyTwo TmTT (keep_tt (dup_bits (neg_bits (false_run n)))))))).
    { eapply ipv_eq_trans.
      - apply keep_tt_cong_nd; [apply ht_dup_bits, ht_neg_bits, ht_false_run; exact Hsn | apply ht_cons; [exact Htt | apply ht_cons; assumption] | exact HL2].
      - eapply ipv_eq_trans; [apply Hkeep_tt_step; apply ht_cons; assumption |].
        apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Htt] | apply Hkeep_tt_step; exact Hdnfr]. }
    assert (HL4 : muIPV_nd [TyN1] Delta (FmEq TyW2 (keep_tt (dup_bits (neg_bits (false_run (TmSucc n))))) (TmCons TyTwo TmTT (TmCons TyTwo TmTT (neg_bits (false_run (TmAdd n n))))))).
    { eapply ipv_eq_trans; [exact HL3 |].
      apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Htt] | apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Htt] | exact Hih]]. }
    assert (Hadd_eq : muIPV_nd [TyN1] Delta (FmEq TyN1 (TmAdd (TmSucc n) (TmSucc n)) (TmSucc (TmSucc (TmAdd n n))))).
    { eapply ipv_eq_trans; [apply ipv_ax; [exact HD | apply Ax_N1_AddSucc; assumption] |].
      apply ipv_succ_cong; [apply T_Add; assumption | apply ht_succ, T_Add; assumption | apply add_succ_r_nd; assumption]. }
    assert (HR1 : muIPV_nd [TyN1] Delta (FmEq TyW2 (neg_bits (false_run (TmAdd (TmSucc n) (TmSucc n)))) (neg_bits (false_run (TmSucc (TmSucc (TmAdd n n))))))).
    { apply neg_bits_cong_nd; [apply ht_false_run, T_Add; assumption | apply ht_false_run, ht_succ, ht_succ, T_Add; assumption |].
      apply false_run_cong_nd; [apply T_Add; assumption | apply ht_succ, ht_succ, T_Add; assumption | exact Hadd_eq]. }
    assert (HR2 : muIPV_nd [TyN1] Delta (FmEq TyW2 (neg_bits (false_run (TmSucc (TmSucc (TmAdd n n))))) (TmCons TyTwo TmTT (TmCons TyTwo TmTT (neg_bits (false_run (TmAdd n n))))))).
    { eapply ipv_eq_trans; [apply neg_bits_false_run_succ_nd; [exact HD | apply ht_succ, T_Add; assumption] |].
      apply ipv_cons_cong_nd; [apply ipv_eq_refl; [exact HD | exact Htt] | apply neg_bits_false_run_succ_nd; [exact HD | apply T_Add; assumption]]. }
    eapply ipv_eq_trans; [exact HL4 |].
    apply ipv_eq_sym; [apply ht_neg_bits, ht_false_run, T_Add; assumption | apply ht_cons; [exact Htt | apply ht_cons; [exact Htt | apply ht_neg_bits, ht_false_run, T_Add; assumption]] |].
    exact (ipv_eq_trans [TyN1] Delta TyW2 _ _ _ HR1 HR2).
Qed.
