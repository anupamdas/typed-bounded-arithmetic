(** * BHSingleSortedLemmas: Section 7.4: structural lemmas for [S^i_2(\mathsf{PV})] and [T^i_2(\mathsf{PV})]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHHierarchyTranslation.

(* ========================================================================= *)
(** *** Theorem 7.10(a): Structural Lemmas for [S^i_2(\mathsf{PV})] and [T^i_2(\mathsf{PV})] *)
(* ========================================================================= *)

Lemma si2_pv_nd_subst : forall i m1 m2 sub Delta Phi,
  si2_pv_nd i m1 Delta Phi ->
  (forall i, i < m1 -> wf_pv_tm m2 (sub i)) ->
  si2_pv_nd i m2 (map (pv1_fm_subst sub) Delta) (pv1_fm_subst sub Phi).
Proof.
  intros lvl m1 m2 sub Delta Phi Hprv; revert m2 sub; induction Hprv; intros m2 sub Hsub; cbn [pv1_fm_subst].
  - apply SI2_Hyp.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + apply in_map; exact H0.
  - eapply SI2_WeakHyp.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map, H0; exact Hy.
    + apply IHHprv; exact Hsub.
  - apply SI2_ImpI; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - eapply SI2_ImpE; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub)].
  - apply SI2_AndI; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub)].
  - eapply SI2_AndEL; exact (IHHprv m2 sub Hsub).
  - eapply SI2_AndER; exact (IHHprv m2 sub Hsub).
  - apply SI2_OrIL; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - apply SI2_OrIR; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - eapply SI2_OrE; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub) | exact (IHHprv3 m2 sub Hsub)].
  - apply SI2_BotE; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - apply SI2_DNE; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    apply SI2_ForallI.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + pose proof (IHHprv (S m2) (up_pv_tm sub) Hup) as H1.
      replace (map pv1_fm_shift (map (pv1_fm_subst sub) Delta))
        with (map (pv1_fm_subst (up_pv_tm sub)) (map pv1_fm_shift Delta)); [exact H1 |].
      rewrite !map_map; apply map_ext; intro A; unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity.
  - pose proof (IHHprv m2 sub Hsub) as H1; cbn [pv1_fm_subst] in H1.
    pose proof (SI2_ForallE lvl m2 _ (pv_tm_subst sub u) _ (wf_pv_tm_subst m m2 sub u H Hsub) H1) as H2.
    unfold pv1_fm_subst0 in *; rewrite !pv1_fm_subst_comp in H2 |- *.
    replace (pv1_fm_subst (fun i => pv_tm_subst sub (scons u PVVar i)) Phi)
      with (pv1_fm_subst (fun i => pv_tm_subst (scons (pv_tm_subst sub u) PVVar) (up_pv_tm sub i)) Phi)
      by (apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    exact H2.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    apply SI2_ExistsI with (u := pv_tm_subst sub u);
      [ eapply wf_pv1_fm_subst; [exact H | exact Hup]
      | eapply wf_pv_tm_subst; [exact H0 | exact Hsub] |].
    pose proof (IHHprv m2 sub Hsub) as H1.
    unfold pv1_fm_subst0 in *; rewrite !pv1_fm_subst_comp in H1 |- *.
    replace (pv1_fm_subst (fun i => pv_tm_subst (scons (pv_tm_subst sub u) PVVar) (up_pv_tm sub i)) Phi)
      with (pv1_fm_subst (fun i => pv_tm_subst sub (scons u PVVar i)) Phi)
      by (apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    exact H1.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    eapply SI2_ExistsE;
      [ eapply wf_pv1_fm_subst; [exact H | exact Hsub]
      | exact (IHHprv1 m2 sub Hsub) |].
    pose proof (IHHprv2 (S m2) (up_pv_tm sub) Hup) as H2; cbn [map] in H2.
    replace (pv1_fm_shift (pv1_fm_subst sub Psi))
      with (pv1_fm_subst (up_pv_tm sub) (pv1_fm_shift Psi))
      by (unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity).
    replace (map pv1_fm_shift (map (pv1_fm_subst sub) Delta))
      with (map (pv1_fm_subst (up_pv_tm sub)) (map pv1_fm_shift Delta))
      by (rewrite !map_map; apply map_ext; intro A; unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity).
    exact H2.
  - apply SI2_EqI.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + eapply wf_pv_tm_subst; eauto.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    pose proof (IHHprv1 m2 sub Hsub) as Heq; cbn [pv1_fm_subst] in Heq.
    pose proof (IHHprv2 m2 sub Hsub) as Hs.
    assert (He_s : pv1_fm_subst sub (pv1_fm_subst0 s Phi) = pv1_fm_subst0 (pv_tm_subst sub s) (pv1_fm_subst (up_pv_tm sub) Phi))
      by (unfold pv1_fm_subst0; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_t : pv1_fm_subst sub (pv1_fm_subst0 t Phi) = pv1_fm_subst0 (pv_tm_subst sub t) (pv1_fm_subst (up_pv_tm sub) Phi))
      by (unfold pv1_fm_subst0; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    rewrite He_t; rewrite He_s in Hs.
    exact (SI2_EqE lvl m2 _ _ _ _ (wf_pv1_fm_subst (S m) (S m2) (up_pv_tm sub) Phi H Hup) Heq Hs).
  - apply SI2_Eq.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + exact (PVEq_Subst m m2 sub s t H0 Hsub).
  - unfold pv_w_tt, pv_w_ff; cbn [PVNot pv1_fm_subst pv_tm_subst map].
    apply SI2_NonTriv.
    rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    assert (HD2 : Forall (wf_pv1_fm m2) (map (pv1_fm_subst sub) Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub]).
    set (Phi' := pv1_fm_subst (up_pv_tm sub) Phi).
    pose proof (SI2_OpenInd lvl m2 (map (pv1_fm_subst sub) Delta) Phi' (pv_tm_subst sub u)
                  HD2 (wf_pv1_fm_subst _ _ _ _ H0 Hup)
                  (eq_trans (is_open_pv1_fm_subst (up_pv_tm sub) Phi) H1)
                  (wf_pv_tm_subst _ _ _ _ H2 Hsub)) as Hind.
    assert (He_nil : pv1_fm_subst0 PVNil Phi' = pv1_fm_subst sub (pv1_fm_subst0 PVNil Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_u : pv1_fm_subst0 (pv_tm_subst sub u) Phi' = pv1_fm_subst sub (pv1_fm_subst0 u Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_c : forall b0,
      pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi' =
      pv1_fm_subst (up_pv_tm sub) (pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi)).
    { intro b0; unfold Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity |].
      cbn [pv_tm_subst scons]; unfold up_pv_tm, pv_tm_shift; cbn [scons]; rewrite pv_tm_subst_ren, pv_tm_ren_as_subst; reflexivity. }
    rewrite He_nil, He_u, (He_c false), (He_c true) in Hind; exact Hind.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    assert (HD2 : Forall (wf_pv1_fm m2) (map (pv1_fm_subst sub) Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub]).
    set (Phi' := pv1_fm_subst (up_pv_tm sub) Phi).
    pose proof (SI2_PIND lvl m2 (map (pv1_fm_subst sub) Delta) Phi' (pv_tm_subst sub u)
                  HD2 (wf_pv1_fm_subst _ _ _ _ H0 Hup)
                  (proj1 is_pv_PH_b_subst _ Phi H1 (up_pv_tm sub))
                  (wf_pv_tm_subst _ _ _ _ H2 Hsub)) as Hind.
    assert (He_nil : pv1_fm_subst0 PVNil Phi' = pv1_fm_subst sub (pv1_fm_subst0 PVNil Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_u : pv1_fm_subst0 (pv_tm_subst sub u) Phi' = pv1_fm_subst sub (pv1_fm_subst0 u Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_c : forall b0,
      pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi' =
      pv1_fm_subst (up_pv_tm sub) (pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi)).
    { intro b0; unfold Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity |].
      cbn [pv_tm_subst scons]; unfold up_pv_tm, pv_tm_shift; cbn [scons]; rewrite pv_tm_subst_ren, pv_tm_ren_as_subst; reflexivity. }
    rewrite He_nil, He_u, (He_c false), (He_c true) in Hind; exact Hind.
Qed.

Lemma si2_pv_nd_ren : forall i m1 m2 xi Delta Phi,
  si2_pv_nd i m1 Delta Phi ->
  (forall i, i < m1 -> xi i < m2) ->
  si2_pv_nd i m2 (map (pv1_fm_ren xi) Delta) (pv1_fm_ren xi Phi).
Proof.
  intros lvl m1 m2 xi Delta Phi Hprv Hxi.
  replace (map (pv1_fm_ren xi) Delta) with (map (pv1_fm_subst (fun i => PVVar (xi i))) Delta)
    by (apply map_ext; intro A; symmetry; apply pv1_fm_ren_as_subst).
  rewrite pv1_fm_ren_as_subst.
  apply (si2_pv_nd_subst lvl m1 m2 (fun i => PVVar (xi i)) Delta Phi Hprv).
  intros i Hi; constructor; apply Hxi; exact Hi.
Qed.

Lemma ti2_pv_nd_subst : forall i m1 m2 sub Delta Phi,
  ti2_pv_nd i m1 Delta Phi ->
  (forall i, i < m1 -> wf_pv_tm m2 (sub i)) ->
  ti2_pv_nd i m2 (map (pv1_fm_subst sub) Delta) (pv1_fm_subst sub Phi).
Proof.
  intros lvl m1 m2 sub Delta Phi Hprv; revert m2 sub; induction Hprv; intros m2 sub Hsub; cbn [pv1_fm_subst].
  - apply TI2_Hyp.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + apply in_map; exact H0.
  - eapply TI2_WeakHyp.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map, H0; exact Hy.
    + apply IHHprv; exact Hsub.
  - apply TI2_ImpI; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - eapply TI2_ImpE; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub)].
  - apply TI2_AndI; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub)].
  - eapply TI2_AndEL; exact (IHHprv m2 sub Hsub).
  - eapply TI2_AndER; exact (IHHprv m2 sub Hsub).
  - apply TI2_OrIL; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - apply TI2_OrIR; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - eapply TI2_OrE; [exact (IHHprv1 m2 sub Hsub) | exact (IHHprv2 m2 sub Hsub) | exact (IHHprv3 m2 sub Hsub)].
  - apply TI2_BotE; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - apply TI2_DNE; [eapply wf_pv1_fm_subst; eauto | exact (IHHprv m2 sub Hsub)].
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    apply TI2_ForallI.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + pose proof (IHHprv (S m2) (up_pv_tm sub) Hup) as H1.
      replace (map pv1_fm_shift (map (pv1_fm_subst sub) Delta))
        with (map (pv1_fm_subst (up_pv_tm sub)) (map pv1_fm_shift Delta)); [exact H1 |].
      rewrite !map_map; apply map_ext; intro A; unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity.
  - pose proof (IHHprv m2 sub Hsub) as H1; cbn [pv1_fm_subst] in H1.
    pose proof (TI2_ForallE lvl m2 _ (pv_tm_subst sub u) _ (wf_pv_tm_subst m m2 sub u H Hsub) H1) as H2.
    unfold pv1_fm_subst0 in *; rewrite !pv1_fm_subst_comp in H2 |- *.
    replace (pv1_fm_subst (fun i => pv_tm_subst sub (scons u PVVar i)) Phi)
      with (pv1_fm_subst (fun i => pv_tm_subst (scons (pv_tm_subst sub u) PVVar) (up_pv_tm sub i)) Phi)
      by (apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    exact H2.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    apply TI2_ExistsI with (u := pv_tm_subst sub u);
      [ eapply wf_pv1_fm_subst; [exact H | exact Hup]
      | eapply wf_pv_tm_subst; [exact H0 | exact Hsub] |].
    pose proof (IHHprv m2 sub Hsub) as H1.
    unfold pv1_fm_subst0 in *; rewrite !pv1_fm_subst_comp in H1 |- *.
    replace (pv1_fm_subst (fun i => pv_tm_subst (scons (pv_tm_subst sub u) PVVar) (up_pv_tm sub i)) Phi)
      with (pv1_fm_subst (fun i => pv_tm_subst sub (scons u PVVar i)) Phi)
      by (apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    exact H1.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    eapply TI2_ExistsE;
      [ eapply wf_pv1_fm_subst; [exact H | exact Hsub]
      | exact (IHHprv1 m2 sub Hsub) |].
    pose proof (IHHprv2 (S m2) (up_pv_tm sub) Hup) as H2; cbn [map] in H2.
    replace (pv1_fm_shift (pv1_fm_subst sub Psi))
      with (pv1_fm_subst (up_pv_tm sub) (pv1_fm_shift Psi))
      by (unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity).
    replace (map pv1_fm_shift (map (pv1_fm_subst sub) Delta))
      with (map (pv1_fm_subst (up_pv_tm sub)) (map pv1_fm_shift Delta))
      by (rewrite !map_map; apply map_ext; intro A; unfold pv1_fm_shift; rewrite pv1_fm_subst_ren, pv1_fm_ren_subst; reflexivity).
    exact H2.
  - apply TI2_EqI.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + eapply wf_pv_tm_subst; eauto.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    pose proof (IHHprv1 m2 sub Hsub) as Heq; cbn [pv1_fm_subst] in Heq.
    pose proof (IHHprv2 m2 sub Hsub) as Hs.
    assert (He_s : pv1_fm_subst sub (pv1_fm_subst0 s Phi) = pv1_fm_subst0 (pv_tm_subst sub s) (pv1_fm_subst (up_pv_tm sub) Phi))
      by (unfold pv1_fm_subst0; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_t : pv1_fm_subst sub (pv1_fm_subst0 t Phi) = pv1_fm_subst0 (pv_tm_subst sub t) (pv1_fm_subst (up_pv_tm sub) Phi))
      by (unfold pv1_fm_subst0; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    rewrite He_t; rewrite He_s in Hs.
    exact (TI2_EqE lvl m2 _ _ _ _ (wf_pv1_fm_subst (S m) (S m2) (up_pv_tm sub) Phi H Hup) Heq Hs).
  - apply TI2_Eq.
    + rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
    + exact (PVEq_Subst m m2 sub s t H0 Hsub).
  - unfold pv_w_tt, pv_w_ff; cbn [PVNot pv1_fm_subst pv_tm_subst map].
    apply TI2_NonTriv.
    rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub].
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    assert (HD2 : Forall (wf_pv1_fm m2) (map (pv1_fm_subst sub) Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub]).
    set (Phi' := pv1_fm_subst (up_pv_tm sub) Phi).
    pose proof (TI2_OpenInd lvl m2 (map (pv1_fm_subst sub) Delta) Phi' (pv_tm_subst sub u)
                  HD2 (wf_pv1_fm_subst _ _ _ _ H0 Hup)
                  (eq_trans (is_open_pv1_fm_subst (up_pv_tm sub) Phi) H1)
                  (wf_pv_tm_subst _ _ _ _ H2 Hsub)) as Hind.
    assert (He_nil : pv1_fm_subst0 PVNil Phi' = pv1_fm_subst sub (pv1_fm_subst0 PVNil Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_u : pv1_fm_subst0 (pv_tm_subst sub u) Phi' = pv1_fm_subst sub (pv1_fm_subst0 u Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_c : forall b0,
      pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi' =
      pv1_fm_subst (up_pv_tm sub) (pv1_fm_subst (scons (PVCons b0 (PVVar 0)) (fun i => PVVar (S i))) Phi)).
    { intro b0; unfold Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity |].
      cbn [pv_tm_subst scons]; unfold up_pv_tm, pv_tm_shift; cbn [scons]; rewrite pv_tm_subst_ren, pv_tm_ren_as_subst; reflexivity. }
    rewrite He_nil, He_u, (He_c false), (He_c true) in Hind; exact Hind.
  - assert (Hup : forall i, i < S m -> wf_pv_tm (S m2) (up_pv_tm sub i))
      by (intros [|i] Hi; simpl; [constructor; lia | unfold up_pv_tm, pv_tm_shift; simpl; eapply wf_pv_tm_ren; [apply Hsub; lia | intros j Hj; lia]]).
    assert (HD2 : Forall (wf_pv1_fm m2) (map (pv1_fm_subst sub) Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; eapply wf_pv1_fm_subst; [apply H; exact Hy | exact Hsub]).
    set (Phi' := pv1_fm_subst (up_pv_tm sub) Phi).
    pose proof (TI2_IND lvl m2 (map (pv1_fm_subst sub) Delta) Phi' (pv_tm_subst sub u)
                  HD2 (wf_pv1_fm_subst _ _ _ _ H0 Hup)
                  (proj1 is_pv_PH_b_subst _ Phi H1 (up_pv_tm sub))
                  (wf_pv_tm_subst _ _ _ _ H2 Hsub)) as Hind.
    assert (He_nil : pv1_fm_subst0 PVNil Phi' = pv1_fm_subst sub (pv1_fm_subst0 PVNil Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_u : pv1_fm_subst0 (pv_tm_subst sub u) Phi' = pv1_fm_subst sub (pv1_fm_subst0 u Phi))
      by (unfold pv1_fm_subst0, Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity | unfold up_pv_tm; simpl; rewrite pv_tm_scons_shift; reflexivity]).
    assert (He_d :
      pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun i => PVVar (S i))) Phi' =
      pv1_fm_subst (up_pv_tm sub) (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun i => PVVar (S i))) Phi)).
    { unfold Phi'; rewrite !pv1_fm_subst_comp; apply pv1_fm_subst_ext; intros [|i]; [reflexivity |].
      cbn [pv_tm_subst scons]; unfold up_pv_tm, pv_tm_shift; cbn [scons]; rewrite pv_tm_subst_ren, pv_tm_ren_as_subst; reflexivity. }
    assert (He_lt : pv1_fm_subst (up_pv_tm sub) (PVLt (PVVar 0) (pv_tm_shift u)) =
                    PVLt (PVVar 0) (pv_tm_shift (pv_tm_subst sub u))).
    { unfold PVLt, PVLe, PVNot, pv_dyadic_le; cbn [pv1_fm_subst pv_tm_subst map]; rewrite up_pv_tm_shift_comm; reflexivity. }
    rewrite He_lt; rewrite He_nil, He_u, He_d in Hind; exact Hind.
Qed.

Lemma ti2_pv_nd_ren : forall i m1 m2 xi Delta Phi,
  ti2_pv_nd i m1 Delta Phi ->
  (forall i, i < m1 -> xi i < m2) ->
  ti2_pv_nd i m2 (map (pv1_fm_ren xi) Delta) (pv1_fm_ren xi Phi).
Proof.
  intros lvl m1 m2 xi Delta Phi Hprv Hxi.
  replace (map (pv1_fm_ren xi) Delta) with (map (pv1_fm_subst (fun i => PVVar (xi i))) Delta)
    by (apply map_ext; intro A; symmetry; apply pv1_fm_ren_as_subst).
  rewrite pv1_fm_ren_as_subst.
  apply (ti2_pv_nd_subst lvl m1 m2 (fun i => PVVar (xi i)) Delta Phi Hprv).
  intros i Hi; constructor; apply Hxi; exact Hi.
Qed.
