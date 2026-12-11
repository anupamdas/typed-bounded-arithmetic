(** * BHStarTranslation: Section 7.4: generic [(-)^*]-translation of classical Hilbert derivations (Theorem 7.10(a)). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHSingleSortedLemmas.

(* ========================================================================= *)
(** *** Theorem 7.10(a), Direction [\mu\mathcal{T} \Rightarrow \mathcal{T}(\mathsf{PV})]:
        A Generic [(-)^*]-Translation of Classical Hilbert Derivations into any
        Natural-Deduction Extension of [\mathsf{PV}_1]                              *)
(* ========================================================================= *)

Section GenericStarTranslation.

Variable Tgt : nat -> list pv1_fm -> pv1_fm -> Prop.

Hypothesis Tgt_pv1 : forall m D P, pv1_nd m D P -> Tgt m D P.
Hypothesis Tgt_Hyp : forall m D P, Forall (wf_pv1_fm m) D -> In P D -> Tgt m D P.
Hypothesis Tgt_WeakHyp : forall m D1 D2 P,
  Forall (wf_pv1_fm m) D2 -> (forall X, In X D1 -> In X D2) -> Tgt m D1 P -> Tgt m D2 P.
Hypothesis Tgt_ImpI : forall m D P Q, wf_pv1_fm m P -> Tgt m (P :: D) Q -> Tgt m D (PVImp P Q).
Hypothesis Tgt_ImpE : forall m D P Q, Tgt m D (PVImp P Q) -> Tgt m D P -> Tgt m D Q.
Hypothesis Tgt_AndEL : forall m D P Q, Tgt m D (PVAnd P Q) -> Tgt m D P.
Hypothesis Tgt_AndER : forall m D P Q, Tgt m D (PVAnd P Q) -> Tgt m D Q.
Hypothesis Tgt_ForallI : forall m D P,
  Forall (wf_pv1_fm m) D -> Tgt (S m) (map pv1_fm_shift D) P -> Tgt m D (PVForall P).
Hypothesis Tgt_ExistsE : forall m D P Q,
  wf_pv1_fm m Q -> Tgt m D (PVExists P) ->
  Tgt (S m) (P :: map pv1_fm_shift D) (pv1_fm_shift Q) -> Tgt m D Q.
Hypothesis Tgt_shift : forall m D P,
  Tgt m D P -> Tgt (S m) (map pv1_fm_shift D) (pv1_fm_shift P).

Lemma Tgt_iff_el : forall m D A B, Tgt m D (PVIff A B) -> Tgt m D A -> Tgt m D B.
Proof. intros m D A B Hiff Ha; eapply Tgt_ImpE; [eapply Tgt_AndEL; exact Hiff | exact Ha]. Qed.

Lemma Tgt_iff_er : forall m D A B, Tgt m D (PVIff A B) -> Tgt m D B -> Tgt m D A.
Proof. intros m D A B Hiff Hb; eapply Tgt_ImpE; [eapply Tgt_AndER; exact Hiff | exact Hb]. Qed.

Theorem hilbert_star_to_Tgt : forall (Ax : ctx -> fm -> Prop),
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, Ax G0 psi -> Tgt (length G0) (pv_dom_ctx G0) (tr_fm_pv G0 psi)) ->
  forall G psi,
    hilbert_prv Classical Ax G psi ->
    Tgt (length G) (pv_dom_ctx G) (tr_fm_pv G psi).
Proof.
  intros Ax HAx_wf HAx_tr G psi Hprv.
  induction Hprv.
  - (* H_Ax *) exact (HAx_tr G phi H).
  - apply Tgt_pv1, muPV_to_pv1; apply H_Top; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_BotE; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_K; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_S; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_AndI; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_AndE1; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_AndE2; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_OrI1; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_OrI2; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_OrE; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_LEM; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_ForallElim; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_ExistsIntro; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_EqRefl; assumption.
  - apply Tgt_pv1, muPV_to_pv1; apply H_EqRepl; assumption.
  - (* H_Weak *)
    pose proof (hilbert_wf Classical Ax G phi HAx_wf Hprv) as Hwphi.
    pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx.
    pose proof (Tgt_shift (length G) (pv_dom_ctx G) (tr_fm_pv G phi) IHHprv) as Hsh.
    assert (HD' : Forall (wf_pv1_fm (S (length G))) (pv_dom_ctx (rho :: G)))
      by exact (wf_pv_dom_ctx (rho :: G) (wf_ctx_cons rho G H Hctx)).
    cbn [length]; eapply Tgt_iff_el;
      [ exact (Tgt_pv1 _ _ _ (pv1_tr_fm_shift G rho phi H Hwphi))
      | apply Tgt_WeakHyp with (D1 := map pv1_fm_shift (pv_dom_ctx G));
          [exact HD' | intros A HA; right; exact HA | exact Hsh] ].
  - (* H_MP *)
    cbn [tr_fm_pv] in IHHprv2.
    exact (Tgt_ImpE _ _ _ _ IHHprv2 IHHprv1).
  - (* H_ForallGen *)
    pose proof (wf_fm_wf_ctx _ _ H0) as Hctx; pose proof (wf_pv_dom_ctx G Hctx) as HD.
    pose proof (hilbert_wf Classical Ax (sigma :: G) _ HAx_wf Hprv) as HwImp;
      destruct (wf_fm_imp_inv _ _ _ HwImp) as [_ Hwphi].
    cbn [length tr_fm_pv] in IHHprv.
    assert (HwPsi : wf_pv1_fm (length G) (tr_fm_pv G psi)) by (apply wf_tr_fm_pv; exact H0).
    cbn [tr_fm_pv]; apply Tgt_ImpI; [exact HwPsi |].
    set (D1 := tr_fm_pv G psi :: pv_dom_ctx G);
      assert (HD1 : Forall (wf_pv1_fm (length G)) D1) by (constructor; [exact HwPsi | exact HD]).
    apply Tgt_ForallI; [exact HD1 | cbn [map]].
    apply Tgt_ImpI; [apply wf_pv_dom; [exact H | apply WF_PVVar; lia] |].
    set (D2 := pv_dom sigma (PVVar 0) :: pv1_fm_shift (tr_fm_pv G psi) :: map pv1_fm_shift (pv_dom_ctx G)).
    assert (HD2 : Forall (wf_pv1_fm (S (length G))) D2).
    { constructor; [apply wf_pv_dom; [exact H | apply WF_PVVar; lia] |].
      constructor; [eapply wf_pv1_fm_ren; [exact HwPsi | intros i Hi; lia] |].
      rewrite Forall_forall in HD |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
        eapply wf_pv1_fm_ren; [apply HD; exact Hy | intros i Hi; lia]. }
    assert (Hincl : forall A, In A (pv_dom_ctx (sigma :: G)) -> In A D2)
      by (cbn [pv_dom_ctx]; intros A [<- | HA]; [left; reflexivity | right; right; exact HA]).
    eapply Tgt_ImpE;
      [ apply Tgt_WeakHyp with (D1 := pv_dom_ctx (sigma :: G)); [exact HD2 | exact Hincl | exact IHHprv] |].
    eapply Tgt_iff_el;
      [ apply Tgt_WeakHyp with (D1 := pv_dom_ctx (sigma :: G)); [exact HD2 | exact Hincl | exact (Tgt_pv1 _ _ _ (pv1_tr_fm_shift G sigma psi H H0))]
      | apply Tgt_Hyp; [exact HD2 | right; left; reflexivity] ].
  - (* H_ExistsElim *)
    pose proof (wf_fm_wf_ctx _ _ H0) as Hctx; pose proof (wf_pv_dom_ctx G Hctx) as HD.
    pose proof (hilbert_wf Classical Ax (sigma :: G) _ HAx_wf Hprv) as HwImp;
      destruct (wf_fm_imp_inv _ _ _ HwImp) as [Hwphi _].
    cbn [length tr_fm_pv] in IHHprv.
    assert (HwPsi : wf_pv1_fm (length G) (tr_fm_pv G psi)) by (apply wf_tr_fm_pv; exact H0).
    assert (HwEx : wf_pv1_fm (length G) (tr_fm_pv G (FmExists sigma phi)))
      by (apply wf_tr_fm_pv, WF_Exists; [exact H | exact Hwphi]).
    cbn [tr_fm_pv] in HwEx |- *; apply Tgt_ImpI; [exact HwEx |].
    set (D1 := PVExists (PVAnd (pv_dom sigma (PVVar 0)) (tr_fm_pv (sigma :: G) phi)) :: pv_dom_ctx G);
      assert (HD1 : Forall (wf_pv1_fm (length G)) D1) by (constructor; [exact HwEx | exact HD]).
    eapply Tgt_ExistsE; [exact HwPsi | apply Tgt_Hyp; [exact HD1 | left; reflexivity] | cbn [map]].
    set (AndP := PVAnd (pv_dom sigma (PVVar 0)) (tr_fm_pv (sigma :: G) phi)).
    assert (HwAndP : wf_pv1_fm (S (length G)) AndP)
      by (apply WF_PVAnd; [apply wf_pv_dom; [exact H | apply WF_PVVar; lia] | exact (wf_tr_fm_pv (sigma :: G) phi Hwphi)]).
    set (D2 := AndP :: pv1_fm_shift (PVExists AndP) :: map pv1_fm_shift (pv_dom_ctx G)).
    assert (HD2 : Forall (wf_pv1_fm (S (length G))) D2).
    { constructor; [exact HwAndP | constructor; [eapply wf_pv1_fm_ren; [exact HwEx | intros i Hi; lia] |]].
      rewrite Forall_forall in HD |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]];
        eapply wf_pv1_fm_ren; [apply HD; exact Hy | intros i Hi; lia]. }
    set (Hhyp := Tgt_Hyp (S (length G)) D2 AndP HD2 (or_introl eq_refl)).
    assert (Hlift : forall Chi,
      Tgt (S (length G)) (pv_dom_ctx (sigma :: G)) Chi ->
      Tgt (S (length G)) D2 Chi).
    { intros Chi Hc.
      apply Tgt_ImpE with (P := pv_dom sigma (PVVar 0));
        [ apply Tgt_WeakHyp with (D1 := map pv1_fm_shift (pv_dom_ctx G));
            [ exact HD2 | intros A HA; right; right; exact HA
            | apply Tgt_ImpI; [apply wf_pv_dom; [exact H | apply WF_PVVar; lia] | exact Hc] ]
        | exact (Tgt_AndEL _ _ _ _ Hhyp) ]. }
    eapply Tgt_iff_er; [apply Hlift; exact (Tgt_pv1 _ _ _ (pv1_tr_fm_shift G sigma psi H H0)) |].
    eapply Tgt_ImpE; [apply Hlift; exact IHHprv | exact (Tgt_AndER _ _ _ _ Hhyp)].
Qed.

End GenericStarTranslation.
