(** * BHCircTranslation: Section 7.4: embedding [S^i_2(\mathsf{PV})], [T^i_2(\mathsf{PV})] into [\mu S^i_2], [\mu T^i_2] along [(-)^\circ] (Theorem 7.10(a)). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHStarTranslation.

(* ========================================================================= *)
(** *** Theorem 7.10(a), Direction [\mathcal{T}(\mathsf{PV}) \Rightarrow \mu\mathcal{T}]:
        Embedding [S^i_2(\mathsf{PV})] into [\mu S^i_2] and [T^i_2(\mathsf{PV})] into
        [\mu T^i_2] along [(-)^\circ]                                              *)
(* ========================================================================= *)

(** Any classical extension of [\mu\mathsf{PV}] proves everything [\mu\mathsf{PV}] proves. *)
Lemma muPV_to_any_nd : forall (Ax : ctx -> fm -> Prop),
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  (forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi) ->
  forall G Delta phi, muPV_nd G Delta phi -> nd_prv Classical Ax G Delta phi.
Proof.
  intros Ax HAx_wf HAx_base G Delta phi H.
  destruct (nd_wf Classical _ G Delta phi (muPV_axiom_wf Classical) H) as [Hctx [HD _]].
  apply (hilbert_to_nd Classical Ax HAx_wf G Delta phi Hctx HD).
  apply (hilbert_ax_mono Classical (muPV_axiom Classical) Ax G _ HAx_base).
  exact (nd_to_hilbert Classical _ (muPV_axiom_wf Classical) G Delta phi H).
Qed.

(** Well-formedness invariants of [S^i_2(\mathsf{PV})] and [T^i_2(\mathsf{PV})] derivations. *)
Lemma si2_pv_nd_wf : forall i m Delta Phi,
  si2_pv_nd i m Delta Phi ->
  Forall (wf_pv1_fm m) Delta /\ wf_pv1_fm m Phi.
Proof.
  intros n m Delta Phi Hprv; induction Hprv.
  - split; [exact H | rewrite Forall_forall in H; apply H; exact H0].
  - destruct IHHprv as [_ Hw]; split; assumption.
  - destruct IHHprv as [HD Hw]; inversion HD; subst; split; [assumption | constructor; assumption].
  - destruct IHHprv1 as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv1 as [HD H1], IHHprv2 as [_ H2]; split; [exact HD | constructor; assumption].
  - destruct IHHprv as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv as [HD H1]; split; [exact HD | constructor; assumption].
  - destruct IHHprv as [HD H2]; split; [exact HD | constructor; assumption].
  - destruct IHHprv1 as [HD _], IHHprv2 as [_ Hc]; split; assumption.
  - destruct IHHprv as [HD _]; split; assumption.
  - destruct IHHprv as [HD _]; inversion HD; subst; split; assumption.
  - destruct IHHprv as [_ Hw]; split; [exact H | constructor; exact Hw].
  - destruct IHHprv as [HD Hw]; inversion Hw as [| | | | | ? ? Hbody |]; subst.
    split; [exact HD | eapply wf_pv1_fm_subst; [exact Hbody | intros [|i] Hi; simpl; [exact H | constructor; lia]]].
  - destruct IHHprv as [HD _]; split; [exact HD | constructor; exact H].
  - destruct IHHprv1 as [HD _]; split; [exact HD | exact H].
  - split; [exact H | constructor; exact H0].
  - destruct IHHprv1 as [HD Heq]; inversion Heq; subst.
    split; [exact HD | eapply wf_pv1_fm_subst; [exact H | intros [|i] Hi; simpl; [assumption | constructor; lia]]].
  - destruct (pv_eq_wf _ _ _ H0); split; [exact H | constructor; assumption].
  - split; [exact H | apply WF_PVImp; [apply WF_PVEq; [apply wf_pv_w_tt | apply wf_pv_w_ff] | apply WF_PVBot]].
  - split; [exact H |].
    apply WF_PVImp.
    + apply WF_PVAnd.
      * eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [constructor | constructor; lia]].
      * apply WF_PVForall, WF_PVImp; [exact H0 |].
        apply WF_PVAnd;
          (eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [solve_wf_pv | constructor; lia]]).
    + eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [exact H2 | constructor; lia]].
  - split; [exact H |].
    apply WF_PVImp.
    + apply WF_PVAnd.
      * eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [constructor | constructor; lia]].
      * apply WF_PVForall, WF_PVImp; [exact H0 |].
        apply WF_PVAnd;
          (eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [solve_wf_pv | constructor; lia]]).
    + eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [exact H2 | constructor; lia]].
Qed.

Lemma wf_pv1_PVLt_var0_shift : forall m u,
  wf_pv_tm m u ->
  wf_pv1_fm (S m) (PVLt (PVVar 0) (pv_tm_shift u)).
Proof.
  intros m u Hu.
  assert (Hsu : wf_pv_tm (S m) (pv_tm_shift u))
    by (unfold pv_tm_shift; eapply wf_pv_tm_ren; [exact Hu | intros j Hj; lia]).
  assert (Hv0 : wf_pv_tm (S m) (PVVar 0)) by (apply WF_PVVar; lia).
  unfold PVLt, PVLe, PVNot.
  apply WF_PVAnd;
    [ apply WF_PVEq; [apply wf_pv_dyadic_le; assumption | apply wf_pv_w_tt]
    | apply WF_PVImp; [apply WF_PVEq; assumption | apply WF_PVBot] ].
Qed.

Lemma ti2_pv_nd_wf : forall i m Delta Phi,
  ti2_pv_nd i m Delta Phi ->
  Forall (wf_pv1_fm m) Delta /\ wf_pv1_fm m Phi.
Proof.
  intros n m Delta Phi Hprv; induction Hprv.
  - split; [exact H | rewrite Forall_forall in H; apply H; exact H0].
  - destruct IHHprv as [_ Hw]; split; assumption.
  - destruct IHHprv as [HD Hw]; inversion HD; subst; split; [assumption | constructor; assumption].
  - destruct IHHprv1 as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv1 as [HD H1], IHHprv2 as [_ H2]; split; [exact HD | constructor; assumption].
  - destruct IHHprv as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv as [HD Hw]; inversion Hw; subst; split; assumption.
  - destruct IHHprv as [HD H1]; split; [exact HD | constructor; assumption].
  - destruct IHHprv as [HD H2]; split; [exact HD | constructor; assumption].
  - destruct IHHprv1 as [HD _], IHHprv2 as [_ Hc]; split; assumption.
  - destruct IHHprv as [HD _]; split; assumption.
  - destruct IHHprv as [HD _]; inversion HD; subst; split; assumption.
  - destruct IHHprv as [_ Hw]; split; [exact H | constructor; exact Hw].
  - destruct IHHprv as [HD Hw]; inversion Hw as [| | | | | ? ? Hbody |]; subst.
    split; [exact HD | eapply wf_pv1_fm_subst; [exact Hbody | intros [|i] Hi; simpl; [exact H | constructor; lia]]].
  - destruct IHHprv as [HD _]; split; [exact HD | constructor; exact H].
  - destruct IHHprv1 as [HD _]; split; [exact HD | exact H].
  - split; [exact H | constructor; exact H0].
  - destruct IHHprv1 as [HD Heq]; inversion Heq; subst.
    split; [exact HD | eapply wf_pv1_fm_subst; [exact H | intros [|i] Hi; simpl; [assumption | constructor; lia]]].
  - destruct (pv_eq_wf _ _ _ H0); split; [exact H | constructor; assumption].
  - split; [exact H | apply WF_PVImp; [apply WF_PVEq; [apply wf_pv_w_tt | apply wf_pv_w_ff] | apply WF_PVBot]].
  - split; [exact H |].
    apply WF_PVImp.
    + apply WF_PVAnd.
      * eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [constructor | constructor; lia]].
      * apply WF_PVForall, WF_PVImp; [exact H0 |].
        apply WF_PVAnd;
          (eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [solve_wf_pv | constructor; lia]]).
    + eapply wf_pv1_fm_subst; [exact H0 | intros [|i] Hi; simpl; [exact H2 | constructor; lia]].
  - split; [exact H |].
    apply WF_PVImp.
    + apply WF_PVAnd.
      * eapply wf_pv1_fm_subst; [exact H0 | intros [|j] Hj; simpl; [constructor | constructor; lia]].
      * apply WF_PVForall, WF_PVImp; [apply wf_pv1_PVLt_var0_shift; exact H2 |].
        apply WF_PVImp; [exact H0 |].
        eapply wf_pv1_fm_subst; [exact H0 |].
        intros [|j] Hj; cbn [scons]; [apply wf_pv_dyadic_succ; apply WF_PVVar; lia | apply WF_PVVar; lia].
    + eapply wf_pv1_fm_subst; [exact H0 | intros [|j] Hj; simpl; [exact H2 | constructor; lia]].
Qed.

(** *** Substitution bookkeeping for the [(-)^\circ] translation *)

Lemma fm_subst0_ren_up : forall t X,
  fm_subst0 t (fm_ren (up_ren S) X) = fm_subst (scons t (fun k => TmVar (S k))) X.
Proof.
  intros t X; unfold fm_subst0; rewrite fm_subst_ren; apply fm_subst_ext; intros [|j]; reflexivity.
Qed.

Lemma fm_subst0_var0_ren_up : forall X,
  fm_subst0 (TmVar 0) (fm_ren (up_ren S) X) = X.
Proof.
  intros X; unfold fm_subst0; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar X); [apply fm_subst_ext; intros [|j]; reflexivity | apply fm_subst_id].
Qed.

Lemma fm_subst_Iff : forall sub A B,
  fm_subst sub (FmIff A B) = FmIff (fm_subst sub A) (fm_subst sub B).
Proof. reflexivity. Qed.

Lemma fm_subst0_Iff : forall t A B,
  fm_subst0 t (FmIff A B) = FmIff (fm_subst0 t A) (fm_subst0 t B).
Proof. reflexivity. Qed.

Lemma tm_subst_up_shift : forall s t,
  tm_subst (scons s (fun k => TmVar (S k))) (tm_shift t) = tm_shift t.
Proof.
  intros s t; unfold tm_shift; rewrite tm_subst_ren, tm_ren_as_subst_local.
  apply tm_subst_ext; intro j; reflexivity.
Qed.

Lemma fm_subst0_le_imp : forall t u X,
  fm_subst0 t (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) X) =
  FmImp (FmDyadicLe t u) (fm_subst0 t X).
Proof.
  intros t u X; unfold fm_subst0, FmDyadicLe; cbn [fm_subst].
  rewrite tm_subst_DyadicLe, tm_subst_scons_shift; reflexivity.
Qed.

Lemma fm_subst_succ_le_imp : forall s u X,
  fm_subst (scons s (fun k => TmVar (S k))) (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) X) =
  FmImp (FmDyadicLe s (tm_shift u)) (fm_subst (scons s (fun k => TmVar (S k))) X).
Proof.
  intros s u X; unfold FmDyadicLe; cbn [fm_subst].
  rewrite tm_subst_DyadicLe, tm_subst_up_shift; reflexivity.
Qed.

Lemma wf_fm_subst_cons_var0 : forall G b phi,
  has_type (TyW2 :: G) b TyTwo ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm (TyW2 :: G) (fm_subst (scons (TmCons TyTwo b (TmVar 0)) (fun k => TmVar (S k))) phi).
Proof.
  intros G b phi Hb Hw; pose proof (has_type_wf_ctx _ _ _ Hb) as Hc1.
  eapply wf_fm_subst; [exact Hw | exact Hc1 |].
  intros [|k] ty Hk; cbn [scons nth_error] in Hk |- *.
  - inversion Hk; subst; apply has_type_Cons; [exact Hb | apply T_Var; [exact Hc1 | reflexivity]].
  - apply T_Var; [exact Hc1 | exact Hk].
Qed.

Lemma wf_fm_subst_succ_var0 : forall G phi,
  wf_ctx G = true ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm (TyW2 :: G) (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi).
Proof.
  intros G phi Hctx Hw.
  assert (Hc1 : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  eapply wf_fm_subst; [exact Hw | exact Hc1 |].
  intros [|k] ty Hk; cbn [scons nth_error] in Hk |- *.
  - inversion Hk; subst; apply has_type_DyadicSucc, T_Var; [exact Hc1 | reflexivity].
  - apply T_Var; [exact Hc1 | exact Hk].
Qed.

Lemma pv1_circ_subst_cons : forall m b Phi,
  wf_pv1_fm (S m) Phi ->
  pv1_fm_to_fm (pv1_fm_subst (scons (PVCons b (PVVar 0)) (fun j => PVVar (S j))) Phi) =
  fm_subst (scons (TmCons TyTwo (if b then TmTrue else TmFalse) (TmVar 0)) (fun k => TmVar (S k)))
           (pv1_fm_to_fm Phi).
Proof.
  intros m b Phi HwPhi.
  assert (Hsub : forall j, j < S m -> wf_pv_tm (S m) (scons (PVCons b (PVVar 0)) (fun j => PVVar (S j)) j))
    by (intros [|j] Hj; cbn [scons]; [apply WF_PVCons, WF_PVVar; lia | apply WF_PVVar; lia]).
  rewrite <- (fm_subst_pv1_fm_to_fm (S m) (S m) Phi _ HwPhi Hsub).
  apply fm_subst_ext; intros [|k]; reflexivity.
Qed.

Lemma pv1_circ_subst_succ : forall m Phi,
  wf_pv1_fm (S m) Phi ->
  pv1_fm_to_fm (pv1_fm_subst (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j))) Phi) =
  fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) (pv1_fm_to_fm Phi).
Proof.
  intros m Phi HwPhi.
  assert (Hsub : forall j, j < S m -> wf_pv_tm (S m) (scons (pv_dyadic_succ (PVVar 0)) (fun j => PVVar (S j)) j))
    by (intros [|j] Hj; cbn [scons]; [apply wf_pv_dyadic_succ, WF_PVVar; lia | apply WF_PVVar; lia]).
  rewrite <- (fm_subst_pv1_fm_to_fm (S m) (S m) Phi _ HwPhi Hsub).
  apply fm_subst_ext; intros [|k]; [| reflexivity].
  unfold pv_dyadic_succ; cbn [scons pv_tm_to_tm map].
  rewrite tm_subst_DyadicSucc; reflexivity.
Qed.

(** The [(-)^\circ]-image of the [T^i_2(\mathsf{PV})] guard [x < u] follows from [\mathsf{s}(x) \le u]. *)
Lemma pv1_circ_PVLt_from_succ_le : forall m u,
  wf_pv_tm m u ->
  muIPV_nd (repeat TyW2 (S m)) []
    (FmImp (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift (pv_tm_to_tm u)))
           (pv1_fm_to_fm (PVLt (PVVar 0) (pv_tm_shift u)))).
Proof.
  intros m u Hu.
  set (G1 := repeat TyW2 (S m)).
  assert (Hc1 : wf_ctx G1 = true) by apply wf_ctx_repeat_W2.
  assert (Hv0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hsu : wf_pv_tm (S m) (pv_tm_shift u))
    by (unfold pv_tm_shift; eapply wf_pv_tm_ren; [exact Hu | intros j Hj; lia]).
  assert (Hv0w : wf_pv_tm (S m) (PVVar 0)) by (apply WF_PVVar; lia).
  assert (Hu1 : has_type G1 (tm_shift (pv_tm_to_tm u)) TyW2).
  { rewrite <- (pv_tm_to_tm_shift_W2 m u Hu); exact (has_type_pv_tm_to_tm (S m) _ Hsu). }
  assert (HwS : wf_fm G1 (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift (pv_tm_to_tm u))))
    by (apply wf_fm_DyadicLe; [apply has_type_DyadicSucc; exact Hv0 | exact Hu1]).
  apply ND_ImpI; [exact HwS |].
  set (D := [FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift (pv_tm_to_tm u))]).
  assert (HD : Forall (wf_fm G1) D) by (constructor; [exact HwS | constructor]).
  pose proof (dyadic_succ_le_iff_lt_nd G1 D (TmVar 0) (tm_shift (pv_tm_to_tm u)) HD Hv0 Hu1) as Hlt.
  pose proof (nd_iff_l _ _ _ _ _ _ Hlt (ND_Hyp _ _ G1 D _ Hc1 HD (or_introl eq_refl))) as Hand.
  unfold PVLt, PVNot; cbn [pv1_fm_to_fm].
  rewrite (pv_tm_to_tm_shift_W2 m u Hu).
  pose proof (pv1_fm_to_fm_PVLe_iff_nd (S m) D (PVVar 0) (pv_tm_shift u) HD Hv0w Hsu) as Hle.
  rewrite (pv_tm_to_tm_shift_W2 m u Hu) in Hle.
  apply ND_AndI.
  - exact (nd_iff_r _ _ _ _ _ _ Hle (ND_AndE1 _ _ _ _ _ _ Hand)).
  - exact (ND_AndE2 _ _ _ _ _ _ Hand).
Qed.

(** *** The [\Sigma^b_i\text{-}\mathsf{PIND}] instance of [S^i_2(\mathsf{PV})] holds in [\mu S^i_2]
        (axiomatised by [\mathsf{PIND}], Theorem 7.6) for every formula equivalent to a
        [\Sigma^{\prec}_i] formula. *)
Lemma muSi2_PIND_unbounded_inst_nd : forall i G Delta phi q u,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm (TyW2 :: G) q ->
  is_SigmaPrec i q ->
  muSi2_PIND_nd i (TyW2 :: G) [] (FmIff phi q) ->
  muSi2_PIND_nd i G Delta
    (FmImp
      (FmAnd (fm_subst0 (TmNil TyTwo) phi)
        (FmForall TyW2
          (FmImp phi
            (FmAnd (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi)))))
      (fm_subst0 u phi)).
Proof.
  intros i G Delta phi q u HDel Hu Hwphi Hwq Hsig Hiff.
  unfold muSi2_PIND_nd in *.
  pose proof (muSi2_PIND_axiom_wf i) as HAx_wf.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := TyW2 :: G).
  assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hu1 : has_type G1 (tm_shift u) TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (HNil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (Hc0t : has_type G1 (TmCons TyTwo TmFalse (TmVar 0)) TyW2)
    by (apply has_type_Cons; [apply has_type_False; exact Hc1 | exact Hu0]).
  assert (Hc1t : has_type G1 (TmCons TyTwo TmTrue (TmVar 0)) TyW2)
    by (apply has_type_Cons; [apply has_type_True; exact Hc1 | exact Hu0]).
  assert (Hwphi0 : wf_fm G1 (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_cons_var0; [apply has_type_False; exact Hc1 | exact Hwphi]).
  assert (Hwphi1 : wf_fm G1 (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_cons_var0; [apply has_type_True; exact Hc1 | exact Hwphi]).
  set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
        (FmForall TyW2
          (FmImp phi
            (FmAnd (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi)
                   (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi))))).
  assert (HwPrem : wf_fm G Prem).
  { apply WF_And; [eapply wf_fm_subst0; [exact Hwphi | exact HNil] |].
    apply WF_Forall; [reflexivity |]; apply WF_Imp; [exact Hwphi | apply WF_And; assumption]. }
  apply ND_ImpI; [exact HwPrem |].
  set (D1 := Prem :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
  assert (HPrem : nd_prv Classical (muSi2_PIND_axiom i) G D1 Prem)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  assert (Hall1 : nd_prv Classical (muSi2_PIND_axiom i) G D1 (FmForall TyW2 (FmIff phi q))).
  { apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    apply (nd_from_nil Classical _ HAx_wf); [apply Forall_map_fm_shift; [reflexivity | exact HD1] | exact Hiff]. }
  (* Base case q[nil]. *)
  assert (Hq_nil : nd_prv Classical (muSi2_PIND_axiom i) G D1 (fm_subst0 (TmNil TyTwo) q)).
  { pose proof (ND_ForallE _ _ G D1 TyW2 _ (TmNil TyTwo) HNil Hall1) as Hi0.
    rewrite fm_subst0_Iff in Hi0.
    exact (ND_ImpE _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hi0) (ND_AndE1 _ _ _ _ _ _ HPrem)). }
  (* Bounded step for q. *)
  assert (Hq_step : nd_prv Classical (muSi2_PIND_axiom i) G D1
            (FmBForallSub TyW2 TyW2 u
              (FmAnd (FmImp q (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) q))
                     (FmImp q (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) q))))).
  { unfold FmBForallSub; apply ND_ForallI; [reflexivity | exact Hctx | exact HD1 |].
    assert (HwSub : wf_fm G1 (FmSub TyW2 TyW2 (TmVar 0) (tm_shift u))) by (apply WF_Sub; assumption).
    apply ND_ImpI; [exact HwSub |].
    set (D3 := FmSub TyW2 TyW2 (TmVar 0) (tm_shift u) :: map fm_shift D1).
    assert (HD3 : Forall (wf_fm G1) D3)
      by (constructor; [exact HwSub | apply Forall_map_fm_shift; [reflexivity | exact HD1]]).
    assert (Hall3 : nd_prv Classical (muSi2_PIND_axiom i) G1 D3 (FmForall TyW2 (fm_ren (up_ren S) (FmIff phi q)))).
    { apply ND_WeakHyp with (Delta1 := map fm_shift D1);
        [exact HD3 | intros f Hf; right; exact Hf | exact (ND_Weak _ _ _ _ TyW2 _ eq_refl Hall1)]. }
    assert (Hstep3 : nd_prv Classical (muSi2_PIND_axiom i) G1 D3
              (FmForall TyW2 (fm_ren (up_ren S)
                (FmImp phi
                  (FmAnd (fm_subst (scons (TmCons TyTwo TmFalse (TmVar 0)) (fun k => TmVar (S k))) phi)
                         (fm_subst (scons (TmCons TyTwo TmTrue (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
    { apply ND_WeakHyp with (Delta1 := map fm_shift D1);
        [exact HD3 | intros f Hf; right; exact Hf
        | exact (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_AndE2 _ _ _ _ _ _ HPrem))]. }
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ (TmVar 0) Hu0 Hall3) as Hiff0.
    rewrite fm_subst0_var0_ren_up in Hiff0.
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ (TmVar 0) Hu0 Hstep3) as Hst0.
    rewrite fm_subst0_var0_ren_up in Hst0.
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ _ Hc0t Hall3) as Hiffc0.
    rewrite fm_subst0_ren_up, fm_subst_Iff in Hiffc0.
    pose proof (ND_ForallE _ _ G1 D3 TyW2 _ _ Hc1t Hall3) as Hiffc1.
    rewrite fm_subst0_ren_up, fm_subst_Iff in Hiffc1.
    assert (HD4 : Forall (wf_fm G1) (q :: D3)) by (constructor; [exact Hwq | exact HD3]).
    assert (Hphi4 : nd_prv Classical (muSi2_PIND_axiom i) G1 (q :: D3) phi).
    { eapply ND_ImpE; [exact (nd_weaken1 _ _ HAx_wf _ _ _ _ Hwq (ND_AndE2 _ _ _ _ _ _ Hiff0)) |].
      apply ND_Hyp; [exact Hc1 | exact HD4 | left; reflexivity]. }
    pose proof (ND_ImpE _ _ _ _ _ _ (nd_weaken1 _ _ HAx_wf _ _ _ _ Hwq Hst0) Hphi4) as Hboth.
    apply ND_AndI; apply ND_ImpI; try exact Hwq.
    - eapply ND_ImpE;
        [ exact (nd_weaken1 _ _ HAx_wf _ _ _ _ Hwq (ND_AndE1 _ _ _ _ _ _ Hiffc0))
        | exact (ND_AndE1 _ _ _ _ _ _ Hboth) ].
    - eapply ND_ImpE;
        [ exact (nd_weaken1 _ _ HAx_wf _ _ _ _ Hwq (ND_AndE1 _ _ _ _ _ _ Hiffc1))
        | exact (ND_AndE2 _ _ _ _ _ _ Hboth) ]. }
  assert (HPax : nd_prv Classical (muSi2_PIND_axiom i) G D1 (PIND_fm q u))
    by (apply ND_Ax; [exact HD1 | apply Ax_PIND_Ind; assumption]).
  pose proof (ND_ImpE _ _ _ _ _ _ HPax (ND_AndI _ _ _ _ _ _ Hq_nil Hq_step)) as Hq_u.
  pose proof (ND_ForallE _ _ G D1 TyW2 _ u Hu Hall1) as Hiffu.
  rewrite fm_subst0_Iff in Hiffu.
  exact (ND_ImpE _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hiffu) Hq_u).
Qed.

(** *** The [\Sigma^b_i\text{-}\mathsf{IND}] instance of [T^i_2(\mathsf{PV})] holds in [\mu T^i_2]
        for every formula equivalent to a [\Sigma^{\prec}_i] formula, for any guard [L]
        implied by [\mathsf{s}(x) \le u]. *)
Lemma muTi2_unbounded_ind_inst_nd : forall i G Delta phi q u L,
  Forall (wf_fm G) Delta ->
  has_type G u TyW2 ->
  wf_fm (TyW2 :: G) phi ->
  wf_fm (TyW2 :: G) q ->
  wf_fm (TyW2 :: G) L ->
  is_SigmaPrec i q ->
  muTi2_nd i (TyW2 :: G) [] (FmIff phi q) ->
  muTi2_nd i (TyW2 :: G) [] (FmImp (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift u)) L) ->
  muTi2_nd i G Delta
    (FmImp
      (FmAnd (fm_subst0 (TmNil TyTwo) phi)
        (FmForall TyW2
          (FmImp L (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))
      (fm_subst0 u phi)).
Proof.
  intros i G Delta phi q u L HDel Hu Hwphi Hwq HwL Hsig Hiff HL.
  unfold muTi2_nd in *.
  pose proof (muTi2_axiom_wf i) as HAx_wf.
  pose proof (Ax_Ti2_Base i) as HAx_base.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  set (G1 := TyW2 :: G).
  assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
  assert (Hu0 : has_type G1 (TmVar 0) TyW2) by (apply T_Var; [exact Hc1 | reflexivity]).
  assert (Hu1 : has_type G1 (tm_shift u) TyW2) by (apply has_type_weaken; [reflexivity | exact Hu]).
  assert (Hsu0 : has_type G1 (TmDyadicSucc (TmVar 0)) TyW2) by (apply has_type_DyadicSucc; exact Hu0).
  assert (HNil : has_type G (TmNil TyTwo) TyW2) by (apply has_type_Nil; [reflexivity | exact Hctx]).
  assert (Hwsphi : wf_fm G1 (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))
    by (apply wf_fm_subst_succ_var0; [exact Hctx | exact Hwphi]).
  set (Prem := FmAnd (fm_subst0 (TmNil TyTwo) phi)
        (FmForall TyW2 (FmImp L (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi))))).
  assert (HwPrem : wf_fm G Prem).
  { apply WF_And; [eapply wf_fm_subst0; [exact Hwphi | exact HNil] |].
    apply WF_Forall; [reflexivity |]; apply WF_Imp; [exact HwL | apply WF_Imp; assumption]. }
  apply ND_ImpI; [exact HwPrem |].
  set (D1 := Prem :: Delta).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwPrem | exact HDel]).
  assert (HPrem : nd_prv Classical (muTi2_axiom i) G D1 Prem)
    by (apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]).
  assert (HwLe : wf_fm G1 (FmDyadicLe (TmVar 0) (tm_shift u))) by (apply wf_fm_DyadicLe; assumption).
  assert (Hwpp : wf_fm G1 (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi)) by (apply WF_Imp; assumption).
  assert (Hwpq : wf_fm G1 (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) q)) by (apply WF_Imp; assumption).
  assert (Hsig' : is_SigmaPrec i (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) q)).
  { unfold FmDyadicLe; destruct i as [|i'].
    - apply SP_Zero, D0_Imp; [apply D0_Eq | inversion Hsig; assumption].
    - apply SP_Imp; [exact (proj2 (is_Delta0_in_PH (S i') _ (D0_Eq _ _ _))) | exact Hsig]. }
  assert (Hiffpp : nd_prv Classical (muTi2_axiom i) G1 (map fm_shift D1)
            (FmIff (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi)
                   (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) q))).
  { apply (nd_from_nil Classical _ HAx_wf); [apply Forall_map_fm_shift; [reflexivity | exact HD1] |].
    apply ND_AndI.
    - apply ND_ImpI; [exact Hwpp |]; apply ND_ImpI; [exact HwLe |].
      set (Dx := FmDyadicLe (TmVar 0) (tm_shift u) :: [FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi]).
      assert (HDx : Forall (wf_fm G1) Dx) by (constructor; [exact HwLe | constructor; [exact Hwpp | constructor]]).
      eapply ND_ImpE;
        [ exact (nd_from_nil Classical _ HAx_wf _ _ _ HDx (ND_AndE1 _ _ _ _ _ _ Hiff)) |].
      apply (ND_ImpE _ _ _ _ (FmDyadicLe (TmVar 0) (tm_shift u)) phi);
        [apply ND_Hyp; [exact Hc1 | exact HDx | right; left; reflexivity]
        | apply ND_Hyp; [exact Hc1 | exact HDx | left; reflexivity]].
    - apply ND_ImpI; [exact Hwpq |]; apply ND_ImpI; [exact HwLe |].
      set (Dx := FmDyadicLe (TmVar 0) (tm_shift u) :: [FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) q]).
      assert (HDx : Forall (wf_fm G1) Dx) by (constructor; [exact HwLe | constructor; [exact Hwpq | constructor]]).
      eapply ND_ImpE;
        [ exact (nd_from_nil Classical _ HAx_wf _ _ _ HDx (ND_AndE2 _ _ _ _ _ _ Hiff)) |].
      apply (ND_ImpE _ _ _ _ (FmDyadicLe (TmVar 0) (tm_shift u)) q);
        [apply ND_Hyp; [exact Hc1 | exact HDx | right; left; reflexivity]
        | apply ND_Hyp; [exact Hc1 | exact HDx | left; reflexivity]]. }
  pose proof (cl_dyadic_ind_iff_transfer_nd (muTi2_axiom i) HAx_wf HAx_base G D1 u
                (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi)
                (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) q)
                HD1 Hu Hwpp Hwpq Hiffpp
                (ND_Ax _ _ G D1 _ HD1 (Ax_Ti2_Ind i G u _ Hu Hwpq Hsig'))) as HDphi.
  assert (HwNilLe : wf_fm G (FmDyadicLe (TmNil TyTwo) u)) by (apply wf_fm_DyadicLe; assumption).
  assert (Hb : nd_prv Classical (muTi2_axiom i) G D1
                 (fm_subst0 (TmNil TyTwo) (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi))).
  { rewrite fm_subst0_le_imp.
    apply ND_ImpI; [exact HwNilLe |].
    exact (nd_weaken1 _ _ HAx_wf _ _ _ _ HwNilLe (ND_AndE1 _ _ _ _ _ _ HPrem)). }
  assert (Hs : nd_prv Classical (muTi2_axiom i) G D1
     (FmBForallDyadicLe u
        (FmImp (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi)
               (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k)))
                  (FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi))))).
  { apply (nd_bforall_dyadic_le_intro Classical _ G D1 u _ HD1 Hu).
    set (D2 := FmDyadicLe (TmVar 0) (tm_shift u) :: FmPrec (TmVar 0) (tm_shift u) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [exact HwLe | constructor; [apply WF_Sub; apply (T_Norm _ _ TyW2); assumption
                                                  | apply Forall_map_fm_shift; [reflexivity | exact HD1]]]).
    rewrite fm_subst_succ_le_imp.
    apply ND_ImpI; [exact Hwpp |].
    assert (HwSle : wf_fm G1 (FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift u))) by (apply wf_fm_DyadicLe; assumption).
    apply ND_ImpI; [exact HwSle |].
    set (D5 := FmDyadicLe (TmDyadicSucc (TmVar 0)) (tm_shift u)
               :: FmImp (FmDyadicLe (TmVar 0) (tm_shift u)) phi :: D2).
    assert (HD5 : Forall (wf_fm G1) D5) by (constructor; [exact HwSle | constructor; [exact Hwpp | exact HD2]]).
    assert (Hphi5 : nd_prv Classical (muTi2_axiom i) G1 D5 phi).
    { apply (ND_ImpE _ _ _ _ (FmDyadicLe (TmVar 0) (tm_shift u)) phi);
        [apply ND_Hyp; [exact Hc1 | exact HD5 | right; left; reflexivity]
        | apply ND_Hyp; [exact Hc1 | exact HD5 | right; right; left; reflexivity]]. }
    assert (HL5 : nd_prv Classical (muTi2_axiom i) G1 D5 L).
    { eapply ND_ImpE;
        [ exact (nd_from_nil Classical _ HAx_wf _ _ _ HD5 HL)
        | apply ND_Hyp; [exact Hc1 | exact HD5 | left; reflexivity] ]. }
    assert (Hst5 : nd_prv Classical (muTi2_axiom i) G1 D5
              (FmForall TyW2 (fm_ren (up_ren S)
                (FmImp L (FmImp phi (fm_subst (scons (TmDyadicSucc (TmVar 0)) (fun k => TmVar (S k))) phi)))))).
    { apply ND_WeakHyp with (Delta1 := map fm_shift D1);
        [exact HD5 | intros f Hf; right; right; right; right; exact Hf
        | exact (ND_Weak _ _ _ _ TyW2 _ eq_refl (ND_AndE2 _ _ _ _ _ _ HPrem))]. }
    pose proof (ND_ForallE _ _ G1 D5 TyW2 _ (TmVar 0) Hu0 Hst5) as Hst0.
    rewrite fm_subst0_var0_ren_up in Hst0.
    exact (ND_ImpE _ _ _ _ _ _ (ND_ImpE _ _ _ _ _ _ Hst0 HL5) Hphi5). }
  pose proof (ND_ImpE _ _ _ _ _ _ HDphi (ND_AndI _ _ _ _ _ _ Hb Hs)) as Hall.
  pose proof (ipv_to_any_nd Classical _ HAx_wf HAx_base G D1 _ (dyadic_le_refl_eq_nd G D1 u HD1 Hu)) as Huu.
  pose proof (nd_bforall_dyadic_le_elim Classical _ HAx_wf HAx_base G D1 u u _ HD1 Hu Hu Hall Huu) as Hpu.
  rewrite fm_subst0_le_imp in Hpu.
  exact (ND_ImpE _ _ _ _ _ _ Hpu Huu).
Qed.

(** *** Theorem 7.10(a), Direction A for [S^i_2]: every [S^i_2(\mathsf{PV})] derivation
        translates along [(-)^\circ] into [\mu S^i_2] (in its [\mathsf{PIND}] axiomatisation). *)
Theorem si2_pv_nd_to_muSi2_PIND_nd : forall i m Delta Phi,
  si2_pv_nd i m Delta Phi ->
  muSi2_PIND_nd i (repeat TyW2 m) (map pv1_fm_to_fm Delta) (pv1_fm_to_fm Phi).
Proof.
  intros i m Delta Phi Hprv; unfold muSi2_PIND_nd.
  pose proof (muPV_to_any_nd _ (muSi2_PIND_axiom_wf i) (Ax_PIND_Base i)) as HPV.
  induction Hprv.
  - apply ND_Hyp;
      [ apply wf_ctx_repeat_W2
      | rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | apply in_map; exact H0 ].
  - eapply ND_WeakHyp;
      [ rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map, H0; exact Hy
      | exact IHHprv ].
  - cbn [pv1_fm_to_fm]; apply ND_ImpI; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm] in IHHprv1; eapply ND_ImpE; [exact IHHprv1 | exact IHHprv2].
  - cbn [pv1_fm_to_fm]; apply ND_AndI; [exact IHHprv1 | exact IHHprv2].
  - cbn [pv1_fm_to_fm] in IHHprv; eapply ND_AndE1; exact IHHprv.
  - cbn [pv1_fm_to_fm] in IHHprv; eapply ND_AndE2; exact IHHprv.
  - cbn [pv1_fm_to_fm]; apply ND_OrI1; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm]; apply ND_OrI2; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm] in IHHprv1; eapply ND_OrE; [exact IHHprv1 | exact IHHprv2 | exact IHHprv3].
  - cbn [pv1_fm_to_fm] in IHHprv; apply ND_BotE; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - (* PV1_DNE via ND_LEM *)
    destruct (si2_pv_nd_wf _ _ _ _ Hprv) as [HD0 _]; inversion HD0 as [| ? ? _ HD]; subst.
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in HD |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, HD; exact Hy).
    pose proof (wf_fm_pv1_fm_to_fm m Phi H) as HwP.
    eapply ND_OrE; [apply ND_LEM; [reflexivity | exact HD' | exact HwP] | |].
    + apply ND_Hyp; [apply wf_ctx_repeat_W2 | constructor; [exact HwP | exact HD'] | left; reflexivity].
    + apply ND_BotE; [exact HwP | exact IHHprv].
  - (* PV1_ForallI *)
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy).
    cbn [pv1_fm_to_fm]; apply ND_ForallI; [reflexivity | apply wf_ctx_repeat_W2 | exact HD' |].
    replace (map fm_shift (map pv1_fm_to_fm Delta))
      with (map pv1_fm_to_fm (map pv1_fm_shift Delta)); [exact IHHprv |].
    rewrite !map_map; apply map_ext_in; intros A HA.
    rewrite Forall_forall in H; pose proof (H A HA) as HwA.
    symmetry; exact (fm_ren_pv1_fm_to_fm m (S m) A S HwA (fun i Hi => ltac:(lia))).
  - (* PV1_ForallE *)
    destruct (si2_pv_nd_wf _ _ _ _ Hprv) as [_ HwF]; inversion HwF as [| | | | | ? ? HwPhi |]; subst.
    cbn [pv1_fm_to_fm] in IHHprv.
    rewrite <- (fm_subst0_pv1_fm_to_fm m u Phi HwPhi H).
    exact (ND_ForallE _ _ _ _ TyW2 _ (pv_tm_to_tm u) (has_type_pv_tm_to_tm m u H) IHHprv).
  - (* PV1_ExistsI *)
    cbn [pv1_fm_to_fm]; apply ND_ExistsI with (t := pv_tm_to_tm u);
      [ exact (wf_fm_pv1_fm_to_fm (S m) Phi H)
      | exact (has_type_pv_tm_to_tm m u H0)
      | rewrite (fm_subst0_pv1_fm_to_fm m u Phi H H0); exact IHHprv ].
  - (* PV1_ExistsE *)
    destruct (si2_pv_nd_wf _ _ _ _ Hprv1) as [HD _].
    cbn [pv1_fm_to_fm] in IHHprv1; cbn [map] in IHHprv2.
    eapply ND_ExistsE; [exact (wf_fm_pv1_fm_to_fm m Psi H) | exact IHHprv1 |].
    unfold fm_shift at 2; rewrite (fm_ren_pv1_fm_to_fm m (S m) Psi S H (fun i Hi => ltac:(lia))).
    replace (map fm_shift (map pv1_fm_to_fm Delta))
      with (map pv1_fm_to_fm (map pv1_fm_shift Delta)); [exact IHHprv2 |].
    rewrite !map_map; apply map_ext_in; intros A HA.
    rewrite Forall_forall in HD; pose proof (HD A HA) as HwA.
    symmetry; exact (fm_ren_pv1_fm_to_fm m (S m) A S HwA (fun i Hi => ltac:(lia))).
  - (* PV1_EqI *)
    cbn [pv1_fm_to_fm]; apply ND_EqI;
      [ rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | exact (has_type_pv_tm_to_tm m s H0) ].
  - (* PV1_EqE *)
    destruct (si2_pv_nd_wf _ _ _ _ Hprv1) as [_ Heq]; inversion Heq as [| ? ? ? Hs Ht | | | | |]; subst.
    cbn [pv1_fm_to_fm] in IHHprv1.
    rewrite <- (fm_subst0_pv1_fm_to_fm m t Phi H Ht).
    eapply ND_EqE with (s := pv_tm_to_tm s);
      [ exact (wf_fm_pv1_fm_to_fm (S m) Phi H)
      | exact IHHprv1
      | rewrite (fm_subst0_pv1_fm_to_fm m s Phi H Hs); exact IHHprv2 ].
  - (* SI2_Eq *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_Eq; assumption.
  - (* SI2_NonTriv *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_NonTriv; assumption.
  - (* SI2_OpenInd *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_OpenInd; assumption.
  - (* SI2_PIND *)
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy).
    destruct (proj1 pv_PH_b_to_PH_Prec i Phi H1 (S m) H0) as [q [Hsig [Hwq Hiffq]]].
    assert (Hnil : wf_pv_tm m PVNil) by constructor.
    cbn [pv1_fm_to_fm].
    rewrite <- (fm_subst0_pv1_fm_to_fm m PVNil Phi H0 Hnil),
            <- (fm_subst0_pv1_fm_to_fm m u Phi H0 H2),
            (pv1_circ_subst_cons m false Phi H0), (pv1_circ_subst_cons m true Phi H0).
    exact (muSi2_PIND_unbounded_inst_nd i (repeat TyW2 m) _ (pv1_fm_to_fm Phi) q (pv_tm_to_tm u)
             HD' (has_type_pv_tm_to_tm m u H2) (wf_fm_pv1_fm_to_fm (S m) Phi H0) Hwq Hsig
             (ipv_to_any_nd Classical _ (muSi2_PIND_axiom_wf i) (Ax_PIND_Base i) _ _ _ Hiffq)).
Qed.

(** *** Theorem 7.10(a), Direction A for [T^i_2]. *)
Theorem ti2_pv_nd_to_muTi2_nd : forall i m Delta Phi,
  ti2_pv_nd i m Delta Phi ->
  muTi2_nd i (repeat TyW2 m) (map pv1_fm_to_fm Delta) (pv1_fm_to_fm Phi).
Proof.
  intros i m Delta Phi Hprv; unfold muTi2_nd.
  pose proof (muPV_to_any_nd _ (muTi2_axiom_wf i) (Ax_Ti2_Base i)) as HPV.
  induction Hprv.
  - apply ND_Hyp;
      [ apply wf_ctx_repeat_W2
      | rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | apply in_map; exact H0 ].
  - eapply ND_WeakHyp;
      [ rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply in_map, H0; exact Hy
      | exact IHHprv ].
  - cbn [pv1_fm_to_fm]; apply ND_ImpI; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm] in IHHprv1; eapply ND_ImpE; [exact IHHprv1 | exact IHHprv2].
  - cbn [pv1_fm_to_fm]; apply ND_AndI; [exact IHHprv1 | exact IHHprv2].
  - cbn [pv1_fm_to_fm] in IHHprv; eapply ND_AndE1; exact IHHprv.
  - cbn [pv1_fm_to_fm] in IHHprv; eapply ND_AndE2; exact IHHprv.
  - cbn [pv1_fm_to_fm]; apply ND_OrI1; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm]; apply ND_OrI2; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - cbn [pv1_fm_to_fm] in IHHprv1; eapply ND_OrE; [exact IHHprv1 | exact IHHprv2 | exact IHHprv3].
  - cbn [pv1_fm_to_fm] in IHHprv; apply ND_BotE; [apply wf_fm_pv1_fm_to_fm; exact H | exact IHHprv].
  - (* PV1_DNE via ND_LEM *)
    destruct (ti2_pv_nd_wf _ _ _ _ Hprv) as [HD0 _]; inversion HD0 as [| ? ? _ HD]; subst.
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in HD |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, HD; exact Hy).
    pose proof (wf_fm_pv1_fm_to_fm m Phi H) as HwP.
    eapply ND_OrE; [apply ND_LEM; [reflexivity | exact HD' | exact HwP] | |].
    + apply ND_Hyp; [apply wf_ctx_repeat_W2 | constructor; [exact HwP | exact HD'] | left; reflexivity].
    + apply ND_BotE; [exact HwP | exact IHHprv].
  - (* PV1_ForallI *)
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy).
    cbn [pv1_fm_to_fm]; apply ND_ForallI; [reflexivity | apply wf_ctx_repeat_W2 | exact HD' |].
    replace (map fm_shift (map pv1_fm_to_fm Delta))
      with (map pv1_fm_to_fm (map pv1_fm_shift Delta)); [exact IHHprv |].
    rewrite !map_map; apply map_ext_in; intros A HA.
    rewrite Forall_forall in H; pose proof (H A HA) as HwA.
    symmetry; exact (fm_ren_pv1_fm_to_fm m (S m) A S HwA (fun i Hi => ltac:(lia))).
  - (* PV1_ForallE *)
    destruct (ti2_pv_nd_wf _ _ _ _ Hprv) as [_ HwF]; inversion HwF as [| | | | | ? ? HwPhi |]; subst.
    cbn [pv1_fm_to_fm] in IHHprv.
    rewrite <- (fm_subst0_pv1_fm_to_fm m u Phi HwPhi H).
    exact (ND_ForallE _ _ _ _ TyW2 _ (pv_tm_to_tm u) (has_type_pv_tm_to_tm m u H) IHHprv).
  - (* PV1_ExistsI *)
    cbn [pv1_fm_to_fm]; apply ND_ExistsI with (t := pv_tm_to_tm u);
      [ exact (wf_fm_pv1_fm_to_fm (S m) Phi H)
      | exact (has_type_pv_tm_to_tm m u H0)
      | rewrite (fm_subst0_pv1_fm_to_fm m u Phi H H0); exact IHHprv ].
  - (* PV1_ExistsE *)
    destruct (ti2_pv_nd_wf _ _ _ _ Hprv1) as [HD _].
    cbn [pv1_fm_to_fm] in IHHprv1; cbn [map] in IHHprv2.
    eapply ND_ExistsE; [exact (wf_fm_pv1_fm_to_fm m Psi H) | exact IHHprv1 |].
    unfold fm_shift at 2; rewrite (fm_ren_pv1_fm_to_fm m (S m) Psi S H (fun i Hi => ltac:(lia))).
    replace (map fm_shift (map pv1_fm_to_fm Delta))
      with (map pv1_fm_to_fm (map pv1_fm_shift Delta)); [exact IHHprv2 |].
    rewrite !map_map; apply map_ext_in; intros A HA.
    rewrite Forall_forall in HD; pose proof (HD A HA) as HwA.
    symmetry; exact (fm_ren_pv1_fm_to_fm m (S m) A S HwA (fun i Hi => ltac:(lia))).
  - (* PV1_EqI *)
    cbn [pv1_fm_to_fm]; apply ND_EqI;
      [ rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy
      | exact (has_type_pv_tm_to_tm m s H0) ].
  - (* PV1_EqE *)
    destruct (ti2_pv_nd_wf _ _ _ _ Hprv1) as [_ Heq]; inversion Heq as [| ? ? ? Hs Ht | | | | |]; subst.
    cbn [pv1_fm_to_fm] in IHHprv1.
    rewrite <- (fm_subst0_pv1_fm_to_fm m t Phi H Ht).
    eapply ND_EqE with (s := pv_tm_to_tm s);
      [ exact (wf_fm_pv1_fm_to_fm (S m) Phi H)
      | exact IHHprv1
      | rewrite (fm_subst0_pv1_fm_to_fm m s Phi H Hs); exact IHHprv2 ].
  - (* TI2_Eq *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_Eq; assumption.
  - (* TI2_NonTriv *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_NonTriv; assumption.
  - (* TI2_OpenInd *) apply HPV, pv1_nd_to_muPV_nd; apply PV1_OpenInd; assumption.
  - (* TI2_IND *)
    assert (HD' : Forall (wf_fm (repeat TyW2 m)) (map pv1_fm_to_fm Delta))
      by (rewrite Forall_forall in H |- *; intros x Hx; apply in_map_iff in Hx as [y [<- Hy]]; apply wf_fm_pv1_fm_to_fm, H; exact Hy).
    destruct (proj1 pv_PH_b_to_PH_Prec i Phi H1 (S m) H0) as [q [Hsig [Hwq Hiffq]]].
    assert (Hnil : wf_pv_tm m PVNil) by constructor.
    pose proof (wf_fm_pv1_fm_to_fm (S m) _ (wf_pv1_PVLt_var0_shift m u H2)) as HwL.
    cbn [pv1_fm_to_fm].
    rewrite <- (fm_subst0_pv1_fm_to_fm m PVNil Phi H0 Hnil),
            <- (fm_subst0_pv1_fm_to_fm m u Phi H0 H2),
            (pv1_circ_subst_succ m Phi H0).
    exact (muTi2_unbounded_ind_inst_nd i (repeat TyW2 m) _ (pv1_fm_to_fm Phi) q (pv_tm_to_tm u) _
             HD' (has_type_pv_tm_to_tm m u H2) (wf_fm_pv1_fm_to_fm (S m) Phi H0) Hwq HwL Hsig
             (ipv_to_any_nd Classical _ (muTi2_axiom_wf i) (Ax_Ti2_Base i) _ _ _ Hiffq)
             (ipv_to_any_nd Classical _ (muTi2_axiom_wf i) (Ax_Ti2_Base i) _ _ _
                (pv1_circ_PVLt_from_succ_le m u H2))).
Qed.
