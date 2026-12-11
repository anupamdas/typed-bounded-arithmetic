(** * Section 3.1-3.2 & Appendix A: Proof Systems and Standard-Model Soundness

    Mechanises:
    - Definition 3.2: Context-indexed multi-sorted Hilbert calculi
      [H^i_mu] (intuitionistic) and [H^c_mu] (classical), explicitly guarded
      for possibly empty sorts, together with general multi-variable term
      substitution [hilbert_subst] and renaming [hilbert_ren].
    - Section 3.2 & Definition 3.5: Non-logical axioms (D1)-(D5), (S1)-(S5),
      (N1)-(N2), conditional Cobham unfolding (I1), and bounded substructure
      induction (Delta^sqsubset_0-IND), defining [muIPV] and [muPV] (as well
      as the multi-sorted hierarchy theories [muS^i_2] of Definition 7.4).
    - Appendix A (Definition A.1, Figure 2, Proposition A.2): Context-indexed
      multi-sorted Natural Deduction calculi [ND^i_mu] and [ND^c_mu] and
      their exact equivalence [prop_A_2_hilbert_nd_equiv] with the Hilbert
      presentations.
    - Constructive Decidability of [Delta^sqsubset_0] in the standard model [M]
      ([Delta0_sat_dec]), Tarski semantic soundness of [muIPV], [muPV], and
      [muS^i_2], empty-sort soundness sanity checks, and consistency
      ([~ muPV_prv [] FmBot], [~ muSi2_prv i [] FmBot]). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas.

(** ** Logic Mode: Intuitionistic vs. Classical *)

Inductive mode : Type :=
| Intuitionistic : mode
| Classical      : mode.

(** ** Context-Indexed Multi-Sorted Hilbert Calculi (Definition 3.2) *)

Inductive hilbert_prv (m : mode) (Ax : ctx -> fm -> Prop) : ctx -> fm -> Prop :=
| H_Ax : forall G phi,
    Ax G phi ->
    hilbert_prv m Ax G phi
(* Heyting propositional axiom schemas *)
| H_Top : forall G,
    wf_ctx G = true ->
    hilbert_prv m Ax G FmTop
| H_BotE : forall G phi,
    wf_fm G phi ->
    hilbert_prv m Ax G (FmImp FmBot phi)
| H_K : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp phi (FmImp psi phi))
| H_S : forall G phi psi chi,
    wf_fm G phi ->
    wf_fm G psi ->
    wf_fm G chi ->
    hilbert_prv m Ax G
      (FmImp (FmImp phi (FmImp psi chi))
             (FmImp (FmImp phi psi) (FmImp phi chi)))
| H_AndI : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp phi (FmImp psi (FmAnd phi psi)))
| H_AndE1 : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp (FmAnd phi psi) phi)
| H_AndE2 : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp (FmAnd phi psi) psi)
| H_OrI1 : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp phi (FmOr phi psi))
| H_OrI2 : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    hilbert_prv m Ax G (FmImp psi (FmOr phi psi))
| H_OrE : forall G phi psi chi,
    wf_fm G phi ->
    wf_fm G psi ->
    wf_fm G chi ->
    hilbert_prv m Ax G
      (FmImp (FmImp phi chi)
             (FmImp (FmImp psi chi)
                    (FmImp (FmOr phi psi) chi)))
| H_LEM : forall G phi,
    m = Classical ->
    wf_fm G phi ->
    hilbert_prv m Ax G (FmOr phi (FmNot phi))
(* Gamma-guarded quantifier axioms (safe for uninhabited sorts) *)
| H_ForallElim : forall G sigma phi t,
    wf_fm (sigma :: G) phi ->
    has_type G t sigma ->
    hilbert_prv m Ax G (FmImp (FmForall sigma phi) (fm_subst0 t phi))
| H_ExistsIntro : forall G sigma phi t,
    wf_fm (sigma :: G) phi ->
    has_type G t sigma ->
    hilbert_prv m Ax G (FmImp (fm_subst0 t phi) (FmExists sigma phi))
(* Multi-sorted equality axioms *)
| H_EqRefl : forall G sigma t,
    has_type G t sigma ->
    hilbert_prv m Ax G (FmEq sigma t t)
| H_EqRepl : forall G sigma s t phi,
    has_type G s sigma ->
    has_type G t sigma ->
    wf_fm (sigma :: G) phi ->
    hilbert_prv m Ax G
      (FmImp (FmEq sigma s t) (FmImp (fm_subst0 s phi) (fm_subst0 t phi)))
(* Inference rules *)
| H_Weak : forall G rho phi,
    is_closed rho = true ->
    hilbert_prv m Ax G phi ->
    hilbert_prv m Ax (rho :: G) (fm_shift phi)
| H_MP : forall G phi psi,
    hilbert_prv m Ax G phi ->
    hilbert_prv m Ax G (FmImp phi psi) ->
    hilbert_prv m Ax G psi
| H_ForallGen : forall G sigma psi phi,
    is_closed sigma = true ->
    wf_fm G psi ->
    hilbert_prv m Ax (sigma :: G) (FmImp (fm_shift psi) phi) ->
    hilbert_prv m Ax G (FmImp psi (FmForall sigma phi))
| H_ExistsElim : forall G sigma phi psi,
    is_closed sigma = true ->
    wf_fm G psi ->
    hilbert_prv m Ax (sigma :: G) (FmImp phi (fm_shift psi)) ->
    hilbert_prv m Ax G (FmImp (FmExists sigma phi) psi).

(** *** Well-Formedness of Hilbert Derivations *)

Lemma hilbert_wf : forall m Ax G phi,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  hilbert_prv m Ax G phi ->
  wf_fm G phi.
Proof.
  intros m Ax G phi HAx Hprv.
  induction Hprv.
  - apply HAx; exact H.
  - apply WF_Top; exact H.
  - apply WF_Imp; [apply WF_Bot, (wf_fm_wf_ctx _ _ H) | exact H].
  - apply WF_Imp; [exact H | apply WF_Imp; auto].
  - apply WF_Imp.
    + apply WF_Imp; [exact H | apply WF_Imp; auto].
    + apply WF_Imp; apply WF_Imp; auto.
  - apply WF_Imp; [exact H | apply WF_Imp; [exact H0 | apply WF_And; auto]].
  - apply WF_Imp; [apply WF_And; auto | exact H].
  - apply WF_Imp; [apply WF_And; auto | exact H0].
  - apply WF_Imp; [exact H | apply WF_Or; auto].
  - apply WF_Imp; [exact H0 | apply WF_Or; auto].
  - apply WF_Imp; [apply WF_Imp; auto |].
    apply WF_Imp; [apply WF_Imp; auto | apply WF_Imp; [apply WF_Or; auto | exact H1]].
  - apply WF_Or; [exact H0 | apply wf_fm_Not; exact H0].
  - pose proof (has_type_closed _ _ _ H0) as Hsig.
    apply WF_Imp; [apply WF_Forall; auto | eapply wf_fm_subst0; eauto].
  - pose proof (has_type_closed _ _ _ H0) as Hsig.
    apply WF_Imp; [eapply wf_fm_subst0; eauto | apply WF_Exists; auto].
  - apply WF_Eq; auto.
  - apply WF_Imp; [apply WF_Eq; auto |].
    apply WF_Imp; eapply wf_fm_subst0; eauto.
  - apply wf_fm_weaken; auto.
  - inversion IHHprv2; subst; assumption.
  - inversion IHHprv; subst.
    apply WF_Imp; [exact H0 | apply WF_Forall; auto].
  - inversion IHHprv; subst.
    apply WF_Imp; [apply WF_Exists; auto | exact H0].
Qed.

Lemma hilbert_ax_mono : forall m (Ax1 Ax2 : ctx -> fm -> Prop) G phi,
  (forall G0 psi, Ax1 G0 psi -> Ax2 G0 psi) ->
  hilbert_prv m Ax1 G phi ->
  hilbert_prv m Ax2 G phi.
Proof.
  intros m Ax1 Ax2 G phi Hsub Hprv.
  induction Hprv.
  - apply H_Ax, Hsub; assumption.
  - apply H_Top; assumption.
  - apply H_BotE; assumption.
  - apply H_K; assumption.
  - apply H_S; assumption.
  - apply H_AndI; assumption.
  - apply H_AndE1; assumption.
  - apply H_AndE2; assumption.
  - apply H_OrI1; assumption.
  - apply H_OrI2; assumption.
  - apply H_OrE; assumption.
  - apply H_LEM; assumption.
  - apply H_ForallElim; assumption.
  - apply H_ExistsIntro with (t := t); assumption.
  - apply H_EqRefl; assumption.
  - apply H_EqRepl; assumption.
  - apply H_Weak; assumption.
  - apply H_MP with (phi := phi); assumption.
  - apply H_ForallGen; assumption.
  - apply H_ExistsElim; assumption.
Qed.

Lemma hilbert_mode_mono : forall (Ax1 Ax2 : ctx -> fm -> Prop) G phi m,
  (forall G0 psi, Ax1 G0 psi -> Ax2 G0 psi) ->
  hilbert_prv Intuitionistic Ax1 G phi ->
  hilbert_prv m Ax2 G phi.
Proof.
  intros Ax1 Ax2 G phi m Hsub Hprv.
  remember Intuitionistic as m0 eqn:Em.
  induction Hprv; subst; try discriminate.
  - apply H_Ax, Hsub; assumption.
  - apply H_Top; assumption.
  - apply H_BotE; assumption.
  - apply H_K; assumption.
  - apply H_S; assumption.
  - apply H_AndI; assumption.
  - apply H_AndE1; assumption.
  - apply H_AndE2; assumption.
  - apply H_OrI1; assumption.
  - apply H_OrI2; assumption.
  - apply H_OrE; assumption.
  - apply H_ForallElim; assumption.
  - apply H_ExistsIntro with (t := t); assumption.
  - apply H_EqRefl; assumption.
  - apply H_EqRepl; assumption.
  - apply H_Weak; auto.
  - apply H_MP with (phi := phi); auto.
  - apply H_ForallGen; auto.
  - apply H_ExistsElim; auto.
Qed.

Lemma wf_fm_and_inv : forall G a b,
  wf_fm G (FmAnd a b) -> wf_fm G a /\ wf_fm G b.
Proof.
  intros G a b H; inversion H; subst; auto.
Qed.

Lemma wf_fm_or_inv : forall G a b,
  wf_fm G (FmOr a b) -> wf_fm G a /\ wf_fm G b.
Proof.
  intros G a b H; inversion H; subst; auto.
Qed.

Lemma wf_fm_imp_inv : forall G a b,
  wf_fm G (FmImp a b) -> wf_fm G a /\ wf_fm G b.
Proof.
  intros G a b H; inversion H; subst; auto.
Qed.

Lemma wf_fm_exists_inv : forall G sigma phi,
  wf_fm G (FmExists sigma phi) -> is_closed sigma = true /\ wf_fm (sigma :: G) phi.
Proof.
  intros G sigma phi H; inversion H; subst; auto.
Qed.

(** *** Basic Propositional Combinators and Multi-Variable Substitution *)

Section HilbertCombinators.
  Variable m : mode.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.

  Lemma h_wf : forall G phi, hilbert_prv m Ax G phi -> wf_fm G phi.
  Proof.
    intros G phi H; eapply hilbert_wf; eauto.
  Qed.

  Lemma h_imp_id : forall G phi,
    wf_fm G phi ->
    hilbert_prv m Ax G (FmImp phi phi).
  Proof.
    intros G phi Hphi.
    eapply H_MP.
    - apply (H_K m Ax G phi phi); auto.
    - eapply H_MP.
      + apply (H_K m Ax G phi (FmImp phi phi)); [exact Hphi | apply WF_Imp; auto].
      + apply (H_S m Ax G phi (FmImp phi phi) phi); [exact Hphi | apply WF_Imp; auto | exact Hphi].
  Qed.

  Lemma h_const : forall G psi phi,
    wf_fm G psi ->
    hilbert_prv m Ax G phi ->
    hilbert_prv m Ax G (FmImp psi phi).
  Proof.
    intros G psi phi Hpsi Hphi.
    pose proof (h_wf _ _ Hphi) as Hwphi.
    eapply H_MP; [exact Hphi | apply H_K; auto].
  Qed.

  Lemma h_imp_trans : forall G a b c,
    hilbert_prv m Ax G (FmImp a b) ->
    hilbert_prv m Ax G (FmImp b c) ->
    hilbert_prv m Ax G (FmImp a c).
  Proof.
    intros G a b c Hab Hbc.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hab)) as [Hwa Hwb].
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hbc)) as [_ Hwc].
    eapply H_MP; [exact Hab |].
    eapply H_MP; [apply h_const; [exact Hwa | exact Hbc] |].
    apply H_S; auto.
  Qed.

  Lemma h_mp2 : forall G d a b,
    hilbert_prv m Ax G (FmImp d a) ->
    hilbert_prv m Ax G (FmImp d (FmImp a b)) ->
    hilbert_prv m Ax G (FmImp d b).
  Proof.
    intros G d a b Hda Hdab.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hda)) as [Hwd Hwa].
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hdab)) as [_ Hwab].
    destruct (wf_fm_imp_inv _ _ _ Hwab) as [_ Hwb].
    eapply H_MP; [exact Hda |].
    eapply H_MP; [exact Hdab |].
    apply H_S; auto.
  Qed.

  Lemma h_and_intro : forall G d a b,
    hilbert_prv m Ax G (FmImp d a) ->
    hilbert_prv m Ax G (FmImp d b) ->
    hilbert_prv m Ax G (FmImp d (FmAnd a b)).
  Proof.
    intros G d a b Hda Hdb.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hda)) as [Hwd Hwa].
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hdb)) as [_ Hwb].
    eapply h_mp2; [exact Hdb |].
    eapply h_imp_trans; [exact Hda |].
    apply H_AndI; auto.
  Qed.

  Lemma h_curry_swap : forall G a d b,
    hilbert_prv m Ax G (FmImp (FmAnd a d) b) ->
    hilbert_prv m Ax G (FmImp d (FmImp a b)).
  Proof.
    intros G a d b Hadb.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hadb)) as [Hwad Hwb].
    destruct (wf_fm_and_inv _ _ _ Hwad) as [Hwa Hwd].
    assert (Hdaad : hilbert_prv m Ax G (FmImp d (FmImp a (FmAnd a d)))).
    { eapply h_imp_trans; [apply (H_K m Ax G d a Hwd Hwa) |].
      eapply H_MP;
        [ apply (H_AndI m Ax G a d Hwa Hwd)
        | apply (H_S m Ax G a d (FmAnd a d) Hwa Hwd (WF_And G a d Hwa Hwd)) ]. }
    eapply H_MP; [exact Hdaad |].
    eapply H_MP.
    - apply h_const; [exact Hwd |].
      eapply H_MP.
      + apply h_const; [exact Hwa | exact Hadb].
      + apply H_S; [exact Hwa | apply WF_And; auto | exact Hwb].
    - apply H_S;
        [ exact Hwd
        | apply WF_Imp; [exact Hwa | apply WF_And; auto]
        | apply WF_Imp; auto ].
  Qed.

  Lemma h_curry : forall G a d b,
    hilbert_prv m Ax G (FmImp (FmAnd a d) b) ->
    hilbert_prv m Ax G (FmImp a (FmImp d b)).
  Proof.
    intros G a d b Hadb.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hadb)) as [Hwad Hwb].
    destruct (wf_fm_and_inv _ _ _ Hwad) as [Hwa Hwd].
    assert (Haad : hilbert_prv m Ax G (FmImp a (FmImp d (FmAnd a d))))
      by (apply H_AndI; auto).
    eapply H_MP; [exact Haad |].
    eapply H_MP.
    - apply h_const; [exact Hwa |].
      eapply H_MP.
      + apply h_const; [exact Hwd | exact Hadb].
      + apply H_S; [exact Hwd | apply WF_And; auto | exact Hwb].
    - apply H_S;
        [ exact Hwa
        | apply WF_Imp; [exact Hwd | apply WF_And; auto]
        | apply WF_Imp; auto ].
  Qed.

  Lemma h_uncurry_swap : forall G a d b,
    hilbert_prv m Ax G (FmImp d (FmImp a b)) ->
    hilbert_prv m Ax G (FmImp (FmAnd a d) b).
  Proof.
    intros G a d b Hdab.
    destruct (wf_fm_imp_inv _ _ _ (h_wf _ _ Hdab)) as [Hwd Hwab].
    destruct (wf_fm_imp_inv _ _ _ Hwab) as [Hwa Hwb].
    eapply h_mp2.
    - apply H_AndE1; auto.
    - eapply h_imp_trans; [apply H_AndE2; auto | exact Hdab].
  Qed.

  Lemma hilbert_forall_intro : forall G sigma phi,
    is_closed sigma = true ->
    hilbert_prv m Ax (sigma :: G) phi ->
    hilbert_prv m Ax G (FmForall sigma phi).
  Proof.
    intros G sigma phi Hsig Hphi.
    pose proof (h_wf _ _ Hphi) as Hwphi.
    pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx'.
    unfold wf_ctx in *; simpl in Hctx'.
    apply andb_true_iff in Hctx' as [_ Hctx].
    eapply H_MP; [apply H_Top; exact Hctx |].
    apply H_ForallGen; [exact Hsig | apply WF_Top; exact Hctx |].
    apply h_const; [apply WF_Top; unfold wf_ctx in *; simpl; rewrite Hsig, Hctx; reflexivity | exact Hphi].
  Qed.

  (** Single-variable term substitution (Definition 3.2, line 464) *)
  Lemma hilbert_subst0 : forall G sigma phi t,
    hilbert_prv m Ax (sigma :: G) phi ->
    has_type G t sigma ->
    hilbert_prv m Ax G (fm_subst0 t phi).
  Proof.
    intros G sigma phi t Hphi Ht.
    pose proof (has_type_closed _ _ _ Ht) as Hsig.
    pose proof (h_wf _ _ Hphi) as Hwphi.
    eapply H_MP.
    - apply hilbert_forall_intro; [exact Hsig | exact Hphi].
    - apply H_ForallElim; [exact Hwphi | exact Ht].
  Qed.

  Lemma tm_subst_ext_wf_mut :
    (forall G t s,
      has_type G t s ->
      forall sub1 sub2,
        (forall x a, nth_error G x = Some a -> sub1 x = sub2 x) ->
        tm_subst sub1 t = tm_subst sub2 t) /\
    (forall G alphas betas bs,
      has_type_branches G alphas betas bs ->
      forall sub1 sub2,
        (forall x a, nth_error G x = Some a -> sub1 x = sub2 x) ->
        map (tm_subst (up_tm sub1)) bs = map (tm_subst (up_tm sub2)) bs).
  Proof.
    apply has_type_comb.
    - intros G x s _ Hnth sub1 sub2 Hext; simpl; eapply Hext; exact Hnth.
    - intros G s r _ _ IHr sub1 sub2 Hext; simpl; f_equal; apply IHr; auto.
    - intros G _ sub1 sub2 _; reflexivity.
    - intros G s t sigma tau _ IHs _ IHt sub1 sub2 Hext; simpl; f_equal; auto.
    - intros G r sigma tau _ IHr sub1 sub2 Hext; simpl; f_equal; apply IHr; auto.
    - intros G r sigma tau _ IHr sub1 sub2 Hext; simpl; f_equal; apply IHr; auto.
    - intros G sigma tau s _ _ IHs sub1 sub2 Hext; simpl; f_equal; apply IHs; auto.
    - intros G sigma tau t _ _ IHt sub1 sub2 Hext; simpl; f_equal; apply IHt; auto.
    - intros G r u v sigma tau rho _ IHr _ IHu _ IHv sub1 sub2 Hext; simpl; f_equal; auto.
      + apply IHu; intros [|x] a Hnth; simpl in *; [reflexivity | f_equal; eapply Hext; exact Hnth].
      + apply IHv; intros [|x] a Hnth; simpl in *; [reflexivity | f_equal; eapply Hext; exact Hnth].
    - intros G F t _ _ IHt sub1 sub2 Hext; simpl; f_equal; apply IHt; auto.
    - intros G F u _ IHu sub1 sub2 Hext; simpl; f_equal; apply IHu; auto.
    - intros G F alphas betas v bs _ _ _ _ _ _ IHv _ IHbs sub1 sub2 Hext; simpl; f_equal; auto.
    - intros G t sigma _ IHt sub1 sub2 Hext; simpl; f_equal; apply IHt; auto.
    - intros G m0 n _ IHm _ IHn sub1 sub2 Hext; simpl; f_equal; auto.
    - intros G m0 n _ IHm _ IHn sub1 sub2 Hext; simpl; f_equal; auto.
    - intros G F sigma tau u t b _ _ IHu _ IHt _ IHb sub1 sub2 Hext; simpl; f_equal; auto.
      apply IHt; intros [|x] a Hnth; simpl in *; [reflexivity | f_equal; eapply Hext; exact Hnth].
    - intros G sub1 sub2 _; reflexivity.
    - intros G a b s alphas betas bs _ IHs _ IHbs sub1 sub2 Hext; simpl; f_equal; auto.
      apply IHs; intros [|x] a0 Hnth; simpl in *; [reflexivity | f_equal; eapply Hext; exact Hnth].
  Qed.

  Lemma fm_subst_ext_wf : forall G phi sub1 sub2,
    wf_fm G phi ->
    (forall x a, nth_error G x = Some a -> sub1 x = sub2 x) ->
    fm_subst sub1 phi = fm_subst sub2 phi.
  Proof.
    intros G phi sub1 sub2 Hwf; revert sub1 sub2.
    induction Hwf; intros sub1 sub2 Hext; simpl; auto.
    - f_equal; eapply (proj1 tm_subst_ext_wf_mut); eauto.
    - f_equal; eapply (proj1 tm_subst_ext_wf_mut); eauto.
    - f_equal; [apply IHHwf1 | apply IHHwf2]; auto.
    - f_equal; [apply IHHwf1 | apply IHHwf2]; auto.
    - f_equal; [apply IHHwf1 | apply IHHwf2]; auto.
    - f_equal; apply IHHwf; intros [|x] a Hnth; simpl in *;
        [reflexivity | f_equal; eapply Hext; exact Hnth].
    - f_equal; apply IHHwf; intros [|x] a Hnth; simpl in *;
        [reflexivity | f_equal; eapply Hext; exact Hnth].
  Qed.

  Lemma fm_ren_as_subst : forall phi xi,
    fm_ren xi phi = fm_subst (fun x => TmVar (xi x)) phi.
  Proof.
    intros phi xi.
    transitivity (fm_subst TmVar (fm_ren xi phi));
      [symmetry; apply fm_subst_id | apply fm_subst_ren].
  Qed.

  Lemma hilbert_weaken_nil : forall G2 phi,
    wf_ctx G2 = true ->
    hilbert_prv m Ax [] phi ->
    hilbert_prv m Ax G2 (fm_ren (fun x => length G2 + x) phi).
  Proof.
    induction G2 as [|rho G2' IH]; intros phi Hctx Hprv; simpl.
    - rewrite fm_ren_id; exact Hprv.
    - unfold wf_ctx in *; simpl in Hctx.
      apply andb_true_iff in Hctx as [Hrho Hctx'].
      pose proof (H_Weak m Ax G2' rho _ Hrho (IH phi Hctx' Hprv)) as Hw.
      unfold fm_shift in Hw; rewrite fm_ren_comp in Hw; exact Hw.
  Qed.

  (** General multi-variable term substitution in [hilbert_prv] *)
  Theorem hilbert_subst : forall G1 G2 sub phi,
    hilbert_prv m Ax G1 phi ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
    hilbert_prv m Ax G2 (fm_subst sub phi).
  Proof.
    induction G1 as [|sigma G1' IH]; intros G2 sub phi Hprv Hctx2 Hsub.
    - pose proof (h_wf _ _ Hprv) as Hwphi.
      pose proof (hilbert_weaken_nil G2 phi Hctx2 Hprv) as Hwk.
      rewrite fm_ren_as_subst in Hwk.
      assert (Heq : fm_subst (fun x => TmVar (length G2 + x)) phi = fm_subst sub phi).
      { apply (fm_subst_ext_wf [] phi _ _ Hwphi).
        intros [|x] a Hnth; simpl in Hnth; discriminate. }
      rewrite <- Heq; exact Hwk.
    - pose proof (h_wf _ _ Hprv) as Hwphi.
      pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx1.
      unfold wf_ctx in *; simpl in Hctx1.
      apply andb_true_iff in Hctx1 as [Hsig _].
      pose proof (hilbert_forall_intro G1' sigma phi Hsig Hprv) as Hfa.
      assert (Hsub' : forall x a, nth_error G1' x = Some a -> has_type G2 (sub (S x)) a)
        by (intros x a Hnth; apply (Hsub (S x) a Hnth)).
      pose proof (IH G2 (fun x => sub (S x)) (FmForall sigma phi) Hfa Hctx2 Hsub') as Hfa_sub.
      simpl in Hfa_sub.
      pose proof (h_wf _ _ Hfa_sub) as Hwfa_sub.
      inversion Hwfa_sub as [| | | | | | | G0 sig0 body0 _ Hwbody |]; subst.
      pose proof (Hsub 0 sigma eq_refl) as Ht0.
      pose proof (H_MP m Ax G2 _ _ Hfa_sub (H_ForallElim m Ax G2 sigma _ (sub 0) Hwbody Ht0)) as Hinst.
      unfold fm_subst0 in Hinst.
      rewrite fm_subst_comp in Hinst.
      replace (fm_subst sub phi)
        with (fm_subst (fun i => tm_subst (scons (sub 0) TmVar) (up_tm (fun x => sub (S x)) i)) phi);
        [exact Hinst |].
      apply fm_subst_ext; intros [|i]; simpl; [reflexivity |].
      change (tm_subst (scons (sub 0) TmVar) (tm_shift (sub (S i))))
        with (tm_subst0 (sub 0) (tm_shift (sub (S i)))).
      apply tm_subst0_shift.
  Qed.

  (** General multi-variable renaming (permutation, contraction, weakening) *)
  Corollary hilbert_ren : forall G1 G2 xi phi,
    hilbert_prv m Ax G1 phi ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
    hilbert_prv m Ax G2 (fm_ren xi phi).
  Proof.
    intros G1 G2 xi phi Hprv Hctx2 Hxi.
    rewrite fm_ren_as_subst.
    apply (hilbert_subst G1 G2 (fun x => TmVar (xi x)) phi Hprv Hctx2).
    intros x a Hnth; apply T_Var; [exact Hctx2 | apply Hxi; exact Hnth].
  Qed.

End HilbertCombinators.

(** ** Context-Indexed Multi-Sorted Natural Deduction (Appendix A, Figure 2) *)

Inductive nd_prv (m : mode) (Ax : ctx -> fm -> Prop) : ctx -> list fm -> fm -> Prop :=
| ND_Ax : forall G Delta phi,
    Forall (wf_fm G) Delta ->
    Ax G phi ->
    nd_prv m Ax G Delta phi
| ND_Hyp : forall G Delta phi,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    In phi Delta ->
    nd_prv m Ax G Delta phi
| ND_Weak : forall G Delta rho phi,
    is_closed rho = true ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax (rho :: G) (map fm_shift Delta) (fm_shift phi)
| ND_TopI : forall G Delta,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax G Delta FmTop
| ND_BotE : forall G Delta phi,
    wf_fm G phi ->
    nd_prv m Ax G Delta FmBot ->
    nd_prv m Ax G Delta phi
| ND_AndI : forall G Delta phi psi,
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G Delta psi ->
    nd_prv m Ax G Delta (FmAnd phi psi)
| ND_AndE1 : forall G Delta phi psi,
    nd_prv m Ax G Delta (FmAnd phi psi) ->
    nd_prv m Ax G Delta phi
| ND_AndE2 : forall G Delta phi psi,
    nd_prv m Ax G Delta (FmAnd phi psi) ->
    nd_prv m Ax G Delta psi
| ND_OrI1 : forall G Delta phi psi,
    wf_fm G psi ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G Delta (FmOr phi psi)
| ND_OrI2 : forall G Delta phi psi,
    wf_fm G phi ->
    nd_prv m Ax G Delta psi ->
    nd_prv m Ax G Delta (FmOr phi psi)
| ND_OrE : forall G Delta phi psi chi,
    nd_prv m Ax G Delta (FmOr phi psi) ->
    nd_prv m Ax G (phi :: Delta) chi ->
    nd_prv m Ax G (psi :: Delta) chi ->
    nd_prv m Ax G Delta chi
| ND_ImpI : forall G Delta phi psi,
    wf_fm G phi ->
    nd_prv m Ax G (phi :: Delta) psi ->
    nd_prv m Ax G Delta (FmImp phi psi)
| ND_ImpE : forall G Delta phi psi,
    nd_prv m Ax G Delta (FmImp phi psi) ->
    nd_prv m Ax G Delta phi ->
    nd_prv m Ax G Delta psi
| ND_ForallI : forall G Delta sigma phi,
    is_closed sigma = true ->
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax (sigma :: G) (map fm_shift Delta) phi ->
    nd_prv m Ax G Delta (FmForall sigma phi)
| ND_ForallE : forall G Delta sigma phi t,
    has_type G t sigma ->
    nd_prv m Ax G Delta (FmForall sigma phi) ->
    nd_prv m Ax G Delta (fm_subst0 t phi)
| ND_ExistsI : forall G Delta sigma phi t,
    wf_fm (sigma :: G) phi ->
    has_type G t sigma ->
    nd_prv m Ax G Delta (fm_subst0 t phi) ->
    nd_prv m Ax G Delta (FmExists sigma phi)
| ND_ExistsE : forall G Delta sigma phi psi,
    wf_fm G psi ->
    nd_prv m Ax G Delta (FmExists sigma phi) ->
    nd_prv m Ax (sigma :: G) (phi :: map fm_shift Delta) (fm_shift psi) ->
    nd_prv m Ax G Delta psi
| ND_EqI : forall G Delta sigma t,
    Forall (wf_fm G) Delta ->
    has_type G t sigma ->
    nd_prv m Ax G Delta (FmEq sigma t t)
| ND_EqE : forall G Delta sigma s t phi,
    wf_fm (sigma :: G) phi ->
    nd_prv m Ax G Delta (FmEq sigma s t) ->
    nd_prv m Ax G Delta (fm_subst0 s phi) ->
    nd_prv m Ax G Delta (fm_subst0 t phi)
| ND_LEM : forall G Delta phi,
    m = Classical ->
    Forall (wf_fm G) Delta ->
    wf_fm G phi ->
    nd_prv m Ax G Delta (FmOr phi (FmNot phi))
| ND_WeakHyp : forall G Delta1 Delta2 phi,
    Forall (wf_fm G) Delta2 ->
    (forall psi, In psi Delta1 -> In psi Delta2) ->
    nd_prv m Ax G Delta1 phi ->
    nd_prv m Ax G Delta2 phi.

(** *** Well-Formedness and Structural Properties of Natural Deduction *)

Lemma Forall_map_fm_shift : forall G rho Delta,
  is_closed rho = true ->
  Forall (wf_fm G) Delta ->
  Forall (wf_fm (rho :: G)) (map fm_shift Delta).
Proof.
  intros G rho Delta Hrho H; induction H; simpl; constructor; auto.
  apply wf_fm_weaken; auto.
Qed.

Lemma nd_wf : forall m Ax G Delta phi,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  nd_prv m Ax G Delta phi ->
  wf_ctx G = true /\ Forall (wf_fm G) Delta /\ wf_fm G phi.
Proof.
  intros m Ax G Delta phi HAx Hprv.
  induction Hprv.
  - pose proof (HAx _ _ H0) as Hwphi.
    repeat split; [eapply wf_fm_wf_ctx; exact Hwphi | exact H | exact Hwphi].
  - repeat split; auto.
    rewrite Forall_forall in H0; apply H0; exact H1.
  - destruct IHHprv as [Hctx [HDel Hwphi]].
    repeat split.
    + unfold wf_ctx in *; simpl; rewrite H, Hctx; reflexivity.
    + apply Forall_map_fm_shift; auto.
    + apply wf_fm_weaken; auto.
  - repeat split; auto; apply WF_Top; exact H.
  - destruct IHHprv as [Hctx [HDel _]]; repeat split; auto.
  - destruct IHHprv1 as [Hctx [HDel H1]], IHHprv2 as [_ [_ H2]].
    repeat split; auto; apply WF_And; auto.
  - destruct IHHprv as [Hctx [HDel H12]]; inversion H12; subst; auto.
  - destruct IHHprv as [Hctx [HDel H12]]; inversion H12; subst; auto.
  - destruct IHHprv as [Hctx [HDel H1]]; repeat split; auto; apply WF_Or; auto.
  - destruct IHHprv as [Hctx [HDel H2]]; repeat split; auto; apply WF_Or; auto.
  - destruct IHHprv1 as [Hctx [HDel _]], IHHprv2 as [_ [_ Hchi]].
    repeat split; auto.
  - destruct IHHprv as [Hctx [HDel Hpsi]]; inversion HDel; subst.
    repeat split; auto; apply WF_Imp; auto.
  - destruct IHHprv1 as [Hctx [HDel Himp]]; inversion Himp; subst; auto.
  - destruct IHHprv as [_ [_ Hwphi]].
    repeat split; auto; apply WF_Forall; auto.
  - destruct IHHprv as [Hctx [HDel Hfa]]; inversion Hfa; subst.
    repeat split; auto; eapply wf_fm_subst0; eauto.
  - destruct IHHprv as [Hctx [HDel _]].
    pose proof (has_type_closed _ _ _ H0) as Hsig.
    repeat split; auto; apply WF_Exists; auto.
  - destruct IHHprv1 as [Hctx [HDel _]]; repeat split; auto.
  - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
    repeat split; auto; apply WF_Eq; auto.
  - destruct IHHprv1 as [Hctx [HDel Heq]]; inversion Heq; subst.
    repeat split; auto; eapply wf_fm_subst0; eauto.
  - pose proof (wf_fm_wf_ctx _ _ H1) as Hctx.
    repeat split; auto; apply WF_Or; [exact H1 | apply wf_fm_Not; exact H1].
  - destruct IHHprv as [Hctx [_ Hwphi]]; repeat split; auto.
Qed.

Lemma nd_weaken_hyps : forall m Ax G Delta1 phi,
  (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
  nd_prv m Ax G Delta1 phi ->
  forall Delta2,
    Forall (wf_fm G) Delta2 ->
    (forall psi, In psi Delta1 -> In psi Delta2) ->
    nd_prv m Ax G Delta2 phi.
Proof.
  intros m Ax G Delta1 phi _ Hprv Delta2 Hwf2 Hincl.
  eapply ND_WeakHyp; eauto.
Qed.

(** ** Proposition A.2: Equivalence of Hilbert and Natural Deduction Calculi *)

Section HilbertNDEquiv.
  Variable m : mode.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.

  Lemma hilbert_conj_member : forall G Delta phi,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    In phi Delta ->
    hilbert_prv m Ax G (FmImp (conj_list Delta) phi).
  Proof.
    intros G Delta phi Hctx Hwf.
    induction Hwf as [| d Delta' Hwd HwDel IH]; intros Hin; simpl in *.
    - contradiction.
    - pose proof (wf_fm_conj_list G Delta' Hctx HwDel) as HwConj.
      destruct Hin as [<- | Hin].
      + apply H_AndE1; auto.
      + eapply h_imp_trans; [exact HAx_wf | apply H_AndE2; auto | apply IH; exact Hin].
  Qed.

  Lemma hilbert_conj_incl : forall G Delta1 Delta2,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta1 ->
    Forall (wf_fm G) Delta2 ->
    (forall psi, In psi Delta1 -> In psi Delta2) ->
    hilbert_prv m Ax G (FmImp (conj_list Delta2) (conj_list Delta1)).
  Proof.
    intros G Delta1 Delta2 Hctx Hwf1 Hwf2 Hincl.
    induction Hwf1 as [| d Delta1' Hwd HwDel1 IH]; simpl.
    - apply h_const; [exact HAx_wf | apply wf_fm_conj_list; auto | apply H_Top; exact Hctx].
    - apply h_and_intro; [exact HAx_wf | |].
      + apply hilbert_conj_member; [exact Hctx | exact Hwf2 | apply Hincl; left; reflexivity].
      + apply IH; intros psi Hpsi; apply Hincl; right; exact Hpsi.
  Qed.

  Lemma nd_to_hilbert : forall G Delta phi,
    nd_prv m Ax G Delta phi ->
    hilbert_prv m Ax G (FmImp (conj_list Delta) phi).
  Proof.
    intros G Delta phi Hprv.
    induction Hprv.
    - pose proof (HAx_wf _ _ H0) as Hwphi.
      pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx.
      apply h_const; [exact HAx_wf | apply wf_fm_conj_list; auto | apply H_Ax; exact H0].
    - apply hilbert_conj_member; auto.
    - pose proof (H_Weak m Ax G rho _ H IHHprv) as Hwk.
      unfold fm_shift in Hwk at 1; simpl in Hwk.
      fold (fm_shift (conj_list Delta)) in Hwk.
      fold (fm_shift phi) in Hwk.
      rewrite fm_shift_conj_list in Hwk; exact Hwk.
    - apply h_const; [exact HAx_wf | apply wf_fm_conj_list; auto | apply H_Top; exact H].
    - eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_BotE; exact H].
    - eapply h_and_intro; [exact HAx_wf | exact IHHprv1 | exact IHHprv2].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [_ [_ Hand]]; inversion Hand; subst.
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_AndE1; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [_ [_ Hand]]; inversion Hand; subst.
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_AndE2; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [_ [_ Hwphi]].
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_OrI1; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [_ [_ Hwpsi]].
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_OrI2; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv1) as [_ [_ Hor]]; inversion Hor; subst.
      destruct (nd_wf m Ax _ _ _ HAx_wf Hprv2) as [_ [_ Hchi]].
      simpl in IHHprv2, IHHprv3.
      pose proof (h_curry_swap m Ax HAx_wf _ _ _ _ IHHprv2) as Hc1.
      pose proof (h_curry_swap m Ax HAx_wf _ _ _ _ IHHprv3) as Hc2.
      eapply h_mp2; [exact HAx_wf | exact IHHprv1 |].
      eapply h_mp2; [exact HAx_wf | exact Hc2 |].
      eapply h_imp_trans; [exact HAx_wf | exact Hc1 | apply H_OrE; auto].
    - simpl in IHHprv.
      apply h_curry_swap; [exact HAx_wf | exact IHHprv].
    - eapply h_mp2; [exact HAx_wf | exact IHHprv2 | exact IHHprv1].
    - rewrite <- fm_shift_conj_list in IHHprv.
      apply H_ForallGen; [exact H | apply wf_fm_conj_list; auto | exact IHHprv].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [_ [_ Hfa]]; inversion Hfa; subst.
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_ForallElim; auto].
    - eapply h_imp_trans; [exact HAx_wf | exact IHHprv | apply H_ExistsIntro; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv1) as [Hctx [HDel Hex]].
      destruct (wf_fm_exists_inv _ _ _ Hex) as [Hsig Hwphi].
      simpl in IHHprv2.
      rewrite <- fm_shift_conj_list in IHHprv2.
      pose proof (h_curry m Ax HAx_wf _ _ _ _ IHHprv2) as Hcur.
      change (FmImp (fm_shift (conj_list Delta)) (fm_shift psi))
        with (fm_shift (FmImp (conj_list Delta) psi)) in Hcur.
      pose proof (wf_fm_conj_list G Delta Hctx HDel) as HwConj.
      pose proof (H_ExistsElim m Ax G sigma phi (FmImp (conj_list Delta) psi)
                    Hsig (WF_Imp _ _ _ HwConj H) Hcur) as HexE.
      eapply h_mp2; [exact HAx_wf | apply h_imp_id; exact HwConj |].
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv1 | exact HexE].
    - apply h_const; [exact HAx_wf | apply wf_fm_conj_list; [eapply has_type_wf_ctx; exact H0 | exact H] |].
      apply H_EqRefl; exact H0.
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv1) as [_ [_ Heq]]; inversion Heq; subst.
      eapply h_mp2; [exact HAx_wf | exact IHHprv2 |].
      eapply h_imp_trans; [exact HAx_wf | exact IHHprv1 | apply H_EqRepl; auto].
    - pose proof (wf_fm_wf_ctx _ _ H1) as Hctx.
      apply h_const; [exact HAx_wf | apply wf_fm_conj_list; auto | apply H_LEM; auto].
    - destruct (nd_wf m Ax _ _ _ HAx_wf Hprv) as [Hctx [HDel1 _]].
      eapply h_imp_trans; [exact HAx_wf | apply hilbert_conj_incl; eauto | exact IHHprv].
  Qed.

  Lemma hilbert_to_nd_nil : forall G phi,
    hilbert_prv m Ax G phi ->
    nd_prv m Ax G [] phi.
  Proof.
    intros G phi Hprv.
    induction Hprv.
    - apply ND_Ax; [constructor | exact H].
    - apply ND_TopI; [exact H | constructor].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      apply ND_ImpI; [apply WF_Bot; exact Hctx |].
      apply ND_BotE; [exact H |].
      apply ND_Hyp; [exact Hctx | repeat constructor; auto; apply WF_Bot; exact Hctx | left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      apply ND_ImpI; [exact H |].
      apply ND_ImpI; [exact H0 |].
      apply ND_Hyp; [exact Hctx | repeat constructor; auto | right; left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      assert (Hw1 : wf_fm G (FmImp phi (FmImp psi chi))) by (repeat apply WF_Imp; auto).
      assert (Hw2 : wf_fm G (FmImp phi psi)) by (apply WF_Imp; auto).
      apply ND_ImpI; [exact Hw1 |].
      apply ND_ImpI; [exact Hw2 |].
      apply ND_ImpI; [exact H |].
      assert (HDel : Forall (wf_fm G) [phi; FmImp phi psi; FmImp phi (FmImp psi chi)])
        by (repeat constructor; auto).
      eapply ND_ImpE.
      + eapply ND_ImpE.
        * apply ND_Hyp; [exact Hctx | exact HDel | right; right; left; reflexivity].
        * apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity].
      + eapply ND_ImpE.
        * apply ND_Hyp; [exact Hctx | exact HDel | right; left; reflexivity].
        * apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      apply ND_ImpI; [exact H |].
      apply ND_ImpI; [exact H0 |].
      assert (HDel : Forall (wf_fm G) [psi; phi]) by (repeat constructor; auto).
      apply ND_AndI.
      + apply ND_Hyp; [exact Hctx | exact HDel | right; left; reflexivity].
      + apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      assert (Hwand : wf_fm G (FmAnd phi psi)) by (apply WF_And; auto).
      apply ND_ImpI; [exact Hwand |].
      eapply ND_AndE1, ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      assert (Hwand : wf_fm G (FmAnd phi psi)) by (apply WF_And; auto).
      apply ND_ImpI; [exact Hwand |].
      eapply ND_AndE2, ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      apply ND_ImpI; [exact H |].
      apply ND_OrI1; [exact H0 | apply ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity]].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      apply ND_ImpI; [exact H0 |].
      apply ND_OrI2; [exact H | apply ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity]].
    - pose proof (wf_fm_wf_ctx _ _ H) as Hctx.
      assert (Hw1 : wf_fm G (FmImp phi chi)) by (apply WF_Imp; auto).
      assert (Hw2 : wf_fm G (FmImp psi chi)) by (apply WF_Imp; auto).
      assert (Hw3 : wf_fm G (FmOr phi psi)) by (apply WF_Or; auto).
      apply ND_ImpI; [exact Hw1 |].
      apply ND_ImpI; [exact Hw2 |].
      apply ND_ImpI; [exact Hw3 |].
      assert (HDel : Forall (wf_fm G) [FmOr phi psi; FmImp psi chi; FmImp phi chi])
        by (repeat constructor; auto).
      eapply ND_OrE.
      + apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity].
      + eapply ND_ImpE.
        * apply ND_Hyp; [exact Hctx | constructor; auto | right; right; right; left; reflexivity].
        * apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
      + eapply ND_ImpE.
        * apply ND_Hyp; [exact Hctx | constructor; auto | right; right; left; reflexivity].
        * apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity].
    - apply ND_LEM; [exact H | constructor | exact H0].
    - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
      pose proof (has_type_closed _ _ _ H0) as Hsig.
      assert (Hwfa : wf_fm G (FmForall sigma phi)) by (apply WF_Forall; auto).
      apply ND_ImpI; [exact Hwfa |].
      eapply ND_ForallE; [exact H0 |].
      apply ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity].
    - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
      assert (Hwsub : wf_fm G (fm_subst0 t phi)) by (eapply wf_fm_subst0; eauto).
      apply ND_ImpI; [exact Hwsub |].
      apply ND_ExistsI with (t := t); [exact H | exact H0 |].
      apply ND_Hyp; [exact Hctx | repeat constructor; auto | left; reflexivity].
    - apply ND_EqI; [constructor | exact H].
    - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
      assert (Hweq : wf_fm G (FmEq sigma s t)) by (apply WF_Eq; auto).
      assert (Hws : wf_fm G (fm_subst0 s phi)) by (eapply wf_fm_subst0; eauto).
      apply ND_ImpI; [exact Hweq |].
      apply ND_ImpI; [exact Hws |].
      assert (HDel : Forall (wf_fm G) [fm_subst0 s phi; FmEq sigma s t])
        by (repeat constructor; auto).
      eapply ND_EqE; [exact H1 | |].
      + apply ND_Hyp; [exact Hctx | exact HDel | right; left; reflexivity].
      + apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity].
    - change (@nil fm) with (map fm_shift (@nil fm)).
      apply ND_Weak; [exact H | exact IHHprv].
    - eapply ND_ImpE; [exact IHHprv2 | exact IHHprv1].
    - pose proof (wf_fm_wf_ctx _ _ H0) as Hctx.
      apply ND_ImpI; [exact H0 |].
      apply ND_ForallI; [exact H | exact Hctx | repeat constructor; auto |].
      simpl.
      assert (Hctx' : wf_ctx (sigma :: G) = true)
        by (unfold wf_ctx in *; simpl; rewrite H, Hctx; reflexivity).
      assert (HDel' : Forall (wf_fm (sigma :: G)) [fm_shift psi])
        by (repeat constructor; apply wf_fm_weaken; auto).
      eapply ND_ImpE.
      + eapply nd_weaken_hyps; [exact HAx_wf | exact IHHprv | exact HDel' | intros _ []].
      + apply ND_Hyp; [exact Hctx' | exact HDel' | left; reflexivity].
    - destruct (nd_wf m Ax _ _ _ HAx_wf IHHprv) as [Hctx' [_ Himp]].
      destruct (wf_fm_imp_inv _ _ _ Himp) as [Hwphi _].
      pose proof (wf_fm_wf_ctx _ _ H0) as Hctx.
      assert (Hwex : wf_fm G (FmExists sigma phi)) by (apply WF_Exists; auto).
      apply ND_ImpI; [exact Hwex |].
      assert (HDel : Forall (wf_fm G) [FmExists sigma phi])
        by (constructor; [exact Hwex | constructor]).
      assert (HDel' : Forall (wf_fm (sigma :: G)) [phi; fm_shift (FmExists sigma phi)])
        by (constructor; [exact Hwphi | constructor; [apply wf_fm_weaken; auto | constructor]]).
      eapply ND_ExistsE; [exact H0 | apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] |].
      simpl.
      eapply ND_ImpE.
      + eapply nd_weaken_hyps; [exact HAx_wf | exact IHHprv | exact HDel' | intros _ []].
      + apply ND_Hyp; [exact Hctx' | exact HDel' | left; reflexivity].
  Qed.

  Lemma nd_conj_list_intro : forall G Delta,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    nd_prv m Ax G Delta (conj_list Delta).
  Proof.
    intros G Delta Hctx HDel.
    assert (Hgen : forall Sub,
      Forall (wf_fm G) Sub ->
      (forall x, In x Sub -> In x Delta) ->
      nd_prv m Ax G Delta (conj_list Sub)).
    { induction Sub as [| a Sub' IH]; intros HwSub Hincl; simpl.
      - apply ND_TopI; auto.
      - inversion HwSub; subst.
        apply ND_AndI.
        + apply ND_Hyp; [exact Hctx | exact HDel | apply Hincl; left; reflexivity].
        + apply IH; [assumption | intros x Hx; apply Hincl; right; exact Hx]. }
    apply Hgen; [exact HDel | intros x Hx; exact Hx].
  Qed.

  Lemma hilbert_to_nd : forall G Delta phi,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    hilbert_prv m Ax G (FmImp (conj_list Delta) phi) ->
    nd_prv m Ax G Delta phi.
  Proof.
    intros G Delta phi Hctx HDel Hprv.
    pose proof (hilbert_to_nd_nil G _ Hprv) as Hnil.
    eapply ND_ImpE.
    - eapply nd_weaken_hyps; [exact HAx_wf | exact Hnil | exact HDel | intros _ []].
    - apply nd_conj_list_intro; auto.
  Qed.

  (** Proposition A.2: Equivalence of Hilbert and Natural Deduction Calculi *)
  Theorem prop_A_2_hilbert_nd_equiv : forall G Delta phi,
    wf_ctx G = true ->
    Forall (wf_fm G) Delta ->
    (nd_prv m Ax G Delta phi <-> hilbert_prv m Ax G (FmImp (conj_list Delta) phi)).
  Proof.
    intros G Delta phi Hctx HDel; split.
    - apply nd_to_hilbert.
    - apply hilbert_to_nd; auto.
  Qed.

  Corollary prop_A_2_hilbert_nd_nil : forall G phi,
    (nd_prv m Ax G [] phi <-> hilbert_prv m Ax G phi).
  Proof.
    intros G phi; split; intro Hprv.
    - destruct (nd_wf m Ax G [] phi HAx_wf Hprv) as [Hctx _].
      pose proof (nd_to_hilbert G [] phi Hprv) as Himp; simpl in Himp.
      eapply H_MP; [apply H_Top; exact Hctx | exact Himp].
    - apply hilbert_to_nd_nil; exact Hprv.
  Qed.

  (** General multi-variable term substitution in Natural Deduction *)
  Corollary nd_subst : forall G1 G2 sub Delta phi,
    nd_prv m Ax G1 Delta phi ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
    nd_prv m Ax G2 (map (fm_subst sub) Delta) (fm_subst sub phi).
  Proof.
    intros G1 G2 sub Delta phi Hprv Hctx2 Hsub.
    destruct (nd_wf m Ax G1 Delta phi HAx_wf Hprv) as [_ [HDel1 _]].
    assert (HDel2 : Forall (wf_fm G2) (map (fm_subst sub) Delta)).
    { clear Hprv. induction HDel1 as [| d Delta' Hwd HDel' IH]; [constructor |].
      simpl; constructor; [apply (wf_fm_subst G1 G2 sub d Hwd Hctx2 Hsub) | exact IH]. }
    pose proof (nd_to_hilbert G1 Delta phi Hprv) as Hhil.
    pose proof (hilbert_subst m Ax HAx_wf G1 G2 sub _ Hhil Hctx2 Hsub) as Hhil2.
    simpl in Hhil2; rewrite fm_subst_conj_list in Hhil2.
    apply hilbert_to_nd; auto.
  Qed.

  Corollary nd_subst0 : forall G sigma Delta phi t,
    nd_prv m Ax (sigma :: G) Delta phi ->
    has_type G t sigma ->
    nd_prv m Ax G (map (fm_subst0 t) Delta) (fm_subst0 t phi).
  Proof.
    intros G sigma Delta phi t Hprv Ht.
    pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    unfold fm_subst0.
    apply (nd_subst (sigma :: G) G (scons t TmVar) Delta phi Hprv Hctx).
    intros [|x] a Hnth; simpl in *.
    - inversion Hnth; subst; exact Ht.
    - apply T_Var; [exact Hctx | exact Hnth].
  Qed.

  Corollary nd_ren : forall G1 G2 xi Delta phi,
    nd_prv m Ax G1 Delta phi ->
    wf_ctx G2 = true ->
    (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
    nd_prv m Ax G2 (map (fm_ren xi) Delta) (fm_ren xi phi).
  Proof.
    intros G1 G2 xi Delta phi Hprv Hctx2 Hxi.
    rewrite fm_ren_as_subst.
    replace (map (fm_ren xi) Delta)
      with (map (fm_subst (fun x => TmVar (xi x))) Delta)
      by (apply map_ext; intro a; symmetry; apply fm_ren_as_subst).
    apply (nd_subst G1 G2 (fun x => TmVar (xi x)) Delta phi Hprv Hctx2).
    intros x a Hnth; apply T_Var; [exact Hctx2 | apply Hxi; exact Hnth].
  Qed.

End HilbertNDEquiv.

(** ** Section 3.2: Non-Logical Axioms of [\mu\mathsf{PV}] and [\mu\mathsf{IPV}] *)

(** Candidate step result [\tilde{r}(v)] for Cobham conditional unfolding (I1)
    (Section 3.2, eq. (551)) *)
Definition iter_step_cand (F sigma : ty) (v t b : tm) : tm :=
  let iter_branch := TmIter F sigma (TmVar 0) (tm_ren (up_ren S) t) (tm_shift b) in
  tm_subst0 (TmMap F v [iter_branch]) t.

(** Antecedent of [\Delta^{\sqsubset}_0-IND] (eq. (563) and Definition 3.5):
    In [\mu\mathsf{IPV}], when [\tau = \mu X.\,F(X)], uses the negation-free
    guard [\forall y^\tau \sqsubseteq_{\tau, F(\tau)} \out(x).\,\varphi(y)]. *)
Definition ind_hyp_ante (m : mode) (tau : ty) (phi : fm) : fm :=
  match m, tau with
  | Intuitionistic, TyMu F =>
      FmBForallSub (TyMu F) (unfold_mu F) (TmOut (TmVar 0)) (fm_ren (up_ren S) phi)
  | _, _ =>
      FmBForallStrictSub tau tau (TmVar 0) (fm_ren (up_ren S) phi)
  end.

Definition SubInd_fm (m : mode) (tau rho : ty) (u : tm) (phi : fm) : fm :=
  FmImp
    (FmBForallSub tau rho u (FmImp (ind_hyp_ante m tau phi) phi))
    (FmBForallSub tau rho u phi).

Inductive muPV_axiom (m : mode) : ctx -> fm -> Prop :=
(* Group I: Data Type Axioms (D1)-(D5) *)
| Ax_D1_Zero : forall G r,
    has_type G r TyZero ->
    muPV_axiom m G FmBot
| Ax_D1_One : forall G r,
    has_type G r TyOne ->
    muPV_axiom m G (FmEq TyOne r TmUnit)
| Ax_D2_Fst : forall G sigma tau s t,
    has_type G s sigma ->
    has_type G t tau ->
    muPV_axiom m G (FmEq sigma (TmFst (TmPair s t)) s)
| Ax_D2_Snd : forall G sigma tau s t,
    has_type G s sigma ->
    has_type G t tau ->
    muPV_axiom m G (FmEq tau (TmSnd (TmPair s t)) t)
| Ax_D2_Eta : forall G sigma tau z,
    has_type G z (TyProd sigma tau) ->
    muPV_axiom m G (FmEq (TyProd sigma tau) z (TmPair (TmFst z) (TmSnd z)))
| Ax_D3_BetaL : forall G sigma tau rho s u v,
    is_closed tau = true ->
    has_type G s sigma ->
    has_type (sigma :: G) u rho ->
    has_type (tau :: G) v rho ->
    muPV_axiom m G (FmEq rho (TmCase (TmInl sigma tau s) u v) (tm_subst0 s u))
| Ax_D3_BetaR : forall G sigma tau rho t u v,
    is_closed sigma = true ->
    has_type G t tau ->
    has_type (sigma :: G) u rho ->
    has_type (tau :: G) v rho ->
    muPV_axiom m G (FmEq rho (TmCase (TmInr sigma tau t) u v) (tm_subst0 t v))
| Ax_D3_Disj : forall G sigma tau x y,
    has_type G x sigma ->
    has_type G y tau ->
    muPV_axiom m G
      (FmNot (FmEq (TySum sigma tau) (TmInl sigma tau x) (TmInr sigma tau y)))
| Ax_D3_Exhaust : forall G sigma tau z,
    has_type G z (TySum sigma tau) ->
    muPV_axiom m G
      (FmOr
        (FmBExistsSub sigma (TySum sigma tau) z
          (FmEq (TySum sigma tau) (tm_shift z) (TmInl sigma tau (TmVar 0))))
        (FmBExistsSub tau (TySum sigma tau) z
          (FmEq (TySum sigma tau) (tm_shift z) (TmInr sigma tau (TmVar 0)))))
| Ax_D4_Beta : forall G F v,
    is_closed (TyMu F) = true ->
    has_type G v (unfold_mu F) ->
    muPV_axiom m G (FmEq (unfold_mu F) (TmOut (TmIn F v)) v)
| Ax_D4_Eta : forall G F u,
    has_type G u (TyMu F) ->
    muPV_axiom m G (FmEq (TyMu F) (TmIn F (TmOut u)) u)
| Ax_D5_Var : forall G alphas betas bs i alpha_i beta_i s_i v,
    wf_ctx G = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    nth_error alphas i = Some alpha_i ->
    nth_error betas i = Some beta_i ->
    nth_error bs i = Some s_i ->
    has_type G v alpha_i ->
    muPV_axiom m G (FmEq beta_i (TmMap (TyVar i) v bs) (tm_subst0 v s_i))
| Ax_D5_One : forall G alphas betas bs,
    wf_ctx G = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    muPV_axiom m G (FmEq TyOne (TmMap TyOne TmUnit bs) TmUnit)
| Ax_D5_Prod : forall G G1 G2 alphas betas bs v1 v2,
    wf_ctx G = true ->
    wf_ty (length alphas) G1 = true ->
    wf_ty (length alphas) G2 = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    has_type G v1 (ty_inst alphas G1) ->
    has_type G v2 (ty_inst alphas G2) ->
    muPV_axiom m G
      (FmEq (TyProd (ty_inst betas G1) (ty_inst betas G2))
            (TmMap (TyProd G1 G2) (TmPair v1 v2) bs)
            (TmPair (TmMap G1 v1 bs) (TmMap G2 v2 bs)))
| Ax_D5_SumL : forall G G1 G2 alphas betas bs v1,
    wf_ctx G = true ->
    wf_ty (length alphas) G1 = true ->
    wf_ty (length alphas) G2 = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    has_type G v1 (ty_inst alphas G1) ->
    muPV_axiom m G
      (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
            (TmMap (TySum G1 G2) (TmInl (ty_inst alphas G1) (ty_inst alphas G2) v1) bs)
            (TmInl (ty_inst betas G1) (ty_inst betas G2) (TmMap G1 v1 bs)))
| Ax_D5_SumR : forall G G1 G2 alphas betas bs v2,
    wf_ctx G = true ->
    wf_ty (length alphas) G1 = true ->
    wf_ty (length alphas) G2 = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    has_type G v2 (ty_inst alphas G2) ->
    muPV_axiom m G
      (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
            (TmMap (TySum G1 G2) (TmInr (ty_inst alphas G1) (ty_inst alphas G2) v2) bs)
            (TmInr (ty_inst betas G1) (ty_inst betas G2) (TmMap G2 v2 bs)))
| Ax_D5_Mu : forall G H alphas betas bs v,
    wf_ctx G = true ->
    wf_ty (S (length alphas)) H = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type_branches G alphas betas bs ->
    has_type G v (unfold_mu (ty_subst (up_ty (list_ty_subst alphas)) H)) ->
    muPV_axiom m G
      (FmEq (ty_inst betas (TyMu H))
            (TmMap (TyMu H) (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) v) bs)
            (TmIn (ty_subst (up_ty (list_ty_subst betas)) H)
                  (TmMap H v
                    (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs))))
(* Group II: Substructure Characterization Axioms (S1)-(S5) *)
| Ax_S1 : forall G sigma x,
    has_type G x sigma ->
    muPV_axiom m G
      (FmIff (FmSub sigma TyOne x TmUnit)
             (FmGuardEq sigma TyOne (FmEq sigma x TmUnit)))
| Ax_S2 : forall G sigma tau1 tau2 x y1 y2,
    has_type G x sigma ->
    has_type G y1 tau1 ->
    has_type G y2 tau2 ->
    muPV_axiom m G
      (FmIff (FmSub sigma (TyProd tau1 tau2) x (TmPair y1 y2))
             (FmOr (FmOr (FmGuardEq sigma (TyProd tau1 tau2)
                           (FmEq sigma x (TmPair y1 y2)))
                         (FmSub sigma tau1 x y1))
                   (FmSub sigma tau2 x y2)))
| Ax_S3_L : forall G sigma tau1 tau2 x y1,
    is_closed tau2 = true ->
    has_type G x sigma ->
    has_type G y1 tau1 ->
    muPV_axiom m G
      (FmIff (FmSub sigma (TySum tau1 tau2) x (TmInl tau1 tau2 y1))
             (FmOr (FmGuardEq sigma (TySum tau1 tau2)
                     (FmEq sigma x (TmInl tau1 tau2 y1)))
                   (FmSub sigma tau1 x y1)))
| Ax_S3_R : forall G sigma tau1 tau2 x y2,
    is_closed tau1 = true ->
    has_type G x sigma ->
    has_type G y2 tau2 ->
    muPV_axiom m G
      (FmIff (FmSub sigma (TySum tau1 tau2) x (TmInr tau1 tau2 y2))
             (FmOr (FmGuardEq sigma (TySum tau1 tau2)
                     (FmEq sigma x (TmInr tau1 tau2 y2)))
                   (FmSub sigma tau2 x y2)))
| Ax_S4 : forall G sigma F x z,
    is_closed (TyMu F) = true ->
    has_type G x sigma ->
    has_type G z (unfold_mu F) ->
    muPV_axiom m G
      (FmIff (FmSub sigma (TyMu F) x (TmIn F z))
             (FmOr (FmGuardEq sigma (TyMu F) (FmEq sigma x (TmIn F z)))
                   (FmSub sigma (unfold_mu F) x z)))
| Ax_S5_Trans : forall G sigma rho tau x y z,
    has_type G x sigma ->
    has_type G y rho ->
    has_type G z tau ->
    muPV_axiom m G
      (FmImp (FmAnd (FmSub sigma rho x y) (FmSub rho tau y z))
             (FmSub sigma tau x z))
| Ax_S5_NormMono : forall G sigma tau x y,
    has_type G x sigma ->
    has_type G y tau ->
    muPV_axiom m G
      (FmImp (FmSub sigma tau x y)
             (FmSub TyN1 TyN1 (TmNorm x) (TmNorm y)))
(* Group III: Structural Norm and Tally Semiring Axioms (N1)-(N2) *)
| Ax_N1_AddZero : forall G n,
    has_type G n TyN1 ->
    muPV_axiom m G (FmEq TyN1 (TmAdd TmZeroN1 n) n)
| Ax_N1_AddSucc : forall G m0 n,
    has_type G m0 TyN1 ->
    has_type G n TyN1 ->
    muPV_axiom m G (FmEq TyN1 (TmAdd (TmSucc m0) n) (TmSucc (TmAdd m0 n)))
| Ax_N1_MulZero : forall G n,
    has_type G n TyN1 ->
    muPV_axiom m G (FmEq TyN1 (TmMul TmZeroN1 n) TmZeroN1)
| Ax_N1_MulSucc : forall G m0 n,
    has_type G m0 TyN1 ->
    has_type G n TyN1 ->
    muPV_axiom m G (FmEq TyN1 (TmMul (TmSucc m0) n) (TmAdd n (TmMul m0 n)))
| Ax_N2_Unit : forall G,
    wf_ctx G = true ->
    muPV_axiom m G (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1))
| Ax_N2_Pair : forall G sigma tau x y,
    has_type G x sigma ->
    has_type G y tau ->
    muPV_axiom m G
      (FmEq TyN1 (TmNorm (TmPair x y)) (TmSucc (TmAdd (TmNorm x) (TmNorm y))))
| Ax_N2_Inl : forall G sigma1 sigma2 x,
    is_closed sigma2 = true ->
    has_type G x sigma1 ->
    muPV_axiom m G
      (FmEq TyN1 (TmNorm (TmInl sigma1 sigma2 x)) (TmSucc (TmNorm x)))
| Ax_N2_Inr : forall G sigma1 sigma2 x,
    is_closed sigma1 = true ->
    has_type G x sigma2 ->
    muPV_axiom m G
      (FmEq TyN1 (TmNorm (TmInr sigma1 sigma2 x)) (TmSucc (TmNorm x)))
| Ax_N2_In : forall G F z,
    is_closed (TyMu F) = true ->
    has_type G z (unfold_mu F) ->
    muPV_axiom m G
      (FmEq TyN1 (TmNorm (TmIn F z)) (TmSucc (TmNorm z)))
(* Group IV: Cobham-Bounded Iteration Axiom (I1) *)
| Ax_I1 : forall G F sigma tau v t b,
    is_closed (TyMu F) = true ->
    is_closed sigma = true ->
    has_type G v (unfold_mu F) ->
    has_type (ty_subst0 sigma F :: G) t sigma ->
    has_type G b tau ->
    muPV_axiom m G
      (FmImp
        (FmSub TyN1 TyN1 (TmNorm (iter_step_cand F sigma v t b)) (TmNorm b))
        (FmEq sigma (TmIter F sigma (TmIn F v) t b) (iter_step_cand F sigma v t b)))
(* Group V: Bounded Substructure Induction (\Delta^{\sqsubset}_0-IND) *)
| Ax_SubInd : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    is_Delta0 phi ->
    muPV_axiom m G (SubInd_fm m tau rho u phi).

(** Theory abbreviations (Definition 3.5 & Definition 7.4) *)
Definition muIPV_prv : ctx -> fm -> Prop :=
  hilbert_prv Intuitionistic (muPV_axiom Intuitionistic).

Definition muPV_prv : ctx -> fm -> Prop :=
  hilbert_prv Classical (muPV_axiom Classical).

Definition muIPV_nd : ctx -> list fm -> fm -> Prop :=
  nd_prv Intuitionistic (muPV_axiom Intuitionistic).

Definition muPV_nd : ctx -> list fm -> fm -> Prop :=
  nd_prv Classical (muPV_axiom Classical).

(** The multi-sorted Polynomial Hierarchy theories [\mu S^i_2] (Definition 7.4) *)
Inductive muSi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_Si2_Base : forall G phi,
    muPV_axiom Classical G phi ->
    muSi2_axiom i G phi
| Ax_Si2_Ind : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    is_SigmaPrec i phi ->
    muSi2_axiom i G (SubInd_fm Classical tau rho u phi).

Definition muSi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Classical (muSi2_axiom i).

(** Definition 7.4: [\mu S^0_2] is literally [\mu\mathsf{PV}]. *)
Theorem muSi2_zero_iff_muPV : forall G phi,
  muSi2_prv 0 G phi <-> muPV_prv G phi.
Proof.
  intros G phi; split.
  - apply hilbert_ax_mono. intros G0 psi Hax.
    destruct Hax as [G0 psi Hbase | G0 tau rho u psi Htau Hu Hwf H0].
    + exact Hbase.
    + apply is_SigmaPrec_zero_iff in H0.
      apply Ax_SubInd; auto.
  - apply hilbert_ax_mono. intros G0 psi Hax. apply Ax_Si2_Base; exact Hax.
Qed.

(** *** Well-Formedness and [\Delta^{\sqsubset}_0]-Membership of [\mu\mathsf{PV}] Axioms *)

Lemma has_type_ZeroN1 : forall G,
  wf_ctx G = true -> has_type G TmZeroN1 TyN1.
Proof.
  intros G Hctx. unfold TmZeroN1.
  apply T_In; [reflexivity |].
  apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
Qed.

Lemma has_type_Succ : forall G n,
  has_type G n TyN1 -> has_type G (TmSucc n) TyN1.
Proof.
  intros G n Hn. unfold TmSucc.
  apply T_In; [reflexivity |].
  apply T_Inr; [reflexivity | exact Hn].
Qed.

Lemma has_type_branches_nth : forall G alphas betas bs i a b s,
  has_type_branches G alphas betas bs ->
  nth_error alphas i = Some a ->
  nth_error betas i = Some b ->
  nth_error bs i = Some s ->
  has_type (a :: G) s b.
Proof.
  intros G alphas betas bs i a b s Hbs.
  revert i a b s.
  induction Hbs; intros [|i] a0 b0 s0 Ha Hb Hs; simpl in *; try discriminate.
  - inversion Ha; inversion Hb; inversion Hs; subst; assumption.
  - eapply IHHbs; eauto.
Qed.

Lemma has_type_subst0_tm : forall G sigma arg body rho,
  has_type (sigma :: G) body rho ->
  has_type G arg sigma ->
  has_type G (tm_subst0 arg body) rho.
Proof.
  intros G sigma arg body rho Hbody Harg.
  pose proof (has_type_wf_ctx _ _ _ Harg) as Hctx.
  unfold tm_subst0.
  apply (has_type_subst_gen (sigma :: G) G _ body rho Hbody Hctx).
  intros [|x] a Hnth; simpl in *.
  - inversion Hnth; subst; exact Harg.
  - apply T_Var; [exact Hctx | exact Hnth].
Qed.

Lemma unfold_mu_cons_ty_inst : forall args H,
  wf_ty (S (length args)) H = true ->
  forallb is_closed args = true ->
  unfold_mu (ty_subst (up_ty (list_ty_subst args)) H) =
  ty_inst (ty_inst args (TyMu H) :: args) H.
Proof.
  intros args H Hwf Hclosed.
  unfold unfold_mu, ty_inst, ty_subst0; simpl.
  rewrite !ty_subst_comp.
  apply (ty_subst_ext_wf H (S (length args)) _ _ Hwf).
  intros [|i] Hi; simpl; [reflexivity |].
  unfold list_ty_subst; simpl.
  destruct (nth_error args i) as [a|] eqn:Enth; [| apply nth_error_None in Enth; lia].
  rewrite ty_subst_ren; simpl; apply ty_subst_closed.
  rewrite forallb_forall in Hclosed.
  apply Hclosed, nth_error_In with (n := i); exact Enth.
Qed.

Lemma has_type_iter_step_cand : forall G F sigma tau v t b,
  is_closed (TyMu F) = true ->
  is_closed sigma = true ->
  has_type G v (unfold_mu F) ->
  has_type (ty_subst0 sigma F :: G) t sigma ->
  has_type G b tau ->
  has_type G (iter_step_cand F sigma v t b) sigma.
Proof.
  intros G F sigma tau v t b HcMu Hcsig Hv Ht Hb.
  pose proof (has_type_wf_ctx _ _ _ Hv) as Hctx.
  pose proof (is_closed_subst0 sigma F Hcsig HcMu) as HcFsig.
  assert (HctxMu : wf_ctx (TyMu F :: G) = true)
    by (unfold wf_ctx in *; simpl; rewrite HcMu, Hctx; reflexivity).
  assert (HctxStep : wf_ctx (ty_subst0 sigma F :: TyMu F :: G) = true)
    by (unfold wf_ctx in *; simpl; rewrite HcFsig, HcMu, Hctx; reflexivity).
  unfold iter_step_cand.
  eapply has_type_subst0_tm; [exact Ht |].
  rewrite <- ty_inst_singleton.
  replace (unfold_mu F) with (ty_inst [TyMu F] F) in Hv
    by (rewrite ty_inst_singleton; reflexivity).
  apply (T_Map G F [TyMu F] [sigma] v _ Hctx HcMu);
    [simpl; rewrite HcMu; reflexivity | simpl; rewrite Hcsig; reflexivity | reflexivity | exact Hv |].
  apply TB_Cons; [| apply TB_Nil].
  eapply T_Iter; [exact Hcsig | apply T_Var; [exact HctxMu | reflexivity] | |].
  - apply (has_type_ren (ty_subst0 sigma F :: G) (ty_subst0 sigma F :: TyMu F :: G) (up_ren S) t sigma Ht HctxStep).
    intros [|x] a Hnth; simpl in *; exact Hnth.
  - apply has_type_weaken; [exact HcMu | exact Hb].
Qed.

Lemma wf_fm_SubInd : forall m G tau rho u phi,
  is_closed tau = true ->
  has_type G u rho ->
  wf_fm (tau :: G) phi ->
  wf_fm G (SubInd_fm m tau rho u phi).
Proof.
  intros m G tau rho u phi Htau Hu Hphi.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx1.
  assert (Hctx2 : wf_ctx (tau :: tau :: G) = true)
    by (unfold wf_ctx in *; simpl; rewrite !Htau, Hctx; reflexivity).
  assert (Hphi2 : wf_fm (tau :: tau :: G) (fm_ren (up_ren S) phi)).
  { apply (wf_fm_ren (tau :: G) (tau :: tau :: G) (up_ren S) phi Hphi Hctx2).
    intros [|x] a Hnth; simpl in *; exact Hnth. }
  unfold SubInd_fm.
  apply WF_Imp; [| eapply wf_fm_BForallSub; eauto].
  eapply wf_fm_BForallSub; [exact Htau | exact Hu |].
  apply WF_Imp; [| exact Hphi].
  unfold ind_hyp_ante.
  destruct m; [destruct tau |];
    try (eapply wf_fm_BForallStrictSub;
          [exact Htau | apply T_Var; [exact Hctx1 | reflexivity] | exact Hphi2]).
  eapply wf_fm_BForallSub; [exact Htau | | exact Hphi2].
  apply T_Out, T_Var; [exact Hctx1 | reflexivity].
Qed.

Theorem muPV_axiom_wf : forall m G phi,
  muPV_axiom m G phi -> wf_fm G phi.
Proof.
  intros m G phi Hax; destruct Hax.
  - apply WF_Bot; eapply has_type_wf_ctx; eauto.
  - apply WF_Eq; [exact H | apply T_Unit; eapply has_type_wf_ctx; eauto].
  - apply WF_Eq; [eapply T_Fst, T_Pair; eauto | exact H].
  - apply WF_Eq; [eapply T_Snd, T_Pair; eauto | exact H0].
  - apply WF_Eq; [exact H | apply T_Pair; [eapply T_Fst | eapply T_Snd]; eauto].
  - apply WF_Eq; [eapply T_Case; [apply T_Inl; eauto | exact H1 | exact H2] | eapply has_type_subst0_tm; eauto].
  - apply WF_Eq; [eapply T_Case; [apply T_Inr; eauto | exact H1 | exact H2] | eapply has_type_subst0_tm; eauto].
  - pose proof (has_type_closed _ _ _ H) as Hsig.
    pose proof (has_type_closed _ _ _ H0) as Htau.
    apply wf_fm_Not, WF_Eq; [apply T_Inl | apply T_Inr]; auto.
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    pose proof (has_type_closed _ _ _ H) as Hsum.
    unfold is_closed in Hsum; simpl in Hsum.
    apply andb_true_iff in Hsum as [Hsig Htau].
    apply WF_Or.
    + eapply wf_fm_BExistsSub; [exact Hsig | exact H |].
      apply WF_Eq; [apply has_type_weaken; auto |].
      apply T_Inl; [exact Htau | apply T_Var; [unfold wf_ctx, is_closed in *; simpl; rewrite Hsig, Hctx; reflexivity | reflexivity]].
    + eapply wf_fm_BExistsSub; [exact Htau | exact H |].
      apply WF_Eq; [apply has_type_weaken; auto |].
      apply T_Inr; [exact Hsig | apply T_Var; [unfold wf_ctx, is_closed in *; simpl; rewrite Htau, Hctx; reflexivity | reflexivity]].
  - apply WF_Eq; [apply T_Out, T_In; auto | exact H0].
  - apply WF_Eq; [apply T_In; [eapply has_type_closed; exact H | apply T_Out; exact H] | exact H].
  - assert (Hlen : i < length alphas)
      by (apply nth_error_Some; congruence).
    assert (Halp_eq : ty_inst alphas (TyVar i) = alpha_i)
      by (unfold ty_inst, list_ty_subst; simpl; rewrite H4; reflexivity).
    assert (Hbet_eq : ty_inst betas (TyVar i) = beta_i)
      by (unfold ty_inst, list_ty_subst; simpl; rewrite H5; reflexivity).
    pose proof (has_type_branches_nth G alphas betas bs i alpha_i beta_i s_i H3 H4 H5 H6) as Hsi.
    apply WF_Eq.
    + rewrite <- Hbet_eq; apply T_Map with (alphas := alphas); auto;
        [simpl; apply Nat.ltb_lt; exact Hlen | rewrite Halp_eq; exact H7].
    + eapply has_type_subst0_tm; eauto.
  - apply WF_Eq; [| apply T_Unit; exact H].
    change TyOne with (ty_inst betas TyOne) at 2.
    apply T_Map with (alphas := alphas); auto; apply T_Unit; exact H.
  - apply WF_Eq.
    + change (TyProd (ty_inst betas G1) (ty_inst betas G2)) with (ty_inst betas (TyProd G1 G2)).
      apply T_Map with (alphas := alphas); auto;
        [simpl; rewrite H0, H1; reflexivity | apply T_Pair; auto].
    + apply T_Pair; apply T_Map with (alphas := alphas); auto.
  - pose proof (is_closed_inst alphas G2 ltac:(exact H1) H2) as HcA2.
    pose proof (is_closed_inst betas G2 ltac:(rewrite <- H4; exact H1) H3) as HcB2.
    apply WF_Eq.
    + change (TySum (ty_inst betas G1) (ty_inst betas G2)) with (ty_inst betas (TySum G1 G2)).
      apply T_Map with (alphas := alphas); auto;
        [simpl; rewrite H0, H1; reflexivity | apply T_Inl; auto].
    + apply T_Inl; [exact HcB2 | apply T_Map with (alphas := alphas); auto].
  - pose proof (is_closed_inst alphas G1 ltac:(exact H0) H2) as HcA1.
    pose proof (is_closed_inst betas G1 ltac:(rewrite <- H4; exact H0) H3) as HcB1.
    apply WF_Eq.
    + change (TySum (ty_inst betas G1) (ty_inst betas G2)) with (ty_inst betas (TySum G1 G2)).
      apply T_Map with (alphas := alphas); auto;
        [simpl; rewrite H0, H1; reflexivity | apply T_Inr; auto].
    + apply T_Inr; [exact HcB1 | apply T_Map with (alphas := alphas); auto].
  - (* Ax_D5_Mu *)
    assert (HcMuA : is_closed (ty_inst alphas (TyMu H)) = true)
      by (apply is_closed_inst; [simpl; exact H1 | exact H2]).
    assert (HcMuB : is_closed (ty_inst betas (TyMu H)) = true)
      by (apply is_closed_inst; [simpl; rewrite <- H4; exact H1 | exact H3]).
    apply WF_Eq.
    + apply T_Map with (alphas := alphas); auto.
      change (ty_inst alphas (TyMu H)) with (TyMu (ty_subst (up_ty (list_ty_subst alphas)) H)).
      apply T_In; [exact HcMuA | exact H6].
    + change (ty_inst betas (TyMu H)) with (TyMu (ty_subst (up_ty (list_ty_subst betas)) H)).
      apply T_In; [exact HcMuB |].
      rewrite (unfold_mu_cons_ty_inst betas H ltac:(rewrite <- H4; exact H1) H3).
      rewrite (unfold_mu_cons_ty_inst alphas H H1 H2) in H6.
      apply (T_Map G H (ty_inst alphas (TyMu H) :: alphas) (ty_inst betas (TyMu H) :: betas) v _
               H0 H1);
        [ simpl; rewrite HcMuA, H2; reflexivity
        | simpl; rewrite HcMuB, H3; reflexivity
        | simpl; f_equal; exact H4
        | exact H6
        |].
      apply TB_Cons; [| exact H5].
      assert (HctxA : wf_ctx (ty_inst alphas (TyMu H) :: G) = true)
        by (unfold wf_ctx in *; simpl; rewrite HcMuA, H0; reflexivity).
      apply T_Map with (alphas := alphas); auto; [apply T_Var; [exact HctxA | reflexivity] |].
      eapply (proj2 has_type_ren_mut); eauto.
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    apply wf_fm_Iff; [apply WF_Sub; [exact H | apply T_Unit; exact Hctx] |].
    apply wf_fm_GuardEq; [exact Hctx | intros ->; apply WF_Eq; [exact H | apply T_Unit; exact Hctx]].
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    apply wf_fm_Iff; [apply WF_Sub; [exact H | apply T_Pair; auto] |].
    apply WF_Or; [apply WF_Or |];
      [ apply wf_fm_GuardEq; [exact Hctx | intros ->; apply WF_Eq; [exact H | apply T_Pair; auto]]
      | apply WF_Sub; auto
      | apply WF_Sub; auto ].
  - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
    apply wf_fm_Iff; [apply WF_Sub; [exact H0 | apply T_Inl; auto] |].
    apply WF_Or;
      [ apply wf_fm_GuardEq; [exact Hctx | intros ->; apply WF_Eq; [exact H0 | apply T_Inl; auto]]
      | apply WF_Sub; auto ].
  - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
    apply wf_fm_Iff; [apply WF_Sub; [exact H0 | apply T_Inr; auto] |].
    apply WF_Or;
      [ apply wf_fm_GuardEq; [exact Hctx | intros ->; apply WF_Eq; [exact H0 | apply T_Inr; auto]]
      | apply WF_Sub; auto ].
  - pose proof (has_type_wf_ctx _ _ _ H0) as Hctx.
    apply wf_fm_Iff; [apply WF_Sub; [exact H0 | apply T_In; auto] |].
    apply WF_Or;
      [ apply wf_fm_GuardEq; [exact Hctx | intros ->; apply WF_Eq; [exact H0 | apply T_In; auto]]
      | apply WF_Sub; auto ].
  - apply WF_Imp; [apply WF_And; apply WF_Sub; auto | apply WF_Sub; auto].
  - apply WF_Imp; [apply WF_Sub; auto | apply WF_Sub; eapply T_Norm; eauto].
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    apply WF_Eq; [apply T_Add; [apply has_type_ZeroN1; exact Hctx | exact H] | exact H].
  - apply WF_Eq; [apply T_Add; [apply has_type_Succ; exact H | exact H0] | apply has_type_Succ, T_Add; auto].
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    apply WF_Eq; [apply T_Mul; [apply has_type_ZeroN1; exact Hctx | exact H] | apply has_type_ZeroN1; exact Hctx].
  - apply WF_Eq; [apply T_Mul; [apply has_type_Succ; exact H | exact H0] | apply T_Add; [exact H0 | apply T_Mul; auto]].
  - apply WF_Eq; [eapply T_Norm, T_Unit; exact H | apply has_type_Succ, has_type_ZeroN1; exact H].
  - apply WF_Eq; [eapply T_Norm, T_Pair; eauto | apply has_type_Succ, T_Add; eapply T_Norm; eauto].
  - apply WF_Eq; [eapply T_Norm, T_Inl; eauto | apply has_type_Succ; eapply T_Norm; eauto].
  - apply WF_Eq; [eapply T_Norm, T_Inr; eauto | apply has_type_Succ; eapply T_Norm; eauto].
  - apply WF_Eq; [eapply T_Norm, T_In; eauto | apply has_type_Succ; eapply T_Norm; eauto].
  - pose proof (has_type_iter_step_cand G F sigma tau v t b H H0 H1 H2 H3) as Hcand.
    apply WF_Imp.
    + apply WF_Sub; eapply T_Norm; eauto.
    + apply WF_Eq; [eapply T_Iter; eauto; apply T_In; auto | exact Hcand].
  - apply wf_fm_SubInd; auto.
Qed.

Lemma muSi2_axiom_wf : forall i G phi,
  muSi2_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi Hax; destruct Hax.
  - eapply muPV_axiom_wf; eauto.
  - apply wf_fm_SubInd; auto.
Qed.

Theorem muPV_axiom_Delta0 : forall m G phi,
  muPV_axiom m G phi -> is_Delta0 phi.
Proof.
  intros m G phi Hax; destruct Hax;
    repeat match goal with
    | |- is_Delta0 (FmNot _) => apply is_Delta0_Not
    | |- is_Delta0 (FmIff _ _) => apply is_Delta0_Iff
    | |- is_Delta0 (FmGuardEq _ _ _) => apply is_Delta0_GuardEq
    | |- is_Delta0 (SubInd_fm _ _ _ _ _) => unfold SubInd_fm
    | |- is_Delta0 (ind_hyp_ante _ _ _) =>
        unfold ind_hyp_ante; destruct m; [destruct tau |]
    | |- is_Delta0 (FmBForallSub _ _ _ _) => apply D0_BForallSub
    | |- is_Delta0 (FmBExistsSub _ _ _ _) => apply D0_BExistsSub
    | |- is_Delta0 (FmBForallStrictSub _ _ _ _) => apply D0_BForallStrictSub
    | |- is_Delta0 (FmAnd _ _) => apply D0_And
    | |- is_Delta0 (FmOr _ _) => apply D0_Or
    | |- is_Delta0 (FmImp _ _) => apply D0_Imp
    | |- is_Delta0 (fm_ren _ _) => apply is_Delta0_ren
    | |- is_Delta0 _ => constructor
    end; auto.
Qed.

(** ** Standard-Model Tarski Semantics and Constructive [\Delta^{\sqsubset}_0] Decidability *)

Fixpoint sat_fm (eta : nat -> val) (phi : fm) : Prop :=
  match phi with
  | FmBot => False
  | FmTop => True
  | FmEq _ s t => eval_tm eta s = eval_tm eta t
  | FmSub sigma tau s t => sem_sub sigma (eval_tm eta s) tau (eval_tm eta t) = true
  | FmAnd a b => sat_fm eta a /\ sat_fm eta b
  | FmOr a b => sat_fm eta a \/ sat_fm eta b
  | FmImp a b => sat_fm eta a -> sat_fm eta b
  | FmForall sigma a => forall v, wf_val v sigma = true -> sat_fm (scons v eta) a
  | FmExists sigma a => exists v, wf_val v sigma = true /\ sat_fm (scons v eta) a
  end.

Lemma sat_fm_ext : forall phi eta1 eta2,
  (forall x, eta1 x = eta2 x) ->
  (sat_fm eta1 phi <-> sat_fm eta2 phi).
Proof.
  induction phi as [| | sig s t | sig tau s t | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | sig phi IHphi | sig phi IHphi];
    intros eta1 eta2 Hext; simpl; try tauto.
  - rewrite (eval_tm_ext s eta1 eta2 Hext), (eval_tm_ext t eta1 eta2 Hext); tauto.
  - rewrite (eval_tm_ext s eta1 eta2 Hext), (eval_tm_ext t eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - split; intros H v Hv;
      [apply (IHphi (scons v eta1) (scons v eta2)) | apply (IHphi (scons v eta2) (scons v eta1))];
      try (intros [|x]; simpl; auto); apply H; exact Hv.
  - split; intros [v [Hv Hsat]]; exists v; split; auto;
      [apply (IHphi (scons v eta1) (scons v eta2)) | apply (IHphi (scons v eta2) (scons v eta1))];
      try (intros [|x]; simpl; auto); exact Hsat.
Qed.

Lemma sat_fm_ren : forall phi eta xi,
  sat_fm eta (fm_ren xi phi) <-> sat_fm (fun x => eta (xi x)) phi.
Proof.
  induction phi; intros eta xi; simpl; try tauto.
  - rewrite !eval_tm_ren; tauto.
  - rewrite !eval_tm_ren; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - split; intros H v Hv.
    + pose proof (proj1 (IHphi (scons v eta) (up_ren xi)) (H v Hv)) as H1.
      eapply sat_fm_ext; [| exact H1]. intros [|x]; reflexivity.
    + apply (IHphi (scons v eta) (up_ren xi)).
      eapply sat_fm_ext; [| apply (H v Hv)]. intros [|x]; reflexivity.
  - split; intros [v [Hv Hsat]]; exists v; split; auto.
    + pose proof (proj1 (IHphi (scons v eta) (up_ren xi)) Hsat) as H1.
      eapply sat_fm_ext; [| exact H1]. intros [|x]; reflexivity.
    + apply (IHphi (scons v eta) (up_ren xi)).
      eapply sat_fm_ext; [| exact Hsat]. intros [|x]; reflexivity.
Qed.

Lemma sat_fm_shift : forall phi v eta,
  sat_fm (scons v eta) (fm_shift phi) <-> sat_fm eta phi.
Proof.
  intros phi v eta. unfold fm_shift.
  rewrite sat_fm_ren.
  apply sat_fm_ext; intro x; reflexivity.
Qed.

Lemma sat_fm_subst : forall phi eta sub,
  sat_fm eta (fm_subst sub phi) <-> sat_fm (fun x => eval_tm eta (sub x)) phi.
Proof.
  induction phi; intros eta sub; simpl; try tauto.
  - rewrite !eval_tm_subst; tauto.
  - rewrite !eval_tm_subst; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - split; intros H v Hv.
    + pose proof (proj1 (IHphi (scons v eta) (up_tm sub)) (H v Hv)) as H1.
      eapply sat_fm_ext; [| exact H1].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
    + apply (IHphi (scons v eta) (up_tm sub)).
      eapply sat_fm_ext; [| apply (H v Hv)].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
  - split; intros [v [Hv Hsat]]; exists v; split; auto.
    + pose proof (proj1 (IHphi (scons v eta) (up_tm sub)) Hsat) as H1.
      eapply sat_fm_ext; [| exact H1].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
    + apply (IHphi (scons v eta) (up_tm sub)).
      eapply sat_fm_ext; [| exact Hsat].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
Qed.

Lemma sat_fm_subst0 : forall arg phi eta,
  sat_fm eta (fm_subst0 arg phi) <-> sat_fm (scons (eval_tm eta arg) eta) phi.
Proof.
  intros arg phi eta. unfold fm_subst0.
  rewrite sat_fm_subst.
  apply sat_fm_ext; intros [|x]; reflexivity.
Qed.

(** *** Constructive Decidability of [\Delta^{\sqsubset}_0] in [\mathfrak{M}] *)

Lemma sem_sub_wf : forall y sigma x tau,
  wf_val y tau = true ->
  sem_sub sigma x tau y = true ->
  wf_val x sigma = true.
Proof.
  induction y; intros sigma x tau Hy Hsub; simpl in Hsub;
    apply orb_true_iff in Hsub as [Heq | Hrest].
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev; subst; exact Hy.
  - destruct tau; discriminate.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev; subst; exact Hy.
  - destruct tau; try discriminate; simpl in Hy; eapply IHy; eauto.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev; subst; exact Hy.
  - destruct tau; try discriminate; simpl in Hy; eapply IHy; eauto.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev; subst; exact Hy.
  - destruct tau; try discriminate; simpl in Hy.
    apply andb_true_iff in Hy as [Hy1 Hy2].
    apply orb_true_iff in Hrest as [H1 | H2]; [eapply IHy1 | eapply IHy2]; eauto.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev; subst; exact Hy.
  - destruct tau; try discriminate; simpl in Hy; eapply IHy; eauto.
Qed.

Lemma sem_strict_sub_size_lt : forall y sigma x tau,
  sem_sub sigma x tau y = true ->
  (sigma = tau -> x <> y) ->
  val_size x < val_size y.
Proof.
  intros y sigma x tau Hsub Hneq.
  destruct y; simpl in Hsub; apply orb_true_iff in Hsub as [Heq | Hrest].
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev.
    exfalso; apply (Hneq Et Ev).
  - destruct tau; discriminate.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev.
    exfalso; apply (Hneq Et Ev).
  - destruct tau; try discriminate.
    pose proof (sem_sub_size_le y sigma x tau1 Hrest); simpl; lia.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev.
    exfalso; apply (Hneq Et Ev).
  - destruct tau; try discriminate.
    pose proof (sem_sub_size_le y sigma x tau2 Hrest); simpl; lia.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev.
    exfalso; apply (Hneq Et Ev).
  - destruct tau; try discriminate.
    apply orb_true_iff in Hrest as [H1 | H2].
    + pose proof (sem_sub_size_le y1 sigma x tau1 H1); simpl; lia.
    + pose proof (sem_sub_size_le y2 sigma x tau2 H2); simpl; lia.
  - apply andb_true_iff in Heq as [Et Ev]; apply ty_eqb_eq in Et; apply val_eqb_eq in Ev.
    exfalso; apply (Hneq Et Ev).
  - destruct tau; try discriminate.
    pose proof (sem_sub_size_le y sigma x (unfold_mu tau) Hrest); simpl; lia.
Qed.

Lemma finite_dec_forall : forall (L : list val) (P : val -> Prop),
  (forall v, In v L -> P v \/ ~ P v) ->
  (forall v, In v L -> P v) \/ ~ (forall v, In v L -> P v).
Proof.
  induction L as [|a L' IH]; intros P HP.
  - left; intros v [].
  - destruct (HP a (or_introl eq_refl)) as [HPa | HnPa].
    + destruct (IH P (fun v Hv => HP v (or_intror Hv))) as [Hall | Hnall].
      * left; intros v [<- | Hv]; auto.
      * right; intro H; apply Hnall; intros v Hv; apply H; right; exact Hv.
    + right; intro H; apply HnPa, H; left; reflexivity.
Qed.

Lemma finite_dec_exists : forall (L : list val) (P : val -> Prop),
  (forall v, In v L -> P v \/ ~ P v) ->
  (exists v, In v L /\ P v) \/ (forall v, In v L -> ~ P v).
Proof.
  induction L as [|a L' IH]; intros P HP.
  - right; intros v []; contradiction.
  - destruct (HP a (or_introl eq_refl)) as [HPa | HnPa].
    + left; exists a; split; [left; reflexivity | exact HPa].
    + destruct (IH P (fun v Hv => HP v (or_intror Hv))) as [[v [Hv HPv]] | Hnone].
      * left; exists v; split; [right; exact Hv | exact HPv].
      * right; intros v [<- | Hv]; [exact HnPa | apply (Hnone v Hv)].
Qed.

Lemma sat_StrictSub_dec : forall eta sigma tau s t,
  sat_fm eta (FmStrictSub sigma tau s t) \/ ~ sat_fm eta (FmStrictSub sigma tau s t).
Proof.
  intros eta sigma tau s t. unfold FmStrictSub.
  destruct (ty_eqb sigma tau); simpl.
  - destruct (sem_sub sigma (eval_tm eta s) sigma (eval_tm eta t)) eqn:Esub.
    + destruct (val_eq_dec (eval_tm eta s) (eval_tm eta t)) as [Heq | Hneq].
      * right; intros [_ Hn]; apply Hn; exact Heq.
      * left; split; [reflexivity | exact Hneq].
    + right; intros [H _]; congruence.
  - destruct (sem_sub sigma (eval_tm eta s) tau (eval_tm eta t));
      [left; reflexivity | right; discriminate].
Qed.

Lemma sat_StrictSub_implies_sub : forall eta sigma tau s t,
  sat_fm eta (FmStrictSub sigma tau s t) ->
  sem_sub sigma (eval_tm eta s) tau (eval_tm eta t) = true.
Proof.
  intros eta sigma tau s t. unfold FmStrictSub.
  destruct (ty_eqb sigma tau) eqn:E; simpl.
  - apply ty_eqb_eq in E; subst tau; intros [H _]; exact H.
  - intro H; exact H.
Qed.

Theorem Delta0_sat_dec : forall phi G eta,
  is_Delta0 phi ->
  wf_fm G phi ->
  wf_env G eta ->
  sat_fm eta phi \/ ~ sat_fm eta phi.
Proof.
  intros phi G eta H0.
  revert G eta.
  induction H0; intros G eta Hwf Heta.
  - right; simpl; tauto.
  - left; simpl; tauto.
  - simpl; destruct (val_eq_dec (eval_tm eta s) (eval_tm eta t)); [left | right]; assumption.
  - simpl; destruct (sem_sub sigma (eval_tm eta s) tau (eval_tm eta t));
      [left; reflexivity | right; discriminate].
  - destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta);
      try (left; tauto); right; tauto.
  - destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta);
      try (left; tauto); right; tauto.
  - destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta);
      try (left; tauto); right; tauto.
  - (* D0_BForallSub *)
    inversion Hwf as [| | | | | | | G0 sig0 body0 Hsig Hbody |]; subst.
    inversion Hbody as [| | | | | | G1 g0 p0 Hguard Hwphi | |]; subst.
    inversion Hguard as [| | | G2 sig1 tau1 v0 ts _ Hts | | | | |]; subst.
    destruct (is_inhabited sigma) eqn:Einh.
    + assert (Hvt : wf_val (eval_tm eta t) tau = true).
      { pose proof (default_val_wf sigma Hsig Einh) as Hd0.
        pose proof (eval_tm_wf _ _ _ (scons (default_val sigma) eta) Hts
                      (wf_env_cons G eta _ sigma Hd0 Heta)) as Hwft.
        unfold tm_shift in Hwft; rewrite eval_tm_ren in Hwft; exact Hwft. }
      set (L := enum_subs sigma tau (eval_tm eta t)).
      assert (Hdec : forall v, In v L -> sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
      { intros v Hv. apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
      destruct (finite_dec_forall L (fun v => sat_fm (scons v eta) phi) Hdec) as [Hall | Hnall].
      * left; simpl; intros v Hwv Hsub.
        unfold tm_shift in Hsub; rewrite eval_tm_ren in Hsub.
        apply Hall; unfold L; apply enum_subs_spec; exact Hsub.
      * right; simpl; intro Hfa; apply Hnall; intros v Hv.
        unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        apply (Hfa v Hwv). unfold tm_shift; rewrite eval_tm_ren; exact Hv.
    + left; simpl; intros v Hwv; apply wf_val_implies_inhabited in Hwv; congruence.
  - (* D0_BExistsSub *)
    inversion Hwf as [| | | | | | | | G0 sig0 body0 Hsig Hbody]; subst.
    inversion Hbody as [| | | | G1 g0 p0 Hguard Hwphi | | | |]; subst.
    inversion Hguard as [| | | G2 sig1 tau1 v0 ts _ Hts | | | | |]; subst.
    destruct (is_inhabited sigma) eqn:Einh.
    + assert (Hvt : wf_val (eval_tm eta t) tau = true).
      { pose proof (default_val_wf sigma Hsig Einh) as Hd0.
        pose proof (eval_tm_wf _ _ _ (scons (default_val sigma) eta) Hts
                      (wf_env_cons G eta _ sigma Hd0 Heta)) as Hwft.
        unfold tm_shift in Hwft; rewrite eval_tm_ren in Hwft; exact Hwft. }
      set (L := enum_subs sigma tau (eval_tm eta t)).
      assert (Hdec : forall v, In v L -> sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
      { intros v Hv. apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
      destruct (finite_dec_exists L (fun v => sat_fm (scons v eta) phi) Hdec) as [[v [Hv HPv]] | Hnone].
      * unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        left; simpl; exists v; split; [exact Hwv | split; [| exact HPv]].
        unfold tm_shift; rewrite eval_tm_ren; exact Hv.
      * right; simpl; intros [v [_ [Hsub HPv]]].
        unfold tm_shift in Hsub; rewrite eval_tm_ren in Hsub.
        apply (Hnone v); [unfold L; apply enum_subs_spec; exact Hsub | exact HPv].
    + right; simpl; intros [v [Hwv _]]; apply wf_val_implies_inhabited in Hwv; congruence.
  - (* D0_BForallStrictSub *)
    inversion Hwf as [| | | | | | | G0 sig0 body0 Hsig Hbody |]; subst.
    inversion Hbody as [| | | | | | G1 g0 p0 Hguard Hwphi | |]; subst.
    assert (Hts : has_type (sigma :: G) (tm_shift t) tau).
    { unfold FmStrictSub in Hguard.
      destruct (ty_eqb sigma tau) eqn:Est.
      - apply ty_eqb_eq in Est; subst tau.
        inversion Hguard as [| | | | G2 a0 b0 Ha _ | | | |]; subst.
        inversion Ha; subst; assumption.
      - inversion Hguard; subst; assumption. }
    destruct (is_inhabited sigma) eqn:Einh.
    + assert (Hvt : wf_val (eval_tm eta t) tau = true).
      { pose proof (default_val_wf sigma Hsig Einh) as Hd0.
        pose proof (eval_tm_wf _ _ _ (scons (default_val sigma) eta) Hts
                      (wf_env_cons G eta _ sigma Hd0 Heta)) as Hwft.
        unfold tm_shift in Hwft; rewrite eval_tm_ren in Hwft; exact Hwft. }
      set (L := enum_subs sigma tau (eval_tm eta t)).
      set (P := fun v => sat_fm (scons v eta) (FmStrictSub sigma tau (TmVar 0) (tm_shift t)) ->
                         sat_fm (scons v eta) phi).
      assert (Hdec : forall v, In v L -> P v \/ ~ P v).
      { intros v Hv. unfold P.
        unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        destruct (sat_StrictSub_dec (scons v eta) sigma tau (TmVar 0) (tm_shift t)) as [Hs | Hns];
          [| left; intro H; contradiction].
        destruct (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)) as [Hp | Hnp];
          [left; auto | right; tauto]. }
      destruct (finite_dec_forall L P Hdec) as [Hall | Hnall].
      * left; simpl; intros v Hwv Hs.
        pose proof (sat_StrictSub_implies_sub _ _ _ _ _ Hs) as Hsub.
        simpl in Hsub; unfold tm_shift in Hsub; rewrite eval_tm_ren in Hsub.
        apply (Hall v); [unfold L; apply enum_subs_spec; exact Hsub | exact Hs].
      * right; simpl; intro Hfa; apply Hnall; intros v Hv; unfold P; intro Hs.
        unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        apply (Hfa v Hwv Hs).
    + left; simpl; intros v Hwv; apply wf_val_implies_inhabited in Hwv; congruence.
  - (* D0_BExistsStrictSub *)
    inversion Hwf as [| | | | | | | | G0 sig0 body0 Hsig Hbody]; subst.
    inversion Hbody as [| | | | G1 g0 p0 Hguard Hwphi | | | |]; subst.
    assert (Hts : has_type (sigma :: G) (tm_shift t) tau).
    { unfold FmStrictSub in Hguard.
      destruct (ty_eqb sigma tau) eqn:Est.
      - apply ty_eqb_eq in Est; subst tau.
        inversion Hguard as [| | | | G2 a0 b0 Ha _ | | | |]; subst.
        inversion Ha; subst; assumption.
      - inversion Hguard; subst; assumption. }
    destruct (is_inhabited sigma) eqn:Einh.
    + assert (Hvt : wf_val (eval_tm eta t) tau = true).
      { pose proof (default_val_wf sigma Hsig Einh) as Hd0.
        pose proof (eval_tm_wf _ _ _ (scons (default_val sigma) eta) Hts
                      (wf_env_cons G eta _ sigma Hd0 Heta)) as Hwft.
        unfold tm_shift in Hwft; rewrite eval_tm_ren in Hwft; exact Hwft. }
      set (L := enum_subs sigma tau (eval_tm eta t)).
      set (P := fun v => sat_fm (scons v eta) (FmStrictSub sigma tau (TmVar 0) (tm_shift t)) /\
                         sat_fm (scons v eta) phi).
      assert (Hdec : forall v, In v L -> P v \/ ~ P v).
      { intros v Hv. unfold P.
        unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        destruct (sat_StrictSub_dec (scons v eta) sigma tau (TmVar 0) (tm_shift t)) as [Hs | Hns];
          [| right; tauto].
        destruct (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)) as [Hp | Hnp];
          [left; tauto | right; tauto]. }
      destruct (finite_dec_exists L P Hdec) as [[v [Hv [Hs Hp]]] | Hnone].
      * unfold L in Hv; apply enum_subs_spec in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hvt Hv) as Hwv.
        left; simpl; exists v; split; [exact Hwv | split; auto].
      * right; simpl; intros [v [_ [Hs Hp]]].
        pose proof (sat_StrictSub_implies_sub _ _ _ _ _ Hs) as Hsub.
        simpl in Hsub; unfold tm_shift in Hsub; rewrite eval_tm_ren in Hsub.
        apply (Hnone v); [unfold L; apply enum_subs_spec; exact Hsub | split; auto].
    + right; simpl; intros [v [Hwv _]]; apply wf_val_implies_inhabited in Hwv; congruence.
Qed.

(** *** Double-Negation-Stable Classical Tarski Semantics [sat_cl] *)

Fixpoint sat_cl (eta : nat -> val) (phi : fm) : Prop :=
  match phi with
  | FmBot => False
  | FmTop => True
  | FmEq _ s t => eval_tm eta s = eval_tm eta t
  | FmSub sigma tau s t => sem_sub sigma (eval_tm eta s) tau (eval_tm eta t) = true
  | FmAnd a b => sat_cl eta a /\ sat_cl eta b
  | FmOr a b => ~ (~ sat_cl eta a /\ ~ sat_cl eta b)
  | FmImp a b => sat_cl eta a -> sat_cl eta b
  | FmForall sigma a => forall v, wf_val v sigma = true -> sat_cl (scons v eta) a
  | FmExists sigma a => ~ (forall v, wf_val v sigma = true -> ~ sat_cl (scons v eta) a)
  end.

Lemma sat_cl_stable : forall phi eta,
  ~ ~ sat_cl eta phi -> sat_cl eta phi.
Proof.
  induction phi as [| | sig s t | sig tau s t | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | sig phi IHphi | sig phi IHphi];
    intros eta Hnn; simpl in *.
  - apply Hnn; intro H; exact H.
  - exact I.
  - destruct (val_eq_dec (eval_tm eta s) (eval_tm eta t)) as [Heq | Hneq];
      [exact Heq | exfalso; apply Hnn; exact Hneq].
  - destruct (sem_sub sig (eval_tm eta s) tau (eval_tm eta t));
      [reflexivity | exfalso; apply Hnn; discriminate].
  - split; [apply IHphi1 | apply IHphi2]; tauto.
  - intro H; apply Hnn; intro H2; apply H2; exact H.
  - intro Ha; apply IHphi2; intro Hnb; apply Hnn; intro Hab; apply Hnb, Hab; exact Ha.
  - intros v Hv; apply IHphi; intro Hna; apply Hnn; intro Hall; apply Hna, (Hall v Hv).
  - intro Hall; apply Hnn; intro H2; apply H2; exact Hall.
Qed.

Lemma sat_cl_ext : forall phi eta1 eta2,
  (forall x, eta1 x = eta2 x) ->
  (sat_cl eta1 phi <-> sat_cl eta2 phi).
Proof.
  induction phi as [| | sig s t | sig tau s t | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | phi1 IHphi1 phi2 IHphi2 | sig phi IHphi | sig phi IHphi];
    intros eta1 eta2 Hext; simpl; try tauto.
  - rewrite (eval_tm_ext s eta1 eta2 Hext), (eval_tm_ext t eta1 eta2 Hext); tauto.
  - rewrite (eval_tm_ext s eta1 eta2 Hext), (eval_tm_ext t eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - rewrite (IHphi1 eta1 eta2 Hext), (IHphi2 eta1 eta2 Hext); tauto.
  - split; intros H v Hv;
      [apply (IHphi (scons v eta1) (scons v eta2)) | apply (IHphi (scons v eta2) (scons v eta1))];
      try (intros [|x]; simpl; auto); apply H; exact Hv.
  - split; intros H Hall; apply H; intros v Hv; intro Hsat; apply (Hall v Hv);
      [apply (IHphi (scons v eta2) (scons v eta1)) | apply (IHphi (scons v eta1) (scons v eta2))];
      try (intros [|x]; simpl; auto); exact Hsat.
Qed.

Lemma sat_cl_ren : forall phi eta xi,
  sat_cl eta (fm_ren xi phi) <-> sat_cl (fun x => eta (xi x)) phi.
Proof.
  induction phi; intros eta xi; simpl; try tauto.
  - rewrite !eval_tm_ren; tauto.
  - rewrite !eval_tm_ren; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - split; intros H v Hv.
    + pose proof (proj1 (IHphi (scons v eta) (up_ren xi)) (H v Hv)) as H1.
      eapply sat_cl_ext; [| exact H1]. intros [|x]; reflexivity.
    + apply (IHphi (scons v eta) (up_ren xi)).
      eapply sat_cl_ext; [| apply (H v Hv)]. intros [|x]; reflexivity.
  - split; intros H Hall; apply H; intros v Hv Hsat; apply (Hall v Hv).
    + pose proof (proj1 (IHphi (scons v eta) (up_ren xi)) Hsat) as H1.
      eapply sat_cl_ext; [| exact H1]. intros [|x]; reflexivity.
    + apply (IHphi (scons v eta) (up_ren xi)).
      eapply sat_cl_ext; [| exact Hsat]. intros [|x]; reflexivity.
Qed.

Lemma sat_cl_shift : forall phi v eta,
  sat_cl (scons v eta) (fm_shift phi) <-> sat_cl eta phi.
Proof.
  intros phi v eta. unfold fm_shift.
  rewrite sat_cl_ren.
  apply sat_cl_ext; intro x; reflexivity.
Qed.

Lemma sat_cl_subst : forall phi eta sub,
  sat_cl eta (fm_subst sub phi) <-> sat_cl (fun x => eval_tm eta (sub x)) phi.
Proof.
  induction phi; intros eta sub; simpl; try tauto.
  - rewrite !eval_tm_subst; tauto.
  - rewrite !eval_tm_subst; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - rewrite IHphi1, IHphi2; tauto.
  - split; intros H v Hv.
    + pose proof (proj1 (IHphi (scons v eta) (up_tm sub)) (H v Hv)) as H1.
      eapply sat_cl_ext; [| exact H1].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
    + apply (IHphi (scons v eta) (up_tm sub)).
      eapply sat_cl_ext; [| apply (H v Hv)].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
  - split; intros H Hall; apply H; intros v Hv Hsat; apply (Hall v Hv).
    + pose proof (proj1 (IHphi (scons v eta) (up_tm sub)) Hsat) as H1.
      eapply sat_cl_ext; [| exact H1].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
    + apply (IHphi (scons v eta) (up_tm sub)).
      eapply sat_cl_ext; [| exact Hsat].
      intros [|x]; simpl; [reflexivity | rewrite eval_tm_ren; reflexivity].
Qed.

Lemma sat_cl_subst0 : forall arg phi eta,
  sat_cl eta (fm_subst0 arg phi) <-> sat_cl (scons (eval_tm eta arg) eta) phi.
Proof.
  intros arg phi eta. unfold fm_subst0.
  rewrite sat_cl_subst.
  apply sat_cl_ext; intros [|x]; reflexivity.
Qed.

Lemma sat_cl_StrictSub_iff : forall eta sigma tau s t,
  sat_cl eta (FmStrictSub sigma tau s t) <->
  sat_fm eta (FmStrictSub sigma tau s t).
Proof.
  intros eta sigma tau s t. unfold FmStrictSub.
  destruct (ty_eqb sigma tau); simpl; tauto.
Qed.

(** Constructive agreement of [sat_cl] and [sat_fm] on all [\Delta^{\sqsubset}_0] formulas *)
Theorem sat_cl_iff_sat_Delta0 : forall phi G eta,
  is_Delta0 phi ->
  wf_fm G phi ->
  wf_env G eta ->
  (sat_cl eta phi <-> sat_fm eta phi).
Proof.
  intros phi G eta H0.
  revert G eta.
  induction H0 as
    [ | | sig s t | sig tau s t
    | phi psi H0_1 IHis_Delta0_1 H0_2 IHis_Delta0_2
    | phi psi H0_1 IHis_Delta0_1 H0_2 IHis_Delta0_2
    | phi psi H0_1 IHis_Delta0_1 H0_2 IHis_Delta0_2
    | sigma tau t phi H0 IHis_Delta0
    | sigma tau t phi H0 IHis_Delta0
    | sigma tau t phi H0 IHis_Delta0
    | sigma tau t phi H0 IHis_Delta0 ];
    intros G eta Hwf Heta; try (simpl; tauto).
  - destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta); tauto.
  - destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta).
    destruct (Delta0_sat_dec phi G eta H0_1 Hw1 Heta),
             (Delta0_sat_dec psi G eta H0_2 Hw2 Heta); tauto.
  - destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IHis_Delta0_1 G eta Hw1 Heta), (IHis_Delta0_2 G eta Hw2 Heta); tauto.
  - (* D0_BForallSub *)
    inversion Hwf as [| | | | | | | G0 sig0 body0 Hsig Hbody |]; subst.
    inversion Hbody as [| | | | | | G1 g0 p0 _ Hwphi | |]; subst.
    simpl; split; intros H v Hv Hsub.
    + apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)).
      apply (H v Hv Hsub).
    + apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)).
      apply (H v Hv Hsub).
  - (* D0_BExistsSub *)
    inversion Hwf as [| | | | | | | | G0 sig0 body0 Hsig Hbody]; subst.
    inversion Hbody as [| | | | G1 g0 p0 _ Hwphi | | | |]; subst.
    split.
    + intro Hcl.
      destruct (Delta0_sat_dec (FmBExistsSub sigma tau t phi) G eta
                  (D0_BExistsSub sigma tau t phi H0) Hwf Heta) as [Hyes | Hno]; [exact Hyes |].
      exfalso; apply Hcl; intros v Hv [Hsub Hcl_phi].
      apply Hno; simpl; exists v; split; [exact Hv | split; [exact Hsub |]].
      apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
        exact Hcl_phi.
    + simpl; intros [v [Hv [Hsub Hfm]]] Hall.
      apply (Hall v Hv); split; [exact Hsub |].
      apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
        exact Hfm.
  - (* D0_BForallStrictSub *)
    inversion Hwf as [| | | | | | | G0 sig0 body0 Hsig Hbody |]; subst.
    inversion Hbody as [| | | | | | G1 g0 p0 _ Hwphi | |]; subst.
    simpl; split; intros H v Hv Hs.
    + apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)).
      apply (H v Hv). apply sat_cl_StrictSub_iff; exact Hs.
    + apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)).
      apply (H v Hv). apply sat_cl_StrictSub_iff; exact Hs.
  - (* D0_BExistsStrictSub *)
    inversion Hwf as [| | | | | | | | G0 sig0 body0 Hsig Hbody]; subst.
    inversion Hbody as [| | | | G1 g0 p0 _ Hwphi | | | |]; subst.
    split.
    + intro Hcl.
      destruct (Delta0_sat_dec (FmBExistsStrictSub sigma tau t phi) G eta
                  (D0_BExistsStrictSub sigma tau t phi H0) Hwf Heta) as [Hyes | Hno]; [exact Hyes |].
      exfalso; apply Hcl; intros v Hv [Hs Hcl_phi].
      apply Hno; simpl; exists v; split; [exact Hv | split; [apply sat_cl_StrictSub_iff; exact Hs |]].
      apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
        exact Hcl_phi.
    + simpl; intros [v [Hv [Hs Hfm]]] Hall.
      apply (Hall v Hv); split; [apply sat_cl_StrictSub_iff; exact Hs |].
      apply (IHis_Delta0 (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
        exact Hfm.
Qed.

(** ** Standard-Model Soundness of Non-Logical Axioms and Deductive Systems *)

Lemma wf_ty_unfold_mu_k : forall H k,
  wf_ty (S k) H = true ->
  wf_ty k (unfold_mu H) = true.
Proof.
  intros H k Hwf. unfold unfold_mu, ty_subst0.
  apply (wf_ty_subst H (S k) k); [exact Hwf |].
  intros [|i] Hi; simpl; [exact Hwf | apply Nat.ltb_lt; lia].
Qed.

Lemma eval_map_ext_wf : forall v G k fs1 fs2,
  wf_ty k G = true ->
  (forall i a, i < k -> fs1 i a = fs2 i a) ->
  eval_map fs1 v G = eval_map fs2 v G.
Proof.
  induction v; intros G k fs1 fs2 Hwf Hext; destruct G; simpl in *; auto;
    try (apply Nat.ltb_lt in Hwf; apply Hext; exact Hwf).
  - apply andb_true_iff in Hwf as [H1 _]; f_equal; eapply IHv; eauto.
  - apply andb_true_iff in Hwf as [_ H2]; f_equal; eapply IHv; eauto.
  - apply andb_true_iff in Hwf as [H1 H2]; f_equal; [eapply IHv1 | eapply IHv2]; eauto.
  - f_equal; eapply IHv; [apply wf_ty_unfold_mu_k; exact Hwf | exact Hext].
Qed.

Lemma sat_GuardEq_iff : forall eta sigma tau s v_rhs,
  eval_tm eta s = eval_tm eta s ->
  (sat_fm eta (FmGuardEq sigma tau (FmEq sigma s v_rhs)) <->
   (ty_eqb sigma tau && val_eqb (eval_tm eta s) (eval_tm eta v_rhs) = true)).
Proof.
  intros eta sigma tau s v_rhs _.
  unfold FmGuardEq.
  destruct (ty_eqb sigma tau) eqn:Est; simpl.
  - split; intro H.
    + rewrite H, val_eqb_refl; reflexivity.
    + apply val_eqb_eq; exact H.
  - split; [contradiction | discriminate].
Qed.

Lemma sat_SubInd_gen : forall (sat : (nat -> val) -> fm -> Prop) m G tau rho u phi eta,
  (forall psi eta1 eta2, (forall x, eta1 x = eta2 x) -> (sat eta1 psi <-> sat eta2 psi)) ->
  (forall psi eta0 xi, sat eta0 (fm_ren xi psi) <-> sat (fun x => eta0 (xi x)) psi) ->
  (forall a b eta0, sat eta0 (FmImp a b) <-> (sat eta0 a -> sat eta0 b)) ->
  (forall sig a eta0, sat eta0 (FmForall sig a) <-> (forall v, wf_val v sig = true -> sat (scons v eta0) a)) ->
  (forall sig1 tau1 s1 t1 eta0,
      sat eta0 (FmSub sig1 tau1 s1 t1) <->
      sem_sub sig1 (eval_tm eta0 s1) tau1 (eval_tm eta0 t1) = true) ->
  (forall sig1 tau1 s1 t1 eta0,
      sat eta0 (FmStrictSub sig1 tau1 s1 t1) <->
      sat_fm eta0 (FmStrictSub sig1 tau1 s1 t1)) ->
  has_type G u rho ->
  wf_env G eta ->
  sat eta (SubInd_fm m tau rho u phi).
Proof.
  intros sat m G tau rho u phi eta Hext Hren Himp Hfa Hsub Hssub Hu Heta.
  unfold SubInd_fm, FmBForallSub.
  apply Himp; intro Hstep.
  apply Hfa; intros vx Hwvx.
  apply Himp; intro Hx_sub_u.
  apply Hsub in Hx_sub_u; simpl in Hx_sub_u.
  unfold tm_shift in Hx_sub_u; rewrite eval_tm_ren in Hx_sub_u.
  assert (Hstrong : forall k vx0,
    val_size vx0 <= k ->
    wf_val vx0 tau = true ->
    sem_sub tau vx0 rho (eval_tm eta u) = true ->
    sat (scons vx0 eta) phi).
  { induction k as [|k IHk]; intros vx0 Hsz Hw0 Hsub0.
    - pose proof (val_size_pos vx0); lia.
    - pose proof (proj1 (Hfa _ _ eta) Hstep vx0 Hw0) as Hstep0.
      assert (Hsub0_sat : sat (scons vx0 eta) (FmSub tau rho (TmVar 0) (tm_shift u)))
        by (apply Hsub; simpl; unfold tm_shift; rewrite eval_tm_ren; exact Hsub0).
      pose proof (proj1 (Himp _ _ (scons vx0 eta)) Hstep0 Hsub0_sat) as Hstep1.
      apply (proj1 (Himp _ _ (scons vx0 eta)) Hstep1).
      unfold ind_hyp_ante.
      destruct m; [destruct tau |];
        try (unfold FmBForallStrictSub;
             apply Hfa; intros vy Hwy;
             apply Himp; intro Hy_ss;
             apply Hssub in Hy_ss;
             unfold FmStrictSub in Hy_ss; rewrite ty_eqb_refl in Hy_ss; simpl in Hy_ss;
             destruct Hy_ss as [Hy_sub Hy_neq];
             unfold tm_shift in Hy_sub, Hy_neq; simpl in Hy_sub, Hy_neq;
             pose proof (sem_strict_sub_size_lt vx0 _ vy _ Hy_sub (fun _ => Hy_neq)) as Hlt;
             pose proof (sem_sub_trans _ _ _ _ _ _ Hy_sub Hsub0) as Hy_u;
             apply Hren;
             eapply Hext; [| apply (IHk vy ltac:(lia) Hwy Hy_u)];
             intros [|j]; reflexivity).
      (* Remaining case: Intuitionistic, TyMu tau *)
      unfold FmBForallSub.
      apply Hfa; intros vy Hwy.
      apply Himp; intro Hy_sub.
      apply Hsub in Hy_sub; simpl in Hy_sub.
      destruct vx0 as [| | | | vz]; simpl in Hw0; try discriminate.
      simpl in Hy_sub.
      pose proof (sem_sub_size_le vz (TyMu tau) vy (unfold_mu tau) Hy_sub) as Hle.
      simpl in Hsz.
      assert (Hy_u : sem_sub (TyMu tau) vy rho (eval_tm eta u) = true).
      { eapply sem_sub_trans; [| exact Hsub0].
        simpl; apply orb_true_iff; right; exact Hy_sub. }
      apply Hren.
      eapply Hext; [| apply (IHk vy ltac:(lia) Hwy Hy_u)].
      intros [|j]; reflexivity. }
  apply (Hstrong (val_size vx)); auto.
Qed.

Lemma eval_tm_shift : forall v eta t,
  eval_tm (scons v eta) (tm_shift t) = eval_tm eta t.
Proof.
  intros v eta t. unfold tm_shift.
  rewrite eval_tm_ren. apply eval_tm_ext; intro x; reflexivity.
Qed.

Theorem muPV_axiom_sound : forall m G phi eta,
  muPV_axiom m G phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros m G phi eta Hax Heta.
  destruct Hax.
  - (* Ax_D1_Zero *)
    simpl; pose proof (eval_tm_wf G r TyZero eta H Heta) as Hw.
    destruct (eval_tm eta r); discriminate.
  - (* Ax_D1_One *)
    simpl; pose proof (eval_tm_wf G r TyOne eta H Heta) as Hw.
    destruct (eval_tm eta r); try discriminate; reflexivity.
  - (* Ax_D2_Fst *) reflexivity.
  - (* Ax_D2_Snd *) reflexivity.
  - (* Ax_D2_Eta *)
    simpl; pose proof (eval_tm_wf G z (TyProd sigma tau) eta H Heta) as Hw.
    destruct (eval_tm eta z); try discriminate; reflexivity.
  - (* Ax_D3_BetaL *)
    simpl; symmetry; apply eval_tm_subst0.
  - (* Ax_D3_BetaR *)
    simpl; symmetry; apply eval_tm_subst0.
  - (* Ax_D3_Disj *) simpl; discriminate.
  - (* Ax_D3_Exhaust *)
    simpl.
    pose proof (eval_tm_wf G z (TySum sigma tau) eta H Heta) as Hw.
    destruct (eval_tm eta z) as [| a | b | |] eqn:Ez; simpl in Hw; try discriminate.
    + left; exists a; split; [exact Hw |].
      rewrite !eval_tm_shift, Ez.
      split; [simpl; apply orb_true_iff; right; apply sem_sub_refl | reflexivity].
    + right; exists b; split; [exact Hw |].
      rewrite !eval_tm_shift, Ez.
      split; [simpl; apply orb_true_iff; right; apply sem_sub_refl | reflexivity].
  - (* Ax_D4_Beta *) reflexivity.
  - (* Ax_D4_Eta *)
    simpl; pose proof (eval_tm_wf G u (TyMu F) eta H Heta) as Hw.
    destruct (eval_tm eta u); try discriminate; reflexivity.
  - (* Ax_D5_Var *)
    cbn [sat_fm].
    rewrite eval_tm_map_eq, eval_map_var.
    unfold eval_branch_list; rewrite H6.
    symmetry; apply eval_tm_subst0.
  - (* Ax_D5_One *) reflexivity.
  - (* Ax_D5_Prod *) reflexivity.
  - (* Ax_D5_SumL *) reflexivity.
  - (* Ax_D5_SumR *) reflexivity.
  - (* Ax_D5_Mu *)
    cbn [sat_fm].
    rewrite eval_tm_map_eq.
    replace (eval_tm eta (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) v))
      with (VFold (eval_tm eta v)) by reflexivity.
    simpl eval_map.
    replace (eval_tm eta
              (TmIn (ty_subst (up_ty (list_ty_subst betas)) H)
                    (TmMap H v (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs))))
      with (VFold (eval_tm eta
                    (TmMap H v (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) bs) :: bs))))
      by reflexivity.
    rewrite eval_tm_map_eq.
    f_equal.
    unfold unfold_mu, ty_subst0.
    rewrite eval_map_subst.
    apply eval_map_ext; intros [|i] a.
    + symmetry.
      cbn [eval_branch_list nth_error].
      rewrite eval_tm_map_eq; cbn [eval_tm scons].
      apply eval_map_ext; intros j u0.
      unfold eval_branch_list; rewrite nth_error_map.
      destruct (nth_error bs j) as [bj|] eqn:Ebj; simpl; [| reflexivity].
      rewrite eval_tm_ren.
      apply eval_tm_ext; intros [|x]; reflexivity.
    + simpl; rewrite eval_map_var; reflexivity.
  - (* Ax_S1 *)
    cbn [sat_fm FmIff].
    rewrite sat_GuardEq_iff; [| reflexivity].
    simpl; rewrite orb_false_r; tauto.
  - (* Ax_S2 *)
    cbn [sat_fm FmIff].
    rewrite sat_GuardEq_iff; [| reflexivity].
    simpl; rewrite !orb_true_iff; tauto.
  - (* Ax_S3_L *)
    cbn [sat_fm FmIff].
    rewrite sat_GuardEq_iff; [| reflexivity].
    simpl; rewrite !orb_true_iff; tauto.
  - (* Ax_S3_R *)
    cbn [sat_fm FmIff].
    rewrite sat_GuardEq_iff; [| reflexivity].
    simpl; rewrite !orb_true_iff; tauto.
  - (* Ax_S4 *)
    cbn [sat_fm FmIff].
    rewrite sat_GuardEq_iff; [| reflexivity].
    simpl; rewrite !orb_true_iff; tauto.
  - (* Ax_S5_Trans *)
    simpl; intros [H12 H23]; eapply sem_sub_trans; eauto.
  - (* Ax_S5_NormMono *)
    simpl; intro Hsub; apply sem_sub_tally_iff_le, (sem_sub_size_le _ _ _ _ Hsub).
  - (* Ax_N1_AddZero *)
    pose proof (eval_tm_wf G n TyN1 eta H Heta) as Hwn.
    simpl; apply nat_to_tally_of_wf; exact Hwn.
  - (* Ax_N1_AddSucc *)
    reflexivity.
  - (* Ax_N1_MulZero *)
    reflexivity.
  - (* Ax_N1_MulSucc *)
    simpl; rewrite tally_to_nat_of_nat; reflexivity.
  - (* Ax_N2_Unit *) reflexivity.
  - (* Ax_N2_Pair *)
    simpl; rewrite !tally_to_nat_of_nat.
    replace (S (val_size (eval_tm eta x) + val_size (eval_tm eta y)))
      with (S (val_size (eval_tm eta x)) + val_size (eval_tm eta y)) by lia.
    reflexivity.
  - (* Ax_N2_Inl *) reflexivity.
  - (* Ax_N2_Inr *) reflexivity.
  - (* Ax_N2_In *) reflexivity.
  - (* Ax_I1 *)
    simpl; intro Hguard.
    apply sem_sub_tally_iff_le in Hguard.
    rewrite eval_iter_unfold.
    set (r_sem := eval_tm (scons (eval_map (scons (eval_iter F (val_size (eval_tm eta b)) (default_val sigma)
                                                    (fun z => eval_tm (scons z eta) t))
                                                  (fun _ x => x))
                                           (eval_tm eta v) F) eta) t).
    assert (Hcand : eval_tm eta (iter_step_cand F sigma v t b) = r_sem).
    { unfold iter_step_cand, r_sem.
      rewrite eval_tm_subst0, eval_tm_map_eq.
      f_equal; f_equal.
      apply (eval_map_ext_wf (eval_tm eta v) F 1 _ _ H).
      intros [|i] a Hi; [| lia].
      unfold eval_branch_list; simpl.
      rewrite eval_tm_shift.
      apply eval_iter_ext; intro z.
      rewrite eval_tm_ren.
      apply eval_tm_ext; intros [|x]; reflexivity. }
    rewrite Hcand in Hguard |- *.
    apply Nat.leb_le in Hguard.
    unfold r_sem in *; rewrite Hguard; reflexivity.
  - (* Ax_SubInd *)
    eapply (sat_SubInd_gen sat_fm m G tau rho u phi eta); eauto;
      try (intros; simpl; tauto);
      [exact sat_fm_ext | exact sat_fm_ren].
Qed.

(** *** Soundness of Intuitionistic [\mu\mathsf{IPV}] *)

Lemma hilbert_intuitionistic_sound : forall Ax G phi,
  (forall G0 psi eta, Ax G0 psi -> wf_env G0 eta -> sat_fm eta psi) ->
  hilbert_prv Intuitionistic Ax G phi ->
  forall eta, wf_env G eta -> sat_fm eta phi.
Proof.
  intros Ax G phi HAx Hprv.
  induction Hprv; intros eta Heta; simpl; try discriminate; try tauto.
  - apply (HAx G phi eta H Heta).
  - intros Hfa; apply sat_fm_subst0, Hfa, (eval_tm_wf G t sigma eta H0 Heta).
  - intros Hsub; exists (eval_tm eta t); split;
      [apply (eval_tm_wf G t sigma eta H0 Heta) | apply sat_fm_subst0; exact Hsub].
  - intros Heq Hs; apply sat_fm_subst0.
    apply sat_fm_subst0 in Hs. rewrite <- Heq; exact Hs.
  - apply sat_fm_ren, IHHprv.
    intros x s Hnth; apply (Heta (S x) s Hnth).
  - exact (IHHprv2 eta Heta (IHHprv1 eta Heta)).
  - intros Hpsi v Hv.
    apply (IHHprv (scons v eta) (wf_env_cons G eta v sigma Hv Heta)).
    apply sat_fm_shift; exact Hpsi.
  - intros [v [Hv Hphi]].
    apply (sat_fm_shift psi v eta).
    apply (IHHprv (scons v eta) (wf_env_cons G eta v sigma Hv Heta)); exact Hphi.
Qed.

(** Standard-Model Soundness of Intuitionistic [\mu\mathsf{IPV}] *)
Theorem muIPV_sound : forall G phi eta,
  muIPV_prv G phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros G phi eta Hprv Heta.
  eapply hilbert_intuitionistic_sound; [| exact Hprv | exact Heta].
  intros G0 psi eta0 Hax Heta0; eapply muPV_axiom_sound; eauto.
Qed.

(** *** Soundness of Classical [\mu\mathsf{PV}] and [\mu S^i_2] *)

Lemma hilbert_classical_sound : forall m Ax G phi,
  (forall G0 psi eta, Ax G0 psi -> wf_env G0 eta -> sat_cl eta psi) ->
  hilbert_prv m Ax G phi ->
  forall eta, wf_env G eta -> sat_cl eta phi.
Proof.
  intros m Ax G phi HAx Hprv.
  induction Hprv; intros eta Heta; simpl; try tauto.
  - apply (HAx G phi eta H Heta).
  - intros Hpc Hqc Hor.
    apply sat_cl_stable; intro Hnc.
    apply Hor; split; [intro Hp; apply Hnc, Hpc, Hp | intro Hq; apply Hnc, Hqc, Hq].
  - intros Hfa; apply sat_cl_subst0, Hfa, (eval_tm_wf G t sigma eta H0 Heta).
  - intros Hsub Hall; apply (Hall (eval_tm eta t) (eval_tm_wf G t sigma eta H0 Heta)).
    apply sat_cl_subst0; exact Hsub.
  - intros Heq Hs; apply sat_cl_subst0.
    apply sat_cl_subst0 in Hs. rewrite <- Heq; exact Hs.
  - apply sat_cl_ren, IHHprv.
    intros x s Hnth; apply (Heta (S x) s Hnth).
  - exact (IHHprv2 eta Heta (IHHprv1 eta Heta)).
  - intros Hpsi v Hv.
    apply (IHHprv (scons v eta) (wf_env_cons G eta v sigma Hv Heta)).
    apply sat_cl_shift; exact Hpsi.
  - intro Hex.
    apply sat_cl_stable; intro Hnpsi.
    apply Hex; intros v Hv Hphi.
    apply Hnpsi, (sat_cl_shift psi v eta).
    apply (IHHprv (scons v eta) (wf_env_cons G eta v sigma Hv Heta)); exact Hphi.
Qed.

Lemma muPV_axiom_sound_cl : forall m G phi eta,
  muPV_axiom m G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros m G phi eta Hax Heta.
  apply (sat_cl_iff_sat_Delta0 phi G eta (muPV_axiom_Delta0 m G phi Hax) (muPV_axiom_wf m G phi Hax) Heta).
  eapply muPV_axiom_sound; eauto.
Qed.

Lemma muSi2_axiom_sound_cl : forall i G phi eta,
  muSi2_axiom i G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros i G phi eta Hax Heta; destruct Hax as [G0 phi0 Hbase | G0 tau rho u phi0 _ Hu _ _].
  - eapply muPV_axiom_sound_cl; eauto.
  - eapply (sat_SubInd_gen sat_cl Classical G0 tau rho u phi0 eta); eauto;
      try (intros; simpl; tauto);
      [exact sat_cl_ext | exact sat_cl_ren | intros; apply sat_cl_StrictSub_iff].
Qed.

Theorem muPV_sound_cl : forall G phi eta,
  muPV_prv G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros G phi eta Hprv Heta.
  eapply hilbert_classical_sound; [| exact Hprv | exact Heta].
  intros G0 psi eta0 Hax Heta0; eapply muPV_axiom_sound_cl; eauto.
Qed.

(** Direct Tarski Soundness of Classical [\mu\mathsf{PV}] on all [\Delta^{\sqsubset}_0] formulas *)
Theorem muPV_sound_Delta0 : forall G phi eta,
  is_Delta0 phi ->
  muPV_prv G phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros G phi eta H0 Hprv Heta.
  pose proof (hilbert_wf Classical (muPV_axiom Classical) G phi (muPV_axiom_wf Classical) Hprv) as Hwf.
  apply (sat_cl_iff_sat_Delta0 phi G eta H0 Hwf Heta).
  apply (muPV_sound_cl G phi eta Hprv Heta).
Qed.

Theorem muSi2_sound_cl : forall i G phi eta,
  muSi2_prv i G phi ->
  wf_env G eta ->
  sat_cl eta phi.
Proof.
  intros i G phi eta Hprv Heta.
  eapply hilbert_classical_sound; [| exact Hprv | exact Heta].
  intros G0 psi eta0 Hax Heta0; eapply muSi2_axiom_sound_cl; eauto.
Qed.

Theorem muSi2_sound_Delta0 : forall i G phi eta,
  is_Delta0 phi ->
  muSi2_prv i G phi ->
  wf_env G eta ->
  sat_fm eta phi.
Proof.
  intros i G phi eta H0 Hprv Heta.
  pose proof (hilbert_wf Classical (muSi2_axiom i) G phi (muSi2_axiom_wf i) Hprv) as Hwf.
  apply (sat_cl_iff_sat_Delta0 phi G eta H0 Hwf Heta).
  apply (muSi2_sound_cl i G phi eta Hprv Heta).
Qed.

(** *** Consistency and Empty-Sort Guard Sanity Checks *)

Lemma wf_env_nil : forall eta, wf_env [] eta.
Proof.
  intros eta [|x] s Hnth; simpl in Hnth; discriminate.
Qed.

Theorem muIPV_consistent : ~ muIPV_prv [] FmBot.
Proof.
  intro Hprv.
  exact (muIPV_sound [] FmBot (fun _ => VUnit) Hprv (wf_env_nil _)).
Qed.

Theorem muPV_consistent : ~ muPV_prv [] FmBot.
Proof.
  intro Hprv.
  exact (muPV_sound_cl [] FmBot (fun _ => VUnit) Hprv (wf_env_nil _)).
Qed.

Theorem muSi2_consistent : forall i : nat, ~ muSi2_prv i [] FmBot.
Proof.
  intros i Hprv.
  exact (muSi2_sound_cl i [] FmBot (fun _ => VUnit) Hprv (wf_env_nil _)).
Qed.

(** Empty-sort guard check (Section 3.1, p. 10):
    [\vdash_{\mu\mathsf{IPV}} \forall x^0.\,\bot] IS derivable, yet [\not\vdash_{\mu\mathsf{PV}} \bot]! *)
Proposition empty_sort_forall_bot_provable :
  muIPV_prv [] (FmForall TyZero FmBot).
Proof.
  apply (hilbert_forall_intro Intuitionistic (muPV_axiom Intuitionistic)
           (muPV_axiom_wf Intuitionistic) [] TyZero FmBot eq_refl).
  apply H_Ax.
  apply (Ax_D1_Zero Intuitionistic [TyZero] (TmVar 0)).
  apply T_Var; reflexivity.
Qed.

