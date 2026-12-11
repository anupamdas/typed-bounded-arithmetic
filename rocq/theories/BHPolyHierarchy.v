(** * BHPolyHierarchy (Section 7.1):
    Size-Bounded Quantification, Multi-Sorted PH Predicates (Example 7.2),
    and Exact Descriptive Characterization of the Polynomial Hierarchy (Theorem 7.3). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export Types Terms Semantics Formulas ProofSystems.
From MuPV Require Export BasicTheory ExamplesFP SerializationFP FPCompleteness.
From MuPV Require Export PropReflection Delta0Decidability Witnessing ConservativityPV.
Import Types.

Local Opaque find_tm sub_tm tilde_enc_ap tilde_dec_ap eq_tm w2_norm_word TmListLen TmDyadicLe TmW2LenDyadic dec_tm enc_tm enc_ap chi_Delta0 size_poly.

(* ========================================================================= *)
(** ** Section 7.1: Preliminary Hierarchy Lemmas, [\Delta^\prec_i(\mathcal{T})], and [\mu S^i_2] ND *)
(* ========================================================================= *)

(** Context-indexed Natural Deduction counterpart of [\mu S^i_2] (Appendix A + Definition 7.4). *)
Definition muSi2_nd (i : nat) (G : ctx) (Delta : list fm) (phi : fm) : Prop :=
  nd_prv Classical (muSi2_axiom i) G Delta phi.

Lemma muSi2_nd_iff_prv : forall i G phi,
  muSi2_nd i G [] phi <-> muSi2_prv i G phi.
Proof.
  intros i G phi; apply (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom i) (muSi2_axiom_wf i)).
Qed.

Lemma muSi2_to_nd : forall i G Delta phi,
  Forall (wf_fm G) Delta ->
  muSi2_prv i G phi ->
  muSi2_nd i G Delta phi.
Proof.
  intros i G Delta phi HDel Hprv.
  apply ND_WeakHyp with (Delta1 := []);
    [ exact HDel
    | intros _ []
    | apply muSi2_nd_iff_prv; exact Hprv ].
Qed.

Lemma muSi2_from_nd : forall i G phi,
  muSi2_nd i G [] phi ->
  muSi2_prv i G phi.
Proof.
  intros i G phi Hnd; apply muSi2_nd_iff_prv; exact Hnd.
Qed.

Lemma muPV_nd_to_muSi2_nd : forall i G Delta phi,
  nd_prv Classical (muPV_axiom Classical) G Delta phi ->
  muSi2_nd i G Delta phi.
Proof.
  intros i G Delta phi H; induction H.
  - apply ND_Ax; [exact H | apply Ax_Si2_Base; exact H0].
  - apply ND_Hyp; assumption.
  - apply ND_Weak; assumption.
  - apply ND_TopI; assumption.
  - apply ND_BotE; assumption.
  - apply ND_AndI; assumption.
  - eapply ND_AndE1; eauto.
  - eapply ND_AndE2; eauto.
  - apply ND_OrI1; assumption.
  - apply ND_OrI2; assumption.
  - eapply ND_OrE; eauto.
  - apply ND_ImpI; assumption.
  - eapply ND_ImpE; eauto.
  - apply ND_ForallI; assumption.
  - eapply ND_ForallE; eauto.
  - eapply ND_ExistsI; eauto.
  - eapply ND_ExistsE; eauto.
  - apply ND_EqI; assumption.
  - eapply ND_EqE; eauto.
  - apply ND_LEM; assumption.
  - eapply ND_WeakHyp; eauto.
Qed.

Lemma muPV_to_muSi2 : forall i G phi,
  muPV_prv G phi ->
  muSi2_prv i G phi.
Proof.
  intros i G phi Hprv.
  apply muSi2_from_nd, muPV_nd_to_muSi2_nd.
  apply (proj2 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G phi)); exact Hprv.
Qed.

Lemma muIPV_to_muSi2 : forall i G phi,
  muIPV_prv G phi ->
  muSi2_prv i G phi.
Proof.
  intros i G phi Hprv; apply muPV_to_muSi2, muIPV_to_muPV; exact Hprv.
Qed.

Lemma muIPV_nd_to_muSi2_nd : forall i G Delta phi,
  Forall (wf_fm G) Delta ->
  muIPV_nd G Delta phi ->
  muSi2_nd i G Delta phi.
Proof.
  intros i G Delta phi HDel H.
  pose proof (nd_to_hilbert Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) G Delta phi H) as Hhil.
  pose proof (hilbert_wf Intuitionistic (muPV_axiom Intuitionistic) G _ (muPV_axiom_wf Intuitionistic) Hhil) as Hwimp.
  pose proof (wf_fm_wf_ctx _ _ Hwimp) as Hctx.
  apply (hilbert_to_nd Classical (muSi2_axiom i) (muSi2_axiom_wf i) G Delta phi Hctx HDel).
  apply muIPV_to_muSi2; exact Hhil.
Qed.

(** Monotonicity of [\Sigma^\prec_i, \Pi^\prec_i, \hat{\Sigma}^\prec_i, \hat{\Pi}^\prec_i] in level [i]. *)
Lemma is_PH_succ : forall i phi,
  (is_SigmaPrec i phi -> is_SigmaPrec (S i) phi /\ is_PiPrec (S i) phi) /\
  (is_PiPrec i phi -> is_SigmaPrec (S i) phi /\ is_PiPrec (S i) phi).
Proof.
  intros i phi; split; intro H.
  - split; [apply SP_FromPrevSigma | apply PP_FromPrevSigma]; exact H.
  - split; [apply SP_FromPrevPi | apply PP_FromPrevPi]; exact H.
Qed.

Lemma is_PH_mono : forall i j phi,
  i <= j ->
  (is_SigmaPrec i phi -> is_SigmaPrec j phi) /\
  (is_PiPrec i phi -> is_PiPrec j phi).
Proof.
  intros i j phi Hle; induction Hle as [|j Hle [IHS IHP]].
  - split; auto.
  - split; intro H;
      [ apply SP_FromPrevSigma, IHS; exact H
      | apply PP_FromPrevPi, IHP; exact H ].
Qed.

Lemma is_HatPH_mono : forall i j phi,
  i <= j ->
  (is_HatSigmaPrec i phi -> is_HatSigmaPrec j phi) /\
  (is_HatPiPrec i phi -> is_HatPiPrec j phi).
Proof.
  intros i j phi Hle; induction Hle as [|j Hle [IHS IHP]].
  - split; auto.
  - split; intro H;
      [ apply HSP_FromPrevSigma, IHS; exact H
      | apply HPP_FromPrevPi, IHP; exact H ].
Qed.

Lemma is_Delta0_in_HatPH : forall i phi,
  is_Delta0 phi ->
  is_HatSigmaPrec i phi /\ is_HatPiPrec i phi.
Proof.
  intros i phi H0.
  split;
    [ apply (proj1 (is_HatPH_mono 0 i phi (Nat.le_0_l i))), HSP_Zero; exact H0
    | apply (proj2 (is_HatPH_mono 0 i phi (Nat.le_0_l i))), HPP_Zero; exact H0 ].
Qed.

Lemma is_HatPH_ren :
  (forall i phi, is_HatSigmaPrec i phi -> forall xi, is_HatSigmaPrec i (fm_ren xi phi)) /\
  (forall i phi, is_HatPiPrec i phi -> forall xi, is_HatPiPrec i (fm_ren xi phi)).
Proof.
  apply is_HatPH_comb.
  - intros phi H0 xi; apply HSP_Zero, is_Delta0_ren; exact H0.
  - intros i phi _ IH xi; apply HSP_FromPrevSigma, IH.
  - intros i phi _ IH xi; apply HSP_FromPrevPi, IH.
  - intros i sigma t phi _ IH xi; rewrite fm_ren_BExistsPrec; apply HSP_Step, IH.
  - intros phi H0 xi; apply HPP_Zero, is_Delta0_ren; exact H0.
  - intros i phi _ IH xi; apply HPP_FromPrevSigma, IH.
  - intros i phi _ IH xi; apply HPP_FromPrevPi, IH.
  - intros i sigma t phi _ IH xi; rewrite fm_ren_BForallPrec; apply HPP_Step, IH.
Qed.

Lemma is_HatPH_subst :
  (forall i phi, is_HatSigmaPrec i phi -> forall sub, is_HatSigmaPrec i (fm_subst sub phi)) /\
  (forall i phi, is_HatPiPrec i phi -> forall sub, is_HatPiPrec i (fm_subst sub phi)).
Proof.
  apply is_HatPH_comb.
  - intros phi H0 sub; apply HSP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply HSP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply HSP_FromPrevPi, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BExistsPrec; apply HSP_Step, IH.
  - intros phi H0 sub; apply HPP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply HPP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply HPP_FromPrevPi, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BForallPrec; apply HPP_Step, IH.
Qed.

Lemma is_SigmaPrec_Not : forall i psi,
  is_PiPrec (S i) psi ->
  is_SigmaPrec (S i) (FmNot psi).
Proof.
  intros i psi H; apply SP_Imp; [exact H | apply (proj1 (is_Delta0_in_PH (S i) FmBot D0_Bot))].
Qed.

Lemma is_PiPrec_Not : forall i phi,
  is_SigmaPrec (S i) phi ->
  is_PiPrec (S i) (FmNot phi).
Proof.
  intros i phi H; apply PP_Imp; [exact H | apply (proj2 (is_Delta0_in_PH (S i) FmBot D0_Bot))].
Qed.

Lemma muSi2_mono_nd : forall i j G Delta phi,
  i <= j ->
  muSi2_nd i G Delta phi ->
  muSi2_nd j G Delta phi.
Proof.
  intros i j G Delta phi Hle H; induction H.
  - apply ND_Ax; [exact H |].
    destruct H0 as [G0 psi Hbase | G0 tau rho u phi0 Htau Hu Hwf Hsig].
    + apply Ax_Si2_Base; exact Hbase.
    + apply Ax_Si2_Ind; [exact Htau | exact Hu | exact Hwf | apply (proj1 (is_PH_mono i j phi0 Hle)); exact Hsig].
  - apply ND_Hyp; assumption.
  - apply ND_Weak; assumption.
  - apply ND_TopI; assumption.
  - apply ND_BotE; assumption.
  - apply ND_AndI; assumption.
  - eapply ND_AndE1; eauto.
  - eapply ND_AndE2; eauto.
  - apply ND_OrI1; assumption.
  - apply ND_OrI2; assumption.
  - eapply ND_OrE; eauto.
  - apply ND_ImpI; assumption.
  - eapply ND_ImpE; eauto.
  - apply ND_ForallI; assumption.
  - eapply ND_ForallE; eauto.
  - eapply ND_ExistsI; eauto.
  - eapply ND_ExistsE; eauto.
  - apply ND_EqI; assumption.
  - eapply ND_EqE; eauto.
  - apply ND_LEM; assumption.
  - eapply ND_WeakHyp; eauto.
Qed.

Lemma muSi2_mono : forall i j G phi,
  i <= j ->
  muSi2_prv i G phi ->
  muSi2_prv j G phi.
Proof.
  intros i j G phi Hle Hprv.
  apply muSi2_from_nd, (muSi2_mono_nd i j); [exact Hle | apply muSi2_nd_iff_prv; exact Hprv].
Qed.

(** Definition 7.1(4): [\Delta^\prec_i(\mathcal{T})], formulas [\mathcal{T}]-provably equivalent
    both to a [\Sigma^\prec_i]-formula and to a [\Pi^\prec_i]-formula. *)
Definition in_DeltaPrec (T : ctx -> fm -> Prop) (i : nat) (G : ctx) (phi : fm) : Prop :=
  exists phi_sig phi_pi : fm,
    is_SigmaPrec i phi_sig /\
    is_PiPrec i phi_pi /\
    wf_fm G phi_sig /\
    wf_fm G phi_pi /\
    T G (FmIff phi phi_sig) /\
    T G (FmIff phi phi_pi).

(* ========================================================================= *)
(** ** Example 7.2 ([\mathsf{ex:ph-predicates}]): Coding-Free PH Predicates on Data Structures *)
(* ========================================================================= *)

(** [\mathsf{SAT}(\alpha) :\equiv \exists \nu^{(\mathsf{W}_2 \times \mathsf{2})^*} \preceq (\underline{6} \otimes \|\alpha\|_{\mathsf{Fm}}).\, (\mathsf{eval}(\alpha, \nu) =_{\mathsf{2}} \mathsf{tt})] *)
Definition FmPropSAT (alpha : tm) : fm :=
  FmBExistsPrec TyVal
    (TmMul (nat_tally 6) (TmNorm alpha))
    (FmEq TyTwo (TmEvalProp (tm_shift alpha) (TmVar 0)) TmTrue).

(** [\mathsf{TAUT}(\alpha) :\equiv \forall \nu^{(\mathsf{W}_2 \times \mathsf{2})^*} \preceq (\underline{6} \otimes \|\alpha\|_{\mathsf{Fm}}).\, (\mathsf{eval}(\alpha, \nu) =_{\mathsf{2}} \mathsf{tt})] *)
Definition FmPropTAUT (alpha : tm) : fm :=
  FmBForallPrec TyVal
    (TmMul (nat_tally 6) (TmNorm alpha))
    (FmEq TyTwo (TmEvalProp (tm_shift alpha) (TmVar 0)) TmTrue).

(** [\mathsf{MinEq}(\alpha, k) :\equiv \exists \beta^{\mathsf{Fm}} \preceq k\, \forall \nu \preceq (\underline{6} \otimes (\|\alpha\| \oplus \|k\|)).\, (\mathsf{eval}(\alpha, \nu) = \mathsf{eval}(\beta, \nu))] *)
Definition FmPropMinEq (alpha k : tm) : fm :=
  FmBExistsPrec TyPropFm k
    (FmBForallPrec TyVal
      (TmMul (nat_tally 6) (TmAdd (TmNorm (tm_shift alpha)) (TmNorm (tm_shift k))))
      (FmEq TyTwo
        (TmEvalProp (tm_shift (tm_shift alpha)) (TmVar 0))
        (TmEvalProp (TmVar 1) (TmVar 0)))).

Proposition example_7_2_ph_predicates : forall G alpha k,
  has_type G alpha TyPropFm ->
  has_type G k TyN1 ->
  (wf_fm G (FmPropSAT alpha) /\ is_HatSigmaPrec 1 (FmPropSAT alpha)) /\
  (wf_fm G (FmPropTAUT alpha) /\ is_HatPiPrec 1 (FmPropTAUT alpha)) /\
  (wf_fm G (FmPropMinEq alpha k) /\ is_HatSigmaPrec 2 (FmPropMinEq alpha k)).
Proof.
  intros G alpha k Ha Hk.
  pose proof (has_type_wf_ctx _ _ _ Ha) as Hctx.
  assert (HcVal : is_closed TyVal = true) by reflexivity.
  assert (HcFm : is_closed TyPropFm = true) by reflexivity.
  assert (Hb1 : has_type G (TmMul (nat_tally 6) (TmNorm alpha)) TyN1)
    by (apply T_Mul; [apply has_type_nat_tally; exact Hctx | eapply T_Norm; exact Ha]).
  assert (Hev1 : wf_fm (TyVal :: G) (FmEq TyTwo (TmEvalProp (tm_shift alpha) (TmVar 0)) TmTrue)).
  { apply WF_Eq.
    - apply has_type_EvalProp;
        [ apply has_type_weaken; [exact HcVal | exact Ha]
        | apply T_Var; [apply wf_ctx_cons; [exact HcVal | exact Hctx] | reflexivity] ].
    - apply has_type_True, wf_ctx_cons; [exact HcVal | exact Hctx]. }
  repeat split.
  - eapply wf_fm_BExistsPrec; [exact HcVal | exact Hb1 | exact Hev1].
  - unfold FmPropSAT; apply HSP_Step, HSP_FromPrevPi, HPP_Zero, D0_Eq.
  - eapply wf_fm_BForallPrec; [exact HcVal | exact Hb1 | exact Hev1].
  - unfold FmPropTAUT; apply HPP_Step, HPP_FromPrevSigma, HSP_Zero, D0_Eq.
  - unfold FmPropMinEq.
    eapply wf_fm_BExistsPrec; [exact HcFm | exact Hk |].
    assert (Hctx1 : wf_ctx (TyPropFm :: G) = true) by (apply wf_ctx_cons; [exact HcFm | exact Hctx]).
    assert (Ha1 : has_type (TyPropFm :: G) (tm_shift alpha) TyPropFm)
      by (apply has_type_weaken; [exact HcFm | exact Ha]).
    assert (Hk1 : has_type (TyPropFm :: G) (tm_shift k) TyN1)
      by (apply has_type_weaken; [exact HcFm | exact Hk]).
    eapply wf_fm_BForallPrec.
    + exact HcVal.
    + apply T_Mul; [apply has_type_nat_tally; exact Hctx1 | apply T_Add; eapply T_Norm; eauto].
    + assert (Hctx2 : wf_ctx (TyVal :: TyPropFm :: G) = true)
        by (apply wf_ctx_cons; [exact HcVal | exact Hctx1]).
      apply WF_Eq; apply has_type_EvalProp;
        [ apply has_type_weaken; [exact HcVal | exact Ha1]
        | apply T_Var; [exact Hctx2 | reflexivity]
        | apply T_Var; [exact Hctx2 | reflexivity]
        | apply T_Var; [exact Hctx2 | reflexivity] ].
  - unfold FmPropMinEq.
    apply HSP_Step, HSP_FromPrevPi, HPP_Step, HPP_FromPrevSigma, HSP_Zero, D0_Eq.
Qed.

(* ========================================================================= *)
(** ** Finite Size-Ball Enumerators and Constructive [sat_cl <-> sat_fm] on [\Sigma^\prec_i, \Pi^\prec_i] *)
(* ========================================================================= *)

(** Computable finite enumeration of all well-formed constructor trees [v : \sigma]
    with [val_size v <= B]. Note that every value constructor strictly increases
    [val_size] (with [val_size VUnit = 1]), so structural recursion on [B : nat]
    alone terminates across arbitrary interleaved [\mu]-types! *)
Fixpoint enum_vals_le (B : nat) (sigma : ty) {struct B} : list val :=
  match B with
  | 0 => []
  | S B' =>
      match sigma with
      | TyZero => []
      | TyOne => [VUnit]
      | TyVar _ => []
      | TySum s1 s2 =>
          map VInl (enum_vals_le B' s1) ++ map VInr (enum_vals_le B' s2)
      | TyProd s1 s2 =>
          flat_map
            (fun v1 =>
               map (VPair v1)
                 (filter (fun v2 => Nat.leb (val_size v1 + val_size v2) B')
                         (enum_vals_le B' s2)))
            (enum_vals_le B' s1)
      | TyMu F =>
          map VFold (enum_vals_le B' (unfold_mu F))
      end
  end.

Lemma enum_vals_le_spec : forall B sigma v,
  is_closed sigma = true ->
  (In v (enum_vals_le B sigma) <-> (wf_val v sigma = true /\ val_size v <= B)).
Proof.
  induction B as [|B' IH]; intros sigma v Hc.
  - simpl; split; [intros [] | intros [_ Hle]; pose proof (val_size_pos v); lia].
  - destruct sigma as [| | j | s1 s2 | s1 s2 | F]; try (simpl in Hc; discriminate).
    + simpl; split; [intros [] | intros [Hw _]; destruct v; discriminate].
    + simpl; split.
      * intros [<- | []]; split; [reflexivity | simpl; lia].
      * intros [Hw _]; destruct v; try discriminate; left; reflexivity.
    + unfold is_closed in Hc; cbn [wf_ty] in Hc; apply andb_true_iff in Hc as [Hc1 Hc2].
      cbn [enum_vals_le]; rewrite in_app_iff, !in_map_iff; split.
      * intros [[a [<- Ha]] | [b [<- Hb]]].
        -- apply (IH s1 a Hc1) in Ha as [Hw Hle]; simpl; split; [exact Hw | lia].
        -- apply (IH s2 b Hc2) in Hb as [Hw Hle]; simpl; split; [exact Hw | lia].
      * intros [Hw Hle]; destruct v as [| a | b | |]; try discriminate; simpl in Hw, Hle.
        -- left; exists a; split; [reflexivity | apply (IH s1 a Hc1); split; [exact Hw | lia]].
        -- right; exists b; split; [reflexivity | apply (IH s2 b Hc2); split; [exact Hw | lia]].
    + unfold is_closed in Hc; cbn [wf_ty] in Hc; apply andb_true_iff in Hc as [Hc1 Hc2].
      cbn [enum_vals_le]; rewrite in_flat_map; split.
      * intros [v1 [Hv1 Hmap]].
        rewrite in_map_iff in Hmap; destruct Hmap as [v2 [<- Hfil]].
        rewrite filter_In in Hfil; destruct Hfil as [Hv2 Hleb].
        apply Nat.leb_le in Hleb.
        apply (IH s1 v1 Hc1) in Hv1 as [Hw1 _].
        apply (IH s2 v2 Hc2) in Hv2 as [Hw2 _].
        simpl; rewrite Hw1, Hw2; split; [reflexivity | lia].
      * intros [Hw Hle]; destruct v as [| | | v1 v2 |]; try discriminate; simpl in Hw, Hle.
        apply andb_true_iff in Hw as [Hw1 Hw2].
        pose proof (val_size_pos v1) as Hp1; pose proof (val_size_pos v2) as Hp2.
        exists v1; split; [apply (IH s1 v1 Hc1); split; [exact Hw1 | lia] |].
        rewrite in_map_iff; exists v2; split; [reflexivity |].
        rewrite filter_In; split; [apply (IH s2 v2 Hc2); split; [exact Hw2 | lia] | apply Nat.leb_le; lia].
    + pose proof (is_closed_unfold_mu F Hc) as HcF.
      cbn [enum_vals_le]; rewrite in_map_iff; split.
      * intros [u [<- Hu]]; apply (IH (unfold_mu F) u HcF) in Hu as [Hw Hle];
          simpl; split; [exact Hw | lia].
      * intros [Hw Hle]; destruct v as [| | | | u]; try discriminate; simpl in Hw, Hle.
        exists u; split; [reflexivity | apply (IH (unfold_mu F) u HcF); split; [exact Hw | lia]].
Qed.

Lemma has_type_norm_inv : forall G t,
  has_type G (TmNorm t) TyN1 ->
  exists tau, is_closed tau = true /\ has_type G t tau.
Proof.
  intros G t Hn; inversion Hn; subst.
  eexists; split; [eapply has_type_closed; eassumption | eassumption].
Qed.

Lemma wf_fm_BForallPrec_inv : forall G sigma t psi,
  wf_fm G (FmBForallPrec sigma t psi) ->
  exists tau,
    is_closed sigma = true /\ is_closed tau = true /\
    has_type G t tau /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma t psi Hw.
  destruct (wf_fm_forall_inv _ _ _ Hw) as [Hs Himp].
  destruct (wf_fm_imp_inv _ _ _ Himp) as [Hsub Hpsi].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Hnt_sh].
  destruct (has_type_norm_inv _ _ Hnt_sh) as [tau [Htau Ht_sh]].
  pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht.
  exists tau; repeat split; assumption.
Qed.

Lemma wf_fm_BExistsPrec_inv : forall G sigma t psi,
  wf_fm G (FmBExistsPrec sigma t psi) ->
  exists tau,
    is_closed sigma = true /\ is_closed tau = true /\
    has_type G t tau /\ wf_fm (sigma :: G) psi.
Proof.
  intros G sigma t psi Hw.
  destruct (wf_fm_exists_inv _ _ _ Hw) as [Hs Hand].
  destruct (wf_fm_and_inv _ _ _ Hand) as [Hsub Hpsi].
  destruct (wf_fm_sub_inv _ _ _ _ _ Hsub) as [_ Hnt_sh].
  destruct (has_type_norm_inv _ _ Hnt_sh) as [tau [Htau Ht_sh]].
  pose proof (has_type_tm_shift_inv G sigma t tau Ht_sh) as Ht.
  exists tau; repeat split; assumption.
Qed.

Lemma sat_Prec_iff_le : forall eta s t,
  sat_fm eta (FmPrec s t) <-> val_size (eval_tm eta s) <= val_size (eval_tm eta t).
Proof.
  intros eta s t; simpl; apply sem_sub_tally_iff_le.
Qed.

(** Constructive decidability of [sat_fm] on all [\Sigma^\prec_i] and [\Pi^\prec_i] formulas. *)
Lemma PH_sat_dec :
  (forall i phi, is_SigmaPrec i phi ->
     forall G eta, wf_fm G phi -> wf_env G eta -> sat_fm eta phi \/ ~ sat_fm eta phi) /\
  (forall i phi, is_PiPrec i phi ->
     forall G eta, wf_fm G phi -> wf_env G eta -> sat_fm eta phi \/ ~ sat_fm eta phi).
Proof.
  apply is_PH_comb.
  - intros phi H0 G eta Hwf Heta; exact (Delta0_sat_dec phi G eta H0 Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i psi phi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    pose proof (eval_tm_wf G s tau eta Hts Heta) as Hws.
    set (L := enum_subs sigma tau (eval_tm eta s)).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv.
      pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_forall L (fun v => sat_fm (scons v eta) phi) HdecL) as [Hall | Hnall].
    + left; simpl; intros v Hwv Hsub; rewrite eval_tm_shift in Hsub.
      apply Hall, (enum_subs_spec (eval_tm eta s) sigma tau v); exact Hsub.
    + right; intro Hsat; apply Hnall; intros v Hv.
      apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv; pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      apply (Hsat v Hwv); simpl; rewrite eval_tm_shift; exact Hv.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    pose proof (eval_tm_wf G s tau eta Hts Heta) as Hws.
    set (L := enum_subs sigma tau (eval_tm eta s)).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv.
      pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_exists L (fun v => sat_fm (scons v eta) phi) HdecL) as [[v [Hv Hpv]] | Hnone].
    + left; simpl; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv; pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exists v; split; [exact Hwv | split; [rewrite eval_tm_shift; exact Hv | exact Hpv]].
    + right; simpl; intros [v [Hwv [Hsub Hpv]]]; rewrite eval_tm_shift in Hsub.
      exact (Hnone v (proj2 (enum_subs_spec (eval_tm eta s) sigma tau v) Hsub) Hpv).
  - intros i sigma t phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    set (B := val_size (eval_tm eta t)).
    set (L := enum_vals_le B sigma).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_vals_le_spec B sigma v Hs) in Hv as [Hwv _].
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_exists L (fun v => sat_fm (scons v eta) phi) HdecL) as [[v [Hv Hpv]] | Hnone].
    + left; apply (enum_vals_le_spec B sigma v Hs) in Hv as [Hwv Hle].
      exists v; split; [exact Hwv | split; [simpl; rewrite eval_tm_shift; apply sem_sub_tally_iff_le; exact Hle | exact Hpv]].
    + right; intros [v [Hwv [Hprec Hpv]]].
      simpl in Hprec; rewrite eval_tm_shift in Hprec; apply sem_sub_tally_iff_le in Hprec.
      exact (Hnone v (proj2 (enum_vals_le_spec B sigma v Hs) (conj Hwv Hprec)) Hpv).
  - intros phi H0 G eta Hwf Heta; exact (Delta0_sat_dec phi G eta H0 Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    destruct (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    pose proof (eval_tm_wf G s tau eta Hts Heta) as Hws.
    set (L := enum_subs sigma tau (eval_tm eta s)).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv.
      pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_forall L (fun v => sat_fm (scons v eta) phi) HdecL) as [Hall | Hnall].
    + left; simpl; intros v Hwv Hsub; rewrite eval_tm_shift in Hsub.
      apply Hall, (enum_subs_spec (eval_tm eta s) sigma tau v); exact Hsub.
    + right; intro Hsat; apply Hnall; intros v Hv.
      apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv; pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      apply (Hsat v Hwv); simpl; rewrite eval_tm_shift; exact Hv.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    pose proof (eval_tm_wf G s tau eta Hts Heta) as Hws.
    set (L := enum_subs sigma tau (eval_tm eta s)).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv.
      pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_exists L (fun v => sat_fm (scons v eta) phi) HdecL) as [[v [Hv Hpv]] | Hnone].
    + left; simpl; apply (enum_subs_spec (eval_tm eta s) sigma tau v) in Hv; pose proof (sem_sub_wf _ _ _ _ Hws Hv) as Hwv.
      exists v; split; [exact Hwv | split; [rewrite eval_tm_shift; exact Hv | exact Hpv]].
    + right; simpl; intros [v [Hwv [Hsub Hpv]]]; rewrite eval_tm_shift in Hsub.
      exact (Hnone v (proj2 (enum_subs_spec (eval_tm eta s) sigma tau v) Hsub) Hpv).
  - intros i sigma t phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    set (B := val_size (eval_tm eta t)).
    set (L := enum_vals_le B sigma).
    assert (HdecL : forall v, In v L ->
      sat_fm (scons v eta) phi \/ ~ sat_fm (scons v eta) phi).
    { intros v Hv; apply (enum_vals_le_spec B sigma v Hs) in Hv as [Hwv _].
      exact (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hwv Heta)). }
    destruct (finite_dec_forall L (fun v => sat_fm (scons v eta) phi) HdecL) as [Hall | Hnall].
    + left; intros v Hwv Hprec.
      simpl in Hprec; rewrite eval_tm_shift in Hprec; apply sem_sub_tally_iff_le in Hprec.
      exact (Hall v (proj2 (enum_vals_le_spec B sigma v Hs) (conj Hwv Hprec))).
    + right; intro Hsat; apply Hnall; intros v Hv.
      apply (enum_vals_le_spec B sigma v Hs) in Hv as [Hwv Hle].
      apply (Hsat v Hwv); simpl; rewrite eval_tm_shift; apply sem_sub_tally_iff_le; exact Hle.
Qed.

(** Constructive equivalence of classical [sat_cl] and direct Tarski [sat_fm]
    across ALL [\Sigma^\prec_i] and [\Pi^\prec_i] formulas in [\mathfrak{M}]. *)
Theorem sat_cl_iff_sat_PH :
  (forall i phi, is_SigmaPrec i phi ->
     forall G eta, wf_fm G phi -> wf_env G eta -> (sat_cl eta phi <-> sat_fm eta phi)) /\
  (forall i phi, is_PiPrec i phi ->
     forall G eta, wf_fm G phi -> wf_env G eta -> (sat_cl eta phi <-> sat_fm eta phi)).
Proof.
  apply is_PH_comb.
  - intros phi H0 G eta Hwf Heta; exact (sat_cl_iff_sat_Delta0 phi G eta H0 Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i phi psi H1 IH1 H2 IH2 G eta Hwf Heta.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta).
    destruct (proj1 PH_sat_dec (S i) phi H1 G eta Hw1 Heta),
             (proj1 PH_sat_dec (S i) psi H2 G eta Hw2 Heta); tauto.
  - intros i psi phi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    simpl; split; intros H v Hv Hsub;
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
      exact (H v Hv Hsub).
  - intros i sigma tau s phi H1 IH G eta Hwf Heta.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    split.
    + intro Hcl.
      destruct (proj1 PH_sat_dec (S i) (FmBExistsSub sigma tau s phi)
                  (SP_BExistsSub i sigma tau s phi H1) G eta Hwf Heta) as [Hyes | Hno]; [exact Hyes |].
      exfalso; apply Hcl; intros v Hv [Hsub Hcl_p]; apply Hno.
      exists v; split; [exact Hv | split; [exact Hsub |]].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hcl_p.
    + intros [v [Hv [Hsub Hfm]]] Hall; apply (Hall v Hv); split; [exact Hsub |].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hfm.
  - intros i sigma t phi H1 IH G eta Hwf Heta.
    destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    split.
    + intro Hcl.
      destruct (proj1 PH_sat_dec (S i) (FmBExistsPrec sigma t phi)
                  (SP_BExistsPrec i sigma t phi H1) G eta Hwf Heta) as [Hyes | Hno]; [exact Hyes |].
      exfalso; apply Hcl; intros v Hv [Hprec Hcl_p]; apply Hno.
      exists v; split; [exact Hv | split; [exact Hprec |]].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hcl_p.
    + intros [v [Hv [Hprec Hfm]]] Hall; apply (Hall v Hv); split; [exact Hprec |].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hfm.
  - intros phi H0 G eta Hwf Heta; exact (sat_cl_iff_sat_Delta0 phi G eta H0 Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi _ IH G eta Hwf Heta; exact (IH G eta Hwf Heta).
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i phi psi H1 IH1 H2 IH2 G eta Hwf Heta.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta).
    destruct (proj2 PH_sat_dec (S i) phi H1 G eta Hw1 Heta),
             (proj2 PH_sat_dec (S i) psi H2 G eta Hw2 Heta); tauto.
  - intros i phi psi _ IH1 _ IH2 G eta Hwf Heta.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2]; simpl.
    rewrite (IH1 G eta Hw1 Heta), (IH2 G eta Hw2 Heta); tauto.
  - intros i sigma tau s phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    simpl; split; intros H v Hv Hsub;
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
      exact (H v Hv Hsub).
  - intros i sigma tau s phi H1 IH G eta Hwf Heta.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    split.
    + intro Hcl.
      destruct (proj2 PH_sat_dec (S i) (FmBExistsSub sigma tau s phi)
                  (PP_BExistsSub i sigma tau s phi H1) G eta Hwf Heta) as [Hyes | Hno]; [exact Hyes |].
      exfalso; apply Hcl; intros v Hv [Hsub Hcl_p]; apply Hno.
      exists v; split; [exact Hv | split; [exact Hsub |]].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hcl_p.
    + intros [v [Hv [Hsub Hfm]]] Hall; apply (Hall v Hv); split; [exact Hsub |].
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta)); exact Hfm.
  - intros i sigma t phi _ IH G eta Hwf Heta.
    destruct (wf_fm_BForallPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    simpl; split; intros H v Hv Hprec;
      apply (IH (sigma :: G) (scons v eta) Hwphi (wf_env_cons G eta v sigma Hv Heta));
      exact (H v Hv Hprec).
Qed.

Lemma sat_fm_ext_on_ctx : forall G phi eta1 eta2,
  wf_fm G phi ->
  (forall j, j < length G -> eta1 j = eta2 j) ->
  (sat_fm eta1 phi <-> sat_fm eta2 phi).
Proof.
  intros G phi eta1 eta2 Hwf; revert eta1 eta2; induction Hwf; intros eta1 eta2 Hext; simpl; try tauto.
  - erewrite (eval_tm_ext_on_ctx G s sigma eta1 eta2 H),
             (eval_tm_ext_on_ctx G t sigma eta1 eta2 H0);
      [tauto | intros i a Ha; apply Hext, nth_error_Some; congruence
             | intros i a Ha; apply Hext, nth_error_Some; congruence].
  - erewrite (eval_tm_ext_on_ctx G s sigma eta1 eta2 H),
             (eval_tm_ext_on_ctx G t tau eta1 eta2 H0);
      [tauto | intros i a Ha; apply Hext, nth_error_Some; congruence
             | intros i a Ha; apply Hext, nth_error_Some; congruence].
  - rewrite (IHHwf1 eta1 eta2 Hext), (IHHwf2 eta1 eta2 Hext); tauto.
  - rewrite (IHHwf1 eta1 eta2 Hext), (IHHwf2 eta1 eta2 Hext); tauto.
  - rewrite (IHHwf1 eta1 eta2 Hext), (IHHwf2 eta1 eta2 Hext); tauto.
  - split; intros Hall v Hv;
      [ apply (proj1 (IHHwf (scons v eta1) (scons v eta2)
                  ltac:(intros [|j] Hj; simpl in *; [reflexivity | apply Hext; lia])))
      | apply (proj2 (IHHwf (scons v eta1) (scons v eta2)
                  ltac:(intros [|j] Hj; simpl in *; [reflexivity | apply Hext; lia]))) ];
      apply Hall; exact Hv.
  - split; intros [v [Hv Hsat]]; exists v; split; [exact Hv | | exact Hv |];
      [ apply (proj1 (IHHwf (scons v eta1) (scons v eta2)
                  ltac:(intros [|j] Hj; simpl in *; [reflexivity | apply Hext; lia])))
      | apply (proj2 (IHHwf (scons v eta1) (scons v eta2)
                  ltac:(intros [|j] Hj; simpl in *; [reflexivity | apply Hext; lia]))) ];
      exact Hsat.
Qed.

(* ========================================================================= *)
(** ** Semantic Polynomial Hierarchy [\Sigma^p_i, \Pi^p_i] on Strings and Constructor Trees *)
(* ========================================================================= *)

Fixpoint sum_lengths (ws : list (list bool)) : nat :=
  match ws with
  | [] => 0
  | w :: ws' => length w + sum_lengths ws'
  end.

Lemma nth_length_le_sum_lengths : forall ws j,
  length (nth j ws []) <= sum_lengths ws.
Proof.
  induction ws as [|w ws' IH]; intros [|j]; simpl; [lia | lia | lia | pose proof (IH j); lia].
Qed.

Fixpoint pow_nat (base exp : nat) : nat :=
  match exp with
  | 0 => 1
  | S e => base * pow_nat base e
  end.

Lemma pow_nat_pos : forall b e,
  1 <= b -> 1 <= pow_nat b e.
Proof.
  intros b e Hb; induction e as [|e IH]; simpl; [lia | nia].
Qed.

Lemma pow_nat_mono_base : forall b1 b2 e,
  b1 <= b2 -> pow_nat b1 e <= pow_nat b2 e.
Proof.
  intros b1 b2 e Hle; induction e as [|e IH]; simpl; [lia | nia].
Qed.

Lemma pow_nat_mono_exp : forall b e1 e2,
  1 <= b -> e1 <= e2 -> pow_nat b e1 <= pow_nat b e2.
Proof.
  intros b e1 e2 Hb Hle; induction Hle as [|e2 Hle IH]; [lia | simpl].
  replace (pow_nat b e1) with (1 * pow_nat b e1) at 1 by lia.
  apply Nat.mul_le_mono; [exact Hb | exact IH].
Qed.

Lemma pow_nat_add : forall b e1 e2,
  pow_nat b (e1 + e2) = pow_nat b e1 * pow_nat b e2.
Proof.
  intros b e1 e2; induction e1 as [|e1 IH]; simpl; [lia | rewrite IH; nia].
Qed.

Lemma pow_nat_mul : forall b e1 e2,
  pow_nat (pow_nat b e1) e2 = pow_nat b (e1 * e2).
Proof.
  intros b e1 e2; induction e2 as [|e2 IH]; simpl;
    [ replace (e1 * 0) with 0 by lia; reflexivity
    | replace (e1 * S e2) with (e1 + e1 * e2) by lia; rewrite pow_nat_add, IH; reflexivity ].
Qed.

Definition poly_bound_val (C deg : nat) (ws : list (list bool)) : nat :=
  C * pow_nat (1 + sum_lengths ws) deg.

(** Bounding any multivariate polynomial [p : mpoly] on [x_j <= A * (1 + sum_lengths ws)^d]
    by a single [C * (1 + sum_lengths ws)^deg]. *)
Fixpoint mpoly_to_C_deg (A d : nat) (p : mpoly) : nat * nat :=
  match p with
  | MPConst c => (c, 0)
  | MPVar _ => (A, d)
  | MPAdd p1 p2 =>
      let '(C1, d1) := mpoly_to_C_deg A d p1 in
      let '(C2, d2) := mpoly_to_C_deg A d p2 in
      (C1 + C2, Nat.max d1 d2)
  | MPMul p1 p2 =>
      let '(C1, d1) := mpoly_to_C_deg A d p1 in
      let '(C2, d2) := mpoly_to_C_deg A d p2 in
      (C1 * C2, d1 + d2)
  end.

Lemma eval_mpoly_le_poly_bound : forall A d (xs : nat -> nat) (ws : list (list bool)) (p : mpoly),
  (forall j, xs j <= poly_bound_val A d ws) ->
  eval_mpoly xs p <=
  poly_bound_val (fst (mpoly_to_C_deg A d p)) (snd (mpoly_to_C_deg A d p)) ws.
Proof.
  intros A d xs ws p Hxs; induction p as [c | j | p1 IH1 p2 IH2 | p1 IH1 p2 IH2]; simpl.
  - unfold poly_bound_val; simpl; lia.
  - exact (Hxs j).
  - destruct (mpoly_to_C_deg A d p1) as [C1 d1], (mpoly_to_C_deg A d p2) as [C2 d2];
      simpl in *; unfold poly_bound_val in *.
    assert (Hb1 : pow_nat (1 + sum_lengths ws) d1 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
      by (apply pow_nat_mono_exp; [lia | lia]).
    assert (Hb2 : pow_nat (1 + sum_lengths ws) d2 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
      by (apply pow_nat_mono_exp; [lia | lia]).
    nia.
  - destruct (mpoly_to_C_deg A d p1) as [C1 d1], (mpoly_to_C_deg A d p2) as [C2 d2];
      simpl in *; unfold poly_bound_val in *.
    rewrite pow_nat_add; nia.
Qed.

(** Finite computable enumeration of all binary strings [w : list bool] of length [<= L]. *)
Fixpoint enum_bits_exact (L : nat) : list (list bool) :=
  match L with
  | 0 => [[]]
  | S L' => map (cons false) (enum_bits_exact L') ++ map (cons true) (enum_bits_exact L')
  end.

Fixpoint enum_bits_le (L : nat) : list (list bool) :=
  match L with
  | 0 => [[]]
  | S L' => enum_bits_le L' ++ enum_bits_exact (S L')
  end.

Lemma enum_bits_exact_spec : forall L w,
  In w (enum_bits_exact L) <-> length w = L.
Proof.
  induction L as [|L' IH]; intro w; simpl.
  - split; [intros [<- | []]; reflexivity | intro H; destruct w; [left; reflexivity | simpl in H; lia]].
  - rewrite in_app_iff, !in_map_iff; split.
    + intros [[w' [<- Hw']] | [w' [<- Hw']]]; apply IH in Hw'; simpl; lia.
    + intro Hlen; destruct w as [|[|] w']; [simpl in Hlen; lia | |].
      * right; exists w'; split; [reflexivity | apply IH; simpl in Hlen; lia].
      * left; exists w'; split; [reflexivity | apply IH; simpl in Hlen; lia].
Qed.

Lemma enum_bits_le_spec : forall L w,
  In w (enum_bits_le L) <-> length w <= L.
Proof.
  induction L as [|L' IH]; intro w; cbn [enum_bits_le].
  - split; [intros [<- | []]; simpl; lia | intro H; destruct w; [left; reflexivity | simpl in H; lia]].
  - rewrite in_app_iff, IH, enum_bits_exact_spec; lia.
Qed.

Lemma finite_dec_forall_bits : forall (L : list (list bool)) (P : list bool -> Prop),
  (forall w, In w L -> P w \/ ~ P w) ->
  (forall w, In w L -> P w) \/ ~ (forall w, In w L -> P w).
Proof.
  induction L as [|a L' IH]; intros P HP.
  - left; intros w [].
  - destruct (HP a (or_introl eq_refl)) as [HPa | HnPa].
    + destruct (IH P (fun w Hw => HP w (or_intror Hw))) as [Hall | Hnall].
      * left; intros w [<- | Hw]; auto.
      * right; intro H; apply Hnall; intros w Hw; apply H; right; exact Hw.
    + right; intro H; apply HnPa, H; left; reflexivity.
Qed.

Lemma finite_dec_exists_bits : forall (L : list (list bool)) (P : list bool -> Prop),
  (forall w, In w L -> P w \/ ~ P w) ->
  (exists w, In w L /\ P w) \/ (forall w, In w L -> ~ P w).
Proof.
  induction L as [|a L' IH]; intros P HP.
  - right; intros w []; contradiction.
  - destruct (HP a (or_introl eq_refl)) as [HPa | HnPa].
    + left; exists a; split; [left; reflexivity | exact HPa].
    + destruct (IH P (fun w Hw => HP w (or_intror Hw))) as [[w [Hw HPw]] | Hnone].
      * left; exists w; split; [right; exact Hw | exact HPw].
      * right; intros w [<- | Hw]; [exact HnPa | exact (Hnone w Hw)].
Qed.

(** Polynomial-time string decision procedures on [\mathsf{W}_2^k] via our polynomial
    step-cost machine model [(eval_tm, eval_cost)] of Section 3.3 (Theorem 3.7). *)
Definition in_PTIME_W2 (k : nat) (P : list (list bool) -> Prop) : Prop :=
  exists (t_str : tm) (C deg : nat),
    has_type (repeat TyW2 k) t_str TyTwo /\
    forall ws, length ws = k ->
      eval_cost (bits_env ws) t_str <= poly_bound_val C deg ws /\
      (P ws <-> eval_tm (bits_env ws) t_str = VInr VUnit).

(** Every well-typed string recognizer [repeat TyW2 k |- t_str : TyTwo] automatically
    runs in polynomial step-cost [poly_bound_val C deg ws] by Theorem 3.7. *)
Lemma typed_W2_recognizer_in_PTIME : forall k t_str (P : list (list bool) -> Prop),
  has_type (repeat TyW2 k) t_str TyTwo ->
  (forall ws, length ws = k -> (P ws <-> eval_tm (bits_env ws) t_str = VInr VUnit)) ->
  in_PTIME_W2 k P.
Proof.
  intros k t_str P Ht HP.
  set (cd := mpoly_to_C_deg 5 1 (cost_poly t_str)).
  exists t_str, (fst cd), (snd cd); split; [exact Ht |].
  intros ws Hws; split; [| apply HP; exact Hws].
  etransitivity; [apply poly_time_soundness |].
  apply eval_mpoly_le_poly_bound.
  intro j; unfold bits_env, poly_bound_val; simpl.
  rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (nth j ws []))), val_list_len_bits_to_val.
  pose proof (nth_length_le_sum_lengths ws j); lia.
Qed.

(** Word-level Polynomial Hierarchy [\Sigma^p_i] and [\Pi^p_i] on [\mathsf{W}_2^k]. *)
Fixpoint in_SigmaP_W2 (i : nat) : nat -> (list (list bool) -> Prop) -> Prop :=
  match i with
  | 0 => in_PTIME_W2
  | S i' => fun k P =>
      exists (C deg : nat) (Q : list (list bool) -> Prop),
        in_PiP_W2 i' (S k) Q /\
        forall ws, length ws = k ->
          (P ws <-> exists w : list bool, length w <= poly_bound_val C deg ws /\ Q (w :: ws))
  end
with in_PiP_W2 (i : nat) : nat -> (list (list bool) -> Prop) -> Prop :=
  match i with
  | 0 => in_PTIME_W2
  | S i' => fun k P =>
      exists (C deg : nat) (Q : list (list bool) -> Prop),
        in_SigmaP_W2 i' (S k) Q /\
        forall ws, length ws = k ->
          (P ws <-> forall w : list bool, length w <= poly_bound_val C deg ws -> Q (w :: ws))
  end.

(** Multi-sorted Polynomial Hierarchy [\Sigma^p_i] and [\Pi^p_i] over constructor-tree
    tuples [\prod_{j < k} [\sigma_j]] under the standard Polish string encodings
    [\mathsf{enc}_{\sigma_j}] of Lemma 4.4 / Theorem 4.5. *)
Definition in_SigmaP (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop) : Prop :=
  exists P : list (list bool) -> Prop,
    in_SigmaP_W2 i (length sigmas) P /\
    forall eta, wf_env sigmas eta -> (R eta <-> P (encode_env_bits sigmas eta)).

Definition in_PiP (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop) : Prop :=
  exists P : list (list bool) -> Prop,
    in_PiP_W2 i (length sigmas) P /\
    forall eta, wf_env sigmas eta -> (R eta <-> P (encode_env_bits sigmas eta)).

(** Pure syntax-free Cobham word-algebra Polynomial Hierarchy (zero reference to [tm]/[ty]). *)
Definition in_Cobham_PTIME_W2 (k : nat) (P : list (list bool) -> Prop) : Prop :=
  exists c : cobham_fn,
    cobham_valid k c /\
    forall ws, length ws = k -> (P ws <-> eval_cobham c ws <> []).

Fixpoint in_Cobham_SigmaP_W2 (i : nat) : nat -> (list (list bool) -> Prop) -> Prop :=
  match i with
  | 0 => in_Cobham_PTIME_W2
  | S i' => fun k P =>
      exists (C deg : nat) (Q : list (list bool) -> Prop),
        in_Cobham_PiP_W2 i' (S k) Q /\
        forall ws, length ws = k ->
          (P ws <-> exists w : list bool, length w <= poly_bound_val C deg ws /\ Q (w :: ws))
  end
with in_Cobham_PiP_W2 (i : nat) : nat -> (list (list bool) -> Prop) -> Prop :=
  match i with
  | 0 => in_Cobham_PTIME_W2
  | S i' => fun k P =>
      exists (C deg : nat) (Q : list (list bool) -> Prop),
        in_Cobham_SigmaP_W2 i' (S k) Q /\
        forall ws, length ws = k ->
          (P ws <-> forall w : list bool, length w <= poly_bound_val C deg ws -> Q (w :: ws))
  end.

Definition in_Cobham_SigmaP (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop) : Prop :=
  exists P : list (list bool) -> Prop,
    in_Cobham_SigmaP_W2 i (length sigmas) P /\
    forall eta, wf_env sigmas eta -> (R eta <-> P (encode_env_bits sigmas eta)).

Definition in_Cobham_PiP (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop) : Prop :=
  exists P : list (list bool) -> Prop,
    in_Cobham_PiP_W2 i (length sigmas) P /\
    forall eta, wf_env sigmas eta -> (R eta <-> P (encode_env_bits sigmas eta)).

Lemma in_Cobham_PTIME_implies_PTIME_W2 : forall k P,
  in_Cobham_PTIME_W2 k P ->
  in_PTIME_W2 k P.
Proof.
  intros k P [c [Hvc Hc]].
  set (t_c := cobham_to_tm c).
  set (t_nonempty := TmNotB (eq_tm TyW2 t_c (TmNil TyTwo))).
  apply (typed_W2_recognizer_in_PTIME k t_nonempty P).
  - unfold t_nonempty, t_c.
    apply has_type_NotB, has_type_eq_tm;
      [ reflexivity
      | apply cobham_to_tm_typed; exact Hvc
      | apply has_type_Nil; [reflexivity | apply wf_ctx_repeat_W2] ].
  - intros ws Hws.
    rewrite (Hc ws Hws).
    unfold t_nonempty, t_c.
    assert (Htc : has_type (repeat TyW2 k) (cobham_to_tm c) TyW2)
      by (apply cobham_to_tm_typed; exact Hvc).
    assert (Hnil : has_type (repeat TyW2 k) (TmNil TyTwo) TyW2)
      by (apply has_type_Nil; [reflexivity | apply wf_ctx_repeat_W2]).
    pose proof (muIPV_sound (repeat TyW2 k)
                  (FmIff (FmEq TyTwo (eq_tm TyW2 (cobham_to_tm c) (TmNil TyTwo)) TmTrue)
                         (FmEq TyW2 (cobham_to_tm c) (TmNil TyTwo)))
                  (bits_env ws)
                  (ipv_to_prv _ _ (lemma_5_1_a_eq_iff_nd TyW2 (repeat TyW2 k) [] _ _
                                    eq_refl (Forall_nil _) Htc Hnil))
                  (wf_env_bits_env k ws)) as Heq_iff.
    pose proof (eval_tm_wf (repeat TyW2 k) (eq_tm TyW2 (cobham_to_tm c) (TmNil TyTwo)) TyTwo
                  (bits_env ws) (has_type_eq_tm TyW2 (repeat TyW2 k) _ _ eq_refl Htc Hnil)
                  (wf_env_bits_env k ws)) as Hwb.
    assert (Hev_c : eval_tm (bits_env ws) (cobham_to_tm c) = bits_to_val (eval_cobham c ws)).
    { apply (cobham_to_tm_correct k c Hvc ws (bits_env ws) Hws); intros j _; reflexivity. }
    cbn [sat_fm FmIff] in Heq_iff.
    rewrite Hev_c in Heq_iff.
    set (b0 := eval_tm (bits_env ws) (eq_tm TyW2 (cobham_to_tm c) (TmNil TyTwo))) in *.
    assert (Hnot_ev : eval_tm (bits_env ws) (TmNotB (eq_tm TyW2 (cobham_to_tm c) (TmNil TyTwo))) =
                      match b0 with VInl _ => VInr VUnit | _ => VInl VUnit end).
    { unfold TmNotB, TmIfB; cbn [eval_tm]; fold b0.
      destruct b0 as [| u0 | u0 | |]; simpl in Hwb; try discriminate;
        destruct u0; try discriminate; reflexivity. }
    rewrite Hnot_ev.
    assert (Hnil_bits : bits_to_val (eval_cobham c ws) = eval_tm (bits_env ws) (TmNil TyTwo) <->
                        eval_cobham c ws = []).
    { split; intro H.
      - apply (f_equal val_to_bits) in H; rewrite val_to_bits_of_bits in H; exact H.
      - rewrite H; reflexivity. }
    rewrite Hnil_bits in Heq_iff.
    destruct b0 as [| u0 | u0 | |]; simpl in Hwb; try discriminate;
      destruct u0; try discriminate;
      [ split; [intros _; reflexivity | intros _ Hnil_c; apply proj2 in Heq_iff; specialize (Heq_iff Hnil_c); discriminate]
      | split; [intro Hne; exfalso; apply Hne, (proj1 Heq_iff eq_refl) | discriminate] ].
Qed.

Lemma in_Cobham_PH_W2_implies_PH_W2 : forall i,
  (forall k P, in_Cobham_SigmaP_W2 i k P -> in_SigmaP_W2 i k P) /\
  (forall k P, in_Cobham_PiP_W2 i k P -> in_PiP_W2 i k P).
Proof.
  induction i as [|i [IHS IHP]].
  - split; apply in_Cobham_PTIME_implies_PTIME_W2.
  - split; intros k P [C [deg [Q [HQ HP]]]];
      [ exists C, deg, Q; split; [apply IHP; exact HQ | exact HP]
      | exists C, deg, Q; split; [apply IHS; exact HQ | exact HP] ].
Qed.

(* ========================================================================= *)
(** ** Closure Properties of [\Sigma^p_i] and [\Pi^p_i] on Binary Strings *)
(* ========================================================================= *)

Lemma in_PH_W2_ext : forall i,
  (forall k P1 P2,
     (forall ws, length ws = k -> (P1 ws <-> P2 ws)) ->
     in_SigmaP_W2 i k P1 -> in_SigmaP_W2 i k P2) /\
  (forall k P1 P2,
     (forall ws, length ws = k -> (P1 ws <-> P2 ws)) ->
     in_PiP_W2 i k P1 -> in_PiP_W2 i k P2).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros k P1 P2 Hext [t_str [C [deg [Ht HP1]]]];
      (exists t_str, C, deg; split;
       [ exact Ht
       | intros ws Hws; destruct (HP1 ws Hws) as [Hc Hiff]; split; [exact Hc | rewrite <- (Hext ws Hws); exact Hiff] ]).
  - split; intros k P1 P2 Hext [C [deg [Q [HQ HP1]]]];
      (exists C, deg, Q; split; [exact HQ | intros ws Hws; rewrite <- (Hext ws Hws); exact (HP1 ws Hws)]).
Qed.

(** Constructive decidability and negation duality of [\Sigma^p_i] and [\Pi^p_i]. *)
Lemma in_PH_W2_dec : forall i,
  (forall k P, in_SigmaP_W2 i k P -> forall ws, length ws = k -> P ws \/ ~ P ws) /\
  (forall k P, in_PiP_W2 i k P -> forall ws, length ws = k -> P ws \/ ~ P ws).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros k P [t_str [C [deg [Ht HP]]]] ws Hws;
      destruct (HP ws Hws) as [_ Hiff]; rewrite Hiff;
      destruct (val_eq_dec (eval_tm (bits_env ws) t_str) (VInr VUnit)); tauto.
  - split.
    + intros k P [C [deg [Q [HQ HP]]]] ws Hws.
      rewrite (HP ws Hws).
      set (B := poly_bound_val C deg ws).
      destruct (finite_dec_exists_bits (enum_bits_le B) (fun w => Q (w :: ws))
                  (fun w _ => IHP (S k) Q HQ (w :: ws) (f_equal S Hws))) as [[w [Hw Hqw]] | Hnone].
      * left; exists w; split; [apply enum_bits_le_spec; exact Hw | exact Hqw].
      * right; intros [w [Hle Hqw]]; exact (Hnone w (proj2 (enum_bits_le_spec B w) Hle) Hqw).
    + intros k P [C [deg [Q [HQ HP]]]] ws Hws.
      rewrite (HP ws Hws).
      set (B := poly_bound_val C deg ws).
      destruct (finite_dec_forall_bits (enum_bits_le B) (fun w => Q (w :: ws))
                  (fun w _ => IHS (S k) Q HQ (w :: ws) (f_equal S Hws))) as [Hall | Hnall].
      * left; intros w Hle; apply Hall, enum_bits_le_spec; exact Hle.
      * right; intro Hsat; apply Hnall; intros w Hw; apply Hsat, enum_bits_le_spec; exact Hw.
Qed.

Lemma in_PH_W2_not : forall i,
  (forall k P, in_PiP_W2 i k P -> in_SigmaP_W2 i k (fun ws => ~ P ws)) /\
  (forall k P, in_SigmaP_W2 i k P -> in_PiP_W2 i k (fun ws => ~ P ws)).
Proof.
  induction i as [|i [IHS IHP]].
  - assert (Hnot0 : forall k P, in_PTIME_W2 k P -> in_PTIME_W2 k (fun ws => ~ P ws)).
    { intros k P [t_str [C [deg [Ht HP]]]].
      apply (typed_W2_recognizer_in_PTIME k (TmNotB t_str) (fun ws => ~ P ws));
        [apply has_type_NotB; exact Ht |].
      intros ws Hws; destruct (HP ws Hws) as [_ Hiff]; rewrite Hiff.
      pose proof (eval_tm_wf (repeat TyW2 k) t_str TyTwo (bits_env ws) Ht (wf_env_bits_env k ws)) as Hwb.
      set (b0 := eval_tm (bits_env ws) t_str) in *.
      unfold TmNotB, TmIfB; cbn [eval_tm]; fold b0.
      destruct b0 as [| u0 | u0 | |]; simpl in Hwb; try discriminate;
        destruct u0; try discriminate; simpl;
        [split; [intros _; reflexivity | intros _ H; discriminate H]
        |split; [intro H; exfalso; apply H; reflexivity | discriminate]]. }
    split; exact Hnot0.
  - split.
    + intros k P [C [deg [Q [HQ HP]]]].
      exists C, deg, (fun ys => ~ Q ys); split; [apply IHP; exact HQ |].
      intros ws Hws; rewrite (HP ws Hws).
      set (B := poly_bound_val C deg ws).
      split.
      * intro Hnfa.
        destruct (finite_dec_exists_bits (enum_bits_le B) (fun w => ~ Q (w :: ws))
                    (fun w _ => ltac:(destruct (proj1 (in_PH_W2_dec i) (S k) Q HQ (w :: ws) (f_equal S Hws)); tauto)))
          as [[w [Hw Hnq]] | Hnone].
        -- exists w; split; [apply enum_bits_le_spec; exact Hw | exact Hnq].
        -- exfalso; apply Hnfa; intros w Hle.
           destruct (proj1 (in_PH_W2_dec i) (S k) Q HQ (w :: ws) (f_equal S Hws)) as [Hy | Hn]; [exact Hy |].
           exfalso; exact (Hnone w (proj2 (enum_bits_le_spec B w) Hle) Hn).
      * intros [w [Hle Hnq]] Hall; exact (Hnq (Hall w Hle)).
    + intros k P [C [deg [Q [HQ HP]]]].
      exists C, deg, (fun ys => ~ Q ys); split; [apply IHS; exact HQ |].
      intros ws Hws; rewrite (HP ws Hws); split.
      * intros Hnex w Hle Hq; apply Hnex; exists w; exact (conj Hle Hq).
      * intros Hall [w [Hle Hq]]; exact (Hall w Hle Hq).
Qed.

(** Composition of [\Sigma^p_i] / [\Pi^p_i] predicates with [\mu\mathsf{PV}] word terms:
    if [ts : list tm] is a list of [m] terms each typed [repeat TyW2 k |- t_r : TyW2],
    then [ws |-> P (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts)]
    remains in [\Sigma^p_i] (resp. [\Pi^p_i]). *)
Lemma sum_lengths_eval_terms_poly : forall k (ts : list tm),
  Forall (fun t_r => has_type (repeat TyW2 k) t_r TyW2) ts ->
  exists C_s deg_s : nat,
    forall ws, length ws = k ->
      1 + sum_lengths (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts) <=
      poly_bound_val C_s deg_s ws.
Proof.
  intros k ts Hts; induction Hts as [|t_r ts' Ht Hts' [C' [d' IH]]].
  - exists 1, 0; intros ws _; unfold poly_bound_val; simpl; lia.
  - set (cd := mpoly_to_C_deg 5 1 (size_poly t_r)).
    exists (fst cd + C'), (Nat.max (snd cd) d').
    intros ws Hws; simpl.
    pose proof (IH ws Hws) as Hih.
    pose proof (eval_tm_wf (repeat TyW2 k) t_r TyW2 (bits_env ws) Ht (wf_env_bits_env k ws)) as Hwv.
    pose proof (val_size_TyW2_eq _ Hwv) as Hsz_eq.
    assert (Hlen_le : length (val_to_bits (eval_tm (bits_env ws) t_r)) <=
                      poly_bound_val (fst cd) (snd cd) ws).
    { assert (H1 : length (val_to_bits (eval_tm (bits_env ws) t_r)) <= val_size (eval_tm (bits_env ws) t_r)).
      { rewrite Hsz_eq; rewrite <- (bits_to_val_of_wf _ Hwv) at 2; rewrite val_list_len_bits_to_val; lia. }
      etransitivity; [exact H1 |].
      etransitivity; [apply poly_size_soundness |].
      apply eval_mpoly_le_poly_bound; intro j; unfold bits_env, poly_bound_val; simpl.
      rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (nth j ws []))), val_list_len_bits_to_val.
      pose proof (nth_length_le_sum_lengths ws j); lia. }
    unfold poly_bound_val in *.
    assert (Hp1 : pow_nat (1 + sum_lengths ws) (snd cd) <= pow_nat (1 + sum_lengths ws) (Nat.max (snd cd) d'))
      by (apply pow_nat_mono_exp; [lia | lia]).
    assert (Hp2 : pow_nat (1 + sum_lengths ws) d' <= pow_nat (1 + sum_lengths ws) (Nat.max (snd cd) d'))
      by (apply pow_nat_mono_exp; [lia | lia]).
    nia.
Qed.

Lemma map_nth_eval_bits : forall k (ts : list tm) ws j,
  Forall (fun t_r => has_type (repeat TyW2 k) t_r TyW2) ts ->
  j < length ts ->
  bits_env (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts) j =
  eval_tm (bits_env ws) (nth j ts (TmNil TyTwo)).
Proof.
  intros k ts ws j Hts; revert j; induction Hts as [|t_r ts' Ht Hts' IH]; intros [|j] Hj; simpl in *; try lia.
  - unfold bits_env; simpl.
    apply bits_to_val_of_wf, (eval_tm_wf (repeat TyW2 k) t_r TyW2 (bits_env ws) Ht (wf_env_bits_env k ws)).
  - exact (IH j ltac:(lia)).
Qed.

(** Exact-length word terms [poly_word_tm C deg ts : TyW2] whose evaluation in [\mathfrak{M}]
    has bit-length literally equal to [C * (1 + sum_lengths [|t_0|, ..., |t_{m-1}|])^deg]. *)
Definition TmTailW2 (w : tm) : tm :=
  TmCase (TmOut w) (TmNil TyTwo) (TmSnd (TmVar 0)).

Lemma has_type_TailW2 : forall G w,
  has_type G w TyW2 ->
  has_type G (TmTailW2 w) TyW2.
Proof.
  intros G w Hw; pose proof (has_type_wf_ctx _ _ _ Hw) as Hctx.
  unfold TmTailW2.
  pose proof (T_Out G (FList TyTwo) w Hw) as Ho; rewrite unfold_mu_FList in Ho.
  eapply T_Case;
    [ exact Ho
    | apply has_type_Nil; [reflexivity | apply wf_ctx_cons; [reflexivity | exact Hctx]]
    | eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [reflexivity | exact Hctx] | reflexivity] ].
Qed.

Lemma val_list_len_TailW2 : forall G w eta,
  has_type G w TyW2 ->
  wf_env G eta ->
  val_list_len (eval_tm eta (TmTailW2 w)) = Nat.pred (val_list_len (eval_tm eta w)).
Proof.
  intros G w eta Hw Heta.
  pose proof (eval_tm_wf G w TyW2 eta Hw Heta) as Hwv.
  destruct (wf_val_TyList_inv TyTwo (eval_tm eta w) eq_refl Hwv) as [Heq | [x [xs [Heq [_ _]]]]];
    unfold TmTailW2; cbn [eval_tm]; rewrite Heq; reflexivity.
Qed.

Fixpoint TmWordConst (n : nat) : tm :=
  match n with
  | 0 => TmNil TyTwo
  | S n' => TmCons TyTwo TmFalse (TmWordConst n')
  end.

Lemma has_type_WordConst : forall G n,
  wf_ctx G = true ->
  has_type G (TmWordConst n) TyW2.
Proof.
  intros G n Hctx; induction n as [|n' IH]; simpl.
  - apply has_type_Nil; [reflexivity | exact Hctx].
  - apply has_type_Cons; [apply has_type_False; exact Hctx | exact IH].
Qed.

Lemma val_list_len_WordConst : forall n eta,
  val_list_len (eval_tm eta (TmWordConst n)) = n.
Proof.
  induction n as [|n' IH]; intro eta; simpl; [reflexivity | cbn [eval_tm val_list_len]; f_equal; exact (IH eta)].
Qed.

Fixpoint TmWordSum (ts : list tm) : tm :=
  match ts with
  | [] => TmNil TyTwo
  | t :: ts' => TmApp TyTwo t (TmWordSum ts')
  end.

Lemma has_type_WordSum : forall G ts,
  wf_ctx G = true ->
  Forall (fun t => has_type G t TyW2) ts ->
  has_type G (TmWordSum ts) TyW2.
Proof.
  intros G ts Hctx Hts; induction Hts as [|t ts' Ht _ IH]; simpl.
  - apply has_type_Nil; [reflexivity | exact Hctx].
  - apply has_type_App; [reflexivity | exact Ht | exact IH].
Qed.

Lemma length_val_to_bits_eq_val_list_len : forall v,
  wf_val v TyW2 = true ->
  length (val_to_bits v) = val_list_len v.
Proof.
  intros v Hw; rewrite <- (bits_to_val_of_wf v Hw) at 2; rewrite val_list_len_bits_to_val; reflexivity.
Qed.

Lemma val_list_len_WordSum : forall G ts eta,
  wf_ctx G = true ->
  Forall (fun t => has_type G t TyW2) ts ->
  wf_env G eta ->
  val_list_len (eval_tm eta (TmWordSum ts)) =
  sum_lengths (map (fun t => val_to_bits (eval_tm eta t)) ts).
Proof.
  intros G ts eta Hctx Hts Heta; induction Hts as [|t ts' Ht Hts' IH]; cbn [TmWordSum map sum_lengths]; [reflexivity |].
  pose proof (has_type_WordSum G ts' Hctx Hts') as Hsum.
  rewrite (eval_App_val_app TyTwo G t (TmWordSum ts') eta eq_refl Ht Hsum Heta), val_list_len_app, IH.
  rewrite (length_val_to_bits_eq_val_list_len _ (eval_tm_wf G t TyW2 eta Ht Heta)); reflexivity.
Qed.

Definition TmWordMulLen (u v : tm) : tm :=
  TmTailW2 (TmSmash u v).

Lemma has_type_WordMulLen : forall G u v,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  has_type G (TmWordMulLen u v) TyW2.
Proof.
  intros G u v Hu Hv; apply has_type_TailW2, has_type_Smash; assumption.
Qed.

Lemma val_list_len_WordMulLen : forall G u v eta,
  has_type G u TyW2 ->
  has_type G v TyW2 ->
  wf_env G eta ->
  val_list_len (eval_tm eta (TmWordMulLen u v)) =
  val_list_len (eval_tm eta u) * val_list_len (eval_tm eta v).
Proof.
  intros G u v eta Hu Hv Heta; unfold TmWordMulLen.
  rewrite (val_list_len_TailW2 G (TmSmash u v) eta (has_type_Smash G u v Hu Hv) Heta).
  rewrite (eval_Smash_gen_len G u v eta Hu Hv Heta); reflexivity.
Qed.

Fixpoint TmWordPow (u : tm) (deg : nat) : tm :=
  match deg with
  | 0 => TmWordConst 1
  | S d => TmWordMulLen u (TmWordPow u d)
  end.

Lemma has_type_WordPow : forall G u deg,
  has_type G u TyW2 ->
  has_type G (TmWordPow u deg) TyW2.
Proof.
  intros G u deg Hu; induction deg as [|d IH]; cbn [TmWordPow].
  - apply has_type_WordConst; eapply has_type_wf_ctx; exact Hu.
  - apply has_type_WordMulLen; [exact Hu | exact IH].
Qed.

Lemma val_list_len_WordPow : forall G u deg eta,
  has_type G u TyW2 ->
  wf_env G eta ->
  val_list_len (eval_tm eta (TmWordPow u deg)) = pow_nat (val_list_len (eval_tm eta u)) deg.
Proof.
  intros G u deg eta Hu Heta; induction deg as [|d IH]; cbn [TmWordPow pow_nat].
  - apply val_list_len_WordConst.
  - rewrite (val_list_len_WordMulLen G u (TmWordPow u d) eta Hu (has_type_WordPow G u d Hu) Heta), IH; reflexivity.
Qed.

Definition poly_word_tm (C deg : nat) (ts : list tm) : tm :=
  TmWordMulLen (TmWordConst C)
               (TmWordPow (TmCons TyTwo TmFalse (TmWordSum ts)) deg).

Lemma has_type_poly_word_tm : forall G C deg ts,
  wf_ctx G = true ->
  Forall (fun t => has_type G t TyW2) ts ->
  has_type G (poly_word_tm C deg ts) TyW2.
Proof.
  intros G C deg ts Hctx Hts; unfold poly_word_tm.
  apply has_type_WordMulLen;
    [ apply has_type_WordConst; exact Hctx
    | apply has_type_WordPow, has_type_Cons;
        [ apply has_type_False; exact Hctx
        | apply has_type_WordSum; assumption ] ].
Qed.

Lemma val_list_len_poly_word_tm : forall G C deg ts eta,
  wf_ctx G = true ->
  Forall (fun t => has_type G t TyW2) ts ->
  wf_env G eta ->
  val_list_len (eval_tm eta (poly_word_tm C deg ts)) =
  poly_bound_val C deg (map (fun t => val_to_bits (eval_tm eta t)) ts).
Proof.
  intros G C deg ts eta Hctx Hts Heta; unfold poly_word_tm, poly_bound_val.
  assert (Hbase : has_type G (TmCons TyTwo TmFalse (TmWordSum ts)) TyW2)
    by (apply has_type_Cons; [apply has_type_False; exact Hctx | apply has_type_WordSum; assumption]).
  rewrite (val_list_len_WordMulLen G _ _ eta (has_type_WordConst G C Hctx) (has_type_WordPow G _ deg Hbase) Heta).
  rewrite val_list_len_WordConst, (val_list_len_WordPow G _ deg eta Hbase Heta).
  cbn [eval_tm TmCons val_list_len]; rewrite (val_list_len_WordSum G ts eta Hctx Hts Heta); reflexivity.
Qed.

(** Weakening and guarding by [\mathsf{PTIME}] predicates across all levels of [\Sigma^p_i, \Pi^p_i]. *)
Lemma in_PTIME_W2_weaken0 : forall k G_pt,
  in_PTIME_W2 k G_pt ->
  in_PTIME_W2 (S k) (fun ys => G_pt (tl ys)).
Proof.
  intros k G_pt [t_G [C [deg [Ht HG]]]].
  apply (typed_W2_recognizer_in_PTIME (S k) (tm_shift t_G)).
  - change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k).
    apply has_type_weaken; [reflexivity | exact Ht].
  - intros [|w ws] Hlen; [simpl in Hlen; lia | simpl in Hlen].
    destruct (HG ws ltac:(lia)) as [_ Hiff]; simpl; rewrite Hiff.
    unfold tm_shift; rewrite eval_tm_ren.
    assert (Hev : eval_tm (fun j => bits_env (w :: ws) (S j)) t_G = eval_tm (bits_env ws) t_G)
      by (apply eval_tm_ext; intro j; reflexivity).
    rewrite Hev; tauto.
Qed.

Lemma in_PTIME_W2_and : forall k P1 P2,
  in_PTIME_W2 k P1 ->
  in_PTIME_W2 k P2 ->
  in_PTIME_W2 k (fun ws => P1 ws /\ P2 ws).
Proof.
  intros k P1 P2 [t1 [C1 [d1 [Ht1 HP1]]]] [t2 [C2 [d2 [Ht2 HP2]]]].
  apply (typed_W2_recognizer_in_PTIME k (TmAndB t1 t2)); [apply has_type_AndB; assumption |].
  intros ws Hws; destruct (HP1 ws Hws) as [_ H1], (HP2 ws Hws) as [_ H2]; rewrite H1, H2.
  pose proof (eval_tm_wf _ t1 TyTwo _ Ht1 (wf_env_bits_env k ws)) as Hw1.
  pose proof (eval_tm_wf _ t2 TyTwo _ Ht2 (wf_env_bits_env k ws)) as Hw2.
  set (b1 := eval_tm (bits_env ws) t1) in *; set (b2 := eval_tm (bits_env ws) t2) in *.
  unfold TmAndB, TmIfB; cbn [eval_tm]; fold b1.
  destruct b1 as [| u1 | u1 | |]; simpl in Hw1; try discriminate; destruct u1; try discriminate;
    try rewrite eval_tm_shift; fold b2;
    destruct b2 as [| u2 | u2 | |]; simpl in Hw2; try discriminate; destruct u2; try discriminate;
    (split; [intros [Ha Hb]; try discriminate; reflexivity | intro Heq; try discriminate; split; reflexivity]).
Qed.

Lemma in_PTIME_W2_or : forall k P1 P2,
  in_PTIME_W2 k P1 ->
  in_PTIME_W2 k P2 ->
  in_PTIME_W2 k (fun ws => P1 ws \/ P2 ws).
Proof.
  intros k P1 P2 [t1 [C1 [d1 [Ht1 HP1]]]] [t2 [C2 [d2 [Ht2 HP2]]]].
  apply (typed_W2_recognizer_in_PTIME k (TmOrB t1 t2)); [apply has_type_OrB; assumption |].
  intros ws Hws; destruct (HP1 ws Hws) as [_ H1], (HP2 ws Hws) as [_ H2]; rewrite H1, H2.
  pose proof (eval_tm_wf _ t1 TyTwo _ Ht1 (wf_env_bits_env k ws)) as Hw1.
  pose proof (eval_tm_wf _ t2 TyTwo _ Ht2 (wf_env_bits_env k ws)) as Hw2.
  set (b1 := eval_tm (bits_env ws) t1) in *; set (b2 := eval_tm (bits_env ws) t2) in *.
  unfold TmOrB, TmIfB; cbn [eval_tm]; fold b1.
  destruct b1 as [| u1 | u1 | |]; simpl in Hw1; try discriminate; destruct u1; try discriminate;
    try rewrite eval_tm_shift; fold b2;
    destruct b2 as [| u2 | u2 | |]; simpl in Hw2; try discriminate; destruct u2; try discriminate;
    (split; [intros [Ha | Hb]; try discriminate; reflexivity | intro Heq; try discriminate; try (left; reflexivity); right; reflexivity]).
Qed.

Lemma in_PTIME_W2_imp : forall k P1 P2,
  in_PTIME_W2 k P1 ->
  in_PTIME_W2 k P2 ->
  in_PTIME_W2 k (fun ws => P1 ws -> P2 ws).
Proof.
  intros k P1 P2 HP1 HP2.
  pose proof (proj1 (in_PH_W2_dec 0) k P1 HP1) as Hdec1.
  eapply (proj1 (in_PH_W2_ext 0));
    [ | apply in_PTIME_W2_or; [apply (proj1 (in_PH_W2_not 0)); exact HP1 | exact HP2] ].
  intros ws Hws; destruct (Hdec1 ws Hws); tauto.
Qed.

Lemma in_PH_W2_guard_PTIME : forall i,
  (forall k G_pt P,
     in_PTIME_W2 k G_pt ->
     in_SigmaP_W2 i k P ->
     in_SigmaP_W2 i k (fun ws => G_pt ws /\ P ws) /\
     in_SigmaP_W2 i k (fun ws => G_pt ws -> P ws)) /\
  (forall k G_pt P,
     in_PTIME_W2 k G_pt ->
     in_PiP_W2 i k P ->
     in_PiP_W2 i k (fun ws => G_pt ws /\ P ws) /\
     in_PiP_W2 i k (fun ws => G_pt ws -> P ws)).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros k G_pt P HG HP;
      (split; [apply in_PTIME_W2_and | apply in_PTIME_W2_imp]; assumption).
  - split.
    + intros k G_pt P HG [C [deg [Q [HQ HP]]]].
      pose proof (in_PTIME_W2_weaken0 k G_pt HG) as HGw.
      destruct (IHP (S k) (fun ys => G_pt (tl ys)) Q HGw HQ) as [HQ_and HQ_imp].
      split.
      * exists C, deg, (fun ys => G_pt (tl ys) /\ Q ys); split; [exact HQ_and |].
        intros ws Hws; rewrite (HP ws Hws); split.
        -- intros [Hg [w [Hle Hq]]]; exists w; exact (conj Hle (conj Hg Hq)).
        -- intros [w [Hle [Hg Hq]]]; split; [exact Hg | exists w; exact (conj Hle Hq)].
      * exists C, deg, (fun ys => G_pt (tl ys) -> Q ys); split; [exact HQ_imp |].
        intros ws Hws; rewrite (HP ws Hws).
        destruct (proj1 (in_PH_W2_dec 0) k G_pt HG ws Hws) as [Hg | Hng]; split.
        -- intros Himp; destruct (Himp Hg) as [w [Hle Hq]]; exists w; split; [exact Hle | intros _; exact Hq].
        -- intros [w [Hle Himp]] _; exists w; exact (conj Hle (Himp Hg)).
        -- intros _; exists (@nil bool); split; [simpl; lia | intro Hc; contradiction].
        -- intros _ Hc; contradiction.
    + intros k G_pt P HG [C [deg [Q [HQ HP]]]].
      pose proof (in_PTIME_W2_weaken0 k G_pt HG) as HGw.
      destruct (IHS (S k) (fun ys => G_pt (tl ys)) Q HGw HQ) as [HQ_and HQ_imp].
      split.
      * exists C, deg, (fun ys => G_pt (tl ys) /\ Q ys); split; [exact HQ_and |].
        intros ws Hws; rewrite (HP ws Hws); split.
        -- intros [Hg Hall] w Hle; exact (conj Hg (Hall w Hle)).
        -- intros Hall; split;
             [ exact (proj1 (Hall (@nil bool) (Nat.le_0_l _)))
             | intros w Hle; exact (proj2 (Hall w Hle)) ].
      * exists C, deg, (fun ys => G_pt (tl ys) -> Q ys); split; [exact HQ_imp |].
        intros ws Hws; rewrite (HP ws Hws); split;
          [intros Himp w Hle Hg; exact (Himp Hg w Hle) | intros Hall Hg w Hle; exact (Hall w Hle Hg)].
Qed.

Lemma delta0_on_W2_in_PTIME : forall k phi,
  is_Delta0 phi ->
  wf_fm (repeat TyW2 k) phi ->
  in_PTIME_W2 k (fun ws => sat_fm (bits_env ws) phi).
Proof.
  intros k phi HD0 Hwf.
  apply (typed_W2_recognizer_in_PTIME k (chi_Delta0 phi));
    [apply has_type_chi_Delta0; assumption |].
  intros ws _.
  pose proof (muIPV_sound (repeat TyW2 k)
                (FmIff phi (FmEq TyTwo (chi_Delta0 phi) TmTrue))
                (bits_env ws)
                (thm_5_2_char_iff phi (repeat TyW2 k) HD0 Hwf)
                (wf_env_bits_env k ws)) as Hiff.
  cbn [sat_fm FmIff] in Hiff; exact Hiff.
Qed.


Lemma in_PH_W2_subst_terms : forall i,
  (forall m P, in_SigmaP_W2 i m P ->
     forall k (ts : list tm),
       length ts = m ->
       Forall (fun t_r => has_type (repeat TyW2 k) t_r TyW2) ts ->
       in_SigmaP_W2 i k
         (fun ws => P (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts))) /\
  (forall m P, in_PiP_W2 i m P ->
     forall k (ts : list tm),
       length ts = m ->
       Forall (fun t_r => has_type (repeat TyW2 k) t_r TyW2) ts ->
       in_PiP_W2 i k
         (fun ws => P (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts))).
Proof.
  induction i as [|i [IHS IHP]].
  - assert (Hsub0 : forall m P, in_PTIME_W2 m P ->
      forall k (ts : list tm),
        length ts = m ->
        Forall (fun t_r => has_type (repeat TyW2 k) t_r TyW2) ts ->
        in_PTIME_W2 k (fun ws => P (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts))).
    { intros m P [t_str [C [deg [Ht HP]]]] k ts Hlen Hts.
      set (t_comp := tm_subst (list_tm_subst ts) t_str).
      assert (Ht_comp : has_type (repeat TyW2 k) t_comp TyTwo).
      { unfold t_comp; eapply has_type_subst; [exact Ht | apply wf_ctx_repeat_W2 |].
        intros j a Ha.
        assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
        rewrite (nth_error_repeat_W2 m j Hjm) in Ha; inversion Ha; subst a.
        unfold list_tm_subst; rewrite Forall_forall in Hts; apply Hts, nth_In; lia. }
      apply (typed_W2_recognizer_in_PTIME k t_comp); [exact Ht_comp |].
      intros ws Hws.
      destruct (HP (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts)
                   ltac:(rewrite map_length; exact Hlen)) as [_ Hiff].
      rewrite Hiff; unfold t_comp; rewrite eval_tm_subst.
      assert (Hev : eval_tm (bits_env (map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts)) t_str =
                    eval_tm (fun j => eval_tm (bits_env ws) (list_tm_subst ts j)) t_str).
      { eapply eval_tm_ext_on_ctx; [exact Ht |].
        intros j a Ha.
        assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
        unfold list_tm_subst; apply (map_nth_eval_bits k ts ws j Hts); lia. }
      rewrite Hev; tauto. }
    split; exact Hsub0.
  - split.
    + intros m P [C [deg [Q [HQ HP]]]] k ts Hlen Hts.
      destruct (sum_lengths_eval_terms_poly k ts Hts) as [Cs [ds Hsum]].
      set (ts_up := TmVar 0 :: map tm_shift ts).
      assert (Hts_up : Forall (fun t_r => has_type (repeat TyW2 (S k)) t_r TyW2) ts_up).
      { constructor; [apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity] |].
        rewrite Forall_forall in Hts |- *.
        intros u Hu; rewrite in_map_iff in Hu; destruct Hu as [t0 [<- Ht0]].
        change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k).
        apply has_type_weaken; [reflexivity | apply Hts; exact Ht0]. }
      pose proof (IHP (S m) Q HQ (S k) ts_up ltac:(unfold ts_up; simpl; rewrite map_length; lia) Hts_up) as HQ_sub.
      set (t_bnd := poly_word_tm C deg ts).
      assert (Ht_bnd : has_type (repeat TyW2 k) t_bnd TyW2)
        by (apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hts]).
      set (phi_grd := FmPrec (TmVar 0) (tm_shift t_bnd)).
      assert (Hwf_grd : wf_fm (repeat TyW2 (S k)) phi_grd).
      { unfold phi_grd; eapply wf_fm_Prec;
          [ apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k);
            apply has_type_weaken; [reflexivity | exact Ht_bnd] ]. }
      pose proof (delta0_on_W2_in_PTIME (S k) phi_grd (is_Delta0_Prec _ _) Hwf_grd) as Hgrd_pt.
      pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME i) (S k) _ _ Hgrd_pt HQ_sub)) as HQ_grd.
      set (C_new := C * pow_nat (1 + Cs) deg).
      set (deg_new := ds * deg).
      exists C_new, deg_new,
        (fun ys => sat_fm (bits_env ys) phi_grd /\
                   Q (map (fun t_r => val_to_bits (eval_tm (bits_env ys) t_r)) ts_up)).
      split; [exact HQ_grd |].
      intros ws Hws.
      set (ys_ts := map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts).
      rewrite (HP ys_ts ltac:(unfold ys_ts; rewrite map_length; exact Hlen)).
      assert (Hbnd_le : poly_bound_val C deg ys_ts <= poly_bound_val C_new deg_new ws).
      { unfold poly_bound_val, C_new, deg_new.
        pose proof (Hsum ws Hws) as Hs_le; unfold poly_bound_val in Hs_le; fold ys_ts in Hs_le.
        assert (H1 : 1 + sum_lengths ys_ts <= (1 + Cs) * pow_nat (1 + sum_lengths ws) ds).
        { pose proof (pow_nat_pos (1 + sum_lengths ws) ds ltac:(lia)); nia. }
        etransitivity; [apply Nat.mul_le_mono_l, (pow_nat_mono_base _ _ deg H1) |].
        assert (Hmul_pow : forall a b e, pow_nat (a * b) e = pow_nat a e * pow_nat b e).
        { clear; intros a b e; induction e as [|e IH]; simpl; [lia | rewrite IH; nia]. }
        rewrite Hmul_pow, pow_nat_mul; nia. }
      assert (Hgrd_iff : forall w,
        sat_fm (bits_env (w :: ws)) phi_grd <-> length w <= poly_bound_val C deg ys_ts).
      { intro w; unfold phi_grd; rewrite sat_Prec_iff_le;
        change (eval_tm (bits_env (w :: ws)) (TmVar 0)) with (bits_to_val w).
        replace (eval_tm (bits_env (w :: ws)) (tm_shift t_bnd)) with (eval_tm (bits_env ws) t_bnd)
          by (unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro j; reflexivity).
        pose proof (eval_tm_wf (repeat TyW2 k) t_bnd TyW2 (bits_env ws) Ht_bnd (wf_env_bits_env k ws)) as Hwb.
        rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val w)), (val_size_TyW2_eq _ Hwb), val_list_len_bits_to_val.
        unfold t_bnd; rewrite (val_list_len_poly_word_tm (repeat TyW2 k) C deg ts (bits_env ws)
                                 (wf_ctx_repeat_W2 k) Hts (wf_env_bits_env k ws)); fold ys_ts; lia. }
      assert (Hts_up_eq : forall w,
        map (fun t_r => val_to_bits (eval_tm (bits_env (w :: ws)) t_r)) ts_up = w :: ys_ts).
      { intro w; unfold ts_up, ys_ts; simpl; f_equal; [apply val_to_bits_of_bits |].
        rewrite map_map; apply map_ext; intro t_r; f_equal.
        unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro j; reflexivity. }
      split.
      * intros [w [Hle Hqw]]; exists w; split; [lia |].
        rewrite (Hgrd_iff w), (Hts_up_eq w); exact (conj Hle Hqw).
      * intros [w [_ [Hgrd Hqw]]]; rewrite (Hgrd_iff w) in Hgrd; rewrite (Hts_up_eq w) in Hqw.
        exists w; exact (conj Hgrd Hqw).
    + intros m P [C [deg [Q [HQ HP]]]] k ts Hlen Hts.
      destruct (sum_lengths_eval_terms_poly k ts Hts) as [Cs [ds Hsum]].
      set (ts_up := TmVar 0 :: map tm_shift ts).
      assert (Hts_up : Forall (fun t_r => has_type (repeat TyW2 (S k)) t_r TyW2) ts_up).
      { constructor; [apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity] |].
        rewrite Forall_forall in Hts |- *.
        intros u Hu; rewrite in_map_iff in Hu; destruct Hu as [t0 [<- Ht0]].
        change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k).
        apply has_type_weaken; [reflexivity | apply Hts; exact Ht0]. }
      pose proof (IHS (S m) Q HQ (S k) ts_up ltac:(unfold ts_up; simpl; rewrite map_length; lia) Hts_up) as HQ_sub.
      set (t_bnd := poly_word_tm C deg ts).
      assert (Ht_bnd : has_type (repeat TyW2 k) t_bnd TyW2)
        by (apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hts]).
      set (phi_grd := FmPrec (TmVar 0) (tm_shift t_bnd)).
      assert (Hwf_grd : wf_fm (repeat TyW2 (S k)) phi_grd).
      { unfold phi_grd; eapply wf_fm_Prec;
          [ apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k);
            apply has_type_weaken; [reflexivity | exact Ht_bnd] ]. }
      pose proof (delta0_on_W2_in_PTIME (S k) phi_grd (is_Delta0_Prec _ _) Hwf_grd) as Hgrd_pt.
      pose proof (proj2 (proj1 (in_PH_W2_guard_PTIME i) (S k) _ _ Hgrd_pt HQ_sub)) as HQ_grd.
      set (C_new := C * pow_nat (1 + Cs) deg).
      set (deg_new := ds * deg).
      exists C_new, deg_new,
        (fun ys => sat_fm (bits_env ys) phi_grd ->
                   Q (map (fun t_r => val_to_bits (eval_tm (bits_env ys) t_r)) ts_up)).
      split; [exact HQ_grd |].
      intros ws Hws.
      set (ys_ts := map (fun t_r => val_to_bits (eval_tm (bits_env ws) t_r)) ts).
      rewrite (HP ys_ts ltac:(unfold ys_ts; rewrite map_length; exact Hlen)).
      assert (Hbnd_le : poly_bound_val C deg ys_ts <= poly_bound_val C_new deg_new ws).
      { unfold poly_bound_val, C_new, deg_new.
        pose proof (Hsum ws Hws) as Hs_le; unfold poly_bound_val in Hs_le; fold ys_ts in Hs_le.
        assert (H1 : 1 + sum_lengths ys_ts <= (1 + Cs) * pow_nat (1 + sum_lengths ws) ds).
        { pose proof (pow_nat_pos (1 + sum_lengths ws) ds ltac:(lia)); nia. }
        etransitivity; [apply Nat.mul_le_mono_l, (pow_nat_mono_base _ _ deg H1) |].
        assert (Hmul_pow : forall a b e, pow_nat (a * b) e = pow_nat a e * pow_nat b e).
        { clear; intros a b e; induction e as [|e IH]; simpl; [lia | rewrite IH; nia]. }
        rewrite Hmul_pow, pow_nat_mul; nia. }
      assert (Hgrd_iff : forall w,
        sat_fm (bits_env (w :: ws)) phi_grd <-> length w <= poly_bound_val C deg ys_ts).
      { intro w; unfold phi_grd; rewrite sat_Prec_iff_le;
        change (eval_tm (bits_env (w :: ws)) (TmVar 0)) with (bits_to_val w).
        replace (eval_tm (bits_env (w :: ws)) (tm_shift t_bnd)) with (eval_tm (bits_env ws) t_bnd)
          by (unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro j; reflexivity).
        pose proof (eval_tm_wf (repeat TyW2 k) t_bnd TyW2 (bits_env ws) Ht_bnd (wf_env_bits_env k ws)) as Hwb.
        rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val w)), (val_size_TyW2_eq _ Hwb), val_list_len_bits_to_val.
        unfold t_bnd; rewrite (val_list_len_poly_word_tm (repeat TyW2 k) C deg ts (bits_env ws)
                                 (wf_ctx_repeat_W2 k) Hts (wf_env_bits_env k ws)); fold ys_ts; lia. }
      assert (Hts_up_eq : forall w,
        map (fun t_r => val_to_bits (eval_tm (bits_env (w :: ws)) t_r)) ts_up = w :: ys_ts).
      { intro w; unfold ts_up, ys_ts; simpl; f_equal; [apply val_to_bits_of_bits |].
        rewrite map_map; apply map_ext; intro t_r; f_equal.
        unfold tm_shift; rewrite eval_tm_ren; apply eval_tm_ext; intro j; reflexivity. }
      split.
      * intros Hall w _; rewrite (Hgrd_iff w), (Hts_up_eq w); intro Hle; exact (Hall w Hle).
      * intros Hall w Hle; pose proof (Hall w ltac:(lia)) as Hw;
          rewrite (Hgrd_iff w), (Hts_up_eq w) in Hw; exact (Hw Hle).
Qed.

Lemma in_PH_W2_weaken0 : forall i,
  (forall k P, in_SigmaP_W2 i k P -> in_SigmaP_W2 i (S k) (fun ys => P (tl ys))) /\
  (forall k P, in_PiP_W2 i k P -> in_PiP_W2 i (S k) (fun ys => P (tl ys))).
Proof.
  intro i.
  assert (Hts : forall k,
    length (map (fun j => TmVar (S j)) (seq 0 k)) = k /\
    Forall (fun t_r => has_type (repeat TyW2 (S k)) t_r TyW2) (map (fun j => TmVar (S j)) (seq 0 k)) /\
    forall ys, length ys = S k ->
      map (fun t_r => val_to_bits (eval_tm (bits_env ys) t_r)) (map (fun j => TmVar (S j)) (seq 0 k)) = tl ys).
  { intro k; repeat split.
    - rewrite map_length, seq_length; reflexivity.
    - rewrite Forall_forall; intros t_r Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]].
      apply in_seq in Hj.
      apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia].
    - intros [|w ws] Hlen; [simpl in Hlen; lia | simpl in Hlen; simpl tl].
      rewrite map_map.
      transitivity (map (fun j => nth j ws []) (seq 0 k));
        [ apply map_ext; intro j; unfold bits_env; cbn [eval_tm nth]; apply val_to_bits_of_bits |].
      assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l).
      { intro l; induction l as [|a l' IH]; simpl; [reflexivity |].
        f_equal; rewrite <- seq_shift, map_map; exact IH. }
      replace k with (length ws) by lia; apply Hid. }
  split; intros k P HP; destruct (Hts k) as [Hl [Hf Heq]].
  - eapply (proj1 (in_PH_W2_ext i));
      [ | exact (proj1 (in_PH_W2_subst_terms i) k P HP (S k) _ Hl Hf) ].
    intros ys Hys; cbv beta; rewrite (Heq ys Hys); tauto.
  - eapply (proj2 (in_PH_W2_ext i));
      [ | exact (proj2 (in_PH_W2_subst_terms i) k P HP (S k) _ Hl Hf) ].
    intros ys Hys; cbv beta; rewrite (Heq ys Hys); tauto.
Qed.

Lemma in_PH_W2_step_cross : forall i k P,
  (in_PiP_W2 i k P -> in_SigmaP_W2 (S i) k P) /\
  (in_SigmaP_W2 i k P -> in_PiP_W2 (S i) k P).
Proof.
  intros i k P; split; intro HP.
  - exists 0, 0, (fun ys => P (tl ys)); split; [apply (proj2 (in_PH_W2_weaken0 i)); exact HP |].
    intros ws _; split;
      [ intro H; exists (@nil bool); exact (conj (Nat.le_0_l _) H)
      | intros [w [_ H]]; exact H ].
  - exists 0, 0, (fun ys => P (tl ys)); split; [apply (proj1 (in_PH_W2_weaken0 i)); exact HP |].
    intros ws _; split;
      [ intros H w _; exact H
      | intro Hall; exact (Hall (@nil bool) (Nat.le_0_l _)) ].
Qed.

Lemma in_PH_W2_succ : forall i,
  (forall k P, in_SigmaP_W2 i k P -> in_SigmaP_W2 (S i) k P) /\
  (forall k P, in_PiP_W2 i k P -> in_PiP_W2 (S i) k P).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros k P HP;
      [ apply (proj1 (in_PH_W2_step_cross 0 k P)); exact HP
      | apply (proj2 (in_PH_W2_step_cross 0 k P)); exact HP ].
  - split; intros k P [C [deg [Q [HQ HP]]]];
      [ exists C, deg, Q; split; [apply IHP; exact HQ | exact HP]
      | exists C, deg, Q; split; [apply IHS; exact HQ | exact HP] ].
Qed.



(* ========================================================================= *)
(** ** Pair Packing, Association-List Lookup [\mathsf{TmAssoc}], and Full PH Closures *)
(* ========================================================================= *)

Lemma sem_enc_length_le_8_size : forall tau v,
  is_closed tau = true ->
  wf_val v tau = true ->
  length (val_to_bits (sem_enc v tau)) <= 8 * val_size v.
Proof.
  intros tau v Htau Hv.
  pose proof (wf_val_sem_enc tau v Htau Hv) as Hwe.
  rewrite (length_val_to_bits_eq_val_list_len _ Hwe).
  pose proof (val_size_TyW2_eq _ Hwe) as Hsz.
  assert (Henc_ev : eval_tm (scons v (fun _ => VUnit)) (enc_ap tau (TmVar 0)) = sem_enc v tau).
  { rewrite (eval_enc_ap_eq [tau] tau (TmVar 0) (scons v (fun _ => VUnit)) Htau
               (T_Var [tau] 0 tau ltac:(apply wf_ctx_cons; [exact Htau | reflexivity]) eq_refl)
               (wf_env_cons [] (fun _ => VUnit) v tau Hv (wf_env_nil _))); reflexivity. }
  pose proof (muIPV_sound [tau] _ (scons v (fun _ => VUnit))
                (lemma_4_4_enc_norm_bound_prv tau Htau)
                (wf_env_cons [] (fun _ => VUnit) v tau Hv (wf_env_nil _))) as Hbnd.
  cbn [sat_fm] in Hbnd.
  change (eval_tm (scons v (fun _ => VUnit)) (TmNorm (enc_ap tau (TmVar 0))))
    with (nat_to_tally (val_size (eval_tm (scons v (fun _ => VUnit)) (enc_ap tau (TmVar 0))))) in Hbnd.
  rewrite Henc_ev in Hbnd.
  change (eval_tm (scons v (fun _ => VUnit)) (TmMul (nat_tally 8) (TmNorm (TmVar 0))))
    with (nat_to_tally (8 * tally_to_nat (nat_to_tally (val_size v)))) in Hbnd.
  rewrite tally_to_nat_of_nat in Hbnd.
  apply sem_sub_tally_iff_le in Hbnd; lia.
Qed.

Definition TyW2Prod : ty := TyProd TyW2 TyW2.

Definition enc_pair_bits (w1 w2 : list bool) : list bool :=
  val_to_bits (sem_enc (VPair (bits_to_val w1) (bits_to_val w2)) TyW2Prod).

Lemma length_enc_pair_bits_le : forall w1 w2,
  length (enc_pair_bits w1 w2) <= 40 * (length w1 + length w2) + 56.
Proof.
  intros w1 w2; unfold enc_pair_bits.
  assert (Hwf : wf_val (VPair (bits_to_val w1) (bits_to_val w2)) TyW2Prod = true)
    by (simpl; rewrite !wf_val_bits_to_val; reflexivity).
  pose proof (sem_enc_length_le_8_size TyW2Prod _ eq_refl Hwf) as Hle.
  cbn [val_size] in Hle;
    rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val w1)),
            (val_size_TyW2_eq _ (wf_val_bits_to_val w2)),
            !val_list_len_bits_to_val in Hle; lia.
Qed.

Definition dec_pair_fst_tm (u : tm) : tm :=
  TmFst (dec_ap TyW2Prod u).

Definition dec_pair_snd_tm (u : tm) : tm :=
  TmSnd (dec_ap TyW2Prod u).

Lemma has_type_dec_pair_fst : forall G u,
  has_type G u TyW2 -> has_type G (dec_pair_fst_tm u) TyW2.
Proof.
  intros G u Hu; eapply T_Fst; apply (has_type_dec_ap G TyW2Prod u eq_refl eq_refl Hu).
Qed.

Lemma has_type_dec_pair_snd : forall G u,
  has_type G u TyW2 -> has_type G (dec_pair_snd_tm u) TyW2.
Proof.
  intros G u Hu; eapply T_Snd; apply (has_type_dec_ap G TyW2Prod u eq_refl eq_refl Hu).
Qed.

Lemma eval_dec_pair_enc_pair : forall G u eta w1 w2,
  has_type G u TyW2 ->
  wf_env G eta ->
  eval_tm eta u = bits_to_val (enc_pair_bits w1 w2) ->
  val_to_bits (eval_tm eta (dec_pair_fst_tm u)) = w1 /\
  val_to_bits (eval_tm eta (dec_pair_snd_tm u)) = w2.
Proof.
  intros G u eta w1 w2 Hu Heta Heu.
  set (vp := VPair (bits_to_val w1) (bits_to_val w2)).
  assert (Hwvp : wf_val vp TyW2Prod = true)
    by (unfold vp; simpl; rewrite !wf_val_bits_to_val; reflexivity).
  assert (Hdec : eval_tm eta (dec_ap TyW2Prod u) = vp).
  { unfold dec_ap; rewrite eval_tm_subst0, Heu; unfold enc_pair_bits; fold vp.
    rewrite (bits_to_val_of_wf (sem_enc vp TyW2Prod) (wf_val_sem_enc TyW2Prod vp eq_refl Hwvp)).
    rewrite <- (eval_enc_tm_eq TyW2Prod vp eta eq_refl Hwvp).
    exact (eval_dec_enc_id TyW2Prod vp eta eq_refl eq_refl Hwvp). }
  unfold dec_pair_fst_tm, dec_pair_snd_tm; cbn [eval_tm]; rewrite Hdec; unfold vp; simpl.
  rewrite !val_to_bits_of_bits; split; reflexivity.
Qed.

(** Binary closure of [\Sigma^p_i] and [\Pi^p_i] under [\land] and [\lor]. *)
Lemma in_PH_W2_and_or : forall i,
  (forall k P1 P2,
     in_SigmaP_W2 i k P1 -> in_SigmaP_W2 i k P2 ->
     in_SigmaP_W2 i k (fun ws => P1 ws /\ P2 ws) /\
     in_SigmaP_W2 i k (fun ws => P1 ws \/ P2 ws)) /\
  (forall k P1 P2,
     in_PiP_W2 i k P1 -> in_PiP_W2 i k P2 ->
     in_PiP_W2 i k (fun ws => P1 ws /\ P2 ws) /\
     in_PiP_W2 i k (fun ws => P1 ws \/ P2 ws)).
Proof.
  induction i as [|i [IHS IHP]].
  - split; intros k P1 P2 H1 H2;
      (split; [apply in_PTIME_W2_and | apply in_PTIME_W2_or]; assumption).
  - split.
    + intros k P1 P2 [C1 [d1 [Q1 [HQ1 HP1]]]] [C2 [d2 [Q2 [HQ2 HP2]]]].
      set (ts1 := dec_pair_fst_tm (TmVar 0) :: map (fun j => TmVar (S j)) (seq 0 k)).
      set (ts2 := dec_pair_snd_tm (TmVar 0) :: map (fun j => TmVar (S j)) (seq 0 k)).
      assert (Hts1 : length ts1 = S k /\ Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) ts1).
      { unfold ts1; split; [simpl; rewrite map_length, seq_length; reflexivity |].
        constructor;
          [ apply has_type_dec_pair_fst, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]];
            apply in_seq in Hj; apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia] ]. }
      assert (Hts2 : length ts2 = S k /\ Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) ts2).
      { unfold ts2; split; [simpl; rewrite map_length, seq_length; reflexivity |].
        constructor;
          [ apply has_type_dec_pair_snd, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]];
            apply in_seq in Hj; apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia] ]. }
      pose proof (proj2 (in_PH_W2_subst_terms i) (S k) Q1 HQ1 (S k) ts1 (proj1 Hts1) (proj2 Hts1)) as HQ1s.
      pose proof (proj2 (in_PH_W2_subst_terms i) (S k) Q2 HQ2 (S k) ts2 (proj1 Hts2) (proj2 Hts2)) as HQ2s.
      set (vars_k := map (fun j => TmVar (S j)) (seq 0 k)).
      assert (Hvars_k : Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) vars_k)
        by (pose proof (proj2 Hts1) as Htmp; inversion Htmp; assumption).
      set (g1_fm := FmPrec (dec_pair_fst_tm (TmVar 0)) (poly_word_tm C1 d1 vars_k)).
      set (g2_fm := FmPrec (dec_pair_snd_tm (TmVar 0)) (poly_word_tm C2 d2 vars_k)).
      assert (Hwg1 : wf_fm (repeat TyW2 (S k)) g1_fm)
        by (eapply wf_fm_Prec; [apply has_type_dec_pair_fst, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
                               | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hvars_k]]).
      assert (Hwg2 : wf_fm (repeat TyW2 (S k)) g2_fm)
        by (eapply wf_fm_Prec; [apply has_type_dec_pair_snd, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
                               | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hvars_k]]).
      pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME i) (S k) _ _
                    (delta0_on_W2_in_PTIME (S k) g1_fm (is_Delta0_Prec _ _) Hwg1) HQ1s)) as HQ1g.
      pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME i) (S k) _ _
                    (delta0_on_W2_in_PTIME (S k) g2_fm (is_Delta0_Prec _ _) Hwg2) HQ2s)) as HQ2g.
      destruct (IHP (S k) _ _ HQ1g HQ2g) as [HQ_and HQ_or].
      set (C_p := 40 * (C1 + C2) + 56).
      set (d_p := Nat.max d1 d2).
      assert (Hvars_ev : forall wp ws, length ws = k ->
        map (fun t => val_to_bits (eval_tm (bits_env (wp :: ws)) t)) vars_k = ws).
      { intros wp ws Hws; unfold vars_k; rewrite map_map.
        transitivity (map (fun j => nth j ws []) (seq 0 k));
          [apply map_ext; intro j; unfold bits_env; cbn [eval_tm nth]; apply val_to_bits_of_bits |].
        assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l)
          by (intro l; induction l as [|a l' IHl]; simpl; [reflexivity | f_equal; rewrite <- seq_shift, map_map; exact IHl]).
        replace k with (length ws) by lia; apply Hid. }
      assert (Hg1_iff : forall wp ws, length ws = k ->
        sat_fm (bits_env (wp :: ws)) g1_fm <->
        length (val_to_bits (eval_tm (bits_env (wp :: ws)) (dec_pair_fst_tm (TmVar 0)))) <= poly_bound_val C1 d1 ws).
      { intros wp ws Hws; unfold g1_fm; rewrite sat_Prec_iff_le.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (dec_pair_fst_tm (TmVar 0)) TyW2 (bits_env (wp :: ws))
                      (has_type_dec_pair_fst _ _ (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl))
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwf1.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (poly_word_tm C1 d1 vars_k) TyW2 (bits_env (wp :: ws))
                      (has_type_poly_word_tm _ C1 d1 vars_k (wf_ctx_repeat_W2 (S k)) Hvars_k)
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwb1.
        rewrite (val_size_TyW2_eq _ Hwf1), (val_size_TyW2_eq _ Hwb1),
                <- (length_val_to_bits_eq_val_list_len _ Hwf1),
                (val_list_len_poly_word_tm _ C1 d1 vars_k _ (wf_ctx_repeat_W2 (S k)) Hvars_k (wf_env_bits_env (S k) (wp :: ws))),
                (Hvars_ev wp ws Hws); lia. }
      assert (Hg2_iff : forall wp ws, length ws = k ->
        sat_fm (bits_env (wp :: ws)) g2_fm <->
        length (val_to_bits (eval_tm (bits_env (wp :: ws)) (dec_pair_snd_tm (TmVar 0)))) <= poly_bound_val C2 d2 ws).
      { intros wp ws Hws; unfold g2_fm; rewrite sat_Prec_iff_le.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (dec_pair_snd_tm (TmVar 0)) TyW2 (bits_env (wp :: ws))
                      (has_type_dec_pair_snd _ _ (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl))
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwf2.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (poly_word_tm C2 d2 vars_k) TyW2 (bits_env (wp :: ws))
                      (has_type_poly_word_tm _ C2 d2 vars_k (wf_ctx_repeat_W2 (S k)) Hvars_k)
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwb2.
        rewrite (val_size_TyW2_eq _ Hwf2), (val_size_TyW2_eq _ Hwb2),
                <- (length_val_to_bits_eq_val_list_len _ Hwf2),
                (val_list_len_poly_word_tm _ C2 d2 vars_k _ (wf_ctx_repeat_W2 (S k)) Hvars_k (wf_env_bits_env (S k) (wp :: ws))),
                (Hvars_ev wp ws Hws); lia. }
      assert (Hpair_bnd : forall ws w1 w2,
        length w1 <= poly_bound_val C1 d1 ws ->
        length w2 <= poly_bound_val C2 d2 ws ->
        length (enc_pair_bits w1 w2) <= poly_bound_val C_p d_p ws).
      { intros ws w1 w2 H1 H2.
        pose proof (length_enc_pair_bits_le w1 w2) as Henc.
        unfold poly_bound_val, C_p, d_p in *.
        assert (Hp0 : 1 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2)) by (apply pow_nat_pos; lia).
        assert (Hp1 : pow_nat (1 + sum_lengths ws) d1 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
          by (apply pow_nat_mono_exp; lia).
        assert (Hp2 : pow_nat (1 + sum_lengths ws) d2 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
          by (apply pow_nat_mono_exp; lia).
        nia. }
      split.
      * exists C_p, d_p,
          (fun ys => (sat_fm (bits_env ys) g1_fm /\ Q1 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts1)) /\
                     (sat_fm (bits_env ys) g2_fm /\ Q2 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts2))).
        split; [exact HQ_and |].
        intros ws Hws; rewrite (HP1 ws Hws), (HP2 ws Hws); split.
        -- intros [[w1 [Hl1 Hq1]] [w2 [Hl2 Hq2]]].
           exists (enc_pair_bits w1 w2); split; [apply Hpair_bnd; assumption |].
           destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1 w2 :: ws)) w1 w2
                       (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [Ef1 Ef2].
           rewrite (Hg1_iff _ ws Hws), (Hg2_iff _ ws Hws); unfold ts1, ts2; cbn [map]; fold vars_k;
             rewrite (Hvars_ev _ ws Hws), Ef1, Ef2; tauto.
        -- intros [wp [_ [[Hg1 Hq1] [Hg2 Hq2]]]].
           rewrite (Hg1_iff wp ws Hws) in Hg1; rewrite (Hg2_iff wp ws Hws) in Hg2;
             unfold ts1 in Hq1; unfold ts2 in Hq2; cbn [map] in Hq1, Hq2; fold vars_k in Hq1, Hq2;
             rewrite (Hvars_ev wp ws Hws) in Hq1, Hq2.
           split; [eexists; exact (conj Hg1 Hq1) | eexists; exact (conj Hg2 Hq2)].
      * exists C_p, d_p,
          (fun ys => (sat_fm (bits_env ys) g1_fm /\ Q1 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts1)) \/
                     (sat_fm (bits_env ys) g2_fm /\ Q2 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts2))).
        split; [exact HQ_or |].
        intros ws Hws; rewrite (HP1 ws Hws), (HP2 ws Hws); split.
        -- intros [[w1 [Hl1 Hq1]] | [w2 [Hl2 Hq2]]].
           ++ exists (enc_pair_bits w1 []); split; [apply Hpair_bnd; [exact Hl1 | simpl; lia] |].
              destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1 [] :: ws)) w1 []
                          (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [Ef1 _].
              left; rewrite (Hg1_iff _ ws Hws); unfold ts1; cbn [map]; fold vars_k;
                rewrite (Hvars_ev _ ws Hws), Ef1; exact (conj Hl1 Hq1).
           ++ exists (enc_pair_bits [] w2); split; [apply Hpair_bnd; [simpl; lia | exact Hl2] |].
              destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits [] w2 :: ws)) [] w2
                          (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [_ Ef2].
              right; rewrite (Hg2_iff _ ws Hws); unfold ts2; cbn [map]; fold vars_k;
                rewrite (Hvars_ev _ ws Hws), Ef2; exact (conj Hl2 Hq2).
        -- intros [wp [_ [[Hg1 Hq1] | [Hg2 Hq2]]]].
           ++ left; rewrite (Hg1_iff wp ws Hws) in Hg1; unfold ts1 in Hq1; cbn [map] in Hq1; fold vars_k in Hq1;
                rewrite (Hvars_ev wp ws Hws) in Hq1; eexists; exact (conj Hg1 Hq1).
           ++ right; rewrite (Hg2_iff wp ws Hws) in Hg2; unfold ts2 in Hq2; cbn [map] in Hq2; fold vars_k in Hq2;
                rewrite (Hvars_ev wp ws Hws) in Hq2; eexists; exact (conj Hg2 Hq2).
    + (* Dual case for in_PiP_W2 (S i) via De Morgan duality! *)
      intros k P1 P2 HP1 HP2.
      pose proof (proj1 (in_PH_W2_not (S i)) k P1 HP1) as Hn1.
      pose proof (proj1 (in_PH_W2_not (S i)) k P2 HP2) as Hn2.
      (* Note: we just proved the Sigma branch of step (S i) above! Let's invoke De Morgan using dec! *)
      (* Wait: in induction i, we don't have the Sigma branch at (S i) as an named hypothesis unless we assert it first. *)
      (* Let's prove Pi directly by the exact dual pair-decoding or De Morgan from a shared assert! *)
      destruct HP1 as [C1 [d1 [Q1 [HQ1 HP1_eq]]]], HP2 as [C2 [d2 [Q2 [HQ2 HP2_eq]]]].
      set (ts1 := dec_pair_fst_tm (TmVar 0) :: map (fun j => TmVar (S j)) (seq 0 k)).
      set (ts2 := dec_pair_snd_tm (TmVar 0) :: map (fun j => TmVar (S j)) (seq 0 k)).
      assert (Hts1 : length ts1 = S k /\ Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) ts1).
      { unfold ts1; split; [simpl; rewrite map_length, seq_length; reflexivity |].
        constructor;
          [ apply has_type_dec_pair_fst, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]];
            apply in_seq in Hj; apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia] ]. }
      assert (Hts2 : length ts2 = S k /\ Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) ts2).
      { unfold ts2; split; [simpl; rewrite map_length, seq_length; reflexivity |].
        constructor;
          [ apply has_type_dec_pair_snd, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
          | rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]];
            apply in_seq in Hj; apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia] ]. }
      pose proof (proj1 (in_PH_W2_subst_terms i) (S k) Q1 HQ1 (S k) ts1 (proj1 Hts1) (proj2 Hts1)) as HQ1s.
      pose proof (proj1 (in_PH_W2_subst_terms i) (S k) Q2 HQ2 (S k) ts2 (proj1 Hts2) (proj2 Hts2)) as HQ2s.
      set (vars_k := map (fun j => TmVar (S j)) (seq 0 k)).
      assert (Hvars_k : Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) vars_k)
        by (pose proof (proj2 Hts1) as Htmp; inversion Htmp; assumption).
      set (g1_fm := FmPrec (dec_pair_fst_tm (TmVar 0)) (poly_word_tm C1 d1 vars_k)).
      set (g2_fm := FmPrec (dec_pair_snd_tm (TmVar 0)) (poly_word_tm C2 d2 vars_k)).
      assert (Hwg1 : wf_fm (repeat TyW2 (S k)) g1_fm)
        by (eapply wf_fm_Prec; [apply has_type_dec_pair_fst, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
                               | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hvars_k]]).
      assert (Hwg2 : wf_fm (repeat TyW2 (S k)) g2_fm)
        by (eapply wf_fm_Prec; [apply has_type_dec_pair_snd, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]
                               | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hvars_k]]).
      pose proof (proj2 (proj1 (in_PH_W2_guard_PTIME i) (S k) _ _
                    (delta0_on_W2_in_PTIME (S k) g1_fm (is_Delta0_Prec _ _) Hwg1) HQ1s)) as HQ1g.
      pose proof (proj2 (proj1 (in_PH_W2_guard_PTIME i) (S k) _ _
                    (delta0_on_W2_in_PTIME (S k) g2_fm (is_Delta0_Prec _ _) Hwg2) HQ2s)) as HQ2g.
      destruct (IHS (S k) _ _ HQ1g HQ2g) as [HQ_and HQ_or].
      set (C_p := 40 * (C1 + C2) + 56).
      set (d_p := Nat.max d1 d2).
      assert (Hvars_ev : forall wp ws, length ws = k ->
        map (fun t => val_to_bits (eval_tm (bits_env (wp :: ws)) t)) vars_k = ws).
      { intros wp ws Hws; unfold vars_k; rewrite map_map.
        transitivity (map (fun j => nth j ws []) (seq 0 k));
          [apply map_ext; intro j; unfold bits_env; cbn [eval_tm nth]; apply val_to_bits_of_bits |].
        assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l)
          by (intro l; induction l as [|a l' IHl]; simpl; [reflexivity | f_equal; rewrite <- seq_shift, map_map; exact IHl]).
        replace k with (length ws) by lia; apply Hid. }
      assert (Hg1_iff : forall wp ws, length ws = k ->
        sat_fm (bits_env (wp :: ws)) g1_fm <->
        length (val_to_bits (eval_tm (bits_env (wp :: ws)) (dec_pair_fst_tm (TmVar 0)))) <= poly_bound_val C1 d1 ws).
      { intros wp ws Hws; unfold g1_fm; rewrite sat_Prec_iff_le.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (dec_pair_fst_tm (TmVar 0)) TyW2 (bits_env (wp :: ws))
                      (has_type_dec_pair_fst _ _ (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl))
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwf1.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (poly_word_tm C1 d1 vars_k) TyW2 (bits_env (wp :: ws))
                      (has_type_poly_word_tm _ C1 d1 vars_k (wf_ctx_repeat_W2 (S k)) Hvars_k)
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwb1.
        rewrite (val_size_TyW2_eq _ Hwf1), (val_size_TyW2_eq _ Hwb1),
                <- (length_val_to_bits_eq_val_list_len _ Hwf1),
                (val_list_len_poly_word_tm _ C1 d1 vars_k _ (wf_ctx_repeat_W2 (S k)) Hvars_k (wf_env_bits_env (S k) (wp :: ws))),
                (Hvars_ev wp ws Hws); lia. }
      assert (Hg2_iff : forall wp ws, length ws = k ->
        sat_fm (bits_env (wp :: ws)) g2_fm <->
        length (val_to_bits (eval_tm (bits_env (wp :: ws)) (dec_pair_snd_tm (TmVar 0)))) <= poly_bound_val C2 d2 ws).
      { intros wp ws Hws; unfold g2_fm; rewrite sat_Prec_iff_le.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (dec_pair_snd_tm (TmVar 0)) TyW2 (bits_env (wp :: ws))
                      (has_type_dec_pair_snd _ _ (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl))
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwf2.
        pose proof (eval_tm_wf (repeat TyW2 (S k)) (poly_word_tm C2 d2 vars_k) TyW2 (bits_env (wp :: ws))
                      (has_type_poly_word_tm _ C2 d2 vars_k (wf_ctx_repeat_W2 (S k)) Hvars_k)
                      (wf_env_bits_env (S k) (wp :: ws))) as Hwb2.
        rewrite (val_size_TyW2_eq _ Hwf2), (val_size_TyW2_eq _ Hwb2),
                <- (length_val_to_bits_eq_val_list_len _ Hwf2),
                (val_list_len_poly_word_tm _ C2 d2 vars_k _ (wf_ctx_repeat_W2 (S k)) Hvars_k (wf_env_bits_env (S k) (wp :: ws))),
                (Hvars_ev wp ws Hws); lia. }
      assert (Hpair_bnd : forall ws w1 w2,
        length w1 <= poly_bound_val C1 d1 ws ->
        length w2 <= poly_bound_val C2 d2 ws ->
        length (enc_pair_bits w1 w2) <= poly_bound_val C_p d_p ws).
      { intros ws w1 w2 H1 H2.
        pose proof (length_enc_pair_bits_le w1 w2) as Henc.
        unfold poly_bound_val, C_p, d_p in *.
        assert (Hp0 : 1 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2)) by (apply pow_nat_pos; lia).
        assert (Hp1 : pow_nat (1 + sum_lengths ws) d1 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
          by (apply pow_nat_mono_exp; lia).
        assert (Hp2 : pow_nat (1 + sum_lengths ws) d2 <= pow_nat (1 + sum_lengths ws) (Nat.max d1 d2))
          by (apply pow_nat_mono_exp; lia).
        nia. }
      split.
      * exists C_p, d_p,
          (fun ys => (sat_fm (bits_env ys) g1_fm -> Q1 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts1)) /\
                     (sat_fm (bits_env ys) g2_fm -> Q2 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts2))).
        split; [exact HQ_and |].
        intros ws Hws; rewrite (HP1_eq ws Hws), (HP2_eq ws Hws); split.
        -- intros [Ha1 Ha2] wp _; rewrite (Hg1_iff wp ws Hws), (Hg2_iff wp ws Hws);
             unfold ts1, ts2; cbn [map]; fold vars_k; rewrite (Hvars_ev wp ws Hws);
             split; [apply Ha1 | apply Ha2].
        -- intros Hall; split.
           ++ intros w1 Hl1.
              pose proof (Hall (enc_pair_bits w1 []) (Hpair_bnd ws w1 [] Hl1 (Nat.le_0_l _))) as [Hi1 _].
              destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1 [] :: ws)) w1 []
                          (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [Ef1 _].
              rewrite (Hg1_iff _ ws Hws) in Hi1; unfold ts1 in Hi1; cbn [map] in Hi1; fold vars_k in Hi1;
                rewrite (Hvars_ev _ ws Hws), Ef1 in Hi1; exact (Hi1 Hl1).
           ++ intros w2 Hl2.
              pose proof (Hall (enc_pair_bits [] w2) (Hpair_bnd ws [] w2 (Nat.le_0_l _) Hl2)) as [_ Hi2].
              destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits [] w2 :: ws)) [] w2
                          (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [_ Ef2].
              rewrite (Hg2_iff _ ws Hws) in Hi2; unfold ts2 in Hi2; cbn [map] in Hi2; fold vars_k in Hi2;
                rewrite (Hvars_ev _ ws Hws), Ef2 in Hi2; exact (Hi2 Hl2).
      * exists C_p, d_p,
          (fun ys => (sat_fm (bits_env ys) g1_fm -> Q1 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts1)) \/
                     (sat_fm (bits_env ys) g2_fm -> Q2 (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts2))).
        split; [exact HQ_or |].
        intros ws Hws; rewrite (HP1_eq ws Hws), (HP2_eq ws Hws); split.
        -- intros [Ha1 | Ha2] wp _;
             [ left; rewrite (Hg1_iff wp ws Hws); unfold ts1; cbn [map]; fold vars_k; rewrite (Hvars_ev wp ws Hws); apply Ha1
             | right; rewrite (Hg2_iff wp ws Hws); unfold ts2; cbn [map]; fold vars_k; rewrite (Hvars_ev wp ws Hws); apply Ha2 ].
        -- intro Hall.
           set (B1 := poly_bound_val C1 d1 ws).
           destruct (finite_dec_forall_bits (enum_bits_le B1) (fun w1 => Q1 (w1 :: ws))
                       (fun w1 _ => proj1 (in_PH_W2_dec i) (S k) Q1 HQ1 (w1 :: ws) (f_equal S Hws))) as [Hok1 | Hbad1].
           ++ left; intros w1 Hl1; apply Hok1, enum_bits_le_spec; exact Hl1.
           ++ destruct (finite_dec_exists_bits (enum_bits_le B1) (fun w1 => ~ Q1 (w1 :: ws))
                          (fun w1 _ => ltac:(destruct (proj1 (in_PH_W2_dec i) (S k) Q1 HQ1 (w1 :: ws) (f_equal S Hws)); tauto)))
                as [[w1_bad [Hw1_in Hnq1]] | Hnone1].
              ** right; intros w2 Hl2.
                 apply enum_bits_le_spec in Hw1_in.
                 pose proof (Hall (enc_pair_bits w1_bad w2) (Hpair_bnd ws w1_bad w2 Hw1_in Hl2)) as [Hi1 | Hi2].
                 --- destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1_bad w2 :: ws)) w1_bad w2
                                 (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [Ef1 _].
                     rewrite (Hg1_iff _ ws Hws) in Hi1; unfold ts1 in Hi1; cbn [map] in Hi1; fold vars_k in Hi1;
                       rewrite (Hvars_ev _ ws Hws), Ef1 in Hi1; exfalso; exact (Hnq1 (Hi1 Hw1_in)).
                 --- destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1_bad w2 :: ws)) w1_bad w2
                                 (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [_ Ef2].
                     rewrite (Hg2_iff _ ws Hws) in Hi2; unfold ts2 in Hi2; cbn [map] in Hi2; fold vars_k in Hi2;
                       rewrite (Hvars_ev _ ws Hws), Ef2 in Hi2; exact (Hi2 Hl2).
              ** exfalso; apply Hbad1; intros w1 Hw1.
                 destruct (proj1 (in_PH_W2_dec i) (S k) Q1 HQ1 (w1 :: ws) (f_equal S Hws)) as [Hy | Hn];
                   [exact Hy | exfalso; exact (Hnone1 w1 Hw1 Hn)].
Qed.

Lemma in_PH_W2_imp : forall i k P1 P2,
  (in_PiP_W2 i k P1 -> in_SigmaP_W2 i k P2 -> in_SigmaP_W2 i k (fun ws => P1 ws -> P2 ws)) /\
  (in_SigmaP_W2 i k P1 -> in_PiP_W2 i k P2 -> in_PiP_W2 i k (fun ws => P1 ws -> P2 ws)).
Proof.
  intros i k P1 P2; split; intros H1 H2.
  - pose proof (proj2 (in_PH_W2_dec i) k P1 H1) as Hd1.
    eapply (proj1 (in_PH_W2_ext i));
      [ | exact (proj2 (proj1 (in_PH_W2_and_or i) k (fun ws => ~ P1 ws) P2
                         (proj1 (in_PH_W2_not i) k P1 H1) H2)) ].
    intros ws Hws; cbv beta; destruct (Hd1 ws Hws); tauto.
  - pose proof (proj1 (in_PH_W2_dec i) k P1 H1) as Hd1.
    eapply (proj2 (in_PH_W2_ext i));
      [ | exact (proj2 (proj2 (in_PH_W2_and_or i) k (fun ws => ~ P1 ws) P2
                         (proj2 (in_PH_W2_not i) k P1 H1) H2)) ].
    intros ws Hws; cbv beta; destruct (Hd1 ws Hws); tauto.
Qed.

(** Merging two adjacent polynomial-length quantifiers of the same polarity in [\Sigma^p_{S i}] / [\Pi^p_{S i}]. *)
Lemma in_SigmaP_W2_bexists_merge : forall i k C1 d1 P,
  in_SigmaP_W2 (S i) (S k) P ->
  in_SigmaP_W2 (S i) k
    (fun ws => exists w : list bool, length w <= poly_bound_val C1 d1 ws /\ P (w :: ws)).
Proof.
  intros i k C1 d1 P [C2 [d2 [Q [HQ HP]]]].
  set (w1_tm := dec_pair_fst_tm (TmVar 0)).
  set (w2_tm := dec_pair_snd_tm (TmVar 0)).
  set (vars_k := map (fun j => TmVar (S j)) (seq 0 k)).
  set (ts := w2_tm :: w1_tm :: vars_k).
  assert (Hvars_k : Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) vars_k).
  { unfold vars_k; rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin;
      destruct Hin as [j [<- Hj]]; apply in_seq in Hj;
      apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; lia]. }
  assert (Hw1 : has_type (repeat TyW2 (S k)) w1_tm TyW2)
    by (apply has_type_dec_pair_fst, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]).
  assert (Hw2 : has_type (repeat TyW2 (S k)) w2_tm TyW2)
    by (apply has_type_dec_pair_snd, T_Var; [apply wf_ctx_repeat_W2 | reflexivity]).
  assert (Hts : length ts = S (S k) /\ Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) ts)
    by (unfold ts; split; [simpl; unfold vars_k; rewrite map_length, seq_length; reflexivity
                          | constructor; [exact Hw2 | constructor; [exact Hw1 | exact Hvars_k]]]).
  pose proof (proj2 (in_PH_W2_subst_terms i) (S (S k)) Q HQ (S k) ts (proj1 Hts) (proj2 Hts)) as HQs.
  set (g1_fm := FmPrec w1_tm (poly_word_tm C1 d1 vars_k)).
  set (g2_fm := FmPrec w2_tm (poly_word_tm C2 d2 (w1_tm :: vars_k))).
  assert (Hwg1 : wf_fm (repeat TyW2 (S k)) g1_fm)
    by (eapply wf_fm_Prec; [exact Hw1 | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | exact Hvars_k]]).
  assert (Hwg2 : wf_fm (repeat TyW2 (S k)) g2_fm)
    by (eapply wf_fm_Prec; [exact Hw2 | apply has_type_poly_word_tm; [apply wf_ctx_repeat_W2 | constructor; [exact Hw1 | exact Hvars_k]]]).
  pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME i) (S k) _ _
                (delta0_on_W2_in_PTIME (S k) g2_fm (is_Delta0_Prec _ _) Hwg2) HQs)) as HQg2.
  pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME i) (S k) _ _
                (delta0_on_W2_in_PTIME (S k) g1_fm (is_Delta0_Prec _ _) Hwg1) HQg2)) as HQg12.
  (* Upper bound on |enc_pair_bits w1 w2|:
     |w1| <= C1 * X^d1, and 1 + |w1| + sum_lengths ws <= (1 + C1) * X^(max 1 d1),
     so |w2| <= C2 * (1 + C1)^d2 * X^(d2 * max 1 d1). *)
  set (d_u := Nat.max d1 (d2 * Nat.max 1 d1)).
  set (C_u := 40 * (C1 + C2 * pow_nat (1 + C1) d2) + 56).
  exists C_u, d_u,
    (fun ys => sat_fm (bits_env ys) g1_fm /\
               sat_fm (bits_env ys) g2_fm /\
               Q (map (fun t => val_to_bits (eval_tm (bits_env ys) t)) ts)).
  split; [exact HQg12 |].
  intros ws Hws.
  assert (Hvars_ev : forall wp,
    map (fun t => val_to_bits (eval_tm (bits_env (wp :: ws)) t)) vars_k = ws).
  { intro wp; unfold vars_k; rewrite map_map.
    transitivity (map (fun j => nth j ws []) (seq 0 k));
      [apply map_ext; intro j; unfold bits_env; cbn [eval_tm nth]; apply val_to_bits_of_bits |].
    assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l)
      by (intro l; induction l as [|a l' IHl]; simpl; [reflexivity | f_equal; rewrite <- seq_shift, map_map; exact IHl]).
    replace k with (length ws) by lia; apply Hid. }
  assert (Hg1_iff : forall wp,
    sat_fm (bits_env (wp :: ws)) g1_fm <->
    length (val_to_bits (eval_tm (bits_env (wp :: ws)) w1_tm)) <= poly_bound_val C1 d1 ws).
  { intro wp; unfold g1_fm; rewrite sat_Prec_iff_le.
    pose proof (eval_tm_wf _ w1_tm TyW2 (bits_env (wp :: ws)) Hw1 (wf_env_bits_env (S k) _)) as Hwf1.
    pose proof (eval_tm_wf _ (poly_word_tm C1 d1 vars_k) TyW2 (bits_env (wp :: ws))
                  (has_type_poly_word_tm _ C1 d1 vars_k (wf_ctx_repeat_W2 _) Hvars_k) (wf_env_bits_env (S k) _)) as Hwb1.
    rewrite (val_size_TyW2_eq _ Hwf1), (val_size_TyW2_eq _ Hwb1),
            <- (length_val_to_bits_eq_val_list_len _ Hwf1),
            (val_list_len_poly_word_tm _ C1 d1 vars_k _ (wf_ctx_repeat_W2 _) Hvars_k (wf_env_bits_env (S k) _)),
            (Hvars_ev wp); lia. }
  assert (Hg2_iff : forall wp,
    sat_fm (bits_env (wp :: ws)) g2_fm <->
    length (val_to_bits (eval_tm (bits_env (wp :: ws)) w2_tm)) <=
    poly_bound_val C2 d2 (val_to_bits (eval_tm (bits_env (wp :: ws)) w1_tm) :: ws)).
  { intro wp; unfold g2_fm; rewrite sat_Prec_iff_le.
    pose proof (eval_tm_wf _ w2_tm TyW2 (bits_env (wp :: ws)) Hw2 (wf_env_bits_env (S k) _)) as Hwf2.
    assert (H1vk : Forall (fun t => has_type (repeat TyW2 (S k)) t TyW2) (w1_tm :: vars_k))
      by (constructor; [exact Hw1 | exact Hvars_k]).
    pose proof (eval_tm_wf _ (poly_word_tm C2 d2 (w1_tm :: vars_k)) TyW2 (bits_env (wp :: ws))
                  (has_type_poly_word_tm _ C2 d2 _ (wf_ctx_repeat_W2 _) H1vk) (wf_env_bits_env (S k) _)) as Hwb2.
    rewrite (val_size_TyW2_eq _ Hwf2), (val_size_TyW2_eq _ Hwb2),
            <- (length_val_to_bits_eq_val_list_len _ Hwf2),
            (val_list_len_poly_word_tm _ C2 d2 (w1_tm :: vars_k) _ (wf_ctx_repeat_W2 _) H1vk (wf_env_bits_env (S k) _));
      cbn [map]; rewrite (Hvars_ev wp); lia. }
  split.
  - intros [w1 [Hl1 Hpw1]].
    rewrite (HP (w1 :: ws) (f_equal S Hws)) in Hpw1.
    destruct Hpw1 as [w2 [Hl2 Hq]].
    exists (enc_pair_bits w1 w2); split.
    + pose proof (length_enc_pair_bits_le w1 w2) as Henc.
      unfold poly_bound_val, C_u, d_u in *; cbn [sum_lengths] in Hl2.
      set (X := 1 + sum_lengths ws) in *.
      assert (HX1 : 1 <= X) by (unfold X; lia).
      assert (Hbase_w1 : 1 + (length w1 + sum_lengths ws) <= (1 + C1) * pow_nat X (Nat.max 1 d1)).
      { assert (Hp1 : pow_nat X 1 <= pow_nat X (Nat.max 1 d1)) by (apply pow_nat_mono_exp; lia).
        assert (Hpd1 : pow_nat X d1 <= pow_nat X (Nat.max 1 d1)) by (apply pow_nat_mono_exp; lia).
        replace (1 + (length w1 + sum_lengths ws)) with (length w1 + X) by (unfold X; lia).
        cbn [pow_nat] in Hp1; nia. }
      assert (Hw2_up : length w2 <= C2 * pow_nat (1 + C1) d2 * pow_nat X (d2 * Nat.max 1 d1)).
      { etransitivity; [exact Hl2 |].
        etransitivity; [apply Nat.mul_le_mono_l, (pow_nat_mono_base _ _ d2 Hbase_w1) |].
        assert (Hmp : forall a b e, pow_nat (a * b) e = pow_nat a e * pow_nat b e)
          by (clear; intros a b e; induction e as [|e IH]; simpl; [lia | rewrite IH; nia]).
        rewrite Hmp, pow_nat_mul; replace (Nat.max 1 d1 * d2) with (d2 * Nat.max 1 d1) by lia; nia. }
      assert (Hpu0 : 1 <= pow_nat X (Nat.max d1 (d2 * Nat.max 1 d1))) by (apply pow_nat_pos; lia).
      assert (Hpu1 : pow_nat X d1 <= pow_nat X (Nat.max d1 (d2 * Nat.max 1 d1))) by (apply pow_nat_mono_exp; lia).
      assert (Hpu2 : pow_nat X (d2 * Nat.max 1 d1) <= pow_nat X (Nat.max d1 (d2 * Nat.max 1 d1))) by (apply pow_nat_mono_exp; lia).
      nia.
    + destruct (eval_dec_pair_enc_pair (repeat TyW2 (S k)) (TmVar 0) (bits_env (enc_pair_bits w1 w2 :: ws)) w1 w2
                  (T_Var _ 0 TyW2 (wf_ctx_repeat_W2 (S k)) eq_refl) (wf_env_bits_env (S k) _) eq_refl) as [Ef1 Ef2].
      fold w1_tm in Ef1; fold w2_tm in Ef2.
      rewrite (Hg1_iff _), (Hg2_iff _); unfold ts; cbn [map]; rewrite (Hvars_ev _), Ef1, Ef2.
      exact (conj Hl1 (conj Hl2 Hq)).
  - intros [wp [_ [Hg1 [Hg2 Hq]]]].
    rewrite (Hg1_iff wp) in Hg1; rewrite (Hg2_iff wp) in Hg2;
      unfold ts in Hq; cbn [map] in Hq; rewrite (Hvars_ev wp) in Hq.
    set (w1 := val_to_bits (eval_tm (bits_env (wp :: ws)) w1_tm)) in *.
    set (w2 := val_to_bits (eval_tm (bits_env (wp :: ws)) w2_tm)) in *.
    exists w1; split; [exact Hg1 |].
    rewrite (HP (w1 :: ws) (f_equal S Hws)); exists w2; exact (conj Hg2 Hq).
Qed.

Lemma in_PiP_W2_bforall_merge : forall i k C1 d1 P,
  in_PiP_W2 (S i) (S k) P ->
  in_PiP_W2 (S i) k
    (fun ws => forall w : list bool, length w <= poly_bound_val C1 d1 ws -> P (w :: ws)).
Proof.
  intros i k C1 d1 P HP.
  pose proof (proj1 (in_PH_W2_not (S i)) (S k) P HP) as HnP.
  pose proof (in_SigmaP_W2_bexists_merge i k C1 d1 (fun ys => ~ P ys) HnP) as Hex.
  pose proof (proj2 (in_PH_W2_not (S i)) k _ Hex) as HnEx.
  eapply (proj2 (in_PH_W2_ext (S i))); [| exact HnEx].
  intros ws Hws; cbv beta; split.
  - intros Hnex w Hle; destruct (proj2 (in_PH_W2_dec (S i)) (S k) P HP (w :: ws) (f_equal S Hws)) as [Hy | Hn];
      [exact Hy | exfalso; apply Hnex; exists w; exact (conj Hle Hn)].
  - intros Hall [w [Hle Hnp]]; exact (Hnp (Hall w Hle)).
Qed.

(** Native association-list lookup term [\mathsf{TmAssoc}\;\rho\;\sigma\;L\;z : \sigma]
    (Proposition 7.5, also used semantically here for Theorem 7.3 sharp quantification). *)
Definition assoc_step_tm (rho : ty) (z : tm) : tm :=
  TmIfB (eq_tm rho (TmFst (TmFst (TmVar 0))) (tm_shift z))
        (TmSnd (TmFst (TmVar 0)))
        (TmSnd (TmVar 0)).

Definition TmAssocB (rho sigma : ty) (b L z : tm) : tm :=
  TmListCata (TyProd rho sigma) sigma L (def_tm sigma) (assoc_step_tm rho z) b.

Definition TmAssoc (rho sigma : ty) (L z : tm) : tm :=
  TmAssocB rho sigma (TmPair L (def_tm sigma)) L z.

Lemma has_type_AssocB : forall rho sigma G b L z rho_b,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G b rho_b ->
  has_type G L (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  has_type G (TmAssocB rho sigma b L z) sigma.
Proof.
  intros rho sigma G b L z rho_b Hrho Hsig Hisig Hb HL Hz.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  assert (HcP : is_closed (TyProd rho sigma) = true) by (unfold is_closed in *; simpl; rewrite Hrho, Hsig; reflexivity).
  assert (HcSt : is_closed (TyProd (TyProd rho sigma) sigma) = true) by (unfold is_closed in *; simpl; rewrite Hrho, !Hsig; reflexivity).
  assert (Hctx1 : wf_ctx (TyProd (TyProd rho sigma) sigma :: G) = true) by (apply wf_ctx_cons; [exact HcSt | exact Hctx]).
  unfold TmAssocB, assoc_step_tm.
  eapply has_type_ListCata;
    [ exact HcP | exact Hsig | exact HL
    | exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig)
    | | exact Hb ].
  apply has_type_IfB.
  - apply has_type_eq_tm;
      [ exact Hrho
      | eapply T_Fst; eapply T_Fst; apply T_Var; [exact Hctx1 | reflexivity]
      | apply has_type_weaken; [exact HcSt | exact Hz] ].
  - eapply T_Snd; eapply T_Fst; apply T_Var; [exact Hctx1 | reflexivity].
  - eapply T_Snd; apply T_Var; [exact Hctx1 | reflexivity].
Qed.

Lemma has_type_Assoc : forall rho sigma G L z,
  is_closed rho = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G L (TyList (TyProd rho sigma)) ->
  has_type G z rho ->
  has_type G (TmAssoc rho sigma L z) sigma.
Proof.
  intros rho sigma G L z Hrho Hsig Hisig HL Hz.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  unfold TmAssoc; eapply has_type_AssocB;
    [ exact Hrho | exact Hsig | exact Hisig
    | apply T_Pair; [exact HL | exact (has_type_def_tm_ctx G sigma Hctx Hsig Hisig)]
    | exact HL | exact Hz ].
Qed.

Lemma tm_ren_AssocB : forall rho sigma xi b L z,
  is_closed rho = true ->
  tm_ren xi (TmAssocB rho sigma b L z) = TmAssocB rho sigma (tm_ren xi b) (tm_ren xi L) (tm_ren xi z).
Proof.
  intros rho sigma xi b L z Hrho; unfold TmAssocB, assoc_step_tm.
  rewrite tm_ren_ListCata; f_equal; [apply tm_ren_def_tm |].
  rewrite tm_ren_IfB, (tm_ren_eq_tm rho _ _ _ Hrho); cbn [tm_ren]; f_equal; f_equal.
  unfold tm_shift; rewrite !tm_ren_comp; apply tm_ren_ext; intro j; reflexivity.
Qed.

Lemma tm_subst_AssocB : forall rho sigma sub b L z,
  is_closed rho = true ->
  tm_subst sub (TmAssocB rho sigma b L z) = TmAssocB rho sigma (tm_subst sub b) (tm_subst sub L) (tm_subst sub z).
Proof.
  intros rho sigma sub b L z Hrho; unfold TmAssocB, assoc_step_tm.
  rewrite tm_subst_ListCata; f_equal; [apply tm_subst_def_tm |].
  rewrite tm_subst_IfB, (tm_subst_eq_tm rho _ _ _ Hrho); cbn [tm_subst]; f_equal; f_equal.
  apply up_tm_tm_shift.
Qed.

Lemma tm_ren_Assoc : forall rho sigma xi L z,
  is_closed rho = true ->
  tm_ren xi (TmAssoc rho sigma L z) = TmAssoc rho sigma (tm_ren xi L) (tm_ren xi z).
Proof.
  intros rho sigma xi L z Hrho; unfold TmAssoc; rewrite (tm_ren_AssocB rho sigma xi _ _ _ Hrho);
    cbn [tm_ren]; rewrite tm_ren_def_tm; reflexivity.
Qed.

Lemma tm_subst_Assoc : forall rho sigma sub L z,
  is_closed rho = true ->
  tm_subst sub (TmAssoc rho sigma L z) = TmAssoc rho sigma (tm_subst sub L) (tm_subst sub z).
Proof.
  intros rho sigma sub L z Hrho; unfold TmAssoc; rewrite (tm_subst_AssocB rho sigma sub _ _ _ Hrho);
    cbn [tm_subst]; rewrite tm_subst_def_tm; reflexivity.
Qed.

(** Semantic evaluation of [\mathsf{TmAssoc}\;\mathsf{W}_2\;\mathsf{W}_2] on word association lists. *)
Fixpoint bits_eqb (w1 w2 : list bool) : bool :=
  match w1, w2 with
  | [], [] => true
  | b1 :: r1, b2 :: r2 => Bool.eqb b1 b2 && bits_eqb r1 r2
  | _, _ => false
  end.

Lemma bits_eqb_spec : forall w1 w2,
  bits_eqb w1 w2 = true <-> w1 = w2.
Proof.
  induction w1 as [|b1 r1 IH]; intros [|b2 r2]; simpl.
  - split; reflexivity.
  - split; discriminate.
  - split; discriminate.
  - rewrite andb_true_iff, Bool.eqb_true_iff, IH; split;
      [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

Fixpoint sem_assoc_bits (tbl : list (list bool * list bool)) (key : list bool) : list bool :=
  match tbl with
  | [] => []
  | (u, c) :: tbl' => if bits_eqb u key then c else sem_assoc_bits tbl' key
  end.

Fixpoint alist_bits_to_val (tbl : list (list bool * list bool)) : val :=
  match tbl with
  | [] => val_nil
  | (u, c) :: tbl' => val_cons (VPair (bits_to_val u) (bits_to_val c)) (alist_bits_to_val tbl')
  end.

Lemma wf_val_alist_bits_to_val : forall tbl,
  wf_val (alist_bits_to_val tbl) (TyList TyW2Prod) = true.
Proof.
  induction tbl as [|[u c] tbl' IH]; simpl; [reflexivity |].
  change (wf_val (VPair (bits_to_val u) (bits_to_val c)) TyW2Prod &&
          wf_val (alist_bits_to_val tbl') (TyList TyW2Prod) = true).
  rewrite IH, andb_true_r; simpl; rewrite !wf_val_bits_to_val; reflexivity.
Qed.

Lemma val_size_sem_assoc_le : forall tbl key,
  val_size (bits_to_val (sem_assoc_bits tbl key)) <= 3 + val_size (alist_bits_to_val tbl).
Proof.
  induction tbl as [|[u c] tbl' IH]; intro key; simpl.
  - pose proof (val_size_pos val_nil); simpl; lia.
  - destruct (bits_eqb u key).
    + cbn [val_cons val_size]; pose proof (val_size_pos (bits_to_val u));
        pose proof (val_size_pos (alist_bits_to_val tbl')); lia.
    + pose proof (IH key); cbn [val_cons val_size];
        pose proof (val_size_pos (bits_to_val u)); pose proof (val_size_pos (bits_to_val c)); lia.
Qed.

Lemma eval_AssocB_W2_alist : forall G b L z rho_b eta tbl key,
  has_type G b rho_b ->
  has_type G L (TyList TyW2Prod) ->
  has_type G z TyW2 ->
  wf_env G eta ->
  eval_tm eta L = alist_bits_to_val tbl ->
  eval_tm eta z = bits_to_val key ->
  3 + val_size (alist_bits_to_val tbl) <= val_size (eval_tm eta b) ->
  eval_tm eta (TmAssocB TyW2 TyW2 b L z) = bits_to_val (sem_assoc_bits tbl key).
Proof.
  intros G b L z rho_b eta tbl key Hb HL Hz Heta HeL Hez HB.
  unfold TmAssocB, TmListCata; cbn [eval_tm]; rewrite HeL.
  set (B := val_size (eval_tm eta b)) in *.
  assert (Hstep_eq : forall u c r_bits,
    eval_tm (scons (VInr (VPair (VPair (bits_to_val u) (bits_to_val c)) (bits_to_val r_bits))) eta)
      (list_cata_step (def_tm TyW2) (assoc_step_tm TyW2 z)) =
    bits_to_val (if bits_eqb u key then c else r_bits)).
  { intros u c r_bits.
    remember (assoc_step_tm TyW2 z) as g_c eqn:Eg_c.
    unfold list_cata_step; cbn [eval_tm scons]; rewrite eval_tm_ren; subst g_c.
    set (p_st := VPair (VPair (bits_to_val u) (bits_to_val c)) (bits_to_val r_bits)).
    assert (Hext_st : eval_tm (fun x => scons p_st (scons (VInr p_st) eta) (up_ren S x)) (assoc_step_tm TyW2 z) =
                      eval_tm (scons p_st eta) (assoc_step_tm TyW2 z))
      by (apply eval_tm_ext; intros [|j]; reflexivity).
    rewrite Hext_st; unfold assoc_step_tm.
    assert (Heq_b : eval_tm (scons p_st eta) (eq_tm TyW2 (TmFst (TmFst (TmVar 0))) (tm_shift z)) =
                    (if bits_eqb u key then VInr VUnit else VInl VUnit)).
    { pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
      assert (HcSt : is_closed (TyProd TyW2Prod TyW2) = true) by reflexivity.
      assert (Hctx1 : wf_ctx (TyProd TyW2Prod TyW2 :: G) = true) by (apply wf_ctx_cons; [exact HcSt | exact Hctx]).
      assert (Ht1 : has_type (TyProd TyW2Prod TyW2 :: G) (TmFst (TmFst (TmVar 0))) TyW2)
        by (eapply T_Fst; eapply T_Fst; apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Ht2 : has_type (TyProd TyW2Prod TyW2 :: G) (tm_shift z) TyW2)
        by (apply has_type_weaken; [exact HcSt | exact Hz]).
      assert (Hwp : wf_val p_st (TyProd TyW2Prod TyW2) = true)
        by (unfold p_st; simpl; rewrite !wf_val_bits_to_val; reflexivity).
      pose proof (wf_env_cons G eta p_st (TyProd TyW2Prod TyW2) Hwp Heta) as Heta1.
      pose proof (muIPV_sound _ _ (scons p_st eta)
                    (ipv_to_prv _ _ (lemma_5_1_a_eq_iff_nd TyW2 _ [] _ _ eq_refl (Forall_nil _) Ht1 Ht2))
                    Heta1) as Heq_iff.
      pose proof (eval_tm_wf _ (eq_tm TyW2 (TmFst (TmFst (TmVar 0))) (tm_shift z)) TyTwo (scons p_st eta)
                    (has_type_eq_tm TyW2 _ _ _ eq_refl Ht1 Ht2) Heta1) as Hwb.
      cbn [sat_fm FmIff] in Heq_iff.
      change (eval_tm (scons p_st eta) (TmFst (TmFst (TmVar 0)))) with (bits_to_val u) in Heq_iff.
      rewrite eval_tm_shift, Hez in Heq_iff.
      set (bv := eval_tm (scons p_st eta) (eq_tm TyW2 (TmFst (TmFst (TmVar 0))) (tm_shift z))) in *.
      destruct (bits_eqb u key) eqn:Euk.
      - apply bits_eqb_spec in Euk; subst u.
        exact (proj2 Heq_iff eq_refl).
      - destruct bv as [| u0 | u0 | |]; simpl in Hwb; try discriminate; destruct u0; try discriminate; [reflexivity |].
        pose proof (proj1 Heq_iff eq_refl) as Hbu.
        apply (f_equal val_to_bits) in Hbu; rewrite !val_to_bits_of_bits in Hbu.
        apply bits_eqb_spec in Hbu; congruence. }
    unfold TmIfB; cbn [eval_tm scons]; rewrite Heq_b.
    destruct (bits_eqb u key); rewrite eval_tm_shift; cbn [eval_tm scons]; reflexivity. }
  clear HeL; induction tbl as [|[u c] tbl' IH].
  - cbn [alist_bits_to_val sem_assoc_bits]; unfold val_nil.
    rewrite eval_iter_FList_nil; cbv zeta.
    assert (Hnil_step : eval_tm (scons (VInl VUnit) eta) (list_cata_step (def_tm TyW2) (assoc_step_tm TyW2 z)) =
                        bits_to_val [])
      by reflexivity.
    rewrite Hnil_step.
    assert (Hle0 : val_size (bits_to_val []) <= B) by (simpl in HB |- *; lia).
    apply Nat.leb_le in Hle0; rewrite Hle0; reflexivity.
  - cbn [alist_bits_to_val sem_assoc_bits]; unfold val_cons.
    assert (Hwp : wf_val (VPair (bits_to_val u) (bits_to_val c)) TyW2Prod = true)
      by (simpl; rewrite !wf_val_bits_to_val; reflexivity).
    rewrite (eval_iter_FList_cons (TyProd TyW2 TyW2) _ _ _ _ _ eq_refl Hwp); cbv zeta.
    assert (HB' : 3 + val_size (alist_bits_to_val tbl') <= B)
      by (cbn [alist_bits_to_val val_cons val_size] in HB;
          pose proof (val_size_pos (bits_to_val u)); pose proof (val_size_pos (bits_to_val c)); lia).
    rewrite (IH HB'), (Hstep_eq u c (sem_assoc_bits tbl' key)).
    pose proof (val_size_sem_assoc_le ((u, c) :: tbl') key) as Hsz_cur; cbn [sem_assoc_bits] in Hsz_cur.
    assert (Hle_cur : val_size (bits_to_val (if bits_eqb u key then c else sem_assoc_bits tbl' key)) <= B) by lia.
    apply Nat.leb_le in Hle_cur; rewrite Hle_cur; reflexivity.
Qed.

Lemma eval_Assoc_W2_alist : forall G L z eta tbl key,
  has_type G L (TyList TyW2Prod) ->
  has_type G z TyW2 ->
  wf_env G eta ->
  eval_tm eta L = alist_bits_to_val tbl ->
  eval_tm eta z = bits_to_val key ->
  eval_tm eta (TmAssoc TyW2 TyW2 L z) = bits_to_val (sem_assoc_bits tbl key).
Proof.
  intros G L z eta tbl key HL Hz Heta HeL Hez.
  pose proof (has_type_wf_ctx _ _ _ HL) as Hctx.
  unfold TmAssoc; eapply eval_AssocB_W2_alist;
    [ apply T_Pair; [exact HL | exact (has_type_def_tm_ctx G TyW2 Hctx eq_refl eq_refl)]
    | exact HL | exact Hz | exact Heta | exact HeL | exact Hez |].
  cbn [eval_tm val_size]; rewrite HeL; change (val_size (eval_tm eta (def_tm TyW2))) with 3; lia.
Qed.

Lemma val_size_alist_bits_le : forall tbl M_u M_c,
  (forall u c, In (u, c) tbl -> length u <= M_u /\ length c <= M_c) ->
  val_size (alist_bits_to_val tbl) <= 3 + length tbl * (10 + 5 * M_u + 5 * M_c).
Proof.
  induction tbl as [|[u c] tbl' IH]; intros M_u M_c H; simpl; [lia |].
  destruct (H u c (or_introl eq_refl)) as [Hu Hc].
  pose proof (IH M_u M_c (fun u0 c0 Hin => H u0 c0 (or_intror Hin))) as Hih.
  cbn [val_cons val_size];
    rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val u)),
            (val_size_TyW2_eq _ (wf_val_bits_to_val c)),
            !val_list_len_bits_to_val; nia.
Qed.

Lemma build_cert_alist : forall (ks : list (list bool)) (R_k : list bool -> list bool -> Prop),
  (forall u, In u ks -> exists c, R_k u c) ->
  exists tbl : list (list bool * list bool),
    length tbl <= length ks /\
    (forall u c, In (u, c) tbl -> In u ks /\ R_k u c) /\
    (forall u, In u ks -> R_k u (sem_assoc_bits tbl u)).
Proof.
  induction ks as [|u0 ks' IH]; intros R_k HR.
  - exists []; split; [simpl; lia | split; [intros _ _ [] | intros _ []]].
  - destruct (IH R_k (fun u Hu => HR u (or_intror Hu))) as [tbl' [Hlen' [Hmem' Hlook']]].
    destruct (in_dec (list_eq_dec bool_dec) u0 ks') as [Hin | Hnin].
    + exists tbl'; split; [simpl; lia | split].
      * intros u c Huc; destruct (Hmem' u c Huc) as [Huk Hruc]; exact (conj (or_intror Huk) Hruc).
      * intros u [<- | Hu]; [exact (Hlook' u0 Hin) | exact (Hlook' u Hu)].
    + destruct (HR u0 (or_introl eq_refl)) as [c0 Hrc0].
      exists ((u0, c0) :: tbl'); split; [simpl; lia | split].
      * intros u c [Heq | Huc];
          [ inversion Heq; subst; exact (conj (or_introl eq_refl) Hrc0)
          | destruct (Hmem' u c Huc) as [Huk Hruc]; exact (conj (or_intror Huk) Hruc) ].
      * intros u [<- | Hu]; simpl.
        -- replace (bits_eqb u0 u0) with true by (symmetry; apply bits_eqb_spec; reflexivity); exact Hrc0.
        -- destruct (bits_eqb u0 u) eqn:Eeq;
             [ apply bits_eqb_spec in Eeq; subst u; exfalso; exact (Hnin Hu)
             | exact (Hlook' u Hu) ].
Qed.

(** Helper typing/evaluation bridge for [decode_bits_env G ws] via [dec_ap] substitution. *)
Definition dec_env_terms (G : list ty) : list tm :=
  map (fun j => dec_ap (nth j G TyOne) (TmVar j)) (seq 0 (length G)).

Lemma has_type_dec_env_terms : forall G,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  forall j a,
  nth_error G j = Some a ->
  has_type (repeat TyW2 (length G)) (list_tm_subst (dec_env_terms G) j) a.
Proof.
  intros G Hcl Hinh j a Ha.
  set (k := length G).
  assert (Hjk : j < k) by (unfold k; apply nth_error_Some; congruence).
  pose proof (nth_error_nth G j TyOne Ha) as Heqa; subst a.
  unfold list_tm_subst, dec_env_terms; fold k.
  rewrite (map_nth_lt_local _ _ (fun r => dec_ap (nth r G TyOne) (TmVar r)) (seq 0 k) 0 (TmNil TyTwo) j
             ltac:(rewrite seq_length; exact Hjk)).
  rewrite (nth_seq_0 k j 0 Hjk).
  apply has_type_dec_ap;
    [ rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hjk
    | rewrite forallb_forall in Hinh; apply Hinh, nth_In; exact Hjk
    | apply T_Var; [apply wf_ctx_repeat_W2 | apply nth_error_repeat_W2; exact Hjk] ].
Qed.

Lemma wf_env_decode_bits_env : forall G ws,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  wf_env G (decode_bits_env G ws).
Proof.
  intros G ws Hcl Hinh j a Ha.
  assert (Hjk : j < length G) by (apply nth_error_Some; congruence).
  pose proof (nth_error_nth G j TyOne Ha) as Heqa; subst a.
  unfold decode_bits_env.
  eapply eval_tm_wf;
    [ apply has_type_dec_tm;
        [ rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hjk
        | rewrite forallb_forall in Hinh; apply Hinh, nth_In; exact Hjk ]
    | apply wf_env_cons; [apply wf_val_bits_to_val | apply wf_env_nil] ].
Qed.

Lemma eval_subst_dec_env_terms : forall G t tau ws,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  has_type G t tau ->
  eval_tm (bits_env ws) (tm_subst (list_tm_subst (dec_env_terms G)) t) =
  eval_tm (decode_bits_env G ws) t.
Proof.
  intros G t tau ws Hcl Hinh Ht.
  rewrite eval_tm_subst; eapply eval_tm_ext_on_ctx; [exact Ht |].
  intros j a Ha.
  set (k := length G).
  assert (Hjk : j < k) by (unfold k; apply nth_error_Some; congruence).
  unfold list_tm_subst, dec_env_terms, decode_bits_env, dec_ap; fold k.
  rewrite (map_nth_lt_local _ _ (fun r => tm_subst0 (TmVar r) (dec_tm (nth r G TyOne))) (seq 0 k) 0 (TmNil TyTwo) j
             ltac:(rewrite seq_length; exact Hjk)).
  rewrite (nth_seq_0 k j 0 Hjk), eval_tm_subst0; cbn [eval_tm]; unfold bits_env.
  eapply eval_tm_ext_on_ctx;
    [ apply has_type_dec_tm;
        [ rewrite forallb_forall in Hcl; apply Hcl, nth_In; exact Hjk
        | rewrite forallb_forall in Hinh; apply Hinh, nth_In; exact Hjk ]
    | intros [|[|x]] b Hb; simpl in *; [reflexivity | discriminate | discriminate] ].
Qed.

Lemma decode_bits_env_cons : forall sigma G w0 ws j,
  j < S (length G) ->
  decode_bits_env (sigma :: G) (w0 :: ws) j =
  scons (eval_tm (scons (bits_to_val w0) (fun _ => VUnit)) (dec_tm sigma))
        (decode_bits_env G ws) j.
Proof.
  intros sigma G w0 ws [|j] _; reflexivity.
Qed.

Lemma eval_tm_shift_bits_env : forall u ws t,
  eval_tm (bits_env (u :: ws)) (tm_shift t) = eval_tm (bits_env ws) t.
Proof.
  intros u ws t; unfold tm_shift; rewrite eval_tm_ren; reflexivity.
Qed.

(** Sharp substructure universal quantification [\forall z^\sigma \sqsubseteq s] preserves [\Sigma^p_{S i}]. *)
Lemma in_SigmaP_W2_sharp_forall : forall i G sigma tau s P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G s tau ->
  in_SigmaP_W2 (S i) (S (length G)) P_body ->
  in_SigmaP_W2 (S i) (length G)
    (fun ws => forall v, wf_val v sigma = true ->
                 sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true ->
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau s P_body Hcl Hinh Hsig Hisig Htau Hts [C1 [d1 [Q [HQ HP_body]]]].
  set (k := length G).
  set (s_w := tm_subst (list_tm_subst (dec_env_terms G)) s).
  assert (Hs_w : has_type (repeat TyW2 k) s_w tau).
  { unfold s_w, k; eapply has_type_subst;
      [exact Hts | apply wf_ctx_repeat_W2 | apply has_type_dec_env_terms; assumption]. }
  (* Polynomial bound [poly_bound_val Cs ds ws] on [val_size (eval_tm (decode_bits_env G ws) s)] *)
  set (cd_s := mpoly_to_C_deg 5 1 (size_poly s_w)).
  set (Cs := 1 + fst cd_s).
  set (ds := Nat.max 1 (snd cd_s)).
  assert (Hs_sz : forall ws,
    val_size (eval_tm (decode_bits_env G ws) s) <= poly_bound_val Cs ds ws).
  { intro ws; rewrite <- (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts); fold s_w.
    etransitivity; [apply poly_size_soundness |].
    etransitivity; [apply (eval_mpoly_le_poly_bound 5 1 _ ws (size_poly s_w)) |].
    - intro j; unfold bits_env, poly_bound_val; simpl.
      rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (nth j ws []))), val_list_len_bits_to_val.
      pose proof (nth_length_le_sum_lengths ws j); lia.
    - fold cd_s; unfold poly_bound_val, Cs, ds.
      assert (Hp : pow_nat (1 + sum_lengths ws) (snd cd_s) <= pow_nat (1 + sum_lengths ws) (Nat.max 1 (snd cd_s)))
        by (apply pow_nat_mono_exp; lia).
      nia. }
  (* Upper bound on certificate length for any [v \sqsubseteq s]:
     |enc(v)| <= 8 * Cs * X^ds, so 1 + |enc(v)| + sum_lengths ws <= (1 + 8 * Cs) * X^ds,
     hence |cert| <= C1 * (1 + 8 * Cs)^d1 * X^(ds * d1). *)
  set (C_u := 8 * Cs).
  set (d_u := ds).
  set (C_c := C1 * pow_nat (1 + C_u) d1).
  set (d_c := ds * d1).
  (* Upper bound on |enc(alist_bits_to_val tbl)| with |tbl| <= Cs * X^ds:
     val_size (alist) <= 3 + (Cs * X^ds) * (10 + 5 * C_u * X^ds + 5 * C_c * X^d_c),
     so |w_tbl| <= 8 * val_size (alist) <= C_tbl * X^d_tbl. *)
  set (d_tbl := ds + Nat.max ds d_c).
  set (C_tbl := 8 * (3 + Cs * (10 + 5 * C_u + 5 * C_c))).
  assert (Hu_bnd : forall ws v,
    wf_val v sigma = true ->
    sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true ->
    length (val_to_bits (sem_enc v sigma)) <= poly_bound_val C_u d_u ws).
  { intros ws v Hwv Hsub.
    pose proof (sem_enc_length_le_8_size sigma v Hsig Hwv) as Hle1.
    pose proof (sem_sub_size_le _ _ _ _ Hsub) as Hle2.
    pose proof (Hs_sz ws) as Hle3; unfold poly_bound_val, C_u, d_u in *; lia. }
  assert (Hc_bnd : forall ws u,
    length u <= poly_bound_val C_u d_u ws ->
    poly_bound_val C1 d1 (u :: ws) <= poly_bound_val C_c d_c ws).
  { intros ws u Hu; unfold poly_bound_val, C_c, d_c in *; cbn [sum_lengths].
    set (X := 1 + sum_lengths ws) in *.
    assert (H1 : 1 + (length u + sum_lengths ws) <= (1 + C_u) * pow_nat X ds).
    { assert (Hp1 : pow_nat X 1 <= pow_nat X ds) by (apply pow_nat_mono_exp; [unfold X; lia | unfold ds; lia]).
      replace (1 + (length u + sum_lengths ws)) with (length u + X) by (unfold X; lia).
      cbn [pow_nat] in Hp1; unfold d_u in Hu; nia. }
    etransitivity; [apply Nat.mul_le_mono_l, (pow_nat_mono_base _ _ d1 H1) |].
    assert (Hmp : forall a b e, pow_nat (a * b) e = pow_nat a e * pow_nat b e)
      by (clear; intros a b e; induction e as [|e IH]; simpl; [lia | rewrite IH; nia]).
    rewrite Hmp, pow_nat_mul; nia. }
  assert (Htbl_bnd : forall ws tbl,
    length tbl <= poly_bound_val Cs ds ws ->
    (forall u c, In (u, c) tbl -> length u <= poly_bound_val C_u d_u ws /\ length c <= poly_bound_val C_c d_c ws) ->
    length (val_to_bits (sem_enc (alist_bits_to_val tbl) (TyList TyW2Prod))) <= poly_bound_val C_tbl d_tbl ws).
  { intros ws tbl Hlt Hmem.
    pose proof (sem_enc_length_le_8_size (TyList TyW2Prod) (alist_bits_to_val tbl) eq_refl (wf_val_alist_bits_to_val tbl)) as He.
    pose proof (val_size_alist_bits_le tbl (poly_bound_val C_u d_u ws) (poly_bound_val C_c d_c ws) Hmem) as Ha.
    unfold poly_bound_val, C_tbl, d_tbl, d_u in *.
    set (X := 1 + sum_lengths ws) in *.
    assert (Hp_u : pow_nat X ds <= pow_nat X (Nat.max ds d_c)) by (apply pow_nat_mono_exp; [unfold X; lia | lia]).
    assert (Hp_c : pow_nat X d_c <= pow_nat X (Nat.max ds d_c)) by (apply pow_nat_mono_exp; [unfold X; lia | lia]).
    assert (Hp_1 : 1 <= pow_nat X (Nat.max ds d_c)) by (apply pow_nat_pos; unfold X; lia).
    assert (Hp_d : 1 <= pow_nat X ds) by (apply pow_nat_pos; unfold X; lia).
    rewrite pow_nat_add.
    set (P1 := pow_nat X ds) in *; set (P2 := pow_nat X (Nat.max ds d_c)) in *; set (Pc := pow_nat X d_c) in *.
    clearbody Cs ds C_u C_c d_c X P1 P2 Pc.
    assert (Hrow : 10 + 5 * (C_u * P1) + 5 * (C_c * Pc) <= (10 + 5 * C_u + 5 * C_c) * P2) by nia.
    pose proof (Nat.mul_le_mono _ _ _ _ Hlt Hrow) as Hprod.
    set (K := 10 + 5 * C_u + 5 * C_c) in *; clearbody K.
    assert (HP12 : 1 <= P1 * P2) by nia.
    assert (Hassoc : (Cs * P1) * (K * P2) = (Cs * K) * (P1 * P2)) by nia.
    rewrite Hassoc in Hprod; set (CSK := Cs * K) in *; set (P12 := P1 * P2) in *; clearbody CSK P12; nia. }
  (* Split on [i = 0] (direct [\Delta^\sqsubset_0] verification via [FmBForallSub]) vs [i = S i'] (native [\Pi^p_{S i'}] bounded universal check) *)
  destruct i as [|i'].
  - (* Case i = 0: Q is in_PTIME_W2 (S (S k)) *)
    destruct HQ as [t_Q [CQ [dQ [Ht_Q HQ_iff]]]].
    (* In context [sigma :: repeat TyW2 (S k)], Var 0 : sigma (v), Var 1 : TyW2 (w_tbl), Var (2+j) : TyW2 (ws_j) *)
    set (G_chk := sigma :: repeat TyW2 (S k)).
    assert (Hctx_chk : wf_ctx G_chk = true)
      by (unfold G_chk; apply wf_ctx_cons; [exact Hsig | apply wf_ctx_repeat_W2]).
    set (u_tm := enc_ap sigma (TmVar 0)).
    set (tbl_tm := dec_ap (TyList TyW2Prod) (TmVar 1)).
    set (cert_tm := TmAssoc TyW2 TyW2 tbl_tm u_tm).
    set (vars_ws_chk := map (fun j => TmVar (S (S j))) (seq 0 k)).
    assert (Hu_tm : has_type G_chk u_tm TyW2)
      by (apply has_type_enc_ap; [exact Hsig | apply T_Var; [exact Hctx_chk | reflexivity]]).
    assert (Htbl_tm : has_type G_chk tbl_tm (TyList TyW2Prod))
      by (apply has_type_dec_ap; [reflexivity | reflexivity | apply T_Var; [exact Hctx_chk | reflexivity]]).
    assert (Hcert_tm : has_type G_chk cert_tm TyW2)
      by (apply has_type_Assoc; [reflexivity | reflexivity | reflexivity | exact Htbl_tm | exact Hu_tm]).
    assert (Hvars_chk : Forall (fun t => has_type G_chk t TyW2) vars_ws_chk).
    { unfold vars_ws_chk; rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin;
        destruct Hin as [j [<- Hj]]; apply in_seq in Hj.
      unfold G_chk; apply T_Var; [exact Hctx_chk | simpl; apply nth_error_repeat_W2; lia]. }
    set (ts_Q := cert_tm :: u_tm :: vars_ws_chk).
    assert (Ht_Q_sub : has_type G_chk (tm_subst (list_tm_subst ts_Q) t_Q) TyTwo).
    { eapply has_type_subst; [exact Ht_Q | exact Hctx_chk |].
      intros j a Ha; fold k in Ha.
      assert (Hj : j < S (S k)) by (rewrite <- (repeat_length TyW2 (S (S k))); apply nth_error_Some; congruence).
      rewrite (nth_error_repeat_W2 _ j Hj) in Ha; inversion Ha; subst a.
      assert (Hfa_tsQ : Forall (fun t => has_type G_chk t TyW2) ts_Q)
        by (unfold ts_Q; constructor; [exact Hcert_tm | constructor; [exact Hu_tm | exact Hvars_chk]]).
      unfold list_tm_subst; rewrite Forall_forall in Hfa_tsQ; apply Hfa_tsQ, nth_In;
        unfold ts_Q, vars_ws_chk; simpl; rewrite map_length, seq_length; lia. }
    set (bnd_c_tm := poly_word_tm C1 d1 (u_tm :: vars_ws_chk)).
    assert (Hbnd_c_tm : has_type G_chk bnd_c_tm TyW2)
      by (apply has_type_poly_word_tm; [exact Hctx_chk | constructor; [exact Hu_tm | exact Hvars_chk]]).
    set (phi_chk :=
      FmBForallSub sigma tau (tm_shift s_w)
        (FmAnd (FmPrec cert_tm bnd_c_tm)
               (FmEq TyTwo (tm_subst (list_tm_subst ts_Q) t_Q) TmTrue))).
    assert (HD0_chk : is_Delta0 phi_chk)
      by (apply D0_BForallSub, D0_And; [apply is_Delta0_Prec | apply D0_Eq]).
    assert (Hwf_chk : wf_fm (repeat TyW2 (S k)) phi_chk).
    { unfold phi_chk; eapply wf_fm_BForallSub;
        [ exact Hsig
        | change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k);
          apply has_type_weaken; [reflexivity | exact Hs_w]
        | apply WF_And;
            [ eapply wf_fm_Prec; [exact Hcert_tm | exact Hbnd_c_tm]
            | apply WF_Eq; [exact Ht_Q_sub | apply has_type_True; exact Hctx_chk] ] ]. }
    exists C_tbl, d_tbl, (fun ys => sat_fm (bits_env ys) phi_chk).
    split; [exact (delta0_on_W2_in_PTIME (S k) phi_chk HD0_chk Hwf_chk) |].
    intros ws Hws.
    assert (Hvars_chk_ev : forall v w_tbl,
      map (fun t => val_to_bits (eval_tm (scons v (bits_env (w_tbl :: ws))) t)) vars_ws_chk = ws).
    { intros v w_tbl; unfold vars_ws_chk; rewrite map_map.
      transitivity (map (fun j => nth j ws []) (seq 0 k));
        [apply map_ext; intro j; unfold bits_env; cbn [eval_tm scons nth]; apply val_to_bits_of_bits |].
      assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l)
        by (intro l; induction l as [|a l' IHl]; simpl; [reflexivity | f_equal; rewrite <- seq_shift, map_map; exact IHl]).
      replace k with (length ws) by lia; apply Hid. }
    assert (Hbody_chk : forall v w_tbl,
      wf_val v sigma = true ->
      let eta_c := scons v (bits_env (w_tbl :: ws)) in
      let cert_bits := val_to_bits (eval_tm eta_c cert_tm) in
      let u_bits := val_to_bits (sem_enc v sigma) in
      (sat_fm eta_c (FmAnd (FmPrec cert_tm bnd_c_tm)
                           (FmEq TyTwo (tm_subst (list_tm_subst ts_Q) t_Q) TmTrue)) <->
       (length cert_bits <= poly_bound_val C1 d1 (u_bits :: ws) /\
        Q (cert_bits :: u_bits :: ws)))).
    { intros v w_tbl Hwv; cbv zeta.
      set (eta_c := scons v (bits_env (w_tbl :: ws))).
      assert (Heta_c : wf_env G_chk eta_c)
        by (unfold G_chk, eta_c; apply wf_env_cons; [exact Hwv | apply wf_env_bits_env]).
      assert (Hu_ev : eval_tm eta_c u_tm = sem_enc v sigma)
        by (unfold u_tm; rewrite (eval_enc_ap_eq G_chk sigma (TmVar 0) eta_c Hsig
                                    (T_Var G_chk 0 sigma Hctx_chk eq_refl) Heta_c); reflexivity).
      pose proof (eval_tm_wf G_chk cert_tm TyW2 eta_c Hcert_tm Heta_c) as Hwc.
      pose proof (eval_tm_wf G_chk bnd_c_tm TyW2 eta_c Hbnd_c_tm Heta_c) as Hwb.
      assert (Hprec_iff : sat_fm eta_c (FmPrec cert_tm bnd_c_tm) <->
                          length (val_to_bits (eval_tm eta_c cert_tm)) <=
                          poly_bound_val C1 d1 (val_to_bits (sem_enc v sigma) :: ws)).
      { rewrite sat_Prec_iff_le, (val_size_TyW2_eq _ Hwc), (val_size_TyW2_eq _ Hwb),
                <- (length_val_to_bits_eq_val_list_len _ Hwc).
        unfold bnd_c_tm;
          rewrite (val_list_len_poly_word_tm G_chk C1 d1 (u_tm :: vars_ws_chk) eta_c Hctx_chk
                     (Forall_cons _ Hu_tm Hvars_chk) Heta_c);
          cbn [map]; rewrite Hu_ev; unfold eta_c; rewrite (Hvars_chk_ev v w_tbl); lia. }
      assert (HQ_ev : eval_tm eta_c (tm_subst (list_tm_subst ts_Q) t_Q) =
                      eval_tm (bits_env (val_to_bits (eval_tm eta_c cert_tm) :: val_to_bits (sem_enc v sigma) :: ws)) t_Q).
      { rewrite eval_tm_subst; eapply eval_tm_ext_on_ctx; [exact Ht_Q |].
        intros [|[|j]] a Ha; fold k in Ha.
        - unfold list_tm_subst, ts_Q, bits_env; cbn [nth]; symmetry; apply (bits_to_val_of_wf _ Hwc).
        - unfold list_tm_subst, ts_Q, bits_env; cbn [nth]; rewrite Hu_ev; symmetry; apply (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
        - assert (Hjk : j < k)
            by (simpl in Ha; rewrite <- (repeat_length TyW2 k); apply nth_error_Some; congruence).
          unfold list_tm_subst, ts_Q, vars_ws_chk; cbn [nth].
          rewrite (map_nth_lt_local _ _ (fun r => TmVar (S (S r))) (seq 0 k) 0 (TmNil TyTwo) j
                     ltac:(rewrite seq_length; exact Hjk)).
          rewrite (nth_seq_0 k j 0 Hjk); reflexivity. }
      destruct (HQ_iff (val_to_bits (eval_tm eta_c cert_tm) :: val_to_bits (sem_enc v sigma) :: ws)
                       ltac:(simpl; lia)) as [_ Hq_eq].
      cbn [sat_fm]; rewrite <- Hprec_iff, HQ_ev, <- Hq_eq; tauto. }
    split.
    + intro Hall_v.
      set (vs := enum_subs sigma tau (eval_tm (decode_bits_env G ws) s)).
      set (ks := map (fun v => val_to_bits (sem_enc v sigma)) vs).
      pose proof (eval_tm_wf G s tau (decode_bits_env G ws) Hts (wf_env_decode_bits_env G ws Hcl Hinh)) as Hws_val.
      assert (Hks_ex : forall u, In u ks ->
        exists c, length c <= poly_bound_val C1 d1 (u :: ws) /\ Q (c :: u :: ws)).
      { intros u Hu; unfold ks in Hu; rewrite in_map_iff in Hu; destruct Hu as [v [<- Hv]].
        unfold vs in Hv; apply (enum_subs_spec _ sigma tau v) in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hws_val Hv) as Hwv.
        pose proof (Hall_v v Hwv Hv) as Hpb.
        rewrite (HP_body (val_to_bits (sem_enc v sigma) :: ws) (f_equal S Hws)) in Hpb; exact Hpb. }
      destruct (build_cert_alist ks _ Hks_ex) as [tbl [Hltbl [Hmem_tbl Hlook_tbl]]].
      set (w_tbl := val_to_bits (sem_enc (alist_bits_to_val tbl) (TyList TyW2Prod))).
      exists w_tbl; split.
      * apply Htbl_bnd.
        -- unfold ks, vs in Hltbl; rewrite map_length in Hltbl.
           etransitivity; [exact Hltbl | etransitivity; [apply enum_subs_length_le_size | apply Hs_sz]].
        -- intros u c Huc; destruct (Hmem_tbl u c Huc) as [Huk [Hlc _]].
           assert (Hlu : length u <= poly_bound_val C_u d_u ws).
           { unfold ks in Huk; rewrite in_map_iff in Huk; destruct Huk as [v [<- Hv]].
             unfold vs in Hv; apply (enum_subs_spec _ sigma tau v) in Hv.
             exact (Hu_bnd ws v (sem_sub_wf _ _ _ _ Hws_val Hv) Hv). }
           split; [exact Hlu | pose proof (Hc_bnd ws u Hlu); lia].
      * unfold phi_chk, FmBForallSub; cbn [sat_fm scons]; intros v Hwv Hsub.
        rewrite eval_tm_shift, eval_tm_shift_bits_env in Hsub;
          unfold s_w in Hsub; rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts) in Hsub.
        apply (proj2 (Hbody_chk v w_tbl Hwv)).
        assert (Hcert_eq : val_to_bits (eval_tm (scons v (bits_env (w_tbl :: ws))) cert_tm) =
                           sem_assoc_bits tbl (val_to_bits (sem_enc v sigma))).
        { set (eta_c := scons v (bits_env (w_tbl :: ws))).
          assert (Heta_c : wf_env G_chk eta_c)
            by (unfold G_chk, eta_c; apply wf_env_cons; [exact Hwv | apply wf_env_bits_env]).
          assert (Htbl_ev : eval_tm eta_c tbl_tm = alist_bits_to_val tbl).
          { unfold tbl_tm, dec_ap; rewrite eval_tm_subst0; change (eval_tm eta_c (TmVar 1)) with (bits_to_val w_tbl); unfold w_tbl.
            rewrite (bits_to_val_of_wf _ (wf_val_sem_enc (TyList TyW2Prod) _ eq_refl (wf_val_alist_bits_to_val tbl))).
            rewrite <- (eval_enc_tm_eq (TyList TyW2Prod) (alist_bits_to_val tbl) eta_c eq_refl (wf_val_alist_bits_to_val tbl)).
            exact (eval_dec_enc_id (TyList TyW2Prod) (alist_bits_to_val tbl) eta_c eq_refl eq_refl (wf_val_alist_bits_to_val tbl)). }
          assert (Hu_ev : eval_tm eta_c u_tm = bits_to_val (val_to_bits (sem_enc v sigma))).
          { unfold u_tm; rewrite (eval_enc_ap_eq G_chk sigma (TmVar 0) eta_c Hsig (T_Var G_chk 0 sigma Hctx_chk eq_refl) Heta_c); cbn [eval_tm scons].
            symmetry; apply (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)). }
          unfold cert_tm; rewrite (eval_Assoc_W2_alist G_chk tbl_tm u_tm eta_c tbl _ Htbl_tm Hu_tm Heta_c Htbl_ev Hu_ev), val_to_bits_of_bits; reflexivity. }
        rewrite Hcert_eq; apply Hlook_tbl; unfold ks, vs; rewrite in_map_iff;
          exists v; split; [reflexivity | apply enum_subs_spec; exact Hsub].
    + intros [w_tbl [_ Hsat]] v Hwv Hsub.
      unfold phi_chk, FmBForallSub in Hsat; cbn [sat_fm scons] in Hsat.
      assert (Hsub' : sem_sub sigma v tau (eval_tm (scons v (bits_env (w_tbl :: ws))) (tm_shift (tm_shift s_w))) = true).
      { rewrite eval_tm_shift, eval_tm_shift_bits_env; unfold s_w; rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts); exact Hsub. }
      pose proof (proj1 (Hbody_chk v w_tbl Hwv) (Hsat v Hwv Hsub')) as [Hlc Hq].
      rewrite (HP_body (val_to_bits (sem_enc v sigma) :: ws) (f_equal S Hws)).
      eexists; exact (conj Hlc Hq).
  - (* Case i = S i': Q is in_PiP_W2 (S i') (S (S k)) *)
    (* In context [repeat TyW2 (S (S k))], Var 0 = u, Var 1 = w_tbl, Var (2+j) = ws_j *)
    set (G_u := repeat TyW2 (S (S k))).
    assert (Hctx_u : wf_ctx G_u = true) by apply wf_ctx_repeat_W2.
    set (u_var := TmVar 0).
    set (tbl_u := dec_ap (TyList TyW2Prod) (TmVar 1)).
    set (cert_u := TmAssoc TyW2 TyW2 tbl_u u_var).
    set (vars_ws_u := map (fun j => TmVar (S (S j))) (seq 0 k)).
    assert (Hu_var : has_type G_u u_var TyW2) by (apply T_Var; [exact Hctx_u | reflexivity]).
    assert (Htbl_u : has_type G_u tbl_u (TyList TyW2Prod))
      by (apply has_type_dec_ap; [reflexivity | reflexivity | apply T_Var; [exact Hctx_u | reflexivity]]).
    assert (Hcert_u : has_type G_u cert_u TyW2)
      by (apply has_type_Assoc; [reflexivity | reflexivity | reflexivity | exact Htbl_u | exact Hu_var]).
    assert (Hvars_u : Forall (fun t => has_type G_u t TyW2) vars_ws_u).
    { unfold vars_ws_u; rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin;
        destruct Hin as [j [<- Hj]]; apply in_seq in Hj.
      apply T_Var; [exact Hctx_u | apply nth_error_repeat_W2; lia]. }
    set (ts_Qu := cert_u :: u_var :: vars_ws_u).
    assert (Hts_Qu : length ts_Qu = S (S k) /\ Forall (fun t => has_type G_u t TyW2) ts_Qu)
      by (unfold ts_Qu; split; [simpl; unfold vars_ws_u; rewrite map_length, seq_length; reflexivity
                               | constructor; [exact Hcert_u | constructor; [exact Hu_var | exact Hvars_u]]]).
    pose proof (proj2 (in_PH_W2_subst_terms (S i')) (S (S k)) Q HQ (S (S k)) ts_Qu (proj1 Hts_Qu) (proj2 Hts_Qu)) as HQu_sub.
    set (g_c_fm := FmPrec cert_u (poly_word_tm C1 d1 (u_var :: vars_ws_u))).
    assert (Hwg_c : wf_fm G_u g_c_fm)
      by (eapply wf_fm_Prec; [exact Hcert_u | apply has_type_poly_word_tm; [exact Hctx_u | constructor; [exact Hu_var | exact Hvars_u]]]).
    pose proof (proj1 (proj2 (in_PH_W2_guard_PTIME (S i')) (S (S k)) _ _
                  (delta0_on_W2_in_PTIME (S (S k)) g_c_fm (is_Delta0_Prec _ _) Hwg_c) HQu_sub)) as HQu_c.
    set (s_w_sh2 := tm_shift (tm_shift s_w)).
    assert (Hs_w_sh2 : has_type G_u s_w_sh2 tau)
      by (unfold G_u, s_w_sh2; change (repeat TyW2 (S (S k))) with (TyW2 :: TyW2 :: repeat TyW2 k);
          apply has_type_weaken; [reflexivity | apply has_type_weaken; [reflexivity | exact Hs_w]]).
    set (g_dom_fm :=
      FmAnd (FmSub sigma tau (dec_ap sigma u_var) s_w_sh2)
            (FmEq TyW2 (enc_ap sigma (dec_ap sigma u_var)) u_var)).
    assert (Hwg_dom : wf_fm G_u g_dom_fm).
    { apply WF_And.
      - apply WF_Sub; [apply has_type_dec_ap; [exact Hsig | exact Hisig | exact Hu_var] | exact Hs_w_sh2].
      - apply WF_Eq; [apply has_type_enc_ap; [exact Hsig | apply has_type_dec_ap; [exact Hsig | exact Hisig | exact Hu_var]] | exact Hu_var]. }
    pose proof (proj2 (proj2 (in_PH_W2_guard_PTIME (S i')) (S (S k)) _ _
                  (delta0_on_W2_in_PTIME (S (S k)) g_dom_fm (D0_And _ _ (D0_Sub _ _ _ _) (D0_Eq _ _ _)) Hwg_dom) HQu_c)) as HQu_imp.
    (* Note: poly_bound_val C_u d_u ws <= poly_bound_val C_u d_u (w_tbl :: ws) because sum_lengths is monotone!
       And exact membership in [sub] + [enc(dec(u)) = u] already restricts [u] to valid codes of substructures! *)
    pose proof (in_PiP_W2_bforall_merge i' (S k) C_u d_u _ HQu_imp) as HPi_all.
    exists C_tbl, d_tbl,
      (fun ys => forall u : list bool,
         length u <= poly_bound_val C_u d_u ys ->
         sat_fm (bits_env (u :: ys)) g_dom_fm ->
         sat_fm (bits_env (u :: ys)) g_c_fm /\
         Q (map (fun t => val_to_bits (eval_tm (bits_env (u :: ys)) t)) ts_Qu)).
    split; [exact HPi_all |].
    intros ws Hws.
    assert (Hvars_u_ev : forall u w_tbl,
      map (fun t => val_to_bits (eval_tm (bits_env (u :: w_tbl :: ws)) t)) vars_ws_u = ws).
    { intros u w_tbl; unfold vars_ws_u; rewrite map_map.
      transitivity (map (fun j => nth j ws []) (seq 0 k));
        [apply map_ext; intro j; unfold bits_env; cbn [eval_tm nth]; apply val_to_bits_of_bits |].
      assert (Hid : forall (l : list (list bool)), map (fun j => nth j l []) (seq 0 (length l)) = l)
        by (intro l; induction l as [|a l' IHl]; simpl; [reflexivity | f_equal; rewrite <- seq_shift, map_map; exact IHl]).
      replace k with (length ws) by lia; apply Hid. }
    assert (Hgc_iff : forall u w_tbl,
      sat_fm (bits_env (u :: w_tbl :: ws)) g_c_fm <->
      length (val_to_bits (eval_tm (bits_env (u :: w_tbl :: ws)) cert_u)) <= poly_bound_val C1 d1 (u :: ws)).
    { intros u w_tbl; unfold g_c_fm; rewrite sat_Prec_iff_le.
      set (eta_u := bits_env (u :: w_tbl :: ws)).
      pose proof (eval_tm_wf G_u cert_u TyW2 eta_u Hcert_u (wf_env_bits_env _ _)) as Hwc.
      pose proof (eval_tm_wf G_u (poly_word_tm C1 d1 (u_var :: vars_ws_u)) TyW2 eta_u
                    (has_type_poly_word_tm G_u C1 d1 _ Hctx_u (Forall_cons _ Hu_var Hvars_u)) (wf_env_bits_env _ _)) as Hwb.
      rewrite (val_size_TyW2_eq _ Hwc), (val_size_TyW2_eq _ Hwb), <- (length_val_to_bits_eq_val_list_len _ Hwc).
      rewrite (val_list_len_poly_word_tm G_u C1 d1 (u_var :: vars_ws_u) eta_u Hctx_u (Forall_cons _ Hu_var Hvars_u) (wf_env_bits_env _ _));
        cbn [map]; change (eval_tm eta_u u_var) with (bits_to_val u); rewrite val_to_bits_of_bits; unfold eta_u; rewrite (Hvars_u_ev u w_tbl); lia. }
    split.
    + intro Hall_v.
      set (vs := enum_subs sigma tau (eval_tm (decode_bits_env G ws) s)).
      set (ks := map (fun v => val_to_bits (sem_enc v sigma)) vs).
      pose proof (eval_tm_wf G s tau (decode_bits_env G ws) Hts (wf_env_decode_bits_env G ws Hcl Hinh)) as Hws_val.
      assert (Hks_ex : forall u, In u ks ->
        exists c, length c <= poly_bound_val C1 d1 (u :: ws) /\ Q (c :: u :: ws)).
      { intros u Hu; unfold ks in Hu; rewrite in_map_iff in Hu; destruct Hu as [v [<- Hv]].
        unfold vs in Hv; apply (enum_subs_spec _ sigma tau v) in Hv.
        pose proof (sem_sub_wf _ _ _ _ Hws_val Hv) as Hwv.
        pose proof (Hall_v v Hwv Hv) as Hpb.
        rewrite (HP_body (val_to_bits (sem_enc v sigma) :: ws) (f_equal S Hws)) in Hpb; exact Hpb. }
      destruct (build_cert_alist ks _ Hks_ex) as [tbl [Hltbl [Hmem_tbl Hlook_tbl]]].
      set (w_tbl := val_to_bits (sem_enc (alist_bits_to_val tbl) (TyList TyW2Prod))).
      exists w_tbl; split.
      * apply Htbl_bnd.
        -- unfold ks, vs in Hltbl; rewrite map_length in Hltbl.
           etransitivity; [exact Hltbl | etransitivity; [apply enum_subs_length_le_size | apply Hs_sz]].
        -- intros u c Huc; destruct (Hmem_tbl u c Huc) as [Huk [Hlc _]].
           assert (Hlu : length u <= poly_bound_val C_u d_u ws).
           { unfold ks in Huk; rewrite in_map_iff in Huk; destruct Huk as [v [<- Hv]].
             unfold vs in Hv; apply (enum_subs_spec _ sigma tau v) in Hv.
             exact (Hu_bnd ws v (sem_sub_wf _ _ _ _ Hws_val Hv) Hv). }
           split; [exact Hlu | pose proof (Hc_bnd ws u Hlu); lia].
      * intros u _ [Hsub_u Henc_u].
        set (eta_u := bits_env (u :: w_tbl :: ws)) in *.
        set (v := eval_tm eta_u (dec_ap sigma u_var)) in *.
        assert (Hwv : wf_val v sigma = true)
          by (unfold v; eapply eval_tm_wf; [apply has_type_dec_ap; [exact Hsig | exact Hisig | exact Hu_var] | apply wf_env_bits_env]).
        assert (Hsub_v : sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true).
        { cbn [sat_fm] in Hsub_u; unfold eta_u, s_w_sh2 in Hsub_u; rewrite !eval_tm_shift_bits_env in Hsub_u;
            unfold s_w in Hsub_u; rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts) in Hsub_u; exact Hsub_u. }
        assert (Hu_eq : u = val_to_bits (sem_enc v sigma)).
        { cbn [sat_fm] in Henc_u;
          pose proof (eval_enc_ap_eq G_u sigma (dec_ap sigma u_var) eta_u Hsig
                        (has_type_dec_ap _ sigma _ Hsig Hisig Hu_var) (wf_env_bits_env _ _)) as Hev.
          fold v in Hev; rewrite Hev in Henc_u; change (eval_tm eta_u u_var) with (bits_to_val u) in Henc_u.
          apply (f_equal val_to_bits) in Henc_u; rewrite val_to_bits_of_bits in Henc_u; symmetry; exact Henc_u. }
        assert (Hcert_eq : val_to_bits (eval_tm eta_u cert_u) = sem_assoc_bits tbl u).
        { assert (Htbl_ev : eval_tm eta_u tbl_u = alist_bits_to_val tbl).
          { unfold tbl_u, dec_ap; rewrite eval_tm_subst0; change (eval_tm eta_u (TmVar 1)) with (bits_to_val w_tbl); unfold w_tbl.
            rewrite (bits_to_val_of_wf _ (wf_val_sem_enc (TyList TyW2Prod) _ eq_refl (wf_val_alist_bits_to_val tbl))).
            rewrite <- (eval_enc_tm_eq (TyList TyW2Prod) (alist_bits_to_val tbl) eta_u eq_refl (wf_val_alist_bits_to_val tbl)).
            exact (eval_dec_enc_id (TyList TyW2Prod) (alist_bits_to_val tbl) eta_u eq_refl eq_refl (wf_val_alist_bits_to_val tbl)). }
          unfold cert_u; rewrite (eval_Assoc_W2_alist G_u tbl_u u_var eta_u tbl u Htbl_u Hu_var (wf_env_bits_env _ _) Htbl_ev eq_refl),
                                 val_to_bits_of_bits; reflexivity. }
        assert (Hin_ks : In u ks)
          by (rewrite Hu_eq; unfold ks, vs; rewrite in_map_iff; exists v; split; [reflexivity | apply enum_subs_spec; exact Hsub_v]).
        destruct (Hlook_tbl u Hin_ks) as [Hlc Hq].
        unfold eta_u at 1; rewrite (Hgc_iff u w_tbl); fold eta_u; rewrite Hcert_eq; split; [exact Hlc |].
        unfold ts_Qu; cbn [map]; fold eta_u; rewrite Hcert_eq;
          change (eval_tm eta_u u_var) with (bits_to_val u); rewrite val_to_bits_of_bits; unfold eta_u; rewrite (Hvars_u_ev u w_tbl); exact Hq.
    + intros [w_tbl [_ Hall_u]] v Hwv Hsub.
      set (u := val_to_bits (sem_enc v sigma)).
      assert (Hlu_ws : length u <= poly_bound_val C_u d_u ws) by exact (Hu_bnd ws v Hwv Hsub).
      assert (Hlu_ys : length u <= poly_bound_val C_u d_u (w_tbl :: ws)).
      { etransitivity; [exact Hlu_ws |].
        unfold poly_bound_val; apply Nat.mul_le_mono_l, pow_nat_mono_base; simpl; lia. }
      set (eta_u := bits_env (u :: w_tbl :: ws)).
      assert (Hdec_v : eval_tm eta_u (dec_ap sigma u_var) = v).
      { unfold dec_ap; rewrite eval_tm_subst0; change (eval_tm eta_u u_var) with (bits_to_val u); unfold u.
        rewrite (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
        rewrite <- (eval_enc_tm_eq sigma v eta_u Hsig Hwv).
        exact (eval_dec_enc_id sigma v eta_u Hsig Hisig Hwv). }
      assert (Hdom_u : sat_fm eta_u g_dom_fm).
      { split.
        - cbn [sat_fm]; rewrite Hdec_v; unfold eta_u, s_w_sh2; rewrite !eval_tm_shift_bits_env;
            unfold s_w; rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts); exact Hsub.
        - cbn [sat_fm]; rewrite (eval_enc_ap_eq G_u sigma (dec_ap sigma u_var) eta_u Hsig
                                   (has_type_dec_ap _ sigma _ Hsig Hisig Hu_var) (wf_env_bits_env _ _)), Hdec_v;
            change (eval_tm eta_u u_var) with (bits_to_val u); unfold u;
            symmetry; apply (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)). }
      destruct (Hall_u u Hlu_ys Hdom_u) as [Hgc Hq].
      rewrite (Hgc_iff u w_tbl) in Hgc; unfold ts_Qu in Hq; cbn [map] in Hq; rewrite (Hvars_u_ev u w_tbl) in Hq;
        fold eta_u in Hgc, Hq; change (eval_tm eta_u u_var) with (bits_to_val u) in Hq; rewrite val_to_bits_of_bits in Hq.
      rewrite (HP_body (u :: ws) (f_equal S Hws)); eexists; exact (conj Hgc Hq).
Qed.

Lemma in_PiP_W2_sharp_exists : forall i G sigma tau s P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G s tau ->
  in_PiP_W2 (S i) (S (length G)) P_body ->
  in_PiP_W2 (S i) (length G)
    (fun ws => exists v, wf_val v sigma = true /\
                 sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true /\
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau s P_body Hcl Hinh Hsig Hisig Htau Hts HP_body.
  pose proof (proj1 (in_PH_W2_not (S i)) (S (length G)) P_body HP_body) as HnP.
  pose proof (in_SigmaP_W2_sharp_forall i G sigma tau s (fun ys => ~ P_body ys)
                Hcl Hinh Hsig Hisig Htau Hts HnP) as Hfa.
  pose proof (proj2 (in_PH_W2_not (S i)) (length G) _ Hfa) as Hnfa.
  eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hnfa].
  intros ws Hws; cbv beta; split.
  - intro Hnot_all.
    pose proof (eval_tm_wf G s tau (decode_bits_env G ws) Hts (wf_env_decode_bits_env G ws Hcl Hinh)) as Hws_val.
    set (vs := enum_subs sigma tau (eval_tm (decode_bits_env G ws) s)).
    assert (Hdec_v : forall v, In v vs ->
      P_body (val_to_bits (sem_enc v sigma) :: ws) \/ ~ P_body (val_to_bits (sem_enc v sigma) :: ws)).
    { intros v _; apply (proj2 (in_PH_W2_dec (S i)) (S (length G)) P_body HP_body); simpl; lia. }
    destruct (finite_dec_exists vs (fun v => P_body (val_to_bits (sem_enc v sigma) :: ws)) Hdec_v)
      as [[v [Hv Hpv]] | Hnone].
    + unfold vs in Hv; apply (enum_subs_spec _ sigma tau v) in Hv.
      exists v; exact (conj (sem_sub_wf _ _ _ _ Hws_val Hv) (conj Hv Hpv)).
    + exfalso; apply Hnot_all; intros v Hwv Hsub; apply Hnone; unfold vs; apply enum_subs_spec; exact Hsub.
  - intros [v [Hwv [Hsub Hpv]]] Hall; exact (Hall v Hwv Hsub Hpv).
Qed.

(** Bounded size-dominance [\exists y^\sigma \preceq t] / [\forall y^\sigma \preceq t] preserves [\Sigma^p_{S i}] / [\Pi^p_{S i}]. *)
Lemma in_SigmaP_W2_prec_exists : forall i G sigma tau t P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G t tau ->
  in_SigmaP_W2 (S i) (S (length G)) P_body ->
  in_SigmaP_W2 (S i) (length G)
    (fun ws => exists v, wf_val v sigma = true /\
                 val_size v <= val_size (eval_tm (decode_bits_env G ws) t) /\
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau t P_body Hcl Hinh Hsig Hisig Htau Htt HP_body.
  set (k := length G).
  set (t_w := tm_subst (list_tm_subst (dec_env_terms G)) t).
  assert (Ht_w : has_type (repeat TyW2 k) t_w tau)
    by (unfold t_w, k; eapply has_type_subst;
        [exact Htt | apply wf_ctx_repeat_W2 | apply has_type_dec_env_terms; assumption]).
  set (cd_t := mpoly_to_C_deg 5 1 (size_poly t_w)).
  set (C_v := 8 * (1 + fst cd_t)).
  set (d_v := Nat.max 1 (snd cd_t)).
  assert (Hv_bnd : forall ws v,
    wf_val v sigma = true ->
    val_size v <= val_size (eval_tm (decode_bits_env G ws) t) ->
    length (val_to_bits (sem_enc v sigma)) <= poly_bound_val C_v d_v ws).
  { intros ws v Hwv Hle.
    pose proof (sem_enc_length_le_8_size sigma v Hsig Hwv) as He.
    rewrite <- (eval_subst_dec_env_terms G t tau ws Hcl Hinh Htt) in Hle; fold t_w in Hle.
    assert (Ht_sz : val_size (eval_tm (bits_env ws) t_w) <= poly_bound_val (fst cd_t) (snd cd_t) ws).
    { etransitivity; [apply poly_size_soundness |].
      apply (eval_mpoly_le_poly_bound 5 1 _ ws (size_poly t_w)); intro j; unfold bits_env, poly_bound_val; simpl;
        rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val (nth j ws []))), val_list_len_bits_to_val;
        pose proof (nth_length_le_sum_lengths ws j); lia. }
    unfold poly_bound_val, C_v, d_v in *.
    assert (Hp : pow_nat (1 + sum_lengths ws) (snd cd_t) <= pow_nat (1 + sum_lengths ws) (Nat.max 1 (snd cd_t)))
      by (apply pow_nat_mono_exp; lia).
    nia. }
  set (g_prec :=
    FmAnd (FmPrec (dec_ap sigma (TmVar 0)) (tm_shift t_w))
          (FmEq TyW2 (enc_ap sigma (dec_ap sigma (TmVar 0))) (TmVar 0))).
  assert (Hwg : wf_fm (repeat TyW2 (S k)) g_prec).
  { apply WF_And.
    - eapply wf_fm_Prec;
        [ apply has_type_dec_ap; [exact Hsig | exact Hisig | apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]]
        | change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k); apply has_type_weaken; [reflexivity | exact Ht_w] ].
    - apply WF_Eq;
        [ apply has_type_enc_ap; [exact Hsig | apply has_type_dec_ap; [exact Hsig | exact Hisig | apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]]]
        | apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity] ]. }
  pose proof (proj1 (proj1 (in_PH_W2_guard_PTIME (S i)) (S k) _ P_body
                (delta0_on_W2_in_PTIME (S k) g_prec (D0_And _ _ (is_Delta0_Prec _ _) (D0_Eq _ _ _)) Hwg) HP_body)) as HP_grd.
  pose proof (in_SigmaP_W2_bexists_merge i k C_v d_v _ HP_grd) as Hex.
  eapply (proj1 (in_PH_W2_ext (S i))); [| exact Hex].
  intros ws Hws; cbv beta; split.
  - intros [u [_ [[Hprec Henc] Hpu]]].
    set (eta_u := bits_env (u :: ws)) in *.
    set (v := eval_tm eta_u (dec_ap sigma (TmVar 0))) in *.
    assert (Hwv : wf_val v sigma = true)
      by (unfold v; apply (eval_tm_wf (repeat TyW2 (S k)) _ sigma eta_u);
            [apply has_type_dec_ap; [exact Hsig | exact Hisig | apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]] | apply wf_env_bits_env]).
    rewrite sat_Prec_iff_le in Hprec; fold v in Hprec; unfold eta_u in Hprec; rewrite eval_tm_shift_bits_env in Hprec;
      unfold t_w in Hprec; rewrite (eval_subst_dec_env_terms G t tau ws Hcl Hinh Htt) in Hprec.
    pose proof (eval_enc_ap_eq (repeat TyW2 (S k)) sigma (dec_ap sigma (TmVar 0)) eta_u Hsig
                  (has_type_dec_ap _ sigma _ Hsig Hisig (T_Var (repeat TyW2 (S k)) 0 TyW2 (wf_ctx_repeat_W2 _) eq_refl))
                  (wf_env_bits_env _ _)) as Hev.
    fold v in Hev; cbn [sat_fm] in Henc; rewrite Hev in Henc;
      change (eval_tm eta_u (TmVar 0)) with (bits_to_val u) in Henc.
    apply (f_equal val_to_bits) in Henc; rewrite val_to_bits_of_bits in Henc.
    exists v; rewrite Henc; exact (conj Hwv (conj Hprec Hpu)).
  - intros [v [Hwv [Hle Hpv]]].
    set (u := val_to_bits (sem_enc v sigma)).
    exists u; split; [exact (Hv_bnd ws v Hwv Hle) |].
    set (eta_u := bits_env (u :: ws)).
    assert (Hdec_v : eval_tm eta_u (dec_ap sigma (TmVar 0)) = v).
    { unfold dec_ap; rewrite eval_tm_subst0; change (eval_tm eta_u (TmVar 0)) with (bits_to_val u); unfold u.
      rewrite (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
      rewrite <- (eval_enc_tm_eq sigma v eta_u Hsig Hwv).
      exact (eval_dec_enc_id sigma v eta_u Hsig Hisig Hwv). }
    split; [| exact Hpv]; split.
    + rewrite sat_Prec_iff_le, Hdec_v; unfold eta_u; rewrite eval_tm_shift_bits_env; unfold t_w;
        rewrite (eval_subst_dec_env_terms G t tau ws Hcl Hinh Htt); exact Hle.
    + cbn [sat_fm]; rewrite (eval_enc_ap_eq (repeat TyW2 (S k)) sigma (dec_ap sigma (TmVar 0)) eta_u Hsig
                               (has_type_dec_ap _ sigma _ Hsig Hisig (T_Var (repeat TyW2 (S k)) 0 TyW2 (wf_ctx_repeat_W2 _) eq_refl))
                               (wf_env_bits_env _ _)), Hdec_v;
        change (eval_tm eta_u (TmVar 0)) with (bits_to_val u); unfold u;
        symmetry; apply (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
Qed.

Lemma in_PiP_W2_prec_forall : forall i G sigma tau t P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G t tau ->
  in_PiP_W2 (S i) (S (length G)) P_body ->
  in_PiP_W2 (S i) (length G)
    (fun ws => forall v, wf_val v sigma = true ->
                 val_size v <= val_size (eval_tm (decode_bits_env G ws) t) ->
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau t P_body Hcl Hinh Hsig Hisig Htau Htt HP_body.
  pose proof (proj1 (in_PH_W2_not (S i)) _ P_body HP_body) as HnP.
  pose proof (in_SigmaP_W2_prec_exists i G sigma tau t (fun ys => ~ P_body ys)
                Hcl Hinh Hsig Hisig Htau Htt HnP) as Hex.
  pose proof (proj2 (in_PH_W2_not (S i)) _ _ Hex) as Hnex.
  eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hnex].
  intros ws Hws; cbv beta; split.
  - intro Hnot_ex; intros v Hwv Hle.
    destruct (proj2 (in_PH_W2_dec (S i)) _ P_body HP_body (val_to_bits (sem_enc v sigma) :: ws) (f_equal S Hws)) as [Hy | Hn];
      [exact Hy | exfalso; apply Hnot_ex; exists v; exact (conj Hwv (conj Hle Hn))].
  - intros Hall [v [Hwv [Hle Hnp]]]; exact (Hnp (Hall v Hwv Hle)).
Qed.

Lemma in_SigmaP_W2_sharp_exists : forall i G sigma tau s P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G s tau ->
  in_SigmaP_W2 (S i) (S (length G)) P_body ->
  in_SigmaP_W2 (S i) (length G)
    (fun ws => exists v, wf_val v sigma = true /\
                 sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true /\
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau s P_body Hcl Hinh Hsig Hisig Htau Hts HP_body.
  set (k := length G).
  set (s_w := tm_subst (list_tm_subst (dec_env_terms G)) s).
  assert (Hs_w : has_type (repeat TyW2 k) s_w tau)
    by (unfold s_w, k; eapply has_type_subst;
        [exact Hts | apply wf_ctx_repeat_W2 | apply has_type_dec_env_terms; assumption]).
  set (g_sub := FmSub sigma tau (dec_ap sigma (TmVar 0)) (tm_shift s_w)).
  assert (Hwg : wf_fm (repeat TyW2 (S k)) g_sub)
    by (apply WF_Sub;
        [ apply has_type_dec_ap; [exact Hsig | exact Hisig | apply T_Var; [apply wf_ctx_repeat_W2 | reflexivity]]
        | change (repeat TyW2 (S k)) with (TyW2 :: repeat TyW2 k); apply has_type_weaken; [reflexivity | exact Hs_w] ]).
  pose proof (proj1 (proj1 (in_PH_W2_guard_PTIME (S i)) (S k) _ P_body
                (delta0_on_W2_in_PTIME (S k) g_sub (D0_Sub _ _ _ _) Hwg) HP_body)) as HP_grd.
  pose proof (in_SigmaP_W2_prec_exists i G sigma tau s _ Hcl Hinh Hsig Hisig Htau Hts HP_grd) as Hex.
  eapply (proj1 (in_PH_W2_ext (S i))); [| exact Hex].
  intros ws Hws; cbv beta; split.
  - intros [v [Hwv [_ [Hsub Hpv]]]].
    unfold g_sub in Hsub; cbn [sat_fm] in Hsub.
    set (eta_v := bits_env (val_to_bits (sem_enc v sigma) :: ws)) in *.
    assert (Hdec_v : eval_tm eta_v (dec_ap sigma (TmVar 0)) = v).
    { unfold dec_ap; rewrite eval_tm_subst0;
        change (eval_tm eta_v (TmVar 0)) with (bits_to_val (val_to_bits (sem_enc v sigma))).
      rewrite (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
      rewrite <- (eval_enc_tm_eq sigma v eta_v Hsig Hwv).
      exact (eval_dec_enc_id sigma v eta_v Hsig Hisig Hwv). }
    rewrite Hdec_v in Hsub; unfold eta_v in Hsub; rewrite eval_tm_shift_bits_env in Hsub;
      unfold s_w in Hsub; rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts) in Hsub.
    exists v; exact (conj Hwv (conj Hsub Hpv)).
  - intros [v [Hwv [Hsub Hpv]]].
    exists v; repeat split; [exact Hwv | exact (sem_sub_size_le _ _ _ _ Hsub) | | exact Hpv].
    unfold g_sub; cbn [sat_fm].
    set (eta_v := bits_env (val_to_bits (sem_enc v sigma) :: ws)).
    assert (Hdec_v : eval_tm eta_v (dec_ap sigma (TmVar 0)) = v).
    { unfold dec_ap; rewrite eval_tm_subst0;
        change (eval_tm eta_v (TmVar 0)) with (bits_to_val (val_to_bits (sem_enc v sigma))).
      rewrite (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hsig Hwv)).
      rewrite <- (eval_enc_tm_eq sigma v eta_v Hsig Hwv).
      exact (eval_dec_enc_id sigma v eta_v Hsig Hisig Hwv). }
    rewrite Hdec_v; unfold eta_v; rewrite eval_tm_shift_bits_env; unfold s_w;
      rewrite (eval_subst_dec_env_terms G s tau ws Hcl Hinh Hts); exact Hsub.
Qed.

Lemma in_PiP_W2_sharp_forall : forall i G sigma tau s P_body,
  forallb is_closed G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  is_closed tau = true ->
  has_type G s tau ->
  in_PiP_W2 (S i) (S (length G)) P_body ->
  in_PiP_W2 (S i) (length G)
    (fun ws => forall v, wf_val v sigma = true ->
                 sem_sub sigma v tau (eval_tm (decode_bits_env G ws) s) = true ->
                 P_body (val_to_bits (sem_enc v sigma) :: ws)).
Proof.
  intros i G sigma tau s P_body Hcl Hinh Hsig Hisig Htau Hts HP_body.
  pose proof (proj1 (in_PH_W2_not (S i)) _ P_body HP_body) as HnP.
  pose proof (in_SigmaP_W2_sharp_exists i G sigma tau s (fun ys => ~ P_body ys)
                Hcl Hinh Hsig Hisig Htau Hts HnP) as Hex.
  pose proof (proj2 (in_PH_W2_not (S i)) _ _ Hex) as Hnex.
  eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hnex].
  intros ws Hws; cbv beta; split.
  - intros Hnot_ex v Hwv Hsub.
    destruct (proj2 (in_PH_W2_dec (S i)) _ P_body HP_body (val_to_bits (sem_enc v sigma) :: ws) (f_equal S Hws)) as [Hy | Hn];
      [exact Hy | exfalso; apply Hnot_ex; exists v; exact (conj Hwv (conj Hsub Hn))].
  - intros Hall [v [Hwv [Hsub Hnp]]]; exact (Hnp (Hall v Hwv Hsub)).
Qed.

(* ========================================================================= *)
(** ** Theorem 7.3 ([\mathsf{thm:ph-characterization}]): Exact Characterization of [\mathsf{PH}] *)
(* ========================================================================= *)

Lemma in_PTIME_W2_const : forall k (b : bool),
  in_PTIME_W2 k (fun _ => if b then True else False).
Proof.
  intros k [|].
  - apply (typed_W2_recognizer_in_PTIME k TmTrue);
      [apply has_type_True, wf_ctx_repeat_W2 | intros; simpl; tauto].
  - apply (typed_W2_recognizer_in_PTIME k TmFalse);
      [apply has_type_False, wf_ctx_repeat_W2 | intros; simpl; split; [contradiction | discriminate]].
Qed.

Lemma in_PH_W2_const : forall i k (b : bool),
  in_SigmaP_W2 i k (fun _ => if b then True else False) /\
  in_PiP_W2 i k (fun _ => if b then True else False).
Proof.
  induction i as [|i IH]; intros k b.
  - split; apply in_PTIME_W2_const.
  - destruct (IH k b) as [IHS IHP]; split;
      [ apply (proj1 (in_PH_W2_succ i)); exact IHS
      | apply (proj2 (in_PH_W2_succ i)); exact IHP ].
Qed.

(** Direction (a) => (b): every [\Sigma^p_i] (resp. [\Pi^p_i]) word relation over encoded
    terms [enc_ts] in context [G] is definable in [\mathfrak{M}] by a strict [\hat{\Sigma}^\prec_i]
    (resp. [\hat{\Pi}^\prec_i]) formula! *)
Lemma in_PH_W2_to_HatPH : forall i,
  (forall m P, in_SigmaP_W2 i m P ->
     forall G (enc_ts : list tm),
       wf_ctx G = true ->
       length enc_ts = m ->
       Forall (fun t => has_type G t TyW2) enc_ts ->
       exists phi : fm,
         is_HatSigmaPrec i phi /\
         wf_fm G phi /\
         forall eta, wf_env G eta ->
           (P (map (fun t => val_to_bits (eval_tm eta t)) enc_ts) <-> sat_fm eta phi)) /\
  (forall m P, in_PiP_W2 i m P ->
     forall G (enc_ts : list tm),
       wf_ctx G = true ->
       length enc_ts = m ->
       Forall (fun t => has_type G t TyW2) enc_ts ->
       exists phi : fm,
         is_HatPiPrec i phi /\
         wf_fm G phi /\
         forall eta, wf_env G eta ->
           (P (map (fun t => val_to_bits (eval_tm eta t)) enc_ts) <-> sat_fm eta phi)).
Proof.
  induction i as [|i [IHS IHP]].
  - assert (Hbase : forall m P, in_PTIME_W2 m P ->
      forall G (enc_ts : list tm),
        wf_ctx G = true ->
        length enc_ts = m ->
        Forall (fun t => has_type G t TyW2) enc_ts ->
        exists phi : fm,
          is_Delta0 phi /\
          wf_fm G phi /\
          forall eta, wf_env G eta ->
            (P (map (fun t => val_to_bits (eval_tm eta t)) enc_ts) <-> sat_fm eta phi)).
    { intros m P [t_str [C [deg [Ht HP]]]] G enc_ts Hctx Hlen Hts.
      exists (FmEq TyTwo (tm_subst (list_tm_subst enc_ts) t_str) TmTrue).
      assert (Ht_sub : has_type G (tm_subst (list_tm_subst enc_ts) t_str) TyTwo).
      { eapply has_type_subst; [exact Ht | exact Hctx |].
        intros j a Ha.
        assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
        rewrite (nth_error_repeat_W2 m j Hjm) in Ha; inversion Ha; subst a.
        unfold list_tm_subst; rewrite Forall_forall in Hts; apply Hts, nth_In; lia. }
      split; [apply D0_Eq | split; [apply WF_Eq; [exact Ht_sub | apply has_type_True; exact Hctx] |]].
      intros eta Heta; cbn [sat_fm].
      destruct (HP (map (fun t => val_to_bits (eval_tm eta t)) enc_ts)
                   ltac:(rewrite map_length; exact Hlen)) as [_ Hiff].
      rewrite Hiff, eval_tm_subst.
      assert (Hev : eval_tm (bits_env (map (fun t => val_to_bits (eval_tm eta t)) enc_ts)) t_str =
                    eval_tm (fun j => eval_tm eta (list_tm_subst enc_ts j)) t_str).
      { eapply eval_tm_ext_on_ctx; [exact Ht |].
        intros j a Ha.
        assert (Hjm : j < m) by (rewrite <- (repeat_length TyW2 m); apply nth_error_Some; congruence).
        unfold bits_env, list_tm_subst; rewrite <- Hlen in Hjm.
        rewrite (map_nth_lt_local _ _ (fun t => val_to_bits (eval_tm eta t)) enc_ts (TmNil TyTwo) [] j Hjm).
        apply bits_to_val_of_wf, (eval_tm_wf G _ TyW2 eta); [| exact Heta].
        rewrite Forall_forall in Hts; apply Hts, nth_In; exact Hjm. }
      rewrite Hev; tauto. }
    split; intros m P HP G enc_ts Hctx Hlen Hts;
      destruct (Hbase m P HP G enc_ts Hctx Hlen Hts) as [phi [HD0 [Hwf Hsat]]];
      [ exists phi; exact (conj (HSP_Zero _ HD0) (conj Hwf Hsat))
      | exists phi; exact (conj (HPP_Zero _ HD0) (conj Hwf Hsat)) ].
  - split.
    + intros m P [C [deg [Q [HQ HP]]]] G enc_ts Hctx Hlen Hts.
      set (enc_ts' := TmVar 0 :: map tm_shift enc_ts).
      assert (Hctx' : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hts' : Forall (fun t => has_type (TyW2 :: G) t TyW2) enc_ts').
      { constructor; [apply T_Var; [exact Hctx' | reflexivity] |].
        rewrite Forall_forall in Hts |- *; intros t Hin; rewrite in_map_iff in Hin;
          destruct Hin as [t0 [<- Ht0]]; apply has_type_weaken; [reflexivity | apply Hts; exact Ht0]. }
      destruct (IHP (S m) Q HQ (TyW2 :: G) enc_ts' Hctx' ltac:(unfold enc_ts'; simpl; rewrite map_length; lia) Hts')
        as [psi [Hpsi_hat [Hwpsi Hpsi_sat]]].
      exists (FmBExistsPrec TyW2 (poly_word_tm C deg enc_ts) psi).
      split; [apply HSP_Step, HSP_FromPrevPi; exact Hpsi_hat | split].
      * eapply wf_fm_BExistsPrec; [reflexivity | apply has_type_poly_word_tm; [exact Hctx | exact Hts] | exact Hwpsi].
      * intros eta Heta.
        set (ys := map (fun t => val_to_bits (eval_tm eta t)) enc_ts).
        rewrite (HP ys ltac:(unfold ys; rewrite map_length; exact Hlen)).
        assert (Hbnd_len : val_list_len (eval_tm eta (poly_word_tm C deg enc_ts)) = poly_bound_val C deg ys)
          by exact (val_list_len_poly_word_tm G C deg enc_ts eta Hctx Hts Heta).
        pose proof (eval_tm_wf G (poly_word_tm C deg enc_ts) TyW2 eta (has_type_poly_word_tm G C deg enc_ts Hctx Hts) Heta) as Hwb.
        assert (Henc_ts'_ev : forall v,
          wf_val v TyW2 = true ->
          map (fun t => val_to_bits (eval_tm (scons v eta) t)) enc_ts' = val_to_bits v :: ys).
        { intros v _; unfold enc_ts', ys; cbn [map eval_tm scons]; f_equal.
          rewrite map_map; apply map_ext; intro t; rewrite eval_tm_shift; reflexivity. }
        split.
        -- intros [w [Hle Hqw]]; exists (bits_to_val w); split; [apply wf_val_bits_to_val | split].
           ++ rewrite sat_Prec_iff_le; cbn [eval_tm scons]; rewrite eval_tm_shift.
              rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val w)), (val_size_TyW2_eq _ Hwb),
                      val_list_len_bits_to_val, Hbnd_len; lia.
           ++ apply (proj1 (Hpsi_sat (scons (bits_to_val w) eta) (wf_env_cons G eta _ TyW2 (wf_val_bits_to_val w) Heta))).
              rewrite (Henc_ts'_ev _ (wf_val_bits_to_val w)), val_to_bits_of_bits; exact Hqw.
        -- intros [v [Hwv [Hprec Hsat_v]]].
           rewrite sat_Prec_iff_le in Hprec; cbn [eval_tm scons] in Hprec; rewrite eval_tm_shift in Hprec.
           rewrite (val_size_TyW2_eq _ Hwv), (val_size_TyW2_eq _ Hwb),
                   <- (length_val_to_bits_eq_val_list_len _ Hwv), Hbnd_len in Hprec.
           exists (val_to_bits v); split; [lia |].
           pose proof (proj2 (Hpsi_sat (scons v eta) (wf_env_cons G eta v TyW2 Hwv Heta)) Hsat_v) as Hq.
           rewrite (Henc_ts'_ev v Hwv) in Hq; exact Hq.
    + intros m P [C [deg [Q [HQ HP]]]] G enc_ts Hctx Hlen Hts.
      set (enc_ts' := TmVar 0 :: map tm_shift enc_ts).
      assert (Hctx' : wf_ctx (TyW2 :: G) = true) by (apply wf_ctx_cons; [reflexivity | exact Hctx]).
      assert (Hts' : Forall (fun t => has_type (TyW2 :: G) t TyW2) enc_ts').
      { constructor; [apply T_Var; [exact Hctx' | reflexivity] |].
        rewrite Forall_forall in Hts |- *; intros t Hin; rewrite in_map_iff in Hin;
          destruct Hin as [t0 [<- Ht0]]; apply has_type_weaken; [reflexivity | apply Hts; exact Ht0]. }
      destruct (IHS (S m) Q HQ (TyW2 :: G) enc_ts' Hctx' ltac:(unfold enc_ts'; simpl; rewrite map_length; lia) Hts')
        as [psi [Hpsi_hat [Hwpsi Hpsi_sat]]].
      exists (FmBForallPrec TyW2 (poly_word_tm C deg enc_ts) psi).
      split; [apply HPP_Step, HPP_FromPrevSigma; exact Hpsi_hat | split].
      * eapply wf_fm_BForallPrec; [reflexivity | apply has_type_poly_word_tm; [exact Hctx | exact Hts] | exact Hwpsi].
      * intros eta Heta.
        set (ys := map (fun t => val_to_bits (eval_tm eta t)) enc_ts).
        rewrite (HP ys ltac:(unfold ys; rewrite map_length; exact Hlen)).
        assert (Hbnd_len : val_list_len (eval_tm eta (poly_word_tm C deg enc_ts)) = poly_bound_val C deg ys)
          by exact (val_list_len_poly_word_tm G C deg enc_ts eta Hctx Hts Heta).
        pose proof (eval_tm_wf G (poly_word_tm C deg enc_ts) TyW2 eta (has_type_poly_word_tm G C deg enc_ts Hctx Hts) Heta) as Hwb.
        assert (Henc_ts'_ev : forall v,
          wf_val v TyW2 = true ->
          map (fun t => val_to_bits (eval_tm (scons v eta) t)) enc_ts' = val_to_bits v :: ys).
        { intros v _; unfold enc_ts', ys; cbn [map eval_tm scons]; f_equal.
          rewrite map_map; apply map_ext; intro t; rewrite eval_tm_shift; reflexivity. }
        split.
        -- intros Hall v Hwv Hprec.
           rewrite sat_Prec_iff_le in Hprec; cbn [eval_tm scons] in Hprec; rewrite eval_tm_shift in Hprec.
           rewrite (val_size_TyW2_eq _ Hwv), (val_size_TyW2_eq _ Hwb),
                   <- (length_val_to_bits_eq_val_list_len _ Hwv), Hbnd_len in Hprec.
           apply (proj1 (Hpsi_sat (scons v eta) (wf_env_cons G eta v TyW2 Hwv Heta))).
           rewrite (Henc_ts'_ev v Hwv); apply Hall; lia.
        -- intros Hall w Hle.
           pose proof (Hall (bits_to_val w) (wf_val_bits_to_val w)) as Hbw.
           assert (Hprec : sat_fm (scons (bits_to_val w) eta) (FmPrec (TmVar 0) (tm_shift (poly_word_tm C deg enc_ts)))).
           { rewrite sat_Prec_iff_le; cbn [eval_tm scons]; rewrite eval_tm_shift.
             rewrite (val_size_TyW2_eq _ (wf_val_bits_to_val w)), (val_size_TyW2_eq _ Hwb),
                     val_list_len_bits_to_val, Hbnd_len; lia. }
           pose proof (proj2 (Hpsi_sat (scons (bits_to_val w) eta) (wf_env_cons G eta _ TyW2 (wf_val_bits_to_val w) Heta))
                             (Hbw Hprec)) as Hq.
           rewrite (Henc_ts'_ev _ (wf_val_bits_to_val w)), val_to_bits_of_bits in Hq; exact Hq.
Qed.

Lemma sat_fm_decode_bits_env_cons_enc : forall G sigma phi v ws,
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  wf_fm (sigma :: G) phi ->
  wf_val v sigma = true ->
  (sat_fm (scons v (decode_bits_env G ws)) phi <->
   sat_fm (decode_bits_env (sigma :: G) (val_to_bits (sem_enc v sigma) :: ws)) phi).
Proof.
  intros G sigma phi v ws Hs Hisig Hwphi Hwv.
  apply (sat_fm_ext_on_ctx (sigma :: G) phi _ _ Hwphi).
  intros [|j] _; unfold decode_bits_env; simpl; [| reflexivity].
  symmetry;
    rewrite (bits_to_val_of_wf _ (wf_val_sem_enc sigma v Hs Hwv)),
            <- (eval_enc_tm_eq sigma v (fun _ => VUnit) Hs Hwv).
  exact (eval_dec_enc_id sigma v (fun _ => VUnit) Hs Hisig Hwv).
Qed.

(** Direction (c) => (a): every [\Sigma^\prec_i] (resp. [\Pi^\prec_i]) formula over a closed
    inhabited context [G] defines a [\Sigma^p_i] (resp. [\Pi^p_i]) word predicate on [decode_bits_env G ws]. *)
Lemma PH_to_in_PH_W2 :
  (forall i phi, is_SigmaPrec i phi ->
     forall G,
       forallb is_closed G = true ->
       forallb is_inhabited G = true ->
       wf_fm G phi ->
       in_SigmaP_W2 i (length G) (fun ws => sat_fm (decode_bits_env G ws) phi)) /\
  (forall i phi, is_PiPrec i phi ->
     forall G,
       forallb is_closed G = true ->
       forallb is_inhabited G = true ->
       wf_fm G phi ->
       in_PiP_W2 i (length G) (fun ws => sat_fm (decode_bits_env G ws) phi)).
Proof.
  assert (Hbase0 : forall phi G,
    is_Delta0 phi ->
    forallb is_closed G = true ->
    forallb is_inhabited G = true ->
    wf_fm G phi ->
    in_PTIME_W2 (length G) (fun ws => sat_fm (decode_bits_env G ws) phi)).
  { intros phi G HD0 Hcl Hinh Hwf.
    set (t_chi := tm_subst (list_tm_subst (dec_env_terms G)) (chi_Delta0 phi)).
    assert (Ht_chi : has_type (repeat TyW2 (length G)) t_chi TyTwo).
    { unfold t_chi; eapply has_type_subst;
        [ exact (has_type_chi_Delta0 phi G HD0 Hwf)
        | apply wf_ctx_repeat_W2
        | apply has_type_dec_env_terms; assumption ]. }
    apply (typed_W2_recognizer_in_PTIME (length G) t_chi); [exact Ht_chi |].
    intros ws _.
    unfold t_chi; rewrite (eval_subst_dec_env_terms G (chi_Delta0 phi) TyTwo ws Hcl Hinh (has_type_chi_Delta0 phi G HD0 Hwf)).
    pose proof (muIPV_sound G (FmIff phi (FmEq TyTwo (chi_Delta0 phi) TmTrue))
                  (decode_bits_env G ws)
                  (thm_5_2_char_iff phi G HD0 Hwf)
                  (wf_env_decode_bits_env G ws Hcl Hinh)) as Hiff.
    unfold FmIff in Hiff; cbn [sat_fm] in Hiff; exact Hiff. }
  apply is_PH_comb.
  - intros phi H0 G Hcl Hinh Hwf; exact (Hbase0 phi G H0 Hcl Hinh Hwf).
  - intros i phi _ IH G Hcl Hinh Hwf; apply (proj1 (in_PH_W2_succ i)); exact (IH G Hcl Hinh Hwf).
  - intros i phi _ IH G Hcl Hinh Hwf; apply (proj1 (in_PH_W2_step_cross i _ _)); exact (IH G Hcl Hinh Hwf).
  - intros i phi psi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj1 (proj1 (in_PH_W2_and_or (S i)) _ _ _ (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2))).
  - intros i phi psi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj2 (proj1 (in_PH_W2_and_or (S i)) _ _ _ (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2))).
  - intros i psi phi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj1 (in_PH_W2_imp (S i) _ _ _) (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2)).
  - intros i sigma tau s phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_SigmaP_W2_sharp_forall i G sigma tau s _ Hcl Hinh Hs Hisig Htau Hts Hih) as Hsh.
      eapply (proj1 (in_PH_W2_ext (S i))); [| exact Hsh].
      intros ws _; cbv beta; unfold FmBForallSub; cbn [sat_fm eval_tm scons]; split; intros Hall v Hwv Hsub.
      * rewrite eval_tm_shift in Hsub; apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hsub).
      * assert (Hsub' : sem_sub sigma v tau (eval_tm (scons v (decode_bits_env G ws)) (tm_shift s)) = true)
          by (rewrite eval_tm_shift; exact Hsub).
        apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hsub').
    + eapply (proj1 (in_PH_W2_ext (S i))); [| exact (proj1 (in_PH_W2_const (S i) (length G) true))].
      intros ws _; cbv beta; unfold FmBForallSub; cbn [sat_fm]; split; [intros _ v Hwv; apply wf_val_implies_inhabited in Hwv; congruence | intros _; exact I].
  - intros i sigma tau s phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_SigmaP_W2_sharp_exists i G sigma tau s _ Hcl Hinh Hs Hisig Htau Hts Hih) as Hsh.
      eapply (proj1 (in_PH_W2_ext (S i))); [| exact Hsh].
      intros ws _; cbv beta; unfold FmBExistsSub; cbn [sat_fm eval_tm scons]; split; intros [v [Hwv [Hsub Hpv]]].
      * exists v; split; [exact Hwv | split; [rewrite eval_tm_shift; exact Hsub | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
      * exists v; split; [exact Hwv | rewrite eval_tm_shift in Hsub; split; [exact Hsub | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
    + eapply (proj1 (in_PH_W2_ext (S i))); [| exact (proj1 (in_PH_W2_const (S i) (length G) false))].
      intros ws _; cbv beta; unfold FmBExistsSub; cbn [sat_fm]; split; [contradiction | intros [v [Hwv _]]; apply wf_val_implies_inhabited in Hwv; congruence].
  - intros i sigma t phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BExistsPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_SigmaP_W2_prec_exists i G sigma tau t _ Hcl Hinh Hs Hisig Htau Htt Hih) as Hpr.
      eapply (proj1 (in_PH_W2_ext (S i))); [| exact Hpr].
      intros ws _; cbv beta; unfold FmBExistsPrec; cbn [sat_fm]; split; intros [v [Hwv [Hle Hpv]]].
      * exists v; split; [exact Hwv | split; [rewrite sat_Prec_iff_le; cbn [eval_tm scons]; rewrite eval_tm_shift; exact Hle | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
      * exists v; split; [exact Hwv | rewrite sat_Prec_iff_le in Hle; cbn [eval_tm scons] in Hle; rewrite eval_tm_shift in Hle; split; [exact Hle | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
    + eapply (proj1 (in_PH_W2_ext (S i))); [| exact (proj1 (in_PH_W2_const (S i) (length G) false))].
      intros ws _; cbv beta; unfold FmBExistsPrec; cbn [sat_fm]; split; [contradiction | intros [v [Hwv _]]; apply wf_val_implies_inhabited in Hwv; congruence].
  - intros phi H0 G Hcl Hinh Hwf; exact (Hbase0 phi G H0 Hcl Hinh Hwf).
  - intros i phi _ IH G Hcl Hinh Hwf; apply (proj2 (in_PH_W2_step_cross i _ _)); exact (IH G Hcl Hinh Hwf).
  - intros i phi _ IH G Hcl Hinh Hwf; apply (proj2 (in_PH_W2_succ i)); exact (IH G Hcl Hinh Hwf).
  - intros i phi psi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_and_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj1 (proj2 (in_PH_W2_and_or (S i)) _ _ _ (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2))).
  - intros i phi psi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_or_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj2 (proj2 (in_PH_W2_and_or (S i)) _ _ _ (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2))).
  - intros i phi psi _ IH1 _ IH2 G Hcl Hinh Hwf.
    destruct (wf_fm_imp_inv _ _ _ Hwf) as [Hw1 Hw2].
    exact (proj2 (in_PH_W2_imp (S i) _ _ _) (IH1 G Hcl Hinh Hw1) (IH2 G Hcl Hinh Hw2)).
  - intros i sigma tau s phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_PiP_W2_sharp_forall i G sigma tau s _ Hcl Hinh Hs Hisig Htau Hts Hih) as Hsh.
      eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hsh].
      intros ws _; cbv beta; unfold FmBForallSub; cbn [sat_fm eval_tm scons]; split; intros Hall v Hwv Hsub.
      * rewrite eval_tm_shift in Hsub; apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hsub).
      * assert (Hsub' : sem_sub sigma v tau (eval_tm (scons v (decode_bits_env G ws)) (tm_shift s)) = true)
          by (rewrite eval_tm_shift; exact Hsub).
        apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hsub').
    + eapply (proj2 (in_PH_W2_ext (S i))); [| exact (proj2 (in_PH_W2_const (S i) (length G) true))].
      intros ws _; cbv beta; unfold FmBForallSub; cbn [sat_fm]; split; [intros _ v Hwv; apply wf_val_implies_inhabited in Hwv; congruence | intros _; exact I].
  - intros i sigma tau s phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ Hwf) as [Hs [Htau [Hts Hwphi]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_PiP_W2_sharp_exists i G sigma tau s _ Hcl Hinh Hs Hisig Htau Hts Hih) as Hsh.
      eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hsh].
      intros ws _; cbv beta; unfold FmBExistsSub; cbn [sat_fm eval_tm scons]; split; intros [v [Hwv [Hsub Hpv]]].
      * exists v; split; [exact Hwv | split; [rewrite eval_tm_shift; exact Hsub | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
      * exists v; split; [exact Hwv | rewrite eval_tm_shift in Hsub; split; [exact Hsub | apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv); exact Hpv]].
    + eapply (proj2 (in_PH_W2_ext (S i))); [| exact (proj2 (in_PH_W2_const (S i) (length G) false))].
      intros ws _; cbv beta; unfold FmBExistsSub; cbn [sat_fm]; split; [contradiction | intros [v [Hwv _]]; apply wf_val_implies_inhabited in Hwv; congruence].
  - intros i sigma t phi _ IH G Hcl Hinh Hwf.
    destruct (wf_fm_BForallPrec_inv _ _ _ _ Hwf) as [tau [Hs [Htau [Htt Hwphi]]]].
    destruct (is_inhabited sigma) eqn:Hisig.
    + pose proof (IH (sigma :: G) (andb_true_intro (conj Hs Hcl)) (andb_true_intro (conj Hisig Hinh)) Hwphi) as Hih.
      pose proof (in_PiP_W2_prec_forall i G sigma tau t _ Hcl Hinh Hs Hisig Htau Htt Hih) as Hpr.
      eapply (proj2 (in_PH_W2_ext (S i))); [| exact Hpr].
      intros ws _; cbv beta; unfold FmBForallPrec; cbn [sat_fm]; split; intros Hall v Hwv Hle.
      * rewrite sat_Prec_iff_le in Hle; cbn [eval_tm scons] in Hle; rewrite eval_tm_shift in Hle;
          apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hle).
      * assert (Hprec : sat_fm (scons v (decode_bits_env G ws)) (FmPrec (TmVar 0) (tm_shift t)))
          by (rewrite sat_Prec_iff_le; cbn [eval_tm scons]; rewrite eval_tm_shift; exact Hle).
        apply (sat_fm_decode_bits_env_cons_enc G sigma phi v ws Hs Hisig Hwphi Hwv), (Hall v Hwv Hprec).
    + eapply (proj2 (in_PH_W2_ext (S i))); [| exact (proj2 (in_PH_W2_const (S i) (length G) true))].
      intros ws _; cbv beta; unfold FmBForallPrec; cbn [sat_fm]; split; [intros _ v Hwv; apply wf_val_implies_inhabited in Hwv; congruence | intros _; exact I].
Qed.

(** *** Theorem 7.3 ([\mathsf{thm:ph-characterization}]):
    Exact Descriptive Characterization of the Polynomial Hierarchy over Positive Inductive Types *)
Theorem thm_7_3_ph_characterization : forall (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop),
  forallb is_closed sigmas = true ->
  forallb is_inhabited sigmas = true ->
  (* [\Sigma]-Hierarchy: (a) <=> (b) and (b) <=> (c) *)
  ((in_SigmaP i sigmas R <->
    exists phi : fm,
      is_HatSigmaPrec i phi /\
      wf_fm sigmas phi /\
      forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) /\
   ((exists phi : fm,
       is_HatSigmaPrec i phi /\
       wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) <->
    (exists phi : fm,
       is_SigmaPrec i phi /\
       wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)))) /\
  (* [\Pi]-Hierarchy: (a) <=> (b) and (b) <=> (c) *)
  ((in_PiP i sigmas R <->
    exists phi : fm,
      is_HatPiPrec i phi /\
      wf_fm sigmas phi /\
      forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) /\
   ((exists phi : fm,
       is_HatPiPrec i phi /\
       wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) <->
    (exists phi : fm,
       is_PiPrec i phi /\
       wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)))).
Proof.
  intros i sigmas R Hcl Hinh.
  assert (Hctx : wf_ctx sigmas = true).
  { clear -Hcl; induction sigmas as [|s ss IH]; simpl in *; [reflexivity |].
    apply andb_true_iff in Hcl as [Hs Hss]; unfold wf_ctx in *; simpl; rewrite Hs; exact (IH Hss). }
  set (k := length sigmas).
  set (enc_vars := map (fun j => enc_ap (nth j sigmas TyOne) (TmVar j)) (seq 0 k)).
  assert (Henc_vars : length enc_vars = k /\ Forall (fun t => has_type sigmas t TyW2) enc_vars).
  { unfold enc_vars; split; [rewrite map_length, seq_length; reflexivity |].
    rewrite Forall_forall; intros t Hin; rewrite in_map_iff in Hin; destruct Hin as [j [<- Hj]]; apply in_seq in Hj.
    apply has_type_enc_ap; [rewrite forallb_forall in Hcl; apply Hcl, nth_In; lia |].
    apply T_Var; [exact Hctx |].
    destruct (nth_error sigmas j) as [s'|] eqn:Es'; [| apply nth_error_None in Es'; lia].
    rewrite (nth_error_nth sigmas j TyOne Es'); reflexivity. }
  assert (Henc_vars_ev : forall eta,
    wf_env sigmas eta ->
    map (fun t => val_to_bits (eval_tm eta t)) enc_vars = encode_env_bits sigmas eta).
  { intros eta Heta; unfold enc_vars, encode_env_bits; fold k; rewrite map_map.
    apply map_ext_in; intros j Hj; apply in_seq in Hj.
    set (sj := nth j sigmas TyOne).
    assert (Hcsj : is_closed sj = true) by (rewrite forallb_forall in Hcl; apply Hcl, nth_In; lia).
    assert (Hvj : has_type sigmas (TmVar j) sj).
    { apply T_Var; [exact Hctx |].
      destruct (nth_error sigmas j) as [s'|] eqn:Es'; [| apply nth_error_None in Es'; lia].
      unfold sj; rewrite (nth_error_nth sigmas j TyOne Es'); reflexivity. }
    rewrite (eval_enc_ap_eq sigmas sj (TmVar j) eta Hcsj Hvj Heta); reflexivity. }
  assert (HS_ab : in_SigmaP i sigmas R ->
    exists phi : fm, is_HatSigmaPrec i phi /\ wf_fm sigmas phi /\
      forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)).
  { intros [P [HP HR]].
    destruct (proj1 (in_PH_W2_to_HatPH i) k P HP sigmas enc_vars Hctx (proj1 Henc_vars) (proj2 Henc_vars))
      as [phi [Hhat [Hwf Hsat]]].
    exists phi; split; [exact Hhat | split; [exact Hwf |]].
    intros eta Heta; rewrite (HR eta Heta), <- (Henc_vars_ev eta Heta), (Hsat eta Heta).
    symmetry; apply (proj1 sat_cl_iff_sat_PH i phi (proj1 is_HatPH_in_PH i phi Hhat) sigmas eta Hwf Heta). }
  assert (HS_bc :
    (exists phi : fm, is_HatSigmaPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) ->
    (exists phi : fm, is_SigmaPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi))).
  { intros [phi [Hhat [Hwf Hsat]]]; exists phi; exact (conj (proj1 is_HatPH_in_PH i phi Hhat) (conj Hwf Hsat)). }
  assert (HS_ca :
    (exists phi : fm, is_SigmaPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) ->
    in_SigmaP i sigmas R).
  { intros [phi [Hsig [Hwf Hsat]]].
    exists (fun ws => sat_fm (decode_bits_env sigmas ws) phi).
    split; [exact (proj1 PH_to_in_PH_W2 i phi Hsig sigmas Hcl Hinh Hwf) |].
    intros eta Heta; rewrite (Hsat eta Heta), (proj1 sat_cl_iff_sat_PH i phi Hsig sigmas eta Hwf Heta).
    apply (sat_fm_ext_on_ctx sigmas phi eta (decode_bits_env sigmas (encode_env_bits sigmas eta)) Hwf).
    intros j Hj; symmetry; apply decode_encode_env_agree; assumption. }
  assert (HP_ab : in_PiP i sigmas R ->
    exists phi : fm, is_HatPiPrec i phi /\ wf_fm sigmas phi /\
      forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)).
  { intros [P [HP HR]].
    destruct (proj2 (in_PH_W2_to_HatPH i) k P HP sigmas enc_vars Hctx (proj1 Henc_vars) (proj2 Henc_vars))
      as [phi [Hhat [Hwf Hsat]]].
    exists phi; split; [exact Hhat | split; [exact Hwf |]].
    intros eta Heta; rewrite (HR eta Heta), <- (Henc_vars_ev eta Heta), (Hsat eta Heta).
    symmetry; apply (proj2 sat_cl_iff_sat_PH i phi (proj2 is_HatPH_in_PH i phi Hhat) sigmas eta Hwf Heta). }
  assert (HP_bc :
    (exists phi : fm, is_HatPiPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) ->
    (exists phi : fm, is_PiPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi))).
  { intros [phi [Hhat [Hwf Hsat]]]; exists phi; exact (conj (proj2 is_HatPH_in_PH i phi Hhat) (conj Hwf Hsat)). }
  assert (HP_ca :
    (exists phi : fm, is_PiPrec i phi /\ wf_fm sigmas phi /\
       forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) ->
    in_PiP i sigmas R).
  { intros [phi [Hpi [Hwf Hsat]]].
    exists (fun ws => sat_fm (decode_bits_env sigmas ws) phi).
    split; [exact (proj2 PH_to_in_PH_W2 i phi Hpi sigmas Hcl Hinh Hwf) |].
    intros eta Heta; rewrite (Hsat eta Heta), (proj2 sat_cl_iff_sat_PH i phi Hpi sigmas eta Hwf Heta).
    apply (sat_fm_ext_on_ctx sigmas phi eta (decode_bits_env sigmas (encode_env_bits sigmas eta)) Hwf).
    intros j Hj; symmetry; apply decode_encode_env_agree; assumption. }
  split; (split; [split; auto | split; auto]).
Qed.

Corollary thm_7_3_cobham_completeness : forall (i : nat) (sigmas : list ty) (R : (nat -> val) -> Prop),
  forallb is_closed sigmas = true ->
  forallb is_inhabited sigmas = true ->
  (in_Cobham_SigmaP i sigmas R ->
   exists phi : fm,
     is_HatSigmaPrec i phi /\
     wf_fm sigmas phi /\
     forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)) /\
  (in_Cobham_PiP i sigmas R ->
   exists phi : fm,
     is_HatPiPrec i phi /\
     wf_fm sigmas phi /\
     forall eta, wf_env sigmas eta -> (R eta <-> sat_cl eta phi)).
Proof.
  intros i sigmas R Hcl Hinh; destruct (thm_7_3_ph_characterization i sigmas R Hcl Hinh) as [[HS _] [HP _]]; split.
  - intros [P [HPc HR]]; apply HS; exists P; split; [apply (proj1 (in_Cobham_PH_W2_implies_PH_W2 i)); exact HPc | exact HR].
  - intros [P [HPc HR]]; apply HP; exists P; split; [apply (proj2 (in_Cobham_PH_W2_implies_PH_W2 i)); exact HPc | exact HR].
Qed.


