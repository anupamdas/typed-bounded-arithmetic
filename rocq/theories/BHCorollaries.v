(** * BHCorollaries: Section 7.4: Corollary 7.11 (transfer form) and Remark 7.12. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory
  ExamplesFP SerializationFP FPCompleteness PropReflection Delta0Decidability
  Witnessing ConservativityPV.
From MuPV Require Export BHConservativity.

(* ========================================================================= *)
(** *** Corollary 7.11: Transfer of Witnessing, Relative Conservativity and
        Non-Collapse along Theorems 6.1(a) and 7.10(a)

    The manuscript obtains Corollary 7.11 by combining Theorem 7.10 with deep
    external results of single-sorted bounded arithmetic (Buss's witnessing
    theorems, the Buss-Krajicek [\mathsf{PLS}] characterisation, and the
    Krajicek-Pudlak-Takeuti collapse theorem).  Those external theorems are
    not mechanised here.  What is mechanised is the transfer step itself: each
    single-sorted statement, taken as an explicit hypothesis (never as an
    axiom), yields its multi-sorted counterpart for [(-)^\circ]-images, and
    the collapse statements are equivalent on both sides.                    *)
(* ========================================================================= *)

(** The hierarchy [\mu\mathsf{PV} \subseteq \mu S^1_2 \subseteq \mu T^1_2 \subseteq \mu S^2_2 \subseteq \cdots]. *)
Theorem cor_7_11_c_hierarchy_chain : forall i G phi,
  (muPV_prv G phi -> muSi2_prv 1 G phi) /\
  (muSi2_prv (S i) G phi -> muTi2_prv (S i) G phi) /\
  (muTi2_prv (S i) G phi -> muSi2_prv (S (S i)) G phi).
Proof.
  intros i G phi; split; [| split].
  - apply hilbert_ax_mono; intros G0 psi H; apply Ax_Si2_Base; exact H.
  - apply muSi2_to_muTi2.
  - apply muTi2_to_muSi2_succ.
Qed.

(** Corollary 7.11(a), transfer form: any conservativity of [S^{i+1}_2(\mathsf{PV})] over
    [\mathsf{PV}_1] for a class [C] of sentences (e.g. Buss's [\forall\Sigma^b_1]-conservativity
    for [i = 0]) transfers to conservativity of [\mu S^{i+1}_2] over [\mu\mathsf{PV}] on
    [(-)^\circ]-images of [C]. *)
Theorem cor_7_11_a_conservativity_transfer : forall i (C : pv1_fm -> Prop),
  (forall Phi, wf_pv1_fm 0 Phi -> C Phi -> si2_pv_prv (S i) 0 Phi -> pv1_prv 0 Phi) ->
  forall Phi, wf_pv1_fm 0 Phi -> C Phi ->
    muSi2_prv (S i) [] (pv1_fm_to_fm Phi) -> muPV_prv [] (pv1_fm_to_fm Phi).
Proof.
  intros i C Hcons Phi Hwf HC Hmu.
  apply (proj1 (thm_6_1_a_pv1_conservativity 0 Phi Hwf)).
  apply Hcons; [exact Hwf | exact HC |].
  exact (proj2 (thm_7_10_a_si2_conservativity i 0 Phi Hwf) Hmu).
Qed.

(** Corollary 7.11(b), transfer form: conservativity of [S^{i+2}_2(\mathsf{PV})] over
    [T^{i+1}_2(\mathsf{PV})] for a class [C] (Buss: [\forall\Sigma^b_{i+2}]) transfers to
    [\mu S^{i+2}_2] over [\mu T^{i+1}_2] on [(-)^\circ]-images of [C]. *)
Theorem cor_7_11_b_conservativity_transfer : forall i (C : pv1_fm -> Prop),
  (forall Phi, wf_pv1_fm 0 Phi -> C Phi -> si2_pv_prv (S (S i)) 0 Phi -> ti2_pv_prv (S i) 0 Phi) ->
  forall Phi, wf_pv1_fm 0 Phi -> C Phi ->
    muSi2_prv (S (S i)) [] (pv1_fm_to_fm Phi) -> muTi2_prv (S i) [] (pv1_fm_to_fm Phi).
Proof.
  intros i C Hcons Phi Hwf HC Hmu.
  apply (proj1 (thm_7_10_a_ti2_conservativity (S i) 0 Phi Hwf)).
  apply Hcons; [exact Hwf | exact HC |].
  exact (proj2 (thm_7_10_a_si2_conservativity (S i) 0 Phi Hwf) Hmu).
Qed.

(** Corollary 7.11(c), transfer form: a collapse of the multi-sorted hierarchy on
    [(-)^\circ]-images of single-sorted sentences is equivalent to the corresponding collapse
    of the single-sorted hierarchy (which implies the collapse of [\mathsf{PH}] by
    Krajicek-Pudlak-Takeuti; that implication is not mechanised). *)
Theorem cor_7_11_c_collapse_transfer_pv : 
  (forall Phi, wf_pv1_fm 0 Phi -> muSi2_prv 1 [] (pv1_fm_to_fm Phi) -> muPV_prv [] (pv1_fm_to_fm Phi)) <->
  (forall Phi, wf_pv1_fm 0 Phi -> si2_pv_prv 1 0 Phi -> pv1_prv 0 Phi).
Proof.
  split; intros H Phi Hwf Hprv.
  - apply (proj2 (thm_6_1_a_pv1_conservativity 0 Phi Hwf)), H; [exact Hwf |].
    exact (proj1 (thm_7_10_a_si2_conservativity 0 0 Phi Hwf) Hprv).
  - apply (proj1 (thm_6_1_a_pv1_conservativity 0 Phi Hwf)), H; [exact Hwf |].
    exact (proj2 (thm_7_10_a_si2_conservativity 0 0 Phi Hwf) Hprv).
Qed.

Theorem cor_7_11_c_collapse_transfer : forall i,
  (forall Phi, wf_pv1_fm 0 Phi ->
     muSi2_prv (S (S i)) [] (pv1_fm_to_fm Phi) -> muTi2_prv (S i) [] (pv1_fm_to_fm Phi)) <->
  (forall Phi, wf_pv1_fm 0 Phi -> si2_pv_prv (S (S i)) 0 Phi -> ti2_pv_prv (S i) 0 Phi).
Proof.
  intros i; split; intros H Phi Hwf Hprv.
  - apply (proj2 (thm_7_10_a_ti2_conservativity (S i) 0 Phi Hwf)), H; [exact Hwf |].
    exact (proj1 (thm_7_10_a_si2_conservativity (S i) 0 Phi Hwf) Hprv).
  - apply (proj1 (thm_7_10_a_ti2_conservativity (S i) 0 Phi Hwf)), H; [exact Hwf |].
    exact (proj2 (thm_7_10_a_si2_conservativity (S i) 0 Phi Hwf) Hprv).
Qed.

(* ========================================================================= *)
(** *** Remark 7.12: Intuitionistic Counterparts [\mu IS^i_2] and [\mu IT^i_2]

    Positive prenex classes [\Sigma^{\prec,+}_i] / [\Pi^{\prec,+}_i]: built from
    [\Delta^{\sqsubset}_0] by [\land], [\lor], sharp quantifiers and [i] alternating
    positive [\preceq]-quantifiers (no implications).  The intuitionistic theories
    restrict [\mathsf{PIND}] (resp. dyadic [\mathsf{IND}]) to these formulas over
    intuitionistic [\mu\mathsf{IPV}].  We mechanise the definitions and their
    inclusion in the classical theories; the mutual interpretability with
    Cook-Urquhart's [\mathsf{IPV}]/[IS^1_2] and Harnik's hierarchy is external
    and not mechanised.                                                       *)
(* ========================================================================= *)

Inductive is_SigmaPrecPos : nat -> fm -> Prop :=
| SPP_Zero : forall phi, is_Delta0 phi -> is_SigmaPrecPos 0 phi
| SPP_FromPrevSigma : forall i phi, is_SigmaPrecPos i phi -> is_SigmaPrecPos (S i) phi
| SPP_FromPrevPi : forall i phi, is_PiPrecPos i phi -> is_SigmaPrecPos (S i) phi
| SPP_And : forall i phi psi,
    is_SigmaPrecPos (S i) phi -> is_SigmaPrecPos (S i) psi -> is_SigmaPrecPos (S i) (FmAnd phi psi)
| SPP_Or : forall i phi psi,
    is_SigmaPrecPos (S i) phi -> is_SigmaPrecPos (S i) psi -> is_SigmaPrecPos (S i) (FmOr phi psi)
| SPP_BForallSub : forall i sigma tau s phi,
    is_SigmaPrecPos (S i) phi -> is_SigmaPrecPos (S i) (FmBForallSub sigma tau s phi)
| SPP_BExistsSub : forall i sigma tau s phi,
    is_SigmaPrecPos (S i) phi -> is_SigmaPrecPos (S i) (FmBExistsSub sigma tau s phi)
| SPP_BExistsPrec : forall i sigma t phi,
    is_SigmaPrecPos (S i) phi -> is_SigmaPrecPos (S i) (FmBExistsPrec sigma t phi)
with is_PiPrecPos : nat -> fm -> Prop :=
| PPP_Zero : forall phi, is_Delta0 phi -> is_PiPrecPos 0 phi
| PPP_FromPrevSigma : forall i phi, is_SigmaPrecPos i phi -> is_PiPrecPos (S i) phi
| PPP_FromPrevPi : forall i phi, is_PiPrecPos i phi -> is_PiPrecPos (S i) phi
| PPP_And : forall i phi psi,
    is_PiPrecPos (S i) phi -> is_PiPrecPos (S i) psi -> is_PiPrecPos (S i) (FmAnd phi psi)
| PPP_Or : forall i phi psi,
    is_PiPrecPos (S i) phi -> is_PiPrecPos (S i) psi -> is_PiPrecPos (S i) (FmOr phi psi)
| PPP_BForallSub : forall i sigma tau s phi,
    is_PiPrecPos (S i) phi -> is_PiPrecPos (S i) (FmBForallSub sigma tau s phi)
| PPP_BExistsSub : forall i sigma tau s phi,
    is_PiPrecPos (S i) phi -> is_PiPrecPos (S i) (FmBExistsSub sigma tau s phi)
| PPP_BForallPrec : forall i sigma t phi,
    is_PiPrecPos (S i) phi -> is_PiPrecPos (S i) (FmBForallPrec sigma t phi).

Scheme is_SigmaPrecPos_mut := Induction for is_SigmaPrecPos Sort Prop
  with is_PiPrecPos_mut := Induction for is_PiPrecPos Sort Prop.
Combined Scheme is_PHPos_comb from is_SigmaPrecPos_mut, is_PiPrecPos_mut.

Lemma PHPos_in_PH :
  (forall i phi, is_SigmaPrecPos i phi -> is_SigmaPrec i phi) /\
  (forall i phi, is_PiPrecPos i phi -> is_PiPrec i phi).
Proof.
  apply is_PHPos_comb; intros.
  - apply SP_Zero; assumption.
  - apply SP_FromPrevSigma; assumption.
  - apply SP_FromPrevPi; assumption.
  - apply SP_And; assumption.
  - apply SP_Or; assumption.
  - apply SP_BForallSub; assumption.
  - apply SP_BExistsSub; assumption.
  - apply SP_BExistsPrec; assumption.
  - apply PP_Zero; assumption.
  - apply PP_FromPrevSigma; assumption.
  - apply PP_FromPrevPi; assumption.
  - apply PP_And; assumption.
  - apply PP_Or; assumption.
  - apply PP_BForallSub; assumption.
  - apply PP_BExistsSub; assumption.
  - apply PP_BForallPrec; assumption.
Qed.

Inductive muISi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_ISi2_Base : forall G phi,
    muPV_axiom Intuitionistic G phi -> muISi2_axiom i G phi
| Ax_ISi2_Ind : forall G w phi,
    has_type G w TyW2 -> wf_fm (TyW2 :: G) phi -> is_SigmaPrecPos i phi ->
    muISi2_axiom i G (PIND_fm phi w).

Definition muISi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Intuitionistic (muISi2_axiom i).

Inductive muITi2_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_ITi2_Base : forall G phi,
    muPV_axiom Intuitionistic G phi -> muITi2_axiom i G phi
| Ax_ITi2_Ind : forall G w phi,
    has_type G w TyW2 -> wf_fm (TyW2 :: G) phi -> is_SigmaPrecPos i phi ->
    muITi2_axiom i G (DyadicInd_fm phi w).

Definition muITi2_prv (i : nat) : ctx -> fm -> Prop :=
  hilbert_prv Intuitionistic (muITi2_axiom i).

Lemma muIPV_axiom_to_muPV_prv : forall G phi,
  muPV_axiom Intuitionistic G phi -> muPV_prv G phi.
Proof.
  intros G phi H; apply muIPV_to_muPV; unfold muIPV_prv; apply H_Ax; exact H.
Qed.

(** Remark 7.12: [\mu IS^i_2 \subseteq \mu S^i_2] (for [i \ge 1]) and [\mu IT^i_2 \subseteq \mu T^i_2]. *)
Theorem rem_7_12_muISi2_in_muSi2 : forall i G phi,
  muISi2_prv (S i) G phi -> muSi2_prv (S i) G phi.
Proof.
  intros i G phi H.
  destruct (thm_7_6_muSi2_equivalences i G phi) as [_ [_ [_ [HP _]]]].
  apply (proj2 HP); unfold muSi2_PIND_prv.
  pose proof (hilbert_mode_mono (muISi2_axiom (S i)) (muISi2_axiom (S i)) G phi Classical (fun _ _ h => h) H) as Hc.
  clear H HP; revert G phi Hc; apply cl_hilbert_transfer.
  intros G0 psi [G1 chi Hbase | G1 w chi Hw Hwchi Hpos].
  - apply (hilbert_ax_mono Classical (muPV_axiom Classical)); [intros G2 p Hp; apply Ax_PIND_Base; exact Hp |].
    exact (muIPV_axiom_to_muPV_prv G1 chi Hbase).
  - apply H_Ax, Ax_PIND_Ind; [exact Hw | exact Hwchi | exact (proj1 PHPos_in_PH _ _ Hpos)].
Qed.

Theorem rem_7_12_muITi2_in_muTi2 : forall i G phi,
  muITi2_prv i G phi -> muTi2_prv i G phi.
Proof.
  intros i G phi H; unfold muTi2_prv.
  pose proof (hilbert_mode_mono (muITi2_axiom i) (muITi2_axiom i) G phi Classical (fun _ _ h => h) H) as Hc.
  clear H; revert G phi Hc; apply cl_hilbert_transfer.
  intros G0 psi [G1 chi Hbase | G1 w chi Hw Hwchi Hpos].
  - apply (hilbert_ax_mono Classical (muPV_axiom Classical)); [intros G2 p Hp; apply Ax_Ti2_Base; exact Hp |].
    exact (muIPV_axiom_to_muPV_prv G1 chi Hbase).
  - apply H_Ax, Ax_Ti2_Ind; [exact Hw | exact Hwchi | exact (proj1 PHPos_in_PH _ _ Hpos)].
Qed.

(** [\mu\mathsf{IPV} \subseteq \mu IS^i_2] and [\mu\mathsf{IPV} \subseteq \mu IT^i_2]. *)
Theorem rem_7_12_muIPV_in_muISi2_muITi2 : forall i G phi,
  muIPV_prv G phi -> muISi2_prv i G phi /\ muITi2_prv i G phi.
Proof.
  intros i G phi H; split; (eapply hilbert_ax_mono; [| exact H]); intros G0 psi Hp;
    [apply Ax_ISi2_Base | apply Ax_ITi2_Base]; exact Hp.
Qed.
