(** * Witnessing: Section 5.2 — \Pi^{\sqsubset}_2-Conservativity and Polynomial-Time Witnessing

    This module mechanises Section 5.2 (Theorem 5.3) of the manuscript:
    - Multi-variable universal/existential blocks ([forall_close], [exists_close],
      [forall_list], [exists_list]) and tuple packing into products ([prod_ty],
      [pack_terms], [unpack_terms], [pack_fm]);
    - Theorem 5.3(a): \Pi^{\sqsubset}_2-conservativity of classical [\mu\mathsf{PV}]
      over intuitionistic [\mu\mathsf{IPV}], proved constructively via the
      Goedel--Gentzen negative translation and Dragalin/Friedman's A-translation;
    - Theorem 5.3(b): Explicit polynomial-time term witnessing in [\mu\mathsf{IPV}],
      proved constructively via uninhabited-sort elimination ([emp_tm]),
      cut-elimination in a first-order Tait sequent calculus over
      [\mu\mathsf{IPV}]-provable literal clauses, Herbrand disjunction extraction,
      and cascaded boolean selection ([TmIfB]). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.

From MuPV Require Import Types Terms Semantics Formulas ProofSystems.
From MuPV Require Import BasicTheory ExamplesFP PropReflection Delta0Decidability.

(* ========================================================================= *)
(** ** Part 1: Multi-Sort Quantifier Blocks and Product Tuple Packing        *)
(* ========================================================================= *)

Fixpoint exists_close (betas : list ty) (psi : fm) : fm :=
  match betas with
  | [] => psi
  | beta :: rest => exists_close rest (FmExists beta psi)
  end.

Fixpoint forall_close (alphas : list ty) (psi : fm) : fm :=
  match alphas with
  | [] => psi
  | alpha :: rest => forall_close rest (FmForall alpha psi)
  end.

Fixpoint exists_list (betas : list ty) (psi : fm) : fm :=
  match betas with
  | [] => psi
  | beta :: rest => FmExists beta (exists_list rest psi)
  end.

Fixpoint forall_list (alphas : list ty) (psi : fm) : fm :=
  match alphas with
  | [] => psi
  | alpha :: rest => FmForall alpha (forall_list rest psi)
  end.

Lemma exists_close_app : forall b1 b2 psi,
  exists_close (b1 ++ b2) psi = exists_close b2 (exists_close b1 psi).
Proof.
  induction b1 as [|b rest IH]; intros b2 psi; simpl; [reflexivity | apply IH].
Qed.

Lemma forall_close_app : forall a1 a2 psi,
  forall_close (a1 ++ a2) psi = forall_close a2 (forall_close a1 psi).
Proof.
  induction a1 as [|a rest IH]; intros a2 psi; simpl; [reflexivity | apply IH].
Qed.

Lemma exists_list_eq_close_rev : forall betas psi,
  exists_list betas psi = exists_close (rev betas) psi.
Proof.
  induction betas as [|b rest IH]; intros psi; simpl; [reflexivity |].
  rewrite exists_close_app; simpl; rewrite IH; reflexivity.
Qed.

Lemma forall_list_eq_close_rev : forall alphas psi,
  forall_list alphas psi = forall_close (rev alphas) psi.
Proof.
  induction alphas as [|a rest IH]; intros psi; simpl; [reflexivity |].
  rewrite forall_close_app; simpl; rewrite IH; reflexivity.
Qed.

Lemma wf_ctx_app_iff : forall G1 G2,
  wf_ctx (G1 ++ G2) = (wf_ctx G1 && wf_ctx G2)%bool.
Proof.
  intros G1 G2; unfold wf_ctx; apply forallb_app.
Qed.

Lemma wf_ctx_rev : forall G,
  wf_ctx (rev G) = wf_ctx G.
Proof.
  induction G as [|a rest IH]; simpl; [reflexivity |].
  rewrite wf_ctx_app_iff, IH; unfold wf_ctx; simpl.
  rewrite Bool.andb_true_r, Bool.andb_comm; reflexivity.
Qed.

Lemma forallb_inh_app : forall G1 G2,
  forallb is_inhabited (G1 ++ G2) = (forallb is_inhabited G1 && forallb is_inhabited G2)%bool.
Proof.
  intros G1 G2; apply forallb_app.
Qed.

Lemma forallb_inh_rev : forall G,
  forallb is_inhabited (rev G) = forallb is_inhabited G.
Proof.
  induction G as [|a rest IH]; simpl; [reflexivity |].
  rewrite forallb_inh_app, IH; simpl.
  rewrite Bool.andb_true_r, Bool.andb_comm; reflexivity.
Qed.

Lemma wf_fm_exists_close : forall betas G psi,
  wf_ctx betas = true ->
  wf_fm (betas ++ G) psi ->
  wf_fm G (exists_close betas psi).
Proof.
  induction betas as [|b rest IH]; intros G psi Hb Hwf; simpl; [exact Hwf |].
  unfold wf_ctx in Hb; simpl in Hb; apply andb_true_iff in Hb as [Hcb Hrest].
  apply IH; [exact Hrest | apply WF_Exists; [exact Hcb | exact Hwf]].
Qed.

Lemma wf_fm_exists_close_inv : forall betas G psi,
  wf_fm G (exists_close betas psi) ->
  wf_ctx betas = true /\ wf_fm (betas ++ G) psi.
Proof.
  induction betas as [|b rest IH]; intros G psi Hwf; simpl in *; [split; [reflexivity | exact Hwf] |].
  destruct (IH G (FmExists b psi) Hwf) as [Hrest HwEx].
  destruct (wf_fm_exists_inv _ _ _ HwEx) as [Hcb Hwpsi].
  split; [unfold wf_ctx in *; simpl; rewrite Hcb, Hrest; reflexivity | exact Hwpsi].
Qed.

Lemma wf_fm_forall_close : forall alphas G psi,
  wf_ctx alphas = true ->
  wf_fm (alphas ++ G) psi ->
  wf_fm G (forall_close alphas psi).
Proof.
  induction alphas as [|a rest IH]; intros G psi Ha Hwf; simpl; [exact Hwf |].
  unfold wf_ctx in Ha; simpl in Ha; apply andb_true_iff in Ha as [Hca Hrest].
  apply IH; [exact Hrest | apply WF_Forall; [exact Hca | exact Hwf]].
Qed.

Lemma wf_fm_forall_close_inv : forall alphas G psi,
  wf_fm G (forall_close alphas psi) ->
  wf_ctx alphas = true /\ wf_fm (alphas ++ G) psi.
Proof.
  induction alphas as [|a rest IH]; intros G psi Hwf; simpl in *; [split; [reflexivity | exact Hwf] |].
  destruct (IH G (FmForall a psi) Hwf) as [Hrest HwFa].
  destruct (wf_fm_forall_inv _ _ _ HwFa) as [Hca Hwpsi].
  split; [unfold wf_ctx in *; simpl; rewrite Hca, Hrest; reflexivity | exact Hwpsi].
Qed.

Lemma hilbert_forall_close_iff : forall m Ax alphas G psi,
  (forall G0 theta, Ax G0 theta -> wf_fm G0 theta) ->
  (hilbert_prv m Ax (alphas ++ G) psi <-> hilbert_prv m Ax G (forall_close alphas psi)).
Proof.
  intros m Ax alphas G psi HAx_wf; revert G psi.
  induction alphas as [|a rest IH]; intros G psi; simpl; [tauto |].
  split.
  - intro Hprv.
    pose proof (hilbert_wf m Ax _ _ HAx_wf Hprv) as Hwpsi.
    pose proof (wf_fm_wf_ctx _ _ Hwpsi) as Hctx.
    unfold wf_ctx in Hctx; simpl in Hctx; apply andb_true_iff in Hctx as [Hca _].
    apply IH.
    exact (hilbert_forall_intro m Ax HAx_wf (rest ++ G) a psi Hca Hprv).
  - intro Hprv.
    apply IH in Hprv.
    pose proof (hilbert_wf m Ax _ _ HAx_wf Hprv) as HwFa.
    destruct (wf_fm_forall_inv _ _ _ HwFa) as [Hca Hwpsi].
    pose proof (wf_fm_wf_ctx _ _ Hwpsi) as Hctx'.
    pose proof (H_Weak m Ax (rest ++ G) a (FmForall a psi) Hca Hprv) as Hwk.
    simpl in Hwk.
    assert (Hwbody : wf_fm (a :: a :: rest ++ G) (fm_ren (up_ren S) psi)).
    { apply (wf_fm_ren (a :: rest ++ G) (a :: a :: rest ++ G) (up_ren S) psi Hwpsi);
        [apply wf_ctx_cons; auto | intros [|x] s Hnth; exact Hnth]. }
    pose proof (H_MP m Ax (a :: rest ++ G) _ _ Hwk
                  (H_ForallElim m Ax (a :: rest ++ G) a (fm_ren (up_ren S) psi) (TmVar 0)
                     Hwbody (T_Var (a :: rest ++ G) 0 a Hctx' eq_refl))) as Hinst.
    unfold fm_subst0 in Hinst; rewrite fm_subst_ren in Hinst.
    replace (fm_subst (fun x => scons (TmVar 0) TmVar (up_ren S x)) psi) with psi in Hinst; [exact Hinst |].
    transitivity (fm_subst TmVar psi);
      [symmetry; apply fm_subst_id | symmetry; apply fm_subst_ext; intros [|x]; reflexivity].
Qed.

Fixpoint prefix_sub_at (us : list tm) (tail : nat -> tm) (n : nat) : tm :=
  match us with
  | [] => tail n
  | u :: rest =>
      match n with
      | 0 => u
      | S n' => prefix_sub_at rest tail n'
      end
  end.

Definition prefix_sub (us : list tm) : nat -> tm :=
  prefix_sub_at us TmVar.

Lemma prefix_sub_at_ext : forall us t1 t2 n,
  (forall i, t1 i = t2 i) ->
  prefix_sub_at us t1 n = prefix_sub_at us t2 n.
Proof.
  induction us as [|u rest IH]; intros t1 t2 n Heq; simpl; [apply Heq |].
  destruct n as [|n']; [reflexivity | apply IH; exact Heq].
Qed.

Lemma prefix_sub_at_typing : forall betas G1 G2 us tail,
  Forall2 (fun u b => has_type G2 u b) us betas ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (tail x) a) ->
  forall x a, nth_error (betas ++ G1) x = Some a -> has_type G2 (prefix_sub_at us tail x) a.
Proof.
  intros betas G1 G2 us tail Hfa Htail.
  induction Hfa as [|u b us' betas' Hu _ IH]; intros x a Hnth; simpl in *.
  - apply Htail; exact Hnth.
  - destruct x as [|x']; simpl in *; [inversion Hnth; subst; exact Hu | apply IH; exact Hnth].
Qed.

Lemma prefix_sub_typing : forall betas G us,
  wf_ctx G = true ->
  Forall2 (fun u b => has_type G u b) us betas ->
  forall x a, nth_error (betas ++ G) x = Some a -> has_type G (prefix_sub us x) a.
Proof.
  intros betas G us Hctx Hfa.
  apply prefix_sub_at_typing; [exact Hfa |].
  intros x a Hnth; apply T_Var; [exact Hctx | exact Hnth].
Qed.

Lemma wf_fm_prefix_sub : forall betas G us psi,
  wf_ctx G = true ->
  Forall2 (fun u b => has_type G u b) us betas ->
  wf_fm (betas ++ G) psi ->
  wf_fm G (fm_subst (prefix_sub us) psi).
Proof.
  intros betas G us psi Hctx Hfa Hwf.
  apply (wf_fm_subst (betas ++ G) G (prefix_sub us) psi Hwf Hctx).
  apply prefix_sub_typing; auto.
Qed.

Lemma fm_subst_prefix_cons : forall u rest psi,
  fm_subst (prefix_sub (u :: rest)) psi =
  fm_subst0 u (fm_subst (up_tm (prefix_sub rest)) psi).
Proof.
  intros u rest psi; unfold fm_subst0; rewrite fm_subst_comp.
  apply fm_subst_ext; intros [|i]; simpl; [reflexivity |].
  change (tm_subst (scons u TmVar) (tm_shift (prefix_sub rest i)))
    with (tm_subst0 u (tm_shift (prefix_sub rest i))).
  symmetry; apply tm_subst0_shift.
Qed.

Lemma hilbert_exists_close_intro_imp : forall m Ax betas G us psi,
  (forall G0 theta, Ax G0 theta -> wf_fm G0 theta) ->
  wf_ctx G = true ->
  wf_ctx betas = true ->
  wf_fm (betas ++ G) psi ->
  Forall2 (fun u b => has_type G u b) us betas ->
  hilbert_prv m Ax G (FmImp (fm_subst (prefix_sub us) psi) (exists_close betas psi)).
Proof.
  intros m Ax betas G us psi HAx_wf Hctx Hb Hwf Hfa.
  revert psi Hb Hwf.
  induction Hfa as [|u b us' betas' Hu Hfa' IH]; intros psi Hb Hwf; simpl.
  - rewrite fm_subst_id; apply h_imp_id; exact Hwf.
  - unfold wf_ctx in Hb; simpl in Hb; apply andb_true_iff in Hb as [Hcb Hrest].
    rewrite fm_subst_prefix_cons.
    assert (HwEx : wf_fm (betas' ++ G) (FmExists b psi))
      by (apply WF_Exists; [exact Hcb | exact Hwf]).
    assert (Hwsub : wf_fm (b :: G) (fm_subst (up_tm (prefix_sub us')) psi)).
    { apply (wf_fm_subst (b :: betas' ++ G) (b :: G) (up_tm (prefix_sub us')) psi Hwf (wf_ctx_cons b G Hcb Hctx)).
      intros [|x] a Hnth; simpl in *.
      - inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
      - apply has_type_weaken; [exact Hcb | eapply prefix_sub_typing; eauto]. }
    pose proof (H_ExistsIntro m Ax G b (fm_subst (up_tm (prefix_sub us')) psi) u Hwsub Hu) as H1.
    change (FmExists b (fm_subst (up_tm (prefix_sub us')) psi))
      with (fm_subst (prefix_sub us') (FmExists b psi)) in H1.
    eapply (h_imp_trans m Ax HAx_wf); [exact H1 | exact (IH (FmExists b psi) Hrest HwEx)].
Qed.

Lemma hilbert_exists_close_intro : forall m Ax betas G us psi,
  (forall G0 theta, Ax G0 theta -> wf_fm G0 theta) ->
  wf_ctx G = true ->
  wf_ctx betas = true ->
  wf_fm (betas ++ G) psi ->
  Forall2 (fun u b => has_type G u b) us betas ->
  hilbert_prv m Ax G (fm_subst (prefix_sub us) psi) ->
  hilbert_prv m Ax G (exists_close betas psi).
Proof.
  intros m Ax betas G us psi HAx_wf Hctx Hb Hwf Hfa Hprv.
  eapply H_MP; [exact Hprv | eapply hilbert_exists_close_intro_imp; eauto].
Qed.

(** *** Packing a Sort Tuple into a Single Product Sort *)

Fixpoint prod_ty (betas : list ty) : ty :=
  match betas with
  | [] => TyOne
  | b :: rest => TyProd b (prod_ty rest)
  end.

Lemma is_closed_prod_ty : forall betas,
  wf_ctx betas = true ->
  is_closed (prod_ty betas) = true.
Proof.
  induction betas as [|b rest IH]; intro H; simpl; [reflexivity |].
  unfold wf_ctx in H; simpl in H; apply andb_true_iff in H as [Hb Hrest].
  unfold is_closed in *; simpl; rewrite Hb, (IH Hrest); reflexivity.
Qed.

Lemma is_inhabited_prod_ty : forall betas,
  is_inhabited (prod_ty betas) = forallb is_inhabited betas.
Proof.
  induction betas as [|b rest IH]; simpl; [reflexivity |].
  unfold is_inhabited in *; simpl; rewrite IH; reflexivity.
Qed.

Fixpoint pack_terms (us : list tm) : tm :=
  match us with
  | [] => TmUnit
  | u :: rest => TmPair u (pack_terms rest)
  end.

Fixpoint unpack_terms (betas : list ty) (p : tm) : list tm :=
  match betas with
  | [] => []
  | _ :: rest => TmFst p :: unpack_terms rest (TmSnd p)
  end.

Lemma has_type_pack_terms : forall G us betas,
  wf_ctx G = true ->
  Forall2 (fun u b => has_type G u b) us betas ->
  has_type G (pack_terms us) (prod_ty betas).
Proof.
  intros G us betas Hctx Hfa; induction Hfa as [|u b us' betas' Hu _ IH]; simpl.
  - apply T_Unit; exact Hctx.
  - apply T_Pair; [exact Hu | exact IH].
Qed.

Lemma has_type_unpack_terms : forall betas G p,
  wf_ctx betas = true ->
  has_type G p (prod_ty betas) ->
  Forall2 (fun u b => has_type G u b) (unpack_terms betas p) betas.
Proof.
  induction betas as [|b rest IH]; intros G p Hb Hp; simpl; [constructor |].
  unfold wf_ctx in Hb; simpl in Hb; apply andb_true_iff in Hb as [_ Hrest].
  constructor.
  - eapply T_Fst; exact Hp.
  - apply IH; [exact Hrest | eapply T_Snd; exact Hp].
Qed.

Lemma unpack_terms_subst : forall betas sub p,
  map (tm_subst sub) (unpack_terms betas p) = unpack_terms betas (tm_subst sub p).
Proof.
  induction betas as [|b rest IH]; intros sub p; simpl; [reflexivity |].
  f_equal; apply (IH sub (TmSnd p)).
Qed.

Lemma unpack_terms_ren : forall betas xi p,
  map (tm_ren xi) (unpack_terms betas p) = unpack_terms betas (tm_ren xi p).
Proof.
  induction betas as [|b rest IH]; intros xi p; simpl; [reflexivity |].
  f_equal; apply (IH xi (TmSnd p)).
Qed.

Lemma tm_subst_prefix_sub_at : forall us sub tail n,
  tm_subst sub (prefix_sub_at us tail n) =
  prefix_sub_at (map (tm_subst sub) us) (fun i => tm_subst sub (tail i)) n.
Proof.
  induction us as [|u rest IH]; intros sub tail n; simpl; [reflexivity |].
  destruct n as [|n']; simpl; [reflexivity | apply IH].
Qed.

Definition pack_fm (betas : list ty) (phi : fm) : fm :=
  fm_subst (prefix_sub_at (unpack_terms betas (TmVar 0)) (fun i => TmVar (S i))) phi.

Lemma wf_fm_pack_fm : forall betas G phi,
  wf_ctx betas = true ->
  wf_fm (betas ++ G) phi ->
  wf_fm (prod_ty betas :: G) (pack_fm betas phi).
Proof.
  intros betas G phi Hb Hwf.
  pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx_app.
  rewrite wf_ctx_app_iff, Hb in Hctx_app; simpl in Hctx_app.
  assert (Hctx' : wf_ctx (prod_ty betas :: G) = true)
    by (apply wf_ctx_cons; [apply is_closed_prod_ty; exact Hb | exact Hctx_app]).
  unfold pack_fm.
  apply (wf_fm_subst (betas ++ G) (prod_ty betas :: G) _ phi Hwf Hctx').
  apply prefix_sub_at_typing.
  - apply has_type_unpack_terms; [exact Hb | apply T_Var; [exact Hctx' | reflexivity]].
  - intros x a Hnth; apply T_Var; [exact Hctx' | exact Hnth].
Qed.

Lemma is_Delta0_pack_fm : forall betas phi,
  is_Delta0 phi ->
  is_Delta0 (pack_fm betas phi).
Proof.
  intros betas phi HD0; unfold pack_fm; apply is_Delta0_subst; exact HD0.
Qed.

Lemma fm_subst0_pack_fm : forall betas p phi,
  fm_subst0 p (pack_fm betas phi) = fm_subst (prefix_sub (unpack_terms betas p)) phi.
Proof.
  intros betas p phi; unfold pack_fm, fm_subst0; rewrite fm_subst_comp.
  apply fm_subst_ext; intro n.
  rewrite tm_subst_prefix_sub_at, unpack_terms_subst; reflexivity.
Qed.

Local Lemma unpack_pack_eq_ipv : forall G us betas,
  wf_ctx G = true ->
  Forall2 (fun u b => has_type G u b) us betas ->
  Forall2 (fun v_u b => muIPV_prv G (FmEq b (fst v_u) (snd v_u)))
          (combine (unpack_terms betas (pack_terms us)) us) betas.
Proof.
  intros G us betas Hctx Hfa.
  assert (Hgen : forall p,
    has_type G p (prod_ty betas) ->
    muIPV_prv G (FmEq (prod_ty betas) p (pack_terms us)) ->
    Forall2 (fun v_u b => muIPV_prv G (FmEq b (fst v_u) (snd v_u)))
            (combine (unpack_terms betas p) us) betas).
  { induction Hfa as [|u b us' betas' Hu Hfa' IH]; intros p Hp Heq; simpl; [constructor |].
    pose proof (has_type_pack_terms G us' betas' Hctx Hfa') as Hpack'.
    assert (Hpair : has_type G (TmPair u (pack_terms us')) (TyProd b (prod_ty betas')))
      by (apply T_Pair; [exact Hu | exact Hpack']).
    pose proof (prv_to_ipv G [] _ (Forall_nil _) Heq) as Heq_nd.
    constructor; simpl.
    - apply ipv_to_prv.
      assert (Hfst_f : has_type (TyProd b (prod_ty betas') :: G) (TmFst (TmVar 0)) b)
        by (eapply T_Fst; apply T_Var; [apply wf_ctx_cons; [eapply has_type_closed; exact Hp | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G [] (TyProd b (prod_ty betas')) b (TmFst (TmVar 0)) p (TmPair u (pack_terms us'))
                    Hfst_f Heq_nd) as Hc1;
        unfold tm_subst0 in Hc1; simpl in Hc1.
      assert (Hb1 : muIPV_nd G [] (FmEq b (TmFst (TmPair u (pack_terms us'))) u))
        by (apply ND_Ax; [constructor | exact (Ax_D2_Fst Intuitionistic G b (prod_ty betas') u (pack_terms us') Hu Hpack')]).
      eapply ipv_eq_trans; [exact Hc1 | exact Hb1].
    - apply (IH (TmSnd p)); [eapply T_Snd; exact Hp |].
      apply ipv_to_prv.
      assert (Hsnd_f : has_type (TyProd b (prod_ty betas') :: G) (TmSnd (TmVar 0)) (prod_ty betas'))
        by (eapply T_Snd; apply T_Var; [apply wf_ctx_cons; [eapply has_type_closed; exact Hp | exact Hctx] | reflexivity]).
      pose proof (ipv_eq_cong G [] (TyProd b (prod_ty betas')) (prod_ty betas') (TmSnd (TmVar 0)) p (TmPair u (pack_terms us'))
                    Hsnd_f Heq_nd) as Hc2;
        unfold tm_subst0 in Hc2; simpl in Hc2.
      assert (Hb2 : muIPV_nd G [] (FmEq (prod_ty betas') (TmSnd (TmPair u (pack_terms us'))) (pack_terms us')))
        by (apply ND_Ax; [constructor | exact (Ax_D2_Snd Intuitionistic G b (prod_ty betas') u (pack_terms us') Hu Hpack')]).
      eapply ipv_eq_trans; [exact Hc2 | exact Hb2]. }
  apply Hgen; [apply has_type_pack_terms; auto | apply H_EqRefl, has_type_pack_terms; auto].
Qed.

Local Lemma subst_prefix_eq_ipv : forall betas G_tail G vs us tail psi,
  wf_ctx G = true ->
  Forall2 (fun v b => has_type G v b) vs betas ->
  Forall2 (fun u b => has_type G u b) us betas ->
  Forall2 (fun v_u b => muIPV_prv G (FmEq b (fst v_u) (snd v_u))) (combine vs us) betas ->
  (forall x a, nth_error G_tail x = Some a -> has_type G (tail x) a) ->
  wf_fm (betas ++ G_tail) psi ->
  muIPV_prv G (FmImp (fm_subst (prefix_sub_at us tail) psi)
                     (fm_subst (prefix_sub_at vs tail) psi)).
Proof.
  induction betas as [|b rest IH]; intros G_tail G vs us tail psi Hctx Hfv Hfu Heqs Htail Hwf.
  - inversion Hfv; inversion Hfu; subst; simpl.
    apply h_imp_id.
    apply (wf_fm_subst G_tail G tail psi Hwf Hctx Htail).
  - inversion Hfv as [|v b0 vs' betas0 Hv Hfv']; subst.
    inversion Hfu as [|u b1 us' betas1 Hu Hfu']; subst.
    simpl in Heqs; inversion Heqs as [|vu b2 rest_vu betas2 Heq0 Heqs']; subst; simpl in Heq0.
    pose proof (has_type_closed _ _ _ Hu) as Hcb.
    set (tail_b := fun x => match x with 0 => TmVar 0 | S x' => tm_shift (tail x') end).
    assert (Hctx_b : wf_ctx (b :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Htail_b : forall x a, nth_error (b :: G_tail) x = Some a -> has_type (b :: G) (tail_b x) a).
    { intros [|x'] a Hnth; simpl in *.
      - inversion Hnth; subst; apply T_Var; [exact Hctx_b | reflexivity].
      - apply has_type_weaken; [exact Hcb | apply Htail; exact Hnth]. }
    assert (Hfv_b : Forall2 (fun w s => has_type (b :: G) w s) (map tm_shift vs') rest).
    { clear -Hcb Hfv'; induction Hfv'; simpl; constructor; [apply has_type_weaken; auto | auto]. }
    assert (Hfu_b : Forall2 (fun w s => has_type (b :: G) w s) (map tm_shift us') rest).
    { clear -Hcb Hfu'; induction Hfu'; simpl; constructor; [apply has_type_weaken; auto | auto]. }
    assert (Heqs_b : Forall2 (fun v_u s => muIPV_prv (b :: G) (FmEq s (fst v_u) (snd v_u)))
                             (combine (map tm_shift vs') (map tm_shift us')) rest).
    { clear -Hcb Heqs'; revert vs' us' Heqs'.
      induction rest as [|s rest' IHr]; intros [|v0 vs0] [|u0 us0] H; simpl in *;
        try solve [inversion H | constructor].
      apply Forall2_cons_iff in H as [Hhd Htl]; constructor; simpl.
      - exact (H_Weak Intuitionistic _ _ b _ Hcb Hhd).
      - apply IHr; exact Htl. }
    assert (Hpsi_swap : wf_fm (rest ++ b :: G_tail)
      (fm_ren (fun n => match n with 0 => length rest | S n' => if Nat.ltb n' (length rest) then n' else S n' end) psi)).
    { apply (wf_fm_ren (b :: rest ++ G_tail) (rest ++ b :: G_tail) _ psi Hwf).
      - pose proof (wf_fm_wf_ctx _ _ Hwf) as Hc0; unfold wf_ctx in Hc0; simpl in Hc0.
        apply andb_true_iff in Hc0 as [_ Hc0]; rewrite wf_ctx_app_iff in Hc0.
        apply andb_true_iff in Hc0 as [Hcrest HcGt].
        rewrite wf_ctx_app_iff, Hcrest; simpl; apply wf_ctx_cons; auto.
      - intros [|n'] a Hnth; simpl in *.
        + inversion Hnth; subst; rewrite nth_error_app2; [rewrite Nat.sub_diag; reflexivity | lia].
        + destruct (Nat.ltb n' (length rest)) eqn:Elt.
          * apply Nat.ltb_lt in Elt; rewrite nth_error_app1 in Hnth by exact Elt.
            rewrite nth_error_app1 by exact Elt; exact Hnth.
          * apply Nat.ltb_ge in Elt; rewrite nth_error_app2 in Hnth by exact Elt.
            rewrite nth_error_app2 by lia.
            replace (S n' - length rest) with (S (n' - length rest)) by lia; simpl; exact Hnth. }
    pose proof (IH (b :: G_tail) (b :: G) (map tm_shift vs') (map tm_shift us') tail_b _
                  Hctx_b Hfv_b Hfu_b Heqs_b Htail_b Hpsi_swap) as Hstep_b.
    assert (Hsub_u : forall x a, nth_error (b :: G) x = Some a -> has_type G (scons u TmVar x) a)
      by (intros [|x'] a Hnth; simpl in *; [inversion Hnth; subst; exact Hu | apply T_Var; auto]).
    pose proof (hilbert_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  (b :: G) G (scons u TmVar) _ Hstep_b Hctx Hsub_u) as Hstep_u.
    simpl fm_subst in Hstep_u.
    assert (Hlen_u : length us' = length rest) by (clear -Hfu'; induction Hfu'; simpl; auto).
    assert (Hlen_v : length vs' = length rest) by (clear -Hfv'; induction Hfv'; simpl; auto).
    assert (Hidx_sh : forall ws m,
      tm_subst (scons u TmVar) (prefix_sub_at (map tm_shift ws) tail_b
        (if Nat.ltb m (length ws) then m else S m)) =
      prefix_sub_at ws tail m).
    { clear; intros ws; induction ws as [|w ws' IHw]; intro m; simpl.
      - destruct m as [|m']; simpl; apply tm_subst0_shift.
      - destruct m as [|m']; simpl.
        + apply tm_subst0_shift.
        + change (S m' <? S (length ws')) with (m' <? length ws').
          pose proof (IHw m') as Hrec; destruct (m' <? length ws'); simpl; exact Hrec. }
    assert (Hnth_end : forall ws,
      tm_subst (scons u TmVar) (prefix_sub_at (map tm_shift ws) tail_b (length ws)) = u).
    { clear; induction ws as [|w ws' IHw]; simpl; [reflexivity | exact IHw]. }
    assert (Heq_L : fm_subst (scons u TmVar)
      (fm_subst (prefix_sub_at (map tm_shift us') tail_b)
        (fm_ren (fun n => match n with 0 => length rest | S n' => if Nat.ltb n' (length rest) then n' else S n' end) psi))
      = fm_subst (prefix_sub_at (u :: us') tail) psi).
    { rewrite fm_subst_ren, fm_subst_comp; apply fm_subst_ext; intros [|n']; simpl.
      - rewrite <- Hlen_u; apply Hnth_end.
      - rewrite <- Hlen_u; apply Hidx_sh. }
    assert (Heq_R : fm_subst (scons u TmVar)
      (fm_subst (prefix_sub_at (map tm_shift vs') tail_b)
        (fm_ren (fun n => match n with 0 => length rest | S n' => if Nat.ltb n' (length rest) then n' else S n' end) psi))
      = fm_subst0 u (fm_subst (up_tm (prefix_sub_at vs' tail)) psi)).
    { unfold fm_subst0; rewrite fm_subst_ren, !fm_subst_comp; apply fm_subst_ext; intros [|n']; simpl.
      - rewrite <- Hlen_v; apply Hnth_end.
      - rewrite <- Hlen_v, Hidx_sh.
        change (tm_subst (scons u TmVar) (tm_shift (prefix_sub_at vs' tail n')))
          with (tm_subst0 u (tm_shift (prefix_sub_at vs' tail n'))).
        symmetry; apply tm_subst0_shift. }
    rewrite Heq_L, Heq_R in Hstep_u.
    assert (Hw_body : wf_fm (b :: G) (fm_subst (up_tm (prefix_sub_at vs' tail)) psi)).
    { apply (wf_fm_subst (b :: rest ++ G_tail) (b :: G) (up_tm (prefix_sub_at vs' tail)) psi Hwf Hctx_b).
      intros [|x'] a Hnth; simpl in *.
      - inversion Hnth; subst; apply T_Var; [exact Hctx_b | reflexivity].
      - apply has_type_weaken; [exact Hcb | eapply prefix_sub_at_typing; eauto]. }
    assert (Hvu : muIPV_prv G (FmEq b u v))
      by (apply ipv_to_prv, ipv_eq_sym; apply prv_to_ipv; [constructor | exact Heq0]).
    pose proof (H_MP Intuitionistic _ G _ _ Hvu
                  (H_EqRepl Intuitionistic _ G b u v _ Hu Hv Hw_body)) as Hrepl.
    assert (Heq_v : fm_subst0 v (fm_subst (up_tm (prefix_sub_at vs' tail)) psi) =
                    fm_subst (prefix_sub_at (v :: vs') tail) psi).
    { unfold fm_subst0; rewrite fm_subst_comp; apply fm_subst_ext; intros [|i]; simpl; [reflexivity |].
      change (tm_subst (scons v TmVar) (tm_shift (prefix_sub_at vs' tail i)))
        with (tm_subst0 v (tm_shift (prefix_sub_at vs' tail i))).
      apply tm_subst0_shift. }
    rewrite Heq_v in Hrepl.
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hstep_u | exact Hrepl].
Qed.

Fixpoint iter_fm_shift (k : nat) (psi : fm) : fm :=
  match k with
  | 0 => psi
  | S k' => fm_shift (iter_fm_shift k' psi)
  end.

Lemma iter_fm_shift_as_ren : forall k theta,
  iter_fm_shift k theta = fm_ren (fun x => k + x) theta.
Proof.
  induction k as [|k' IH]; intro theta; simpl.
  - symmetry; apply fm_ren_id.
  - rewrite IH; unfold fm_shift; rewrite fm_ren_comp; reflexivity.
Qed.

Lemma wf_fm_iter_shift : forall betas G psi,
  wf_ctx betas = true ->
  wf_fm G psi ->
  wf_fm (betas ++ G) (iter_fm_shift (length betas) psi).
Proof.
  induction betas as [|b rest IH]; intros G psi Hb Hwf; simpl; [exact Hwf |].
  unfold wf_ctx in Hb; simpl in Hb; apply andb_true_iff in Hb as [Hcb Hrest].
  apply wf_fm_weaken; [exact Hcb | apply IH; auto].
Qed.

Lemma hilbert_exists_close_elim : forall m Ax betas G psi chi,
  (forall G0 theta, Ax G0 theta -> wf_fm G0 theta) ->
  wf_ctx betas = true ->
  wf_fm G chi ->
  hilbert_prv m Ax (betas ++ G) (FmImp psi (iter_fm_shift (length betas) chi)) ->
  hilbert_prv m Ax G (FmImp (exists_close betas psi) chi).
Proof.
  intros m Ax betas G psi chi HAx_wf Hb Hwchi; revert psi.
  induction betas as [|b rest IH]; intros psi Hprv; simpl in *; [exact Hprv |].
  unfold wf_ctx in Hb; simpl in Hb; apply andb_true_iff in Hb as [Hcb Hrest].
  apply IH; [exact Hrest |].
  apply H_ExistsElim; [exact Hcb | apply wf_fm_iter_shift; auto | exact Hprv].
Qed.

Fixpoint ctx_prefix_vars (betas : list ty) (off : nat) : list tm :=
  match betas with
  | [] => []
  | _ :: rest => TmVar off :: ctx_prefix_vars rest (S off)
  end.

Lemma ctx_prefix_vars_typing : forall betas G1 G2,
  wf_ctx (G1 ++ betas ++ G2) = true ->
  Forall2 (fun u b => has_type (G1 ++ betas ++ G2) u b)
          (ctx_prefix_vars betas (length G1)) betas.
Proof.
  induction betas as [|b rest IH]; intros G1 G2 Hctx; simpl; [constructor |].
  constructor.
  - apply T_Var; [exact Hctx | rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity].
  - pose proof (IH (G1 ++ [b]) G2) as Hrec.
    rewrite <- app_assoc in Hrec; simpl in Hrec.
    rewrite app_length in Hrec; simpl in Hrec.
    replace (length G1 + 1) with (S (length G1)) in Hrec by lia.
    apply Hrec; exact Hctx.
Qed.

Lemma prefix_sub_at_ctx_vars : forall betas off n,
  prefix_sub_at (ctx_prefix_vars betas off) (fun i => TmVar (off + length betas + i)) n =
  TmVar (off + n).
Proof.
  induction betas as [|b rest IH]; intros off n; simpl.
  - f_equal; lia.
  - destruct n as [|n']; simpl; [f_equal; lia |].
    transitivity (prefix_sub_at (ctx_prefix_vars rest (S off))
                    (fun i => TmVar (S off + length rest + i)) n');
      [apply prefix_sub_at_ext; intro i; f_equal; lia | rewrite IH; f_equal; lia].
Qed.

(** [\mu\mathsf{IPV} \vdash \exists \vec{y} : \vec{\beta}.\,\phi \leftrightarrow \exists p : \prod \vec{\beta}.\,\mathrm{pack\_fm}(\vec{\beta}, \phi)]. *)
Theorem exists_close_iff_packed_muIPV : forall betas G phi,
  wf_ctx betas = true ->
  wf_fm (betas ++ G) phi ->
  muIPV_prv G (FmIff (exists_close betas phi)
                     (FmExists (prod_ty betas) (pack_fm betas phi))).
Proof.
  intros betas G phi Hb Hwphi.
  pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hctx_all.
  rewrite wf_ctx_app_iff, Hb in Hctx_all; simpl in Hctx_all.
  pose proof (is_closed_prod_ty betas Hb) as HcB.
  pose proof (wf_fm_pack_fm betas G phi Hb Hwphi) as Hwpack.
  assert (HwExB : wf_fm G (FmExists (prod_ty betas) (pack_fm betas phi)))
    by (apply WF_Exists; [exact HcB | exact Hwpack]).
  assert (HwExs : wf_fm G (exists_close betas phi))
    by (apply wf_fm_exists_close; auto).
  assert (Hfwd : muIPV_prv G (FmImp (exists_close betas phi)
                                    (FmExists (prod_ty betas) (pack_fm betas phi)))).
  { apply (hilbert_exists_close_elim Intuitionistic _ betas G phi _ (muPV_axiom_wf Intuitionistic) Hb HwExB).
    set (Gext := betas ++ G).
    assert (Hctx_ext : wf_ctx Gext = true)
      by (unfold Gext; rewrite wf_ctx_app_iff, Hb, Hctx_all; reflexivity).
    pose proof (ctx_prefix_vars_typing betas [] G Hctx_ext) as Hvars.
    simpl in Hvars.
    set (us := ctx_prefix_vars betas 0).
    set (p := pack_terms us).
    assert (Hp : has_type Gext p (prod_ty betas)) by (apply has_type_pack_terms; auto).
    pose proof (has_type_unpack_terms betas Gext p Hb Hp) as Hunp.
    pose proof (unpack_pack_eq_ipv Gext us betas Hctx_ext Hvars) as Heqs.
    set (tail_ext := fun i => TmVar (length betas + i)).
    assert (Htail_ext : forall x a, nth_error G x = Some a -> has_type Gext (tail_ext x) a).
    { intros x a Hnth; unfold tail_ext; apply T_Var; [exact Hctx_ext |].
      unfold Gext; rewrite nth_error_app2 by lia.
      replace (length betas + x - length betas) with x by lia; exact Hnth. }
    pose proof (subst_prefix_eq_ipv betas G Gext (unpack_terms betas p) us tail_ext phi
                  Hctx_ext Hunp Hvars Heqs Htail_ext Hwphi) as Himp1.
    assert (Hid : fm_subst (prefix_sub_at us tail_ext) phi = phi).
    { transitivity (fm_subst TmVar phi); [| apply fm_subst_id].
      apply fm_subst_ext; intro n.
      pose proof (prefix_sub_at_ctx_vars betas 0 n) as Hn; simpl in Hn; exact Hn. }
    rewrite Hid in Himp1.
    set (body_ext := fm_subst (prefix_sub_at (unpack_terms betas (TmVar 0))
                                             (fun i => TmVar (S (length betas + i)))) phi).
    assert (Hsh_eq : iter_fm_shift (length betas) (FmExists (prod_ty betas) (pack_fm betas phi)) =
                     FmExists (prod_ty betas) body_ext).
    { rewrite iter_fm_shift_as_ren; simpl; f_equal.
      unfold pack_fm, body_ext; rewrite fm_ren_as_subst, fm_subst_comp.
      apply fm_subst_ext; intro n.
      rewrite tm_subst_prefix_sub_at, unpack_terms_subst; simpl.
      apply prefix_sub_at_ext; intro i; reflexivity. }
    rewrite Hsh_eq.
    assert (Hwbody_ext : wf_fm (prod_ty betas :: Gext) body_ext).
    { pose proof (wf_fm_iter_shift betas G (FmExists (prod_ty betas) (pack_fm betas phi)) Hb HwExB) as Hw0.
      rewrite Hsh_eq in Hw0; destruct (wf_fm_exists_inv _ _ _ Hw0) as [_ Hwb]; exact Hwb. }
    assert (Hsub0_eq : fm_subst0 p body_ext = fm_subst (prefix_sub_at (unpack_terms betas p) tail_ext) phi).
    { unfold body_ext, fm_subst0; rewrite fm_subst_comp.
      apply fm_subst_ext; intro n.
      rewrite tm_subst_prefix_sub_at, unpack_terms_subst; simpl.
      apply prefix_sub_at_ext; intro i; reflexivity. }
    pose proof (H_ExistsIntro Intuitionistic (muPV_axiom Intuitionistic) Gext (prod_ty betas) body_ext p Hwbody_ext Hp) as HexI.
    rewrite Hsub0_eq in HexI.
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp1 | exact HexI]. }
  assert (Hbwd : muIPV_prv G (FmImp (FmExists (prod_ty betas) (pack_fm betas phi))
                                    (exists_close betas phi))).
  { apply H_ExistsElim; [exact HcB | exact HwExs |].
    set (G1 := prod_ty betas :: G).
    assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    assert (Hp0 : has_type G1 (TmVar 0) (prod_ty betas)) by (apply T_Var; [exact Hctx1 | reflexivity]).
    pose proof (has_type_unpack_terms betas G1 (TmVar 0) Hb Hp0) as Hunp0.
    set (phi_sh := fm_ren (fun n => if Nat.ltb n (length betas) then n else S n) phi).
    assert (Hwphi_sh : wf_fm (betas ++ G1) phi_sh).
    { apply (wf_fm_ren (betas ++ G) (betas ++ G1) _ phi Hwphi).
      - rewrite wf_ctx_app_iff, Hb, Hctx1; reflexivity.
      - intros n a Hnth.
        destruct (Nat.ltb n (length betas)) eqn:E.
        + apply Nat.ltb_lt in E; rewrite nth_error_app1 in Hnth by exact E.
          rewrite nth_error_app1 by exact E; exact Hnth.
        + apply Nat.ltb_ge in E; rewrite nth_error_app2 in Hnth by exact E.
          rewrite nth_error_app2 by lia.
          replace (S n - length betas) with (S (n - length betas)) by lia; simpl; exact Hnth. }
    assert (Hpack_eq : pack_fm betas phi = fm_subst (prefix_sub (unpack_terms betas (TmVar 0))) phi_sh).
    { unfold pack_fm, phi_sh; rewrite fm_subst_ren; apply fm_subst_ext; intro n.
      assert (Hlu : length (unpack_terms betas (TmVar 0)) = length betas).
      { assert (Hq : forall q, length (unpack_terms betas q) = length betas)
          by (clear; induction betas as [|b rest IH]; intro q; simpl; auto).
        apply Hq. }
      destruct (Nat.ltb n (length betas)) eqn:E.
      - apply Nat.ltb_lt in E; rewrite <- Hlu in E.
        clear -E; revert n E; induction (unpack_terms betas (TmVar 0)) as [|u us IHu]; intros [|n'] E; simpl in *;
          [lia | lia | reflexivity | apply IHu; lia].
      - apply Nat.ltb_ge in E; rewrite <- Hlu in E.
        clear -E; revert n E; induction (unpack_terms betas (TmVar 0)) as [|u us IHu]; intros n E; simpl in *.
        + reflexivity.
        + destruct n as [|n']; [lia | apply IHu; lia]. }
    assert (Hexs_sh : fm_shift (exists_close betas phi) = exists_close betas phi_sh).
    { assert (Hgen : forall bs off theta,
        fm_ren (fun n => if Nat.ltb n off then n else S n) (exists_close bs theta) =
        exists_close bs (fm_ren (fun n => if Nat.ltb n (length bs + off) then n else S n) theta)).
      { induction bs as [|b0 bs' IHbs]; intros off theta; simpl.
        - reflexivity.
        - rewrite (IHbs off (FmExists b0 theta)); f_equal; simpl; f_equal.
          apply fm_ren_ext; intros [|n']; simpl; [reflexivity |].
          replace (length bs' + S off) with (S (length bs' + off)) by lia.
          change (S n' <? S (length bs' + off)) with (n' <? length bs' + off).
          destruct (Nat.ltb n' (length bs' + off)); reflexivity. }
      unfold fm_shift, phi_sh.
      pose proof (Hgen betas 0 phi) as H0; simpl in H0; rewrite Nat.add_0_r in H0; exact H0. }
    rewrite Hpack_eq, Hexs_sh.
    exact (hilbert_exists_close_intro_imp Intuitionistic _ betas G1 (unpack_terms betas (TmVar 0)) phi_sh
             (muPV_axiom_wf Intuitionistic) Hctx1 Hb Hwphi_sh Hunp0). }
  apply ipv_to_prv, ND_AndI;
    [ apply prv_to_ipv; [exact (Forall_nil _) | exact Hfwd]
    | apply prv_to_ipv; [exact (Forall_nil _) | exact Hbwd] ].
Qed.

(* ========================================================================= *)
(** ** Part 2: Theorem 5.3(a) — \Pi^{\sqsubset}_2-Conservativity via Friedman *)
(* ========================================================================= *)

Fixpoint friedman_tr (D : fm) (psi : fm) : fm :=
  match psi with
  | FmBot => D
  | FmTop => FmTop
  | FmEq s t1 t2 => FmOr (FmEq s t1 t2) D
  | FmSub s tau t1 t2 => FmOr (FmSub s tau t1 t2) D
  | FmAnd a b => FmAnd (friedman_tr D a) (friedman_tr D b)
  | FmOr a b => FmOr (friedman_tr D a) (friedman_tr D b)
  | FmImp a b => FmImp (friedman_tr D a) (friedman_tr D b)
  | FmForall s a => FmForall s (friedman_tr (fm_shift D) a)
  | FmExists s a => FmOr (FmExists s (friedman_tr (fm_shift D) a)) D
  end.

Local Lemma wf_fm_friedman_tr : forall psi G0 D,
  wf_fm G0 D ->
  wf_fm G0 psi ->
  wf_fm G0 (friedman_tr D psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intros G0 D HwD Hwpsi; simpl.
  - exact HwD.
  - exact Hwpsi.
  - apply WF_Or; [exact Hwpsi | exact HwD].
  - apply WF_Or; [exact Hwpsi | exact HwD].
  - destruct (wf_fm_and_inv _ _ _ Hwpsi) as [Ha Hb]; apply WF_And; auto.
  - destruct (wf_fm_or_inv _ _ _ Hwpsi) as [Ha Hb]; apply WF_Or; auto.
  - destruct (wf_fm_imp_inv _ _ _ Hwpsi) as [Ha Hb]; apply WF_Imp; auto.
  - destruct (wf_fm_forall_inv _ _ _ Hwpsi) as [Hs Ha].
    apply WF_Forall; [exact Hs | apply IHa; [apply wf_fm_weaken; auto | exact Ha]].
  - destruct (wf_fm_exists_inv _ _ _ Hwpsi) as [Hs Ha].
    apply WF_Or; [apply WF_Exists; [exact Hs | apply IHa; [apply wf_fm_weaken; auto | exact Ha]] | exact HwD].
Qed.

Local Lemma fm_ren_friedman_tr : forall psi D xi,
  fm_ren xi (friedman_tr D psi) = friedman_tr (fm_ren xi D) (fm_ren xi psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intros D xi; simpl; try reflexivity;
    try (rewrite IHa, IHb; reflexivity).
  - f_equal; rewrite IHa; f_equal.
    unfold fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro x; reflexivity.
  - f_equal; f_equal; rewrite IHa; f_equal.
    unfold fm_shift; rewrite !fm_ren_comp; apply fm_ren_ext; intro x; reflexivity.
Qed.

Local Lemma fm_subst_friedman_tr : forall psi D sub,
  fm_subst sub (friedman_tr D psi) = friedman_tr (fm_subst sub D) (fm_subst sub psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intros D sub; simpl; try reflexivity;
    try (rewrite IHa, IHb; reflexivity).
  - f_equal; rewrite IHa; f_equal.
    unfold fm_shift; rewrite fm_subst_ren, fm_ren_as_subst, fm_subst_comp.
    apply fm_subst_ext; intro x; simpl; unfold tm_shift; rewrite tm_ren_as_subst; reflexivity.
  - f_equal; f_equal; rewrite IHa; f_equal.
    unfold fm_shift; rewrite fm_subst_ren, fm_ren_as_subst, fm_subst_comp.
    apply fm_subst_ext; intro x; simpl; unfold tm_shift; rewrite tm_ren_as_subst; reflexivity.
Qed.

Local Lemma fm_subst0_friedman_tr : forall t D phi,
  fm_subst0 t (friedman_tr (fm_shift D) phi) = friedman_tr D (fm_subst0 t phi).
Proof.
  intros t D phi; unfold fm_subst0; rewrite fm_subst_friedman_tr.
  replace (fm_subst (scons t TmVar) (fm_shift D)) with D; [reflexivity |].
  unfold fm_shift; rewrite fm_subst_ren.
  transitivity (fm_subst TmVar D); [symmetry; apply fm_subst_id | symmetry; apply fm_subst_ext; intro x; reflexivity].
Qed.

Local Lemma friedman_d_implies : forall theta G0 D,
  wf_fm G0 D ->
  wf_fm G0 theta ->
  muIPV_prv G0 (FmImp D (friedman_tr D theta)).
Proof.
  induction theta as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intros G0 D HwD Hwth; simpl.
  - apply h_imp_id; exact HwD.
  - apply (h_const Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact HwD | apply H_Top; eapply wf_fm_wf_ctx; exact HwD].
  - apply H_OrI2; [exact Hwth | exact HwD].
  - apply H_OrI2; [exact Hwth | exact HwD].
  - destruct (wf_fm_and_inv _ _ _ Hwth) as [Ha Hb].
    apply (h_and_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [apply IHa | apply IHb]; auto.
  - destruct (wf_fm_or_inv _ _ _ Hwth) as [Ha Hb].
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [apply IHa; auto | apply H_OrI1; [apply wf_fm_friedman_tr; auto | apply wf_fm_friedman_tr; auto]].
  - destruct (wf_fm_imp_inv _ _ _ Hwth) as [Ha Hb].
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [apply IHb; auto | apply H_K; [apply wf_fm_friedman_tr; auto | apply wf_fm_friedman_tr; auto]].
  - destruct (wf_fm_forall_inv _ _ _ Hwth) as [Hs Ha].
    apply H_ForallGen; [exact Hs | exact HwD | apply IHa; [apply wf_fm_weaken; auto | exact Ha]].
  - destruct (wf_fm_exists_inv _ _ _ Hwth) as [Hs Ha].
    apply H_OrI2; [apply WF_Exists; [exact Hs | apply wf_fm_friedman_tr; [apply wf_fm_weaken; auto | exact Ha]] | exact HwD].
Qed.

(** Generic guarded-\forall and guarded-\exists steps for [friedman_Delta0_exact],
    shared across [\sqsubseteq]-bounded and [\sqsubset]-bounded quantifiers. *)
Local Lemma friedman_guarded_forall : forall G0 D s guard body,
  is_closed s = true ->
  wf_fm G0 D ->
  wf_fm (s :: G0) guard ->
  wf_fm (s :: G0) body ->
  is_Delta0 body ->
  is_Delta0 (FmExists s (FmAnd guard (FmNot body))) ->
  muIPV_prv (s :: G0) (FmImp guard (friedman_tr (fm_shift D) guard)) ->
  muIPV_prv (s :: G0) (FmImp (FmNot guard) (FmImp (friedman_tr (fm_shift D) guard) (fm_shift D))) ->
  muIPV_prv (s :: G0) (FmImp body (friedman_tr (fm_shift D) body)) ->
  muIPV_prv (s :: G0) (FmImp (FmNot body) (FmImp (friedman_tr (fm_shift D) body) (fm_shift D))) ->
  is_Delta0 guard ->
  muIPV_prv G0 (FmImp (FmForall s (FmImp guard body))
                      (friedman_tr D (FmForall s (FmImp guard body)))) /\
  muIPV_prv G0 (FmImp (FmNot (FmForall s (FmImp guard body)))
                      (FmImp (friedman_tr D (FmForall s (FmImp guard body))) D)).
Proof.
  intros G0 D s guard body Hcs HwD Hwg Hwb HDb HDexN Hg1 Hg2 Hb1 Hb2 HDg.
  pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
  set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
  pose proof (wf_fm_friedman_tr guard G1 D1 HwD1 Hwg) as HwgD.
  pose proof (wf_fm_friedman_tr body G1 D1 HwD1 Hwb) as HwbD.
  pose proof (friedman_d_implies body G1 D1 HwD1 Hwb) as HD1b_imp.
  set (A := FmForall s (FmImp guard body)).
  assert (HwA : wf_fm G0 A) by (apply WF_Forall; [exact Hcs | apply WF_Imp; auto]).
  simpl; split.
  - apply H_ForallGen; [exact Hcs | exact HwA |].
    apply ipv_to_prv, ND_ImpI; [apply wf_fm_weaken; auto |].
    apply ND_ImpI; [exact HwgD |].
    set (Del := [friedman_tr D1 guard; fm_shift A]).
    assert (HDel : Forall (wf_fm G1) Del)
      by (constructor; [exact HwgD | constructor; [apply wf_fm_weaken; auto | constructor]]).
    eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd guard G1 Del HDg Hwg HDel) | |].
    + set (Del1 := guard :: Del); assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [exact Hwg | exact HDel]).
      assert (Hfa1 : muIPV_nd G1 Del1 (fm_shift A))
        by (apply ND_Hyp; [exact Hctx1 | exact HDel1 | right; right; left; reflexivity]).
      change (fm_shift A) with (FmForall s (fm_ren (up_ren S) (FmImp guard body))) in Hfa1.
      pose proof (ND_ForallE Intuitionistic _ G1 Del1 s _ (TmVar 0) (T_Var G1 0 s Hctx1 eq_refl) Hfa1) as Hinst.
      assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp guard body)) = FmImp guard body).
      { unfold fm_subst0; rewrite fm_subst_ren.
        transitivity (fm_subst TmVar (FmImp guard body)); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
      rewrite Heq0 in Hinst.
      eapply ND_ImpE;
        [ apply prv_to_ipv; [exact HDel1 | exact Hb1]
        | eapply ND_ImpE; [exact Hinst | apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity]] ].
    + set (Del1 := FmNot guard :: Del); assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [apply wf_fm_Not; exact Hwg | exact HDel]).
      eapply ND_ImpE;
        [ apply prv_to_ipv; [exact HDel1 | exact HD1b_imp]
        | eapply ND_ImpE;
            [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Hg2] | apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity]]
            | apply ND_Hyp; [exact Hctx1 | exact HDel1 | right; left; reflexivity] ] ].
  - set (AD := FmForall s (FmImp (friedman_tr D1 guard) (friedman_tr D1 body))).
    assert (HwAD : wf_fm G0 AD) by (apply WF_Forall; [exact Hcs | apply WF_Imp; auto]).
    apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
    apply ND_ImpI; [exact HwAD |].
    set (Del := [AD; FmNot A]).
    assert (HDel : Forall (wf_fm G0) Del)
      by (constructor; [exact HwAD | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
    set (ExN := FmExists s (FmAnd guard (FmNot body))).
    assert (HwExN : wf_fm G0 ExN)
      by (apply WF_Exists; [exact Hcs | apply WF_And; [exact Hwg | apply wf_fm_Not; exact Hwb]]).
    assert (HnnExN : muIPV_nd G0 Del (FmNot (FmNot ExN))).
    { apply ND_ImpI; [apply wf_fm_Not; exact HwExN |].
      set (DelN := FmNot ExN :: Del); assert (HDelN : Forall (wf_fm G0) DelN) by (constructor; [apply wf_fm_Not; exact HwExN | exact HDel]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HDelN | right; right; left; reflexivity] |].
      apply ND_ForallI; [exact Hcs | exact Hctx | exact HDelN |].
      apply ND_ImpI; [exact Hwg |].
      set (DelN1 := guard :: map fm_shift DelN).
      assert (HDelN1 : Forall (wf_fm G1) DelN1) by (constructor; [exact Hwg | apply Forall_map_fm_shift; auto]).
      eapply ND_ImpE; [apply (thm_5_2_dne_Delta0_nd body G1 DelN1 HDb Hwb HDelN1) |].
      apply ND_ImpI; [apply wf_fm_Not; exact Hwb |].
      set (DelN2 := FmNot body :: DelN1); assert (HDelN2 : Forall (wf_fm G1) DelN2) by (constructor; [apply wf_fm_Not; exact Hwb | exact HDelN1]).
      assert (HnEx1 : muIPV_nd G1 DelN2 (fm_shift (FmNot ExN)))
        by (apply ND_Hyp; [exact Hctx1 | exact HDelN2 | right; right; left; reflexivity]).
      change (fm_shift (FmNot ExN)) with (FmNot (fm_shift ExN)) in HnEx1.
      eapply ND_ImpE; [exact HnEx1 |].
      change (fm_shift ExN) with (FmExists s (fm_ren (up_ren S) (FmAnd guard (FmNot body)))).
      assert (Hw_sh_ex : wf_fm (s :: G1) (fm_ren (up_ren S) (FmAnd guard (FmNot body)))).
      { apply (wf_fm_ren G1 (s :: G1) (up_ren S) _ (WF_And G1 _ _ Hwg (wf_fm_Not G1 body Hwb)));
          [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
      eapply (ND_ExistsI Intuitionistic _ G1 DelN2 s _ (TmVar 0) Hw_sh_ex (T_Var G1 0 s Hctx1 eq_refl)).
      assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd guard (FmNot body))) = FmAnd guard (FmNot body)).
      { unfold fm_subst0; rewrite fm_subst_ren.
        transitivity (fm_subst TmVar (FmAnd guard (FmNot body)));
          [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
      rewrite Heq0; apply ND_AndI;
        [ apply ND_Hyp; [exact Hctx1 | exact HDelN2 | right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx1 | exact HDelN2 | left; reflexivity] ]. }
    pose proof (ND_ImpE _ _ _ _ _ _ (thm_5_2_dne_Delta0_nd ExN G0 Del HDexN HwExN HDel) HnnExN) as HExN.
    eapply (ND_ExistsE Intuitionistic _ G0 Del s _ D HwD HExN).
    set (DelE := FmAnd guard (FmNot body) :: map fm_shift Del).
    assert (HDelE : Forall (wf_fm G1) DelE)
      by (constructor; [apply WF_And; [exact Hwg | apply wf_fm_Not; exact Hwb] | apply Forall_map_fm_shift; auto]).
    assert (HAD1 : muIPV_nd G1 DelE (fm_shift AD))
      by (apply ND_Hyp; [exact Hctx1 | exact HDelE | right; left; reflexivity]).
    change (fm_shift AD) with (FmForall s (fm_ren (up_ren S) (FmImp (friedman_tr D1 guard) (friedman_tr D1 body)))) in HAD1.
    pose proof (ND_ForallE Intuitionistic _ G1 DelE s _ (TmVar 0) (T_Var G1 0 s Hctx1 eq_refl) HAD1) as Hinst.
    assert (Hinst_eq : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmImp (friedman_tr D1 guard) (friedman_tr D1 body))) =
                       FmImp (friedman_tr D1 guard) (friedman_tr D1 body)).
    { unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar (FmImp (friedman_tr D1 guard) (friedman_tr D1 body)));
        [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
    rewrite Hinst_eq in Hinst.
    assert (HgD1 : muIPV_nd G1 DelE (friedman_tr D1 guard))
      by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDelE | exact Hg1] | eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDelE | left; reflexivity]]).
    assert (HbD1 : muIPV_nd G1 DelE (friedman_tr D1 body))
      by (eapply ND_ImpE; [exact Hinst | exact HgD1]).
    eapply ND_ImpE;
      [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDelE | exact Hb2] | eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HDelE | left; reflexivity]]
      | exact HbD1 ].
Qed.

Local Lemma friedman_guarded_exists : forall G0 D s guard body,
  is_closed s = true ->
  wf_fm G0 D ->
  wf_fm (s :: G0) guard ->
  wf_fm (s :: G0) body ->
  is_Delta0 guard ->
  muIPV_prv (s :: G0) (FmImp guard (friedman_tr (fm_shift D) guard)) ->
  muIPV_prv (s :: G0) (FmImp (FmNot guard) (FmImp (friedman_tr (fm_shift D) guard) (fm_shift D))) ->
  muIPV_prv (s :: G0) (FmImp body (friedman_tr (fm_shift D) body)) ->
  muIPV_prv (s :: G0) (FmImp (FmNot body) (FmImp (friedman_tr (fm_shift D) body) (fm_shift D))) ->
  muIPV_prv G0 (FmImp (FmExists s (FmAnd guard body))
                      (friedman_tr D (FmExists s (FmAnd guard body)))) /\
  muIPV_prv G0 (FmImp (FmNot (FmExists s (FmAnd guard body)))
                      (FmImp (friedman_tr D (FmExists s (FmAnd guard body))) D)).
Proof.
  intros G0 D s guard body Hcs HwD Hwg Hwb HDg Hg1 Hg2 Hb1 Hb2.
  pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
  set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
  pose proof (wf_fm_friedman_tr guard G1 D1 HwD1 Hwg) as HwgD.
  pose proof (wf_fm_friedman_tr body G1 D1 HwD1 Hwb) as HwbD.
  set (A := FmExists s (FmAnd guard body)).
  assert (HwA : wf_fm G0 A) by (apply WF_Exists; [exact Hcs | apply WF_And; auto]).
  set (ExD := FmExists s (FmAnd (friedman_tr D1 guard) (friedman_tr D1 body))).
  assert (HwExD : wf_fm G0 ExD) by (apply WF_Exists; [exact Hcs | apply WF_And; auto]).
  simpl; split.
  - apply H_ExistsElim; [exact Hcs | apply WF_Or; [exact HwExD | exact HwD] |].
    apply ipv_to_prv, ND_ImpI; [apply WF_And; [exact Hwg | exact Hwb] |].
    set (Del1 := [FmAnd guard body]); assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [apply WF_And; auto | constructor]).
    change (fm_shift (FmOr ExD D)) with (FmOr (FmExists s (fm_ren (up_ren S) (FmAnd (friedman_tr D1 guard) (friedman_tr D1 body)))) D1).
    apply ND_OrI1; [exact HwD1 |].
    assert (Hw_sh : wf_fm (s :: G1) (fm_ren (up_ren S) (FmAnd (friedman_tr D1 guard) (friedman_tr D1 body)))).
    { apply (wf_fm_ren G1 (s :: G1) (up_ren S) _ (WF_And G1 _ _ HwgD HwbD));
        [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
    eapply (ND_ExistsI Intuitionistic _ G1 Del1 s _ (TmVar 0) Hw_sh (T_Var G1 0 s Hctx1 eq_refl)).
    assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (friedman_tr D1 guard) (friedman_tr D1 body))) =
                   FmAnd (friedman_tr D1 guard) (friedman_tr D1 body)).
    { unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar (FmAnd (friedman_tr D1 guard) (friedman_tr D1 body)));
        [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
    rewrite Heq0; apply ND_AndI.
    + eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Hg1] | eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity]].
    + eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Hb1] | eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity]].
  - apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
    apply ND_ImpI; [apply WF_Or; [exact HwExD | exact HwD] |].
    set (Del := [FmOr ExD D; FmNot A]).
    assert (HDel : Forall (wf_fm G0) Del)
      by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] | |].
    + set (Del0 := ExD :: Del); assert (HDel0 : Forall (wf_fm G0) Del0) by (constructor; [exact HwExD | exact HDel]).
      eapply (ND_ExistsE Intuitionistic _ G0 Del0 s _ D HwD
                (ND_Hyp Intuitionistic _ _ _ _ Hctx HDel0 (or_introl eq_refl))).
      set (DelE := FmAnd (friedman_tr D1 guard) (friedman_tr D1 body) :: map fm_shift Del0).
      assert (HDelE : Forall (wf_fm G1) DelE)
        by (constructor; [apply WF_And; auto | apply Forall_map_fm_shift; auto]).
      eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd guard G1 DelE HDg Hwg HDelE) | |].
      * set (DelS := guard :: DelE); assert (HDelS : Forall (wf_fm G1) DelS) by (constructor; [exact Hwg | exact HDelE]).
        assert (Hnb : muIPV_nd G1 DelS (FmNot body)).
        { apply ND_ImpI; [exact Hwb |].
          set (DelB := body :: DelS); assert (HDelB : Forall (wf_fm G1) DelB) by (constructor; [exact Hwb | exact HDelS]).
          assert (HnA1 : muIPV_nd G1 DelB (fm_shift (FmNot A)))
            by (apply ND_Hyp; [exact Hctx1 | exact HDelB | right; right; right; right; right; left; reflexivity]).
          change (fm_shift (FmNot A)) with (FmNot (fm_shift A)) in HnA1.
          eapply ND_ImpE; [exact HnA1 |].
          change (fm_shift A) with (FmExists s (fm_ren (up_ren S) (FmAnd guard body))).
          assert (Hw_sh : wf_fm (s :: G1) (fm_ren (up_ren S) (FmAnd guard body))).
          { apply (wf_fm_ren G1 (s :: G1) (up_ren S) _ (WF_And G1 _ _ Hwg Hwb));
              [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]. }
          eapply (ND_ExistsI Intuitionistic _ G1 DelB s _ (TmVar 0) Hw_sh (T_Var G1 0 s Hctx1 eq_refl)).
          assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd guard body)) = FmAnd guard body).
          { unfold fm_subst0; rewrite fm_subst_ren.
            transitivity (fm_subst TmVar (FmAnd guard body));
              [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
          rewrite Heq0; apply ND_AndI;
            [ apply ND_Hyp; [exact Hctx1 | exact HDelB | right; left; reflexivity]
            | apply ND_Hyp; [exact Hctx1 | exact HDelB | left; reflexivity] ]. }
        eapply ND_ImpE;
          [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDelS | exact Hb2] | exact Hnb]
          | eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HDelS | right; left; reflexivity] ].
      * set (DelS := FmNot guard :: DelE); assert (HDelS : Forall (wf_fm G1) DelS) by (constructor; [apply wf_fm_Not; exact Hwg | exact HDelE]).
        eapply ND_ImpE;
          [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDelS | exact Hg2] | apply ND_Hyp; [exact Hctx1 | exact HDelS | left; reflexivity]]
          | eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDelS | right; left; reflexivity] ].
    + apply ND_Hyp; [exact Hctx | constructor; [exact HwD | exact HDel] | left; reflexivity].
Qed.

(** Every [\Delta^{\sqsubset}_0] formula [A] satisfies both [A -> A^D] and [~A -> (A^D -> D)]
    in [\mu\mathsf{IPV}] for ANY well-formed target formula [D]. *)
Local Lemma friedman_Delta0_exact : forall A,
  is_Delta0 A ->
  forall G0 D,
    wf_fm G0 D ->
    wf_fm G0 A ->
    muIPV_prv G0 (FmImp A (friedman_tr D A)) /\
    muIPV_prv G0 (FmImp (FmNot A) (FmImp (friedman_tr D A) D)).
Proof.
  intros A HD0; induction HD0 as
    [ | | s t1 t2 | s tau t1 t2
    | a b HDa IHa HDb IHb | a b HDa IHa HDb IHb | a b HDa IHa HDb IHb
    | s tau u body HDb IHb | s tau u body HDb IHb
    | s tau u body HDb IHb | s tau u body HDb IHb ];
    intros G0 D HwD HwA.
  - simpl; split.
    + apply H_BotE; exact HwD.
    + apply (h_const Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [apply wf_fm_Not; exact HwA | apply h_imp_id; exact HwD].
  - simpl; split.
    + apply h_imp_id; exact HwA.
    + pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
      apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [exact HwA |].
      set (Del := [FmTop; FmNot FmTop]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [exact HwA | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      apply ND_BotE; [exact HwD |].
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hctx | exact HDel | right; left; reflexivity]
        | apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] ].
  - simpl; split.
    + apply H_OrI1; [exact HwA | exact HwD].
    + pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
      apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [apply WF_Or; auto |].
      set (Del := [FmOr (FmEq s t1 t2) D; FmNot (FmEq s t1 t2)]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] | |].
      * apply ND_BotE; [exact HwD |].
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx | constructor; [exact HwA | exact HDel] | right; right; left; reflexivity]
          | apply ND_Hyp; [exact Hctx | constructor; [exact HwA | exact HDel] | left; reflexivity] ].
      * apply ND_Hyp; [exact Hctx | constructor; [exact HwD | exact HDel] | left; reflexivity].
  - simpl; split.
    + apply H_OrI1; [exact HwA | exact HwD].
    + pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
      apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [apply WF_Or; auto |].
      set (Del := [FmOr (FmSub s tau t1 t2) D; FmNot (FmSub s tau t1 t2)]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] | |].
      * apply ND_BotE; [exact HwD |].
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx | constructor; [exact HwA | exact HDel] | right; right; left; reflexivity]
          | apply ND_Hyp; [exact Hctx | constructor; [exact HwA | exact HDel] | left; reflexivity] ].
      * apply ND_Hyp; [exact Hctx | constructor; [exact HwD | exact HDel] | left; reflexivity].
  - (* FmAnd *)
    destruct (wf_fm_and_inv _ _ _ HwA) as [Hwa Hwb].
    destruct (IHa G0 D HwD Hwa) as [Ha1 Ha2].
    destruct (IHb G0 D HwD Hwb) as [Hb1 Hb2].
    pose proof (wf_fm_friedman_tr a G0 D HwD Hwa) as HwaD.
    pose proof (wf_fm_friedman_tr b G0 D HwD Hwb) as HwbD.
    pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
    simpl; split.
    + apply ipv_to_prv, ND_ImpI; [exact HwA |].
      set (Del := [FmAnd a b]); assert (HDel : Forall (wf_fm G0) Del) by (constructor; [exact HwA | constructor]).
      apply ND_AndI.
      * eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Ha1] | eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity]].
      * eapply ND_ImpE; [apply prv_to_ipv; [exact HDel | exact Hb1] | eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity]].
    + apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [apply WF_And; auto |].
      set (Del := [FmAnd (friedman_tr D a) (friedman_tr D b); FmNot (FmAnd a b)]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [apply WF_And; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd a G0 Del HDa Hwa HDel) | |].
      * set (Del1 := a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [exact Hwa | exact HDel]).
        eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd b G0 Del1 HDb Hwb HDel1) | |].
        -- set (Del2 := b :: Del1); assert (HDel2 : Forall (wf_fm G0) Del2) by (constructor; [exact Hwb | exact HDel1]).
           apply ND_BotE; [exact HwD |].
           eapply ND_ImpE;
             [ apply ND_Hyp; [exact Hctx | exact HDel2 | right; right; right; left; reflexivity]
             | apply ND_AndI;
                 [ apply ND_Hyp; [exact Hctx | exact HDel2 | right; left; reflexivity]
                 | apply ND_Hyp; [exact Hctx | exact HDel2 | left; reflexivity] ] ].
        -- set (Del2 := FmNot b :: Del1); assert (HDel2 : Forall (wf_fm G0) Del2) by (constructor; [apply wf_fm_Not; exact Hwb | exact HDel1]).
           eapply ND_ImpE;
             [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDel2 | exact Hb2] | apply ND_Hyp; [exact Hctx | exact HDel2 | left; reflexivity]]
             | eapply ND_AndE2; apply ND_Hyp; [exact Hctx | exact HDel2 | right; right; left; reflexivity] ].
      * set (Del1 := FmNot a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [apply wf_fm_Not; exact Hwa | exact HDel]).
        eapply ND_ImpE;
          [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Ha2] | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity]]
          | eapply ND_AndE1; apply ND_Hyp; [exact Hctx | exact HDel1 | right; left; reflexivity] ].
  - (* FmOr *)
    destruct (wf_fm_or_inv _ _ _ HwA) as [Hwa Hwb].
    destruct (IHa G0 D HwD Hwa) as [Ha1 Ha2].
    destruct (IHb G0 D HwD Hwb) as [Hb1 Hb2].
    pose proof (wf_fm_friedman_tr a G0 D HwD Hwa) as HwaD.
    pose proof (wf_fm_friedman_tr b G0 D HwD Hwb) as HwbD.
    pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
    simpl; split.
    + apply ipv_to_prv, ND_ImpI; [exact HwA |].
      set (Del := [FmOr a b]); assert (HDel : Forall (wf_fm G0) Del) by (constructor; [exact HwA | constructor]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] | |].
      * apply ND_OrI1; [exact HwbD |].
        eapply ND_ImpE;
          [ apply prv_to_ipv; [constructor; [exact Hwa | exact HDel] | exact Ha1]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel] | left; reflexivity] ].
      * apply ND_OrI2; [exact HwaD |].
        eapply ND_ImpE;
          [ apply prv_to_ipv; [constructor; [exact Hwb | exact HDel] | exact Hb1]
          | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HDel] | left; reflexivity] ].
    + apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [apply WF_Or; auto |].
      set (Del := [FmOr (friedman_tr D a) (friedman_tr D b); FmNot (FmOr a b)]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HDel | left; reflexivity] | |].
      * set (Del1 := friedman_tr D a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [exact HwaD | exact HDel]).
        assert (Hna : muIPV_nd G0 Del1 (FmNot a)).
        { apply ND_ImpI; [exact Hwa |].
          eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel1] | right; right; right; left; reflexivity]
            | apply ND_OrI1; [exact Hwb | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel1] | left; reflexivity]] ]. }
        eapply ND_ImpE;
          [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Ha2] | exact Hna]
          | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity] ].
      * set (Del1 := friedman_tr D b :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [exact HwbD | exact HDel]).
        assert (Hnb : muIPV_nd G0 Del1 (FmNot b)).
        { apply ND_ImpI; [exact Hwb |].
          eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HDel1] | right; right; right; left; reflexivity]
            | apply ND_OrI2; [exact Hwa | apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HDel1] | left; reflexivity]] ]. }
        eapply ND_ImpE;
          [ eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Hb2] | exact Hnb]
          | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity] ].
  - (* FmImp *)
    destruct (wf_fm_imp_inv _ _ _ HwA) as [Hwa Hwb].
    destruct (IHa G0 D HwD Hwa) as [Ha1 Ha2].
    destruct (IHb G0 D HwD Hwb) as [Hb1 Hb2].
    pose proof (wf_fm_friedman_tr a G0 D HwD Hwa) as HwaD.
    pose proof (wf_fm_friedman_tr b G0 D HwD Hwb) as HwbD.
    pose proof (friedman_d_implies b G0 D HwD Hwb) as HDb_imp.
    pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
    simpl; split.
    + apply ipv_to_prv, ND_ImpI; [exact HwA |].
      apply ND_ImpI; [exact HwaD |].
      set (Del := [friedman_tr D a; FmImp a b]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [exact HwaD | constructor; [exact HwA | constructor]]).
      eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd a G0 Del HDa Hwa HDel) | |].
      * set (Del1 := a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [exact Hwa | exact HDel]).
        eapply ND_ImpE;
          [ apply prv_to_ipv; [exact HDel1 | exact Hb1]
          | eapply ND_ImpE;
              [ apply ND_Hyp; [exact Hctx | exact HDel1 | right; right; left; reflexivity]
              | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity] ] ].
      * set (Del1 := FmNot a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [apply wf_fm_Not; exact Hwa | exact HDel]).
        eapply ND_ImpE;
          [ apply prv_to_ipv; [exact HDel1 | exact HDb_imp]
          | eapply ND_ImpE;
              [ eapply ND_ImpE;
                  [ apply prv_to_ipv; [exact HDel1 | exact Ha2]
                  | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity] ]
              | apply ND_Hyp; [exact Hctx | exact HDel1 | right; left; reflexivity] ] ].
    + apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
      apply ND_ImpI; [apply WF_Imp; auto |].
      set (Del := [FmImp (friedman_tr D a) (friedman_tr D b); FmNot (FmImp a b)]).
      assert (HDel : Forall (wf_fm G0) Del) by (constructor; [apply WF_Imp; auto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
      eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd a G0 Del HDa Hwa HDel) | |].
      * set (Del1 := a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [exact Hwa | exact HDel]).
        assert (Hnb : muIPV_nd G0 Del1 (FmNot b)).
        { apply ND_ImpI; [exact Hwb |].
          eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwb | exact HDel1] | right; right; right; left; reflexivity]
            | apply ND_ImpI; [exact Hwa | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | constructor; [exact Hwb | exact HDel1]] | right; left; reflexivity]] ]. }
        assert (HaD : muIPV_nd G0 Del1 (friedman_tr D a))
          by (eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Ha1] | apply ND_Hyp; [exact Hctx | exact HDel1 | left; reflexivity]]).
        assert (HbD : muIPV_nd G0 Del1 (friedman_tr D b))
          by (eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HDel1 | right; left; reflexivity] | exact HaD]).
        eapply ND_ImpE; [eapply ND_ImpE; [apply prv_to_ipv; [exact HDel1 | exact Hb2] | exact Hnb] | exact HbD].
      * set (Del1 := FmNot a :: Del); assert (HDel1 : Forall (wf_fm G0) Del1) by (constructor; [apply wf_fm_Not; exact Hwa | exact HDel]).
        apply ND_BotE; [exact HwD |].
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx | exact HDel1 | right; right; left; reflexivity]
          | apply ND_ImpI; [exact Hwa |
              apply ND_BotE; [exact Hwb |
                eapply ND_ImpE;
                  [ apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel1] | right; left; reflexivity]
                  | apply ND_Hyp; [exact Hctx | constructor; [exact Hwa | exact HDel1] | left; reflexivity] ] ] ] ].
  - (* D0_BForallSub *)
    destruct (wf_fm_BForallSub_inv _ _ _ _ _ HwA) as [Hcs [_ [Hu Hwbody]]].
    pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
    set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
    set (Sub0 := FmSub s tau (TmVar 0) (tm_shift u)).
    assert (HwSub0 : wf_fm G1 Sub0)
      by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto]).
    destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
    assert (Hg1 : muIPV_prv G1 (FmImp Sub0 (friedman_tr D1 Sub0))) by (simpl; apply H_OrI1; auto).
    assert (Hg2 : muIPV_prv G1 (FmImp (FmNot Sub0) (FmImp (friedman_tr D1 Sub0) D1))).
    { simpl; apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSub0 |].
      apply ND_ImpI; [apply WF_Or; auto |].
      set (Del := [FmOr Sub0 D1; FmNot Sub0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; auto | constructor]]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
      - apply ND_BotE; [exact HwD1 | eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | right; right; left; reflexivity] | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | left; reflexivity]]].
      - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
    exact (friedman_guarded_forall G0 D s Sub0 body Hcs HwD HwSub0 Hwbody HDb
             (D0_BExistsSub s tau u (FmNot body) (is_Delta0_Not body HDb))
             Hg1 Hg2 Hb1 Hb2 (D0_Sub s tau (TmVar 0) (tm_shift u))).
  - (* D0_BExistsSub *)
    destruct (wf_fm_BExistsSub_inv _ _ _ _ _ HwA) as [Hcs [_ [Hu Hwbody]]].
    pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
    set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
    set (Sub0 := FmSub s tau (TmVar 0) (tm_shift u)).
    assert (HwSub0 : wf_fm G1 Sub0)
      by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto]).
    destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
    assert (Hg1 : muIPV_prv G1 (FmImp Sub0 (friedman_tr D1 Sub0))) by (simpl; apply H_OrI1; auto).
    assert (Hg2 : muIPV_prv G1 (FmImp (FmNot Sub0) (FmImp (friedman_tr D1 Sub0) D1))).
    { simpl; apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSub0 |].
      apply ND_ImpI; [apply WF_Or; auto |].
      set (Del := [FmOr Sub0 D1; FmNot Sub0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; auto | constructor]]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
      - apply ND_BotE; [exact HwD1 | eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | right; right; left; reflexivity] | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | left; reflexivity]]].
      - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
    exact (friedman_guarded_exists G0 D s Sub0 body Hcs HwD HwSub0 Hwbody
             (D0_Sub s tau (TmVar 0) (tm_shift u)) Hg1 Hg2 Hb1 Hb2).
  - (* D0_BForallStrictSub *)
    destruct (ty_eqb s tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ HwA) as [Hcs [Hu Hwbody]].
      pose proof (wf_fm_wf_ctx _ _ HwD) as Hctx.
      set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
      set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
      destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
      set (St0 := FmAnd (FmSub s s (TmVar 0) (tm_shift u)) (FmNot (FmEq s (TmVar 0) (tm_shift u)))).
      assert (HwSt0 : wf_fm G1 St0)
        by (apply WF_And; [apply WF_Sub | apply wf_fm_Not, WF_Eq]; (apply T_Var; [exact Hctx1 | reflexivity]) || (apply has_type_weaken; auto)).
      assert (HD0_St0 : is_Delta0 St0)
        by (apply D0_And; [apply D0_Sub | apply is_Delta0_Not, D0_Eq]).
      (* Prove Hg1 and Hg2 for St0 *)
      assert (Hg1 : muIPV_prv G1 (FmImp St0 (friedman_tr D1 St0))).
      { simpl; apply ipv_to_prv, ND_ImpI; [exact HwSt0 |].
        set (Del := [St0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact HwSt0 | constructor]).
        apply ND_AndI.
        - apply ND_OrI1; [exact HwD1 | eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity]].
        - apply ND_ImpI; [apply WF_Or; [apply WF_Eq; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto] | exact HwD1] |].
          set (Del1 := FmOr (FmEq s (TmVar 0) (tm_shift u)) D1 :: Del).
          assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [apply WF_Or; [apply WF_Eq; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto] | exact HwD1] | exact HDel]).
          eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity] | |].
          + set (HwEq0 := WF_Eq G1 s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
            apply ND_BotE; [exact HwD1 |].
            eapply ND_ImpE;
              [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | constructor; [exact HwEq0 | exact HDel1] | right; right; left; reflexivity]
              | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwEq0 | exact HDel1] | left; reflexivity] ].
          + apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel1] | left; reflexivity]. }
      assert (Hg2 : muIPV_prv G1 (FmImp (FmNot St0) (FmImp (friedman_tr D1 St0) D1))).
      { set (HwSub0 := WF_Sub G1 s s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
        set (HwEq0 := WF_Eq G1 s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
        pose proof (wf_fm_friedman_tr St0 G1 D1 HwD1 HwSt0) as HwSt0D.
        apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSt0 |].
        apply ND_ImpI; [exact HwSt0D |].
        set (Del := [friedman_tr D1 St0; FmNot St0]).
        assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact HwSt0D | constructor; [apply wf_fm_Not; exact HwSt0 | constructor]]).
        eapply ND_OrE; [eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
        - set (Del1 := FmSub s s (TmVar 0) (tm_shift u) :: Del).
          assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [exact HwSub0 | exact HDel]).
          eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd (FmEq s (TmVar 0) (tm_shift u)) G1 Del1 (D0_Eq _ _ _) HwEq0 HDel1) | |].
          + set (Del2 := FmEq s (TmVar 0) (tm_shift u) :: Del1); assert (HDel2 : Forall (wf_fm G1) Del2) by (constructor; [exact HwEq0 | exact HDel1]).
            eapply ND_ImpE;
              [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; right; left; reflexivity]
              | apply ND_OrI1; [exact HwD1 | apply ND_Hyp; [exact Hctx1 | exact HDel2 | left; reflexivity]] ].
          + set (Del2 := FmNot (FmEq s (TmVar 0) (tm_shift u)) :: Del1); assert (HDel2 : Forall (wf_fm G1) Del2) by (constructor; [apply wf_fm_Not; exact HwEq0 | exact HDel1]).
            apply ND_BotE; [exact HwD1 |].
            eapply ND_ImpE;
              [ apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; right; right; left; reflexivity]
              | apply ND_AndI;
                  [ apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; left; reflexivity]
                  | apply ND_Hyp; [exact Hctx1 | exact HDel2 | left; reflexivity] ] ].
        - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
      assert (HDexN : is_Delta0 (FmExists s (FmAnd St0 (FmNot body)))).
      { change (FmExists s (FmAnd St0 (FmNot body))) with (FmBExistsStrictSub s s u (FmNot body)) ||
          (pose proof (D0_BExistsStrictSub s s u (FmNot body) (is_Delta0_Not body HDb)) as H0;
           unfold FmBExistsStrictSub, FmStrictSub in H0; rewrite ty_eqb_refl in H0; exact H0). }
      unfold FmBForallStrictSub, FmStrictSub; rewrite ty_eqb_refl.
      exact (friedman_guarded_forall G0 D s St0 body Hcs HwD HwSt0 Hwbody HDb HDexN Hg1 Hg2 Hb1 Hb2 HD0_St0).
    + rewrite (FmBForallStrictSub_diff s tau u body Est) in HwA |- *.
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ HwA) as [Hcs [_ [Hu Hwbody]]].
      set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [exact Hcs | eapply wf_fm_wf_ctx; exact HwD]).
      set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
      set (Sub0 := FmSub s tau (TmVar 0) (tm_shift u)).
      assert (HwSub0 : wf_fm G1 Sub0)
        by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto]).
      destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
      assert (Hg1 : muIPV_prv G1 (FmImp Sub0 (friedman_tr D1 Sub0))) by (simpl; apply H_OrI1; auto).
      assert (Hg2 : muIPV_prv G1 (FmImp (FmNot Sub0) (FmImp (friedman_tr D1 Sub0) D1))).
      { simpl; apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSub0 |].
        apply ND_ImpI; [apply WF_Or; auto |].
        set (Del := [FmOr Sub0 D1; FmNot Sub0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; auto | constructor]]).
        eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
        - apply ND_BotE; [exact HwD1 | eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | right; right; left; reflexivity] | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | left; reflexivity]]].
        - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
      exact (friedman_guarded_forall G0 D s Sub0 body Hcs HwD HwSub0 Hwbody HDb
               (D0_BExistsSub s tau u (FmNot body) (is_Delta0_Not body HDb))
               Hg1 Hg2 Hb1 Hb2 (D0_Sub s tau (TmVar 0) (tm_shift u))).
  - (* D0_BExistsStrictSub *)
    destruct (ty_eqb s tau) eqn:Est.
    + apply ty_eqb_eq in Est; subst tau.
      destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ HwA) as [Hcs [Hu Hwbody]].
      set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [exact Hcs | eapply wf_fm_wf_ctx; exact HwD]).
      set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
      destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
      set (St0 := FmAnd (FmSub s s (TmVar 0) (tm_shift u)) (FmNot (FmEq s (TmVar 0) (tm_shift u)))).
      assert (HwSt0 : wf_fm G1 St0)
        by (apply WF_And; [apply WF_Sub | apply wf_fm_Not, WF_Eq]; (apply T_Var; [exact Hctx1 | reflexivity]) || (apply has_type_weaken; auto)).
      assert (HD0_St0 : is_Delta0 St0)
        by (apply D0_And; [apply D0_Sub | apply is_Delta0_Not, D0_Eq]).
      assert (Hg1 : muIPV_prv G1 (FmImp St0 (friedman_tr D1 St0))).
      { simpl; apply ipv_to_prv, ND_ImpI; [exact HwSt0 |].
        set (Del := [St0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact HwSt0 | constructor]).
        apply ND_AndI.
        - apply ND_OrI1; [exact HwD1 | eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity]].
        - apply ND_ImpI; [apply WF_Or; [apply WF_Eq; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto] | exact HwD1] |].
          set (Del1 := FmOr (FmEq s (TmVar 0) (tm_shift u)) D1 :: Del).
          assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [apply WF_Or; [apply WF_Eq; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto] | exact HwD1] | exact HDel]).
          eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel1 | left; reflexivity] | |].
          + set (HwEq0 := WF_Eq G1 s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
            apply ND_BotE; [exact HwD1 |].
            eapply ND_ImpE;
              [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | constructor; [exact HwEq0 | exact HDel1] | right; right; left; reflexivity]
              | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwEq0 | exact HDel1] | left; reflexivity] ].
          + apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel1] | left; reflexivity]. }
      assert (Hg2 : muIPV_prv G1 (FmImp (FmNot St0) (FmImp (friedman_tr D1 St0) D1))).
      { set (HwSub0 := WF_Sub G1 s s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
        set (HwEq0 := WF_Eq G1 s (TmVar 0) (tm_shift u) (T_Var G1 0 s Hctx1 eq_refl) (has_type_weaken G0 s u s Hcs Hu)).
        pose proof (wf_fm_friedman_tr St0 G1 D1 HwD1 HwSt0) as HwSt0D.
        apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSt0 |].
        apply ND_ImpI; [exact HwSt0D |].
        set (Del := [friedman_tr D1 St0; FmNot St0]).
        assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact HwSt0D | constructor; [apply wf_fm_Not; exact HwSt0 | constructor]]).
        eapply ND_OrE; [eapply ND_AndE1; apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
        - set (Del1 := FmSub s s (TmVar 0) (tm_shift u) :: Del).
          assert (HDel1 : Forall (wf_fm G1) Del1) by (constructor; [exact HwSub0 | exact HDel]).
          eapply ND_OrE; [apply (thm_5_2_lem_Delta0_nd (FmEq s (TmVar 0) (tm_shift u)) G1 Del1 (D0_Eq _ _ _) HwEq0 HDel1) | |].
          + set (Del2 := FmEq s (TmVar 0) (tm_shift u) :: Del1); assert (HDel2 : Forall (wf_fm G1) Del2) by (constructor; [exact HwEq0 | exact HDel1]).
            eapply ND_ImpE;
              [ eapply ND_AndE2; apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; right; left; reflexivity]
              | apply ND_OrI1; [exact HwD1 | apply ND_Hyp; [exact Hctx1 | exact HDel2 | left; reflexivity]] ].
          + set (Del2 := FmNot (FmEq s (TmVar 0) (tm_shift u)) :: Del1); assert (HDel2 : Forall (wf_fm G1) Del2) by (constructor; [apply wf_fm_Not; exact HwEq0 | exact HDel1]).
            apply ND_BotE; [exact HwD1 |].
            eapply ND_ImpE;
              [ apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; right; right; left; reflexivity]
              | apply ND_AndI;
                  [ apply ND_Hyp; [exact Hctx1 | exact HDel2 | right; left; reflexivity]
                  | apply ND_Hyp; [exact Hctx1 | exact HDel2 | left; reflexivity] ] ].
        - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
      unfold FmBExistsStrictSub, FmStrictSub; rewrite ty_eqb_refl.
      exact (friedman_guarded_exists G0 D s St0 body Hcs HwD HwSt0 Hwbody HD0_St0 Hg1 Hg2 Hb1 Hb2).
    + rewrite (FmBExistsStrictSub_diff s tau u body Est) in HwA |- *.
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ HwA) as [Hcs [_ [Hu Hwbody]]].
      set (G1 := s :: G0); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; [exact Hcs | eapply wf_fm_wf_ctx; exact HwD]).
      set (D1 := fm_shift D); assert (HwD1 : wf_fm G1 D1) by (apply wf_fm_weaken; auto).
      set (Sub0 := FmSub s tau (TmVar 0) (tm_shift u)).
      assert (HwSub0 : wf_fm G1 Sub0)
        by (apply WF_Sub; [apply T_Var; [exact Hctx1 | reflexivity] | apply has_type_weaken; auto]).
      destruct (IHb G1 D1 HwD1 Hwbody) as [Hb1 Hb2].
      assert (Hg1 : muIPV_prv G1 (FmImp Sub0 (friedman_tr D1 Sub0))) by (simpl; apply H_OrI1; auto).
      assert (Hg2 : muIPV_prv G1 (FmImp (FmNot Sub0) (FmImp (friedman_tr D1 Sub0) D1))).
      { simpl; apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwSub0 |].
        apply ND_ImpI; [apply WF_Or; auto |].
        set (Del := [FmOr Sub0 D1; FmNot Sub0]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [apply WF_Or; auto | constructor; [apply wf_fm_Not; auto | constructor]]).
        eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
        - apply ND_BotE; [exact HwD1 | eapply ND_ImpE; [apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | right; right; left; reflexivity] | apply ND_Hyp; [exact Hctx1 | constructor; [exact HwSub0 | exact HDel] | left; reflexivity]]].
        - apply ND_Hyp; [exact Hctx1 | constructor; [exact HwD1 | exact HDel] | left; reflexivity]. }
      exact (friedman_guarded_exists G0 D s Sub0 body Hcs HwD HwSub0 Hwbody
               (D0_Sub s tau (TmVar 0) (tm_shift u)) Hg1 Hg2 Hb1 Hb2).
Qed.

(** Context-renaming-indexed soundness of Friedman's A-translation on [\mu\mathsf{IPV}]. *)
Local Lemma muIPV_friedman_sound : forall G0 psi,
  muIPV_prv G0 psi ->
  forall G C G_ext xi,
    wf_ctx G = true ->
    wf_fm G C ->
    wf_ctx G_ext = true ->
    (forall x a, nth_error G0 x = Some a -> nth_error (G_ext ++ G) (xi x) = Some a) ->
    muIPV_prv (G_ext ++ G) (friedman_tr (iter_fm_shift (length G_ext) C) (fm_ren xi psi)).
Proof.
  intros G0 psi Hprv.
  remember Intuitionistic as m0 eqn:Em.
  induction Hprv; subst; try discriminate;
    intros G_base C G_ext xi Hctx_base HwC Hctx_ext Hxi.
  - pose proof (muPV_axiom_wf Intuitionistic G phi H) as HwA.
    pose proof (muPV_axiom_Delta0 Intuitionistic G phi H) as HD0A.
    assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (hilbert_ren Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  G (G_ext ++ G_base) xi phi (H_Ax _ _ _ _ H) Hctx_all Hxi) as HA_ren.
    pose proof (wf_fm_ren G (G_ext ++ G_base) xi phi HwA Hctx_all Hxi) as HwA_ren.
    pose proof (is_Delta0_ren phi xi HD0A) as HD0A_ren.
    destruct (friedman_Delta0_exact (fm_ren xi phi) HD0A_ren (G_ext ++ G_base)
                (iter_fm_shift (length G_ext) C) HwD HwA_ren) as [Hfwd _].
    eapply H_MP; [exact HA_ren | exact Hfwd].
  - simpl; apply H_Top; rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (wf_fm_ren G (G_ext ++ G_base) xi phi H Hctx_all Hxi) as Hwphi.
    simpl; apply friedman_d_implies; [exact HwD | exact Hwphi].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_K; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_S; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_AndI; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_AndE1; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_AndE2; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_OrI1; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_OrI2; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    simpl; apply H_OrE; apply wf_fm_friedman_tr; auto; eapply wf_fm_ren; eauto.
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (has_type_closed _ _ _ H0) as Hcs.
    pose proof (has_type_ren G (G_ext ++ G_base) xi t sigma H0 Hctx_all Hxi) as Ht'.
    assert (Hwphi' : wf_fm (sigma :: G_ext ++ G_base) (fm_ren (up_ren xi) phi)).
    { apply (wf_fm_ren (sigma :: G) (sigma :: G_ext ++ G_base) (up_ren xi) phi H);
        [apply wf_ctx_cons; auto | intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth]]. }
    assert (Hsub_eq : fm_ren xi (fm_subst0 t phi) = fm_subst0 (tm_ren xi t) (fm_ren (up_ren xi) phi)).
    { unfold fm_subst0; rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|x]; reflexivity. }
    simpl fm_ren; rewrite Hsub_eq.
    simpl friedman_tr; rewrite <- fm_subst0_friedman_tr.
    apply H_ForallElim; [apply wf_fm_friedman_tr; [apply wf_fm_weaken; auto | exact Hwphi'] | exact Ht'].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (has_type_closed _ _ _ H0) as Hcs.
    pose proof (has_type_ren G (G_ext ++ G_base) xi t sigma H0 Hctx_all Hxi) as Ht'.
    assert (Hwphi' : wf_fm (sigma :: G_ext ++ G_base) (fm_ren (up_ren xi) phi)).
    { apply (wf_fm_ren (sigma :: G) (sigma :: G_ext ++ G_base) (up_ren xi) phi H);
        [apply wf_ctx_cons; auto | intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth]]. }
    assert (Hsub_eq : fm_ren xi (fm_subst0 t phi) = fm_subst0 (tm_ren xi t) (fm_ren (up_ren xi) phi)).
    { unfold fm_subst0; rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|x]; reflexivity. }
    simpl fm_ren; rewrite Hsub_eq.
    simpl friedman_tr; rewrite <- fm_subst0_friedman_tr.
    pose proof (wf_fm_friedman_tr (fm_ren (up_ren xi) phi) (sigma :: G_ext ++ G_base)
                  (fm_shift (iter_fm_shift (length G_ext) C)) (wf_fm_weaken _ _ _ Hcs HwD) Hwphi') as HwF.
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [ apply H_ExistsIntro; [exact HwF | exact Ht']
      | apply H_OrI1; [apply WF_Exists; [exact Hcs | exact HwF] | exact HwD] ].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (has_type_ren G (G_ext ++ G_base) xi t sigma H Hctx_all Hxi) as Ht'.
    simpl; eapply H_MP; [apply H_EqRefl; exact Ht' | apply H_OrI1; [apply WF_Eq; exact Ht' | exact HwD]].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (has_type_closed _ _ _ H) as Hcs.
    pose proof (has_type_ren G (G_ext ++ G_base) xi s sigma H Hctx_all Hxi) as Hs'.
    pose proof (has_type_ren G (G_ext ++ G_base) xi t sigma H0 Hctx_all Hxi) as Ht'.
    assert (Hwphi' : wf_fm (sigma :: G_ext ++ G_base) (fm_ren (up_ren xi) phi)).
    { apply (wf_fm_ren (sigma :: G) (sigma :: G_ext ++ G_base) (up_ren xi) phi H1);
        [apply wf_ctx_cons; auto | intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth]]. }
    assert (Hsub_s : fm_ren xi (fm_subst0 s phi) = fm_subst0 (tm_ren xi s) (fm_ren (up_ren xi) phi)).
    { unfold fm_subst0; rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|x]; reflexivity. }
    assert (Hsub_t : fm_ren xi (fm_subst0 t phi) = fm_subst0 (tm_ren xi t) (fm_ren (up_ren xi) phi)).
    { unfold fm_subst0; rewrite fm_ren_subst, fm_subst_ren; apply fm_subst_ext; intros [|x]; reflexivity. }
    simpl fm_ren; rewrite Hsub_s, Hsub_t; simpl friedman_tr.
    set (D := iter_fm_shift (length G_ext) C).
    pose proof (wf_fm_friedman_tr (fm_ren (up_ren xi) phi) (sigma :: G_ext ++ G_base)
                  (fm_shift D) (wf_fm_weaken _ _ _ Hcs HwD) Hwphi') as HwF.
    pose proof (H_EqRepl Intuitionistic (muPV_axiom Intuitionistic) (G_ext ++ G_base) sigma
                  (tm_ren xi s) (tm_ren xi t) (friedman_tr (fm_shift D) (fm_ren (up_ren xi) phi))
                  Hs' Ht' HwF) as HreplF.
    rewrite !fm_subst0_friedman_tr in HreplF.
    assert (Hwt_sub : wf_fm (G_ext ++ G_base) (fm_subst0 (tm_ren xi t) (fm_ren (up_ren xi) phi)))
      by (eapply wf_fm_subst0; [exact Hwphi' | exact Ht']).
    assert (Hws_sub : wf_fm (G_ext ++ G_base) (fm_subst0 (tm_ren xi s) (fm_ren (up_ren xi) phi)))
      by (eapply wf_fm_subst0; [exact Hwphi' | exact Hs']).
    pose proof (friedman_d_implies _ (G_ext ++ G_base) D HwD Hwt_sub) as HD_imp.
    assert (HD_branch : muIPV_prv (G_ext ++ G_base)
      (FmImp D (FmImp (friedman_tr D (fm_subst0 (tm_ren xi s) (fm_ren (up_ren xi) phi)))
                      (friedman_tr D (fm_subst0 (tm_ren xi t) (fm_ren (up_ren xi) phi)))))).
    { eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ exact HD_imp
        | apply H_K; [apply wf_fm_friedman_tr; auto | apply wf_fm_friedman_tr; auto] ]. }
    eapply H_MP;
      [ exact HD_branch
      | eapply H_MP;
          [ exact HreplF
          | apply H_OrE;
              [ apply WF_Eq; auto
              | exact HwD
              | apply WF_Imp; [apply wf_fm_friedman_tr; auto | apply wf_fm_friedman_tr; auto] ] ] ].
  - unfold fm_shift; rewrite fm_ren_comp.
    apply (IHHprv G_base C G_ext (fun x => xi (S x)) Hctx_base HwC Hctx_ext).
    intros x a Hnth; apply (Hxi (S x) a Hnth).
  - pose proof (IHHprv1 G_base C G_ext xi Hctx_base HwC Hctx_ext Hxi) as H1.
    pose proof (IHHprv2 G_base C G_ext xi Hctx_base HwC Hctx_ext Hxi) as H2.
    simpl in H2; eapply H_MP; [exact H1 | exact H2].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (wf_fm_ren G (G_ext ++ G_base) xi psi H0 Hctx_all Hxi) as Hwpsi'.
    assert (Hctx_ext' : wf_ctx (sigma :: G_ext) = true) by (apply wf_ctx_cons; auto).
    assert (Hxi' : forall x a, nth_error (sigma :: G) x = Some a ->
                               nth_error ((sigma :: G_ext) ++ G_base) (up_ren xi x) = Some a)
      by (intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth]).
    pose proof (IHHprv G_base C (sigma :: G_ext) (up_ren xi) Hctx_base HwC Hctx_ext' Hxi') as Hstep.
    simpl in Hstep.
    assert (Hsh_eq : friedman_tr (fm_shift (iter_fm_shift (length G_ext) C)) (fm_ren (up_ren xi) (fm_shift psi)) =
                     fm_shift (friedman_tr (iter_fm_shift (length G_ext) C) (fm_ren xi psi))).
    { unfold fm_shift; rewrite fm_ren_friedman_tr; f_equal; rewrite !fm_ren_comp; apply fm_ren_ext; intro x; reflexivity. }
    rewrite Hsh_eq in Hstep.
    simpl; apply H_ForallGen; [exact H | apply wf_fm_friedman_tr; auto | exact Hstep].
  - assert (Hctx_all : wf_ctx (G_ext ++ G_base) = true)
      by (rewrite wf_ctx_app_iff, Hctx_ext, Hctx_base; reflexivity).
    pose proof (wf_fm_iter_shift G_ext G_base C Hctx_ext HwC) as HwD.
    pose proof (wf_fm_ren G (G_ext ++ G_base) xi psi H0 Hctx_all Hxi) as Hwpsi'.
    pose proof (wf_fm_friedman_tr (fm_ren xi psi) (G_ext ++ G_base) _ HwD Hwpsi') as HwpsiF.
    assert (Hctx_ext' : wf_ctx (sigma :: G_ext) = true) by (apply wf_ctx_cons; auto).
    assert (Hxi' : forall x a, nth_error (sigma :: G) x = Some a ->
                               nth_error ((sigma :: G_ext) ++ G_base) (up_ren xi x) = Some a)
      by (intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth]).
    pose proof (IHHprv G_base C (sigma :: G_ext) (up_ren xi) Hctx_base HwC Hctx_ext' Hxi') as Hstep.
    simpl in Hstep.
    assert (Hsh_eq : friedman_tr (fm_shift (iter_fm_shift (length G_ext) C)) (fm_ren (up_ren xi) (fm_shift psi)) =
                     fm_shift (friedman_tr (iter_fm_shift (length G_ext) C) (fm_ren xi psi))).
    { unfold fm_shift; rewrite fm_ren_friedman_tr; f_equal; rewrite !fm_ren_comp; apply fm_ren_ext; intro x; reflexivity. }
    rewrite Hsh_eq in Hstep.
    pose proof (H_ExistsElim Intuitionistic _ (G_ext ++ G_base) sigma _ _ H HwpsiF Hstep) as HexE.
    pose proof (friedman_d_implies (fm_ren xi psi) (G_ext ++ G_base) _ HwD Hwpsi') as HD_psi.
    pose proof (hilbert_wf Intuitionistic _ _ _ (muPV_axiom_wf Intuitionistic) HexE) as HwExImp.
    destruct (wf_fm_imp_inv _ _ _ HwExImp) as [HwExF _].
    simpl; eapply H_MP; [exact HD_psi | eapply H_MP; [exact HexE | apply H_OrE; [exact HwExF | exact HwD | exact HwpsiF]]].
Qed.

(** Open-context single-existential core of Theorem 5.3(a). *)
Local Lemma thm_5_3_a_single_exists : forall G B psi,
  is_Delta0 psi ->
  muPV_prv G (FmExists B psi) ->
  muIPV_prv G (FmExists B psi).
Proof.
  intros G B psi HD0 Hcl.
  pose proof (hilbert_wf Classical _ _ _ (muPV_axiom_wf Classical) Hcl) as HwEx.
  pose proof (wf_fm_wf_ctx _ _ HwEx) as Hctx.
  destruct (wf_fm_exists_inv _ _ _ HwEx) as [HcB Hwpsi].
  set (G1 := B :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  set (E := FmEq TyTwo (chi_Delta0 psi) TmTrue).
  assert (HwE : wf_fm G1 E)
    by (apply WF_Eq; [apply has_type_chi_Delta0; [exact HD0 | exact Hwpsi] | apply has_type_True; exact Hctx1]).
  set (C := FmExists B E).
  assert (HwC : wf_fm G C) by (apply WF_Exists; auto).
  pose proof (thm_5_2_char_iff psi G1 HD0 Hwpsi) as Hiff_E.
  (* Step 1: muPV_prv G C *)
  assert (Hcl_E : muPV_prv G C).
  { assert (Himp_cl : muPV_prv G (FmImp (FmExists B psi) C)).
    { apply muIPV_to_muPV.
      apply H_ExistsElim; [exact HcB | exact HwC |].
      apply ipv_to_prv, ND_ImpI; [exact Hwpsi |].
      set (Del := [psi]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact Hwpsi | constructor]).
      assert (HE0 : muIPV_nd G1 Del E)
        by (eapply nd_iff_l; [apply prv_to_ipv; [exact HDel | exact Hiff_E] | apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity]]).
      assert (HwE_sh : wf_fm (B :: G1) (fm_ren (up_ren S) E))
        by (apply (wf_fm_ren G1 (B :: G1) (up_ren S) E HwE); [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]).
      eapply (ND_ExistsI Intuitionistic _ G1 Del B (fm_ren (up_ren S) E) (TmVar 0)
                HwE_sh (T_Var G1 0 B Hctx1 eq_refl)).
      assert (Heq_E : fm_subst0 (TmVar 0) (fm_ren (up_ren S) E) = E).
      { unfold fm_subst0; rewrite fm_subst_ren.
        transitivity (fm_subst TmVar E); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
      rewrite Heq_E; exact HE0. }
    eapply H_MP; [exact Hcl | exact Himp_cl]. }
  (* Step 2: Gödel-Gentzen negative translation into muIPV *)
  assert (Hgg : muIPV_prv G (gg_neg C)).
  { apply (hilbert_gg_neg_gen (muPV_axiom Classical) (muPV_axiom Intuitionistic)
             (muPV_axiom_wf Classical) (muPV_axiom_wf Intuitionistic)); [| exact Hcl_E].
    intros G0 theta Hax.
    pose proof (muPV_axiom_wf Classical G0 theta Hax) as Hw0.
    pose proof (muPV_axiom_Delta0 Classical G0 theta Hax) as Hd0.
    pose proof (prv_to_ipv G0 [] theta (Forall_nil _) (muPV_classical_ax_in_muIPV G0 theta Hax)) as Hth_nd.
    apply ipv_to_prv.
    exact (nd_iff_l _ _ _ _ _ _ (Delta0_iff_gg_neg_nd theta G0 [] Hd0 Hw0 (Forall_nil _)) Hth_nd). }
  (* Step 3: Friedman A-translation at C := FmExists B E *)
  pose proof (muIPV_friedman_sound G (gg_neg C) Hgg G C [] (fun x => x) Hctx HwC eq_refl
                (fun x a Hnth => Hnth)) as Hfr.
  rewrite fm_ren_id in Hfr; simpl iter_fm_shift in Hfr.
  change (friedman_tr C (gg_neg C))
    with (FmImp (FmForall B (FmImp (FmImp (FmImp (FmOr E (fm_shift C)) (fm_shift C)) (fm_shift C)) (fm_shift C))) C)
    in Hfr.
  assert (HC1 : wf_fm G1 (fm_shift C)) by (apply wf_fm_weaken; auto).
  assert (Hp1 : muIPV_nd G1 [] (FmImp (FmOr E (fm_shift C)) (fm_shift C))).
  { apply ND_ImpI; [apply WF_Or; [exact HwE | exact HC1] |].
    set (Del := [FmOr E (fm_shift C)]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [apply WF_Or; auto | constructor]).
    eapply ND_OrE; [apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity] | |].
    - assert (HwE_sh : wf_fm (B :: G1) (fm_ren (up_ren S) E))
        by (apply (wf_fm_ren G1 (B :: G1) (up_ren S) E HwE); [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]).
      eapply (ND_ExistsI Intuitionistic _ G1 (E :: Del) B (fm_ren (up_ren S) E) (TmVar 0)
                HwE_sh (T_Var G1 0 B Hctx1 eq_refl)).
      assert (Heq_E : fm_subst0 (TmVar 0) (fm_ren (up_ren S) E) = E).
      { unfold fm_subst0; rewrite fm_subst_ren.
        transitivity (fm_subst TmVar E); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
      rewrite Heq_E; apply ND_Hyp; [exact Hctx1 | constructor; [exact HwE | exact HDel] | left; reflexivity].
    - apply ND_Hyp; [exact Hctx1 | constructor; [exact HC1 | exact HDel] | left; reflexivity]. }
  assert (Hante : muIPV_prv G (FmForall B (FmImp (FmImp (FmImp (FmOr E (fm_shift C)) (fm_shift C)) (fm_shift C)) (fm_shift C)))).
  { apply (hilbert_forall_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic) G B _ HcB).
    apply ipv_to_prv.
    set (P1 := FmImp (FmOr E (fm_shift C)) (fm_shift C)).
    assert (HwP1 : wf_fm G1 P1) by (apply WF_Imp; [apply WF_Or; auto | exact HC1]).
    apply ND_ImpI; [apply WF_Imp; [exact HwP1 | exact HC1] |].
    eapply ND_ImpE;
      [ apply ND_Hyp; [exact Hctx1 | constructor; [apply WF_Imp; auto | constructor] | left; reflexivity]
      | apply ipv_weaken1; [apply WF_Imp; auto | exact Hp1] ]. }
  pose proof (H_MP _ _ G _ _ Hante Hfr) as HprvC.
  (* Step 4: Convert FmExists B E back to FmExists B psi in muIPV *)
  assert (Hback : muIPV_prv G (FmImp C (FmExists B psi))).
  { apply H_ExistsElim; [exact HcB | exact HwEx |].
    apply ipv_to_prv, ND_ImpI; [exact HwE |].
    set (Del := [E]); assert (HDel : Forall (wf_fm G1) Del) by (constructor; [exact HwE | constructor]).
    assert (Hpsi0 : muIPV_nd G1 Del psi)
      by (eapply nd_iff_r; [apply prv_to_ipv; [exact HDel | exact Hiff_E] | apply ND_Hyp; [exact Hctx1 | exact HDel | left; reflexivity]]).
    assert (Hwpsi_sh : wf_fm (B :: G1) (fm_ren (up_ren S) psi))
      by (apply (wf_fm_ren G1 (B :: G1) (up_ren S) psi Hwpsi); [apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]).
    eapply (ND_ExistsI Intuitionistic _ G1 Del B (fm_ren (up_ren S) psi) (TmVar 0)
              Hwpsi_sh (T_Var G1 0 B Hctx1 eq_refl)).
    assert (Heq_p : fm_subst0 (TmVar 0) (fm_ren (up_ren S) psi) = psi).
    { unfold fm_subst0; rewrite fm_subst_ren.
      transitivity (fm_subst TmVar psi); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]. }
    rewrite Heq_p; exact Hpsi0. }
  eapply H_MP; [exact HprvC | exact Hback].
Qed.

(** Theorem 5.3(a) (Open-Context Form):
    If [\mu\mathsf{PV} \vdash (\vec{x} : G \vdash \exists \vec{y} : \vec{\beta}.\,\varphi(\vec{x}, \vec{y}))]
    for [\varphi \in \Delta^{\sqsubset}_0], then
    [\mu\mathsf{IPV} \vdash (\vec{x} : G \vdash \exists \vec{y} : \vec{\beta}.\,\varphi(\vec{x}, \vec{y}))]. *)
Theorem thm_5_3_a_pi2_conservativity_ctx : forall G betas phi,
  is_Delta0 phi ->
  muPV_prv G (exists_close betas phi) ->
  muIPV_prv G (exists_close betas phi).
Proof.
  intros G betas phi HD0 Hcl.
  pose proof (hilbert_wf Classical _ _ _ (muPV_axiom_wf Classical) Hcl) as HwExs.
  destruct (wf_fm_exists_close_inv betas G phi HwExs) as [Hb Hwphi].
  pose proof (exists_close_iff_packed_muIPV betas G phi Hb Hwphi) as Hpack_iff.
  pose proof (muIPV_to_muPV G _ Hpack_iff) as Hpack_iff_cl.
  destruct (wf_fm_and_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Classical) Hpack_iff_cl)) as [HimpL HimpR].
  assert (Hcl_packed : muPV_prv G (FmExists (prod_ty betas) (pack_fm betas phi)))
    by (eapply H_MP; [exact Hcl | eapply H_MP; [exact Hpack_iff_cl | apply H_AndE1; [exact HimpL | exact HimpR]]]).
  pose proof (thm_5_3_a_single_exists G (prod_ty betas) (pack_fm betas phi)
                (is_Delta0_pack_fm betas phi HD0) Hcl_packed) as Hipv_packed.
  apply ipv_to_prv.
  eapply nd_iff_r;
    [ apply prv_to_ipv; [constructor | exact Hpack_iff]
    | apply prv_to_ipv; [constructor | exact Hipv_packed] ].
Qed.

(** Theorem 5.3(a) (Closed [\Pi^{\sqsubset}_2]-Sentence Form, Manuscript Statement):
    If [\mu\mathsf{PV} \vdash \forall x_1^{\alpha_1}\cdots\forall x_m^{\alpha_m}\,\exists y_1^{\beta_1}\cdots\exists y_k^{\beta_k}.\,\varphi(\vec{x},\vec{y})]
    with [\varphi \in \Delta^{\sqsubset}_0], then
    [\mu\mathsf{IPV} \vdash \forall x_1^{\alpha_1}\cdots\forall x_m^{\alpha_m}\,\exists y_1^{\beta_1}\cdots\exists y_k^{\beta_k}.\,\varphi(\vec{x},\vec{y})]. *)
Theorem thm_5_3_a_pi2_conservativity : forall alphas betas phi,
  is_Delta0 phi ->
  muPV_prv [] (forall_list alphas (exists_list betas phi)) ->
  muIPV_prv [] (forall_list alphas (exists_list betas phi)).
Proof.
  intros alphas betas phi HD0 Hcl.
  rewrite forall_list_eq_close_rev, exists_list_eq_close_rev in Hcl |- *.
  apply (proj1 (hilbert_forall_close_iff Intuitionistic _ (rev alphas) [] _ (muPV_axiom_wf Intuitionistic))).
  apply (proj2 (hilbert_forall_close_iff Classical _ (rev alphas) [] _ (muPV_axiom_wf Classical))) in Hcl.
  rewrite app_nil_r in Hcl |- *.
  exact (thm_5_3_a_pi2_conservativity_ctx (rev alphas) (rev betas) phi HD0 Hcl).
Qed.

(* ========================================================================= *)
(** ** Part 3a: Inhabitation Reflection, Tait Sequent Calculus, Cut-Elim     *)
(* ========================================================================= *)

Definition default_env (G : ctx) (x : nat) : val :=
  match nth_error G x with
  | Some s => default_val s
  | None => VUnit
  end.

Lemma wf_ctx_nth_closed : forall G x s,
  wf_ctx G = true ->
  nth_error G x = Some s ->
  is_closed s = true.
Proof.
  induction G as [|a rest IH]; intros [|x] s Hctx Hnth; simpl in *; try discriminate.
  - unfold wf_ctx in Hctx; simpl in Hctx; apply andb_true_iff in Hctx as [Ha _].
    inversion Hnth; subst; exact Ha.
  - unfold wf_ctx in Hctx; simpl in Hctx; apply andb_true_iff in Hctx as [_ Hrest].
    exact (IH x s Hrest Hnth).
Qed.

Lemma forallb_inh_nth : forall G x s,
  forallb is_inhabited G = true ->
  nth_error G x = Some s ->
  is_inhabited s = true.
Proof.
  induction G as [|a rest IH]; intros [|x] s Hinh Hnth; simpl in *; try discriminate.
  - apply andb_true_iff in Hinh as [Ha _]; inversion Hnth; subst; exact Ha.
  - apply andb_true_iff in Hinh as [_ Hrest]; exact (IH x s Hrest Hnth).
Qed.

Lemma default_env_wf : forall G,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  wf_env G (default_env G).
Proof.
  intros G Hctx Hinh x s Hnth; unfold default_env; rewrite Hnth.
  apply default_val_wf; [eapply wf_ctx_nth_closed; eauto | eapply forallb_inh_nth; eauto].
Qed.

Lemma tm_closed_weaken : forall G t s,
  wf_ctx G = true ->
  has_type [] t s ->
  has_type G (tm_ren (fun x => length G + x) t) s.
Proof.
  intros G t s Hctx Ht.
  apply (has_type_ren [] G (fun x => length G + x) t s Ht Hctx).
  intros [|x] a Hnth; simpl in Hnth; discriminate.
Qed.

Definition def_tm_in (G : ctx) (s : ty) : tm :=
  tm_ren (fun x => length G + x) (def_tm s).

Lemma has_type_def_tm_in : forall G s,
  wf_ctx G = true ->
  is_closed s = true ->
  is_inhabited s = true ->
  has_type G (def_tm_in G s) s.
Proof.
  intros G s Hctx Hcs Hinh.
  destruct (def_tm_typed s Hcs Hinh) as [Ht _].
  apply tm_closed_weaken; auto.
Qed.

(** If some sort in [G] is uninhabited, [emp_tm] constructs a closed-in-[G] term of sort [0]
    and [\mu\mathsf{IPV} \vdash (G \vdash \bot)]. *)
Lemma uninhabited_ctx_zero_tm : forall G,
  wf_ctx G = true ->
  forallb is_inhabited G = false ->
  exists t0, has_type G t0 TyZero.
Proof.
  induction G as [|a rest IH]; intros Hctx Hinh; simpl in *.
  - discriminate.
  - unfold wf_ctx in Hctx; simpl in Hctx; apply andb_true_iff in Hctx as [Hca Hrest].
    destruct (is_inhabited a) eqn:Ea; simpl in Hinh.
    + destruct (IH Hrest Hinh) as [t0 Ht0].
      exists (tm_shift t0); apply has_type_weaken; auto.
    + exists (emp_tm a); apply emp_tm_typed; auto.
Qed.

Lemma uninhabited_ctx_proves_bot : forall G,
  wf_ctx G = true ->
  forallb is_inhabited G = false ->
  muIPV_prv G FmBot.
Proof.
  intros G Hctx Hinh.
  destruct (uninhabited_ctx_zero_tm G Hctx Hinh) as [t0 Ht0].
  apply H_Ax; exact (Ax_D1_Zero Intuitionistic G t0 Ht0).
Qed.

(** In an all-inhabited context [G], every typed term [G |- t : sigma] has [is_inhabited sigma = true]. *)
Lemma inhabited_ctx_no_empty_term : forall G t sigma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  has_type G t sigma ->
  is_inhabited sigma = true.
Proof.
  intros G t sigma Hctx Hinh Ht.
  pose proof (default_env_wf G Hctx Hinh) as Henv.
  pose proof (eval_tm_wf G t sigma (default_env G) Ht Henv) as Hval.
  eapply wf_val_implies_inhabited; exact Hval.
Qed.

(** Soundness of [\mu\mathsf{PV}] in [\mathfrak{M}] reflects existential sort inhabitation. *)
Lemma inhabited_ctx_muPV_exists_inh : forall G B psi,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  muPV_prv G (FmExists B psi) ->
  is_inhabited B = true.
Proof.
  intros G B psi Hctx Hinh Hprv.
  destruct (is_inhabited B) eqn:EB; [reflexivity |].
  pose proof (default_env_wf G Hctx Hinh) as Henv.
  pose proof (muPV_sound_cl G (FmExists B psi) (default_env G) Hprv Henv) as Hsat.
  simpl in Hsat.
  exfalso; apply Hsat; intros v Hv _.
  pose proof (wf_val_implies_inhabited v B Hv) as HinhB.
  congruence.
Qed.

(** Eliminate uninhabited quantifiers and replace [FmSub] atoms with [sub_tm = TmTrue]. *)
Fixpoint elim_empty_fm (psi : fm) : fm :=
  match psi with
  | FmBot => FmBot
  | FmTop => FmTop
  | FmEq s t1 t2 => FmEq s t1 t2
  | FmSub s tau t1 t2 =>
      if is_closed s && is_closed tau
      then FmEq TyTwo (sub_tm s tau t1 t2) TmTrue
      else FmBot
  | FmAnd a b => FmAnd (elim_empty_fm a) (elim_empty_fm b)
  | FmOr a b => FmOr (elim_empty_fm a) (elim_empty_fm b)
  | FmImp a b => FmImp (elim_empty_fm a) (elim_empty_fm b)
  | FmForall sigma a =>
      if is_inhabited sigma then FmForall sigma (elim_empty_fm a) else FmTop
  | FmExists sigma a =>
      if is_inhabited sigma then FmExists sigma (elim_empty_fm a) else FmBot
  end.

Lemma elim_empty_fm_ren : forall psi xi,
  elim_empty_fm (fm_ren xi psi) = fm_ren xi (elim_empty_fm psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intro xi.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (elim_empty_fm (FmSub s tau (tm_ren xi t1) (tm_ren xi t2)) =
            fm_ren xi (if is_closed s && is_closed tau then FmEq TyTwo (sub_tm s tau t1 t2) TmTrue else FmBot)).
    simpl elim_empty_fm.
    destruct (is_closed s) eqn:Hs; [destruct (is_closed tau) eqn:Ht |]; simpl; try reflexivity.
    change (FmEq TyTwo (sub_tm s tau (tm_ren xi t1) (tm_ren xi t2)) TmTrue =
            FmEq TyTwo (tm_ren xi (sub_tm s tau t1 t2)) TmTrue).
    rewrite (tm_ren_sub_tm s tau xi t1 t2 Hs Ht); reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - change (elim_empty_fm (FmForall s (fm_ren (up_ren xi) a)) =
            fm_ren xi (if is_inhabited s then FmForall s (elim_empty_fm a) else FmTop)).
    simpl elim_empty_fm; destruct (is_inhabited s); simpl; [rewrite IHa; reflexivity | reflexivity].
  - change (elim_empty_fm (FmExists s (fm_ren (up_ren xi) a)) =
            fm_ren xi (if is_inhabited s then FmExists s (elim_empty_fm a) else FmBot)).
    simpl elim_empty_fm; destruct (is_inhabited s); simpl; [rewrite IHa; reflexivity | reflexivity].
Qed.

Lemma elim_empty_fm_subst : forall psi sub,
  elim_empty_fm (fm_subst sub psi) = fm_subst sub (elim_empty_fm psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intro sub.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (elim_empty_fm (FmSub s tau (tm_subst sub t1) (tm_subst sub t2)) =
            fm_subst sub (if is_closed s && is_closed tau then FmEq TyTwo (sub_tm s tau t1 t2) TmTrue else FmBot)).
    simpl elim_empty_fm.
    destruct (is_closed s) eqn:Hs; [destruct (is_closed tau) eqn:Ht |]; simpl; try reflexivity.
    change (FmEq TyTwo (sub_tm s tau (tm_subst sub t1) (tm_subst sub t2)) TmTrue =
            FmEq TyTwo (tm_subst sub (sub_tm s tau t1 t2)) TmTrue).
    rewrite (tm_subst_sub_tm s tau sub t1 t2 Hs Ht); reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; destruct (is_inhabited s); simpl; [rewrite IHa; reflexivity | reflexivity].
  - simpl; destruct (is_inhabited s); simpl; [rewrite IHa; reflexivity | reflexivity].
Qed.

(** *** First-Order Negation Normal Form (NNF) Formulas over Inhabited Sorts *)

Inductive nnf : Type :=
| NTop : nnf
| NBot : nnf
| NLitPos : ty -> tm -> tm -> nnf
| NLitNeg : ty -> tm -> tm -> nnf
| NAnd : nnf -> nnf -> nnf
| NOr : nnf -> nnf -> nnf
| NForall : ty -> nnf -> nnf
| NExists : ty -> nnf -> nnf.

Fixpoint nnf_neg (A : nnf) : nnf :=
  match A with
  | NTop => NBot
  | NBot => NTop
  | NLitPos s t1 t2 => NLitNeg s t1 t2
  | NLitNeg s t1 t2 => NLitPos s t1 t2
  | NAnd A1 A2 => NOr (nnf_neg A1) (nnf_neg A2)
  | NOr A1 A2 => NAnd (nnf_neg A1) (nnf_neg A2)
  | NForall s A1 => NExists s (nnf_neg A1)
  | NExists s A1 => NForall s (nnf_neg A1)
  end.

Lemma nnf_neg_invol : forall A, nnf_neg (nnf_neg A) = A.
Proof.
  induction A; simpl; f_equal; auto.
Qed.

Fixpoint nnf_rk (A : nnf) : nat :=
  match A with
  | NTop | NBot | NLitPos _ _ _ | NLitNeg _ _ _ => 0
  | NAnd A1 A2 | NOr A1 A2 => S (Nat.max (nnf_rk A1) (nnf_rk A2))
  | NForall _ A1 | NExists _ A1 => S (nnf_rk A1)
  end.

Lemma nnf_rk_neg : forall A, nnf_rk (nnf_neg A) = nnf_rk A.
Proof.
  induction A; simpl; auto.
Qed.

Fixpoint nnf_ren (xi : nat -> nat) (A : nnf) : nnf :=
  match A with
  | NTop => NTop
  | NBot => NBot
  | NLitPos s t1 t2 => NLitPos s (tm_ren xi t1) (tm_ren xi t2)
  | NLitNeg s t1 t2 => NLitNeg s (tm_ren xi t1) (tm_ren xi t2)
  | NAnd A1 A2 => NAnd (nnf_ren xi A1) (nnf_ren xi A2)
  | NOr A1 A2 => NOr (nnf_ren xi A1) (nnf_ren xi A2)
  | NForall s A1 => NForall s (nnf_ren (up_ren xi) A1)
  | NExists s A1 => NExists s (nnf_ren (up_ren xi) A1)
  end.

Fixpoint nnf_subst (sub : nat -> tm) (A : nnf) : nnf :=
  match A with
  | NTop => NTop
  | NBot => NBot
  | NLitPos s t1 t2 => NLitPos s (tm_subst sub t1) (tm_subst sub t2)
  | NLitNeg s t1 t2 => NLitNeg s (tm_subst sub t1) (tm_subst sub t2)
  | NAnd A1 A2 => NAnd (nnf_subst sub A1) (nnf_subst sub A2)
  | NOr A1 A2 => NOr (nnf_subst sub A1) (nnf_subst sub A2)
  | NForall s A1 => NForall s (nnf_subst (up_tm sub) A1)
  | NExists s A1 => NExists s (nnf_subst (up_tm sub) A1)
  end.

Definition nnf_subst0 (t : tm) (A : nnf) : nnf :=
  nnf_subst (scons t TmVar) A.

Lemma nnf_rk_ren : forall A xi, nnf_rk (nnf_ren xi A) = nnf_rk A.
Proof.
  induction A; intro xi; simpl; auto.
Qed.

Lemma nnf_rk_subst : forall A sub, nnf_rk (nnf_subst sub A) = nnf_rk A.
Proof.
  induction A; intro sub; simpl; auto.
Qed.

Lemma nnf_neg_ren : forall A xi, nnf_ren xi (nnf_neg A) = nnf_neg (nnf_ren xi A).
Proof.
  induction A; intro xi; simpl; f_equal; auto.
Qed.

Lemma nnf_neg_subst : forall A sub, nnf_subst sub (nnf_neg A) = nnf_neg (nnf_subst sub A).
Proof.
  induction A; intro sub; simpl; f_equal; auto.
Qed.

Lemma nnf_ren_ext : forall A xi1 xi2,
  (forall x, xi1 x = xi2 x) ->
  nnf_ren xi1 A = nnf_ren xi2 A.
Proof.
  induction A; intros xi1 xi2 H; simpl; try reflexivity;
    try (f_equal; [apply tm_ren_ext; exact H | apply tm_ren_ext; exact H]);
    try (f_equal; [apply IHA1; exact H | apply IHA2; exact H]);
    (f_equal; apply IHA; intros [|x]; simpl; [reflexivity | f_equal; apply H]).
Qed.

Lemma nnf_subst_ext : forall A s1 s2,
  (forall x, s1 x = s2 x) ->
  nnf_subst s1 A = nnf_subst s2 A.
Proof.
  induction A; intros s1 s2 H; simpl; try reflexivity;
    try (f_equal; [apply tm_subst_ext; exact H | apply tm_subst_ext; exact H]);
    try (f_equal; [apply IHA1; exact H | apply IHA2; exact H]);
    (f_equal; apply IHA; intros [|x]; simpl; [reflexivity | f_equal; apply H]).
Qed.

Lemma nnf_ren_as_subst : forall A xi,
  nnf_ren xi A = nnf_subst (fun x => TmVar (xi x)) A.
Proof.
  induction A; intro xi; simpl; try reflexivity;
    try (f_equal; apply tm_ren_as_subst);
    try (f_equal; auto);
    (f_equal; rewrite IHA; apply nnf_subst_ext; intros [|x]; reflexivity).
Qed.

Lemma nnf_subst_id : forall A, nnf_subst TmVar A = A.
Proof.
  induction A; simpl; try reflexivity;
    try (f_equal; apply tm_subst_id);
    try (f_equal; auto);
    (f_equal; transitivity (nnf_subst TmVar A);
      [apply nnf_subst_ext; intros [|x]; reflexivity | exact IHA]).
Qed.

Lemma nnf_subst_comp : forall A s1 s2,
  nnf_subst s2 (nnf_subst s1 A) = nnf_subst (fun x => tm_subst s2 (s1 x)) A.
Proof.
  induction A; intros s1 s2; simpl; try reflexivity;
    try solve [f_equal; apply tm_subst_comp];
    try solve [f_equal; auto];
    (f_equal; rewrite IHA; apply nnf_subst_ext; intros [|x]; simpl; [reflexivity |];
     unfold tm_shift; rewrite !tm_ren_as_subst, !tm_subst_comp;
     apply tm_subst_ext; intro k; simpl; unfold tm_shift; rewrite tm_ren_as_subst; reflexivity).
Qed.

Lemma nnf_subst0_ren_S : forall t A,
  nnf_subst0 t (nnf_ren S A) = A.
Proof.
  intros t A; unfold nnf_subst0; rewrite nnf_ren_as_subst, nnf_subst_comp.
  transitivity (nnf_subst TmVar A); [apply nnf_subst_ext; intro x; reflexivity | apply nnf_subst_id].
Qed.

Fixpoint wf_nnf (G : ctx) (A : nnf) : Prop :=
  match A with
  | NTop | NBot => wf_ctx G = true /\ forallb is_inhabited G = true
  | NLitPos s t1 t2 | NLitNeg s t1 t2 =>
      wf_ctx G = true /\ forallb is_inhabited G = true /\
      is_closed s = true /\ is_inhabited s = true /\
      has_type G t1 s /\ has_type G t2 s
  | NAnd A1 A2 | NOr A1 A2 => wf_nnf G A1 /\ wf_nnf G A2
  | NForall s A1 | NExists s A1 =>
      wf_ctx G = true /\ forallb is_inhabited G = true /\
      is_closed s = true /\ is_inhabited s = true /\
      wf_nnf (s :: G) A1
  end.

Lemma wf_nnf_neg : forall A G, wf_nnf G A -> wf_nnf G (nnf_neg A).
Proof.
  induction A; intros G H; simpl in *; intuition.
Qed.

Lemma wf_nnf_ren : forall A G1 G2 xi,
  wf_nnf G1 A ->
  wf_ctx G2 = true ->
  forallb is_inhabited G2 = true ->
  (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
  wf_nnf G2 (nnf_ren xi A).
Proof.
  induction A as [| | s t1 t2 | s t1 t2 | A1 IHA1 A2 IHA2 | A1 IHA1 A2 IHA2 | s A IHA | s A IHA];
    intros G1 G2 xi Hw Hc2 Hi2 Hxi; simpl in *;
    try (split; [exact Hc2 | exact Hi2]).
  - destruct Hw as [_ [_ [Hs [His [Ht1 Ht2]]]]].
    repeat split; auto; eapply has_type_ren; eauto.
  - destruct Hw as [_ [_ [Hs [His [Ht1 Ht2]]]]].
    repeat split; auto; eapply has_type_ren; eauto.
  - destruct Hw as [H1 H2]; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct Hw as [H1 H2]; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct Hw as [_ [_ [Hs [His H1]]]].
    repeat split; auto.
    apply (IHA (s :: G1) (s :: G2) (up_ren xi) H1);
      [apply wf_ctx_cons; auto | simpl; rewrite His, Hi2; reflexivity | intros [|x] a Hnth; simpl in *; auto].
  - destruct Hw as [_ [_ [Hs [His H1]]]].
    repeat split; auto.
    apply (IHA (s :: G1) (s :: G2) (up_ren xi) H1);
      [apply wf_ctx_cons; auto | simpl; rewrite His, Hi2; reflexivity | intros [|x] a Hnth; simpl in *; auto].
Qed.

Lemma wf_nnf_subst : forall A G1 G2 sub,
  wf_nnf G1 A ->
  wf_ctx G2 = true ->
  forallb is_inhabited G2 = true ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  wf_nnf G2 (nnf_subst sub A).
Proof.
  induction A as [| | s t1 t2 | s t1 t2 | A1 IHA1 A2 IHA2 | A1 IHA1 A2 IHA2 | s A IHA | s A IHA];
    intros G1 G2 sub Hw Hc2 Hi2 Hsub; simpl in *;
    try (split; [exact Hc2 | exact Hi2]).
  - destruct Hw as [_ [_ [Hs [His [Ht1 Ht2]]]]].
    repeat split; auto; eapply has_type_subst; eauto.
  - destruct Hw as [_ [_ [Hs [His [Ht1 Ht2]]]]].
    repeat split; auto; eapply has_type_subst; eauto.
  - destruct Hw as [H1 H2]; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct Hw as [H1 H2]; split; [eapply IHA1 | eapply IHA2]; eauto.
  - destruct Hw as [_ [_ [Hs [His H1]]]].
    repeat split; auto.
    apply (IHA (s :: G1) (s :: G2) (up_tm sub) H1);
      [ apply wf_ctx_cons; auto
      | simpl; rewrite His, Hi2; reflexivity
      | intros [|x] a Hnth; simpl in *;
          [inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | apply has_type_weaken; auto; apply Hsub; exact Hnth] ].
  - destruct Hw as [_ [_ [Hs [His H1]]]].
    repeat split; auto.
    apply (IHA (s :: G1) (s :: G2) (up_tm sub) H1);
      [ apply wf_ctx_cons; auto
      | simpl; rewrite His, Hi2; reflexivity
      | intros [|x] a Hnth; simpl in *;
          [inversion Hnth; subst; apply T_Var; [apply wf_ctx_cons; auto | reflexivity]
          | apply has_type_weaken; auto; apply Hsub; exact Hnth] ].
Qed.

Lemma wf_nnf_subst0 : forall G s t A,
  has_type G t s ->
  wf_nnf (s :: G) A ->
  wf_nnf G (nnf_subst0 t A).
Proof.
  intros G s t A Ht Hw.
  assert (Hctx : wf_ctx G = true) by (eapply has_type_wf_ctx; exact Ht).
  assert (Hinh : forallb is_inhabited G = true).
  { clear -Hw; induction A; simpl in Hw;
      try solve [destruct Hw as [_ H]; simpl in H; apply andb_true_iff in H as [_ H]; exact H];
      try solve [destruct Hw as [_ [H _]]; simpl in H; apply andb_true_iff in H as [_ H]; exact H];
      try solve [destruct Hw as [H1 _]; exact (IHA1 H1)]. }
  apply (wf_nnf_subst A (s :: G) G (scons t TmVar) Hw Hctx Hinh).
  intros [|x] a Hnth; simpl in *; [inversion Hnth; subst; exact Ht | apply T_Var; auto].
Qed.

Definition is_lit (A : nnf) : bool :=
  match A with
  | NLitPos _ _ _ | NLitNeg _ _ _ => true
  | _ => false
  end.

Lemma is_lit_ren : forall xi A, is_lit (nnf_ren xi A) = is_lit A.
Proof.
  intros xi []; reflexivity.
Qed.

Lemma is_lit_subst : forall sub A, is_lit (nnf_subst sub A) = is_lit A.
Proof.
  intros sub []; reflexivity.
Qed.

Definition lit_to_fm (A : nnf) : fm :=
  match A with
  | NLitPos s t1 t2 => FmEq s t1 t2
  | NLitNeg s t1 t2 => FmNot (FmEq s t1 t2)
  | _ => FmBot
  end.

Fixpoint disj_lits (Gamma : list nnf) : fm :=
  match Gamma with
  | [] => FmBot
  | A :: rest =>
      if is_lit A then FmOr (lit_to_fm A) (disj_lits rest)
      else disj_lits rest
  end.

Lemma is_Delta0_disj_lits : forall Gamma, is_Delta0 (disj_lits Gamma).
Proof.
  induction Gamma as [|A rest IH]; simpl; [apply D0_Bot |].
  destruct A; simpl; auto;
    [apply D0_Or; [apply D0_Eq | exact IH] | apply D0_Or; [apply is_Delta0_Not, D0_Eq | exact IH]].
Qed.

Lemma wf_fm_disj_lits : forall G Gamma,
  wf_ctx G = true ->
  Forall (wf_nnf G) Gamma ->
  wf_fm G (disj_lits Gamma).
Proof.
  intros G Gamma Hctx Hfa; induction Hfa as [|A rest Hw _ IH]; simpl; [apply WF_Bot; exact Hctx |].
  destruct A; simpl in *; auto.
  - destruct Hw as [_ [_ [_ [_ [Ht1 Ht2]]]]]; apply WF_Or; [apply WF_Eq; auto | exact IH].
  - destruct Hw as [_ [_ [_ [_ [Ht1 Ht2]]]]]; apply WF_Or; [apply wf_fm_Not, WF_Eq; auto | exact IH].
Qed.

Lemma fm_ren_disj_lits : forall xi Gamma,
  fm_ren xi (disj_lits Gamma) = disj_lits (map (nnf_ren xi) Gamma).
Proof.
  intros xi Gamma; induction Gamma as [|A rest IH]; simpl; [reflexivity |].
  rewrite is_lit_ren.
  destruct A; simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma fm_subst_disj_lits : forall sub Gamma,
  fm_subst sub (disj_lits Gamma) = disj_lits (map (nnf_subst sub) Gamma).
Proof.
  intros sub Gamma; induction Gamma as [|A rest IH]; simpl; [reflexivity |].
  rewrite is_lit_subst.
  destruct A; simpl; auto; rewrite IH; reflexivity.
Qed.

Lemma lit_in_disj_lits : forall G A Gamma,
  wf_ctx G = true ->
  Forall (wf_nnf G) Gamma ->
  is_lit A = true ->
  In A Gamma ->
  muIPV_prv G (FmImp (lit_to_fm A) (disj_lits Gamma)).
Proof.
  intros G A Gamma Hctx Hfa Hlit Hin.
  induction Hfa as [|B rest HwB Hfa' IH]; [destruct Hin |].
  pose proof (wf_fm_disj_lits G rest Hctx Hfa') as HwRest.
  assert (HwA : wf_fm G (lit_to_fm A)).
  { assert (HwA0 : wf_nnf G A) by (apply Forall_forall with (l := B :: rest); [constructor; auto | exact Hin]).
    destruct A; try discriminate; simpl in *; destruct HwA0 as [_ [_ [_ [_ [H1 H2]]]]];
      [apply WF_Eq; auto | apply wf_fm_Not, WF_Eq; auto]. }
  simpl in Hin; destruct Hin as [Heq | Hin'].
  - subst B; simpl; rewrite Hlit.
    apply H_OrI1; [exact HwA | exact HwRest].
  - pose proof (IH Hin') as Hrec; simpl.
    destruct (is_lit B) eqn:EB; [| exact Hrec].
    assert (HwB_fm : wf_fm G (lit_to_fm B))
      by (destruct B; try discriminate; simpl in *; destruct HwB as [_ [_ [_ [_ [H1 H2]]]]]; [apply WF_Eq; auto | apply wf_fm_Not, WF_Eq; auto]).
    eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
      [exact Hrec | apply H_OrI2; [exact HwB_fm | exact HwRest]].
Qed.

Lemma disj_lits_incl : forall G Gamma1 Gamma2,
  wf_ctx G = true ->
  Forall (wf_nnf G) Gamma1 ->
  Forall (wf_nnf G) Gamma2 ->
  (forall L, is_lit L = true -> In L Gamma1 -> In L Gamma2) ->
  muIPV_prv G (FmImp (disj_lits Gamma1) (disj_lits Gamma2)).
Proof.
  intros G Gamma1 Gamma2 Hctx Hfa1 Hfa2 Hincl.
  pose proof (wf_fm_disj_lits G Gamma2 Hctx Hfa2) as Hw2.
  induction Hfa1 as [|A rest HwA Hfa1' IH]; simpl.
  - apply H_BotE; exact Hw2.
  - assert (HIH : muIPV_prv G (FmImp (disj_lits rest) (disj_lits Gamma2)))
      by (apply IH; intros L HL Hin; apply Hincl; [exact HL | right; exact Hin]).
    destruct (is_lit A) eqn:EA; [| exact HIH].
    pose proof (lit_in_disj_lits G A Gamma2 Hctx Hfa2 EA (Hincl A EA (or_introl eq_refl))) as HA.
    pose proof (wf_fm_disj_lits G rest Hctx Hfa1') as HwRest.
    assert (HwA_fm : wf_fm G (lit_to_fm A))
      by (destruct A; try discriminate; simpl in *; destruct HwA as [_ [_ [_ [_ [H1 H2]]]]]; [apply WF_Eq; auto | apply wf_fm_Not, WF_Eq; auto]).
    eapply H_MP; [exact HIH | eapply H_MP; [exact HA | apply H_OrE; [exact HwA_fm | exact HwRest | exact Hw2]]].
Qed.

(** *** Rank- and Depth-Indexed First-Order Tait Sequent Calculus *)

Inductive tait_prv (rk : nat) : nat -> ctx -> list nnf -> Prop :=
| T_LitAx : forall d G Gamma,
    wf_ctx G = true ->
    forallb is_inhabited G = true ->
    Forall (wf_nnf G) Gamma ->
    muIPV_prv G (disj_lits Gamma) ->
    tait_prv rk d G Gamma
| T_Top : forall d G Gamma,
    wf_ctx G = true ->
    forallb is_inhabited G = true ->
    Forall (wf_nnf G) Gamma ->
    In NTop Gamma ->
    tait_prv rk d G Gamma
| T_Or : forall d G Gamma A B,
    Forall (wf_nnf G) Gamma ->
    In (NOr A B) Gamma ->
    tait_prv rk d G (A :: B :: Gamma) ->
    tait_prv rk (S d) G Gamma
| T_And : forall d G Gamma A B,
    Forall (wf_nnf G) Gamma ->
    In (NAnd A B) Gamma ->
    tait_prv rk d G (A :: Gamma) ->
    tait_prv rk d G (B :: Gamma) ->
    tait_prv rk (S d) G Gamma
| T_Forall : forall d G Gamma sigma A,
    Forall (wf_nnf G) Gamma ->
    is_closed sigma = true ->
    is_inhabited sigma = true ->
    In (NForall sigma A) Gamma ->
    tait_prv rk d (sigma :: G) (A :: map (nnf_ren S) Gamma) ->
    tait_prv rk (S d) G Gamma
| T_Exists : forall d G Gamma sigma A t,
    Forall (wf_nnf G) Gamma ->
    In (NExists sigma A) Gamma ->
    has_type G t sigma ->
    tait_prv rk d G (nnf_subst0 t A :: Gamma) ->
    tait_prv rk (S d) G Gamma
| T_Cut : forall d G Gamma C,
    Forall (wf_nnf G) Gamma ->
    wf_nnf G C ->
    nnf_rk C < rk ->
    tait_prv rk d G (C :: Gamma) ->
    tait_prv rk d G (nnf_neg C :: Gamma) ->
    tait_prv rk (S d) G Gamma.

Lemma tait_wf : forall rk d G Gamma,
  tait_prv rk d G Gamma ->
  wf_ctx G = true /\ forallb is_inhabited G = true /\ Forall (wf_nnf G) Gamma.
Proof.
  intros rk d G Gamma H; induction H; auto;
    try solve [destruct IHtait_prv as [Hc [Hi _]]; repeat split; auto];
    try solve [destruct IHtait_prv1 as [Hc [Hi _]]; repeat split; auto].
  destruct IHtait_prv as [Hc [Hi _]].
  unfold wf_ctx in Hc; simpl in Hc, Hi.
  apply andb_true_iff in Hc as [_ Hc]; apply andb_true_iff in Hi as [_ Hi].
  repeat split; auto.
Qed.

Lemma tait_depth_mono : forall rk d1 G Gamma,
  tait_prv rk d1 G Gamma ->
  forall d2, d1 <= d2 -> tait_prv rk d2 G Gamma.
Proof.
  intros rk d1 G Gamma H; induction H; intros d2 Hle.
  - apply T_LitAx; auto.
  - apply T_Top; auto.
  - destruct d2 as [|d2']; [lia | apply T_Or with (A := A) (B := B); auto; apply IHtait_prv; lia].
  - destruct d2 as [|d2']; [lia | apply T_And with (A := A) (B := B); auto; [apply IHtait_prv1 | apply IHtait_prv2]; lia].
  - destruct d2 as [|d2']; [lia | apply T_Forall with (sigma := sigma) (A := A); auto; apply IHtait_prv; lia].
  - destruct d2 as [|d2']; [lia | apply T_Exists with (sigma := sigma) (A := A) (t := t); auto; apply IHtait_prv; lia].
  - destruct d2 as [|d2']; [lia | apply T_Cut with (C := C); auto; [apply IHtait_prv1 | apply IHtait_prv2]; lia].
Qed.

Lemma tait_rk_mono : forall rk1 rk2 d G Gamma,
  rk1 <= rk2 ->
  tait_prv rk1 d G Gamma ->
  tait_prv rk2 d G Gamma.
Proof.
  intros rk1 rk2 d G Gamma Hle H; induction H.
  - apply T_LitAx; auto.
  - apply T_Top; auto.
  - apply T_Or with (A := A) (B := B); auto.
  - apply T_And with (A := A) (B := B); auto.
  - apply T_Forall with (sigma := sigma) (A := A); auto.
  - apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
  - apply T_Cut with (C := C); auto; lia.
Qed.

Lemma Forall_wf_nnf_map_ren_S : forall G sigma Gamma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  Forall (wf_nnf G) Gamma ->
  Forall (wf_nnf (sigma :: G)) (map (nnf_ren S) Gamma).
Proof.
  intros G sigma Gamma Hc Hi Hs His Hfa; induction Hfa; simpl; constructor; auto.
  apply (wf_nnf_ren x G (sigma :: G) S H);
    [apply wf_ctx_cons; auto | simpl; rewrite His, Hi; reflexivity | intros k a Hnth; exact Hnth].
Qed.

(** Structural weakening, permutation, and contraction preserving [(rk, d)]. *)
Lemma tait_subseq : forall rk d G Gamma1,
  tait_prv rk d G Gamma1 ->
  forall Gamma2,
    Forall (wf_nnf G) Gamma2 ->
    (forall X, In X Gamma1 -> In X Gamma2) ->
    tait_prv rk d G Gamma2.
Proof.
  intros rk d G Gamma1 H; induction H; intros Gamma2 Hwf2 Hincl.
  - apply T_LitAx; auto.
    eapply H_MP; [exact H2 | apply disj_lits_incl; auto; intros L _ Hin; apply Hincl, Hin].
  - apply T_Top; auto.
  - assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; [exact Hwf2 | apply Hincl; exact H0]).
    destruct HwOr as [HwA HwB].
    apply T_Or with (A := A) (B := B); [exact Hwf2 | apply Hincl; exact H0 |].
    apply IHtait_prv; [constructor; [exact HwA | constructor; [exact HwB | exact Hwf2]] |].
    intros X [<- | [<- | HX]]; simpl; auto.
  - assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; [exact Hwf2 | apply Hincl; exact H0]).
    destruct HwAnd as [HwA HwB].
    apply T_And with (A := A) (B := B); [exact Hwf2 | apply Hincl; exact H0 | |].
    + apply IHtait_prv1; [constructor; auto | intros X [<- | HX]; simpl; auto].
    + apply IHtait_prv2; [constructor; auto | intros X [<- | HX]; simpl; auto].
  - destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1.
    apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    apply T_Forall with (sigma := sigma) (A := A); [exact Hwf2 | exact H0 | exact H1 | apply Hincl; exact H2 |].
    apply IHtait_prv; [constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto] |].
    intros X [<- | HX]; simpl; [left; reflexivity | right; apply in_map_iff in HX as [Y [<- HY]]; apply in_map, Hincl, HY].
  - assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; [exact Hwf2 | apply Hincl; exact H0]).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    pose proof (wf_nnf_subst0 G sigma t A H1 HwA) as HwSub.
    apply T_Exists with (sigma := sigma) (A := A) (t := t); [exact Hwf2 | apply Hincl; exact H0 | exact H1 |].
    apply IHtait_prv; [constructor; auto | intros X [<- | HX]; simpl; auto].
  - apply T_Cut with (C := C); [exact Hwf2 | exact H0 | exact H1 | |].
    + apply IHtait_prv1; [constructor; auto | intros X [<- | HX]; simpl; auto].
    + apply IHtait_prv2; [constructor; [apply wf_nnf_neg; exact H0 | exact Hwf2] | intros X [<- | HX]; simpl; auto].
Qed.

(** Multi-variable substitution in [tait_prv], preserving [(rk, d)]. *)
Lemma tait_subst : forall rk d G1 Gamma,
  tait_prv rk d G1 Gamma ->
  forall G2 sub,
    wf_ctx G2 = true ->
    forallb is_inhabited G2 = true ->
    (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
    tait_prv rk d G2 (map (nnf_subst sub) Gamma).
Proof.
  intros rk d G1 Gamma H; induction H; intros G2 sub Hc2 Hi2 Hsub.
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H1 Hc2 Hi2 Hsub; induction H1; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    apply T_LitAx; auto.
    rewrite <- fm_subst_disj_lits.
    exact (hilbert_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic) G G2 sub _ H2 Hc2 Hsub).
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H1 Hc2 Hi2 Hsub; induction H1; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    apply T_Top; auto.
    change NTop with (nnf_subst sub NTop); apply in_map; exact H2.
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (destruct (tait_wf _ _ _ _ H1) as [_ [_ Hw]]; inversion Hw as [|? ? ? Hw']; inversion Hw'; subst;
          clear -H Hc2 Hi2 Hsub; induction H; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    apply T_Or with (A := nnf_subst sub A) (B := nnf_subst sub B);
      [ exact Hwf2
      | change (NOr (nnf_subst sub A) (nnf_subst sub B)) with (nnf_subst sub (NOr A B)); apply in_map; exact H0
      | exact (IHtait_prv G2 sub Hc2 Hi2 Hsub) ].
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H Hc2 Hi2 Hsub; induction H; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    apply T_And with (A := nnf_subst sub A) (B := nnf_subst sub B);
      [ exact Hwf2
      | change (NAnd (nnf_subst sub A) (nnf_subst sub B)) with (nnf_subst sub (NAnd A B)); apply in_map; exact H0
      | exact (IHtait_prv1 G2 sub Hc2 Hi2 Hsub)
      | exact (IHtait_prv2 G2 sub Hc2 Hi2 Hsub) ].
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H Hc2 Hi2 Hsub; induction H; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    assert (Hc2' : wf_ctx (sigma :: G2) = true) by (apply wf_ctx_cons; auto).
    assert (Hi2' : forallb is_inhabited (sigma :: G2) = true) by (simpl; rewrite H1, Hi2; reflexivity).
    assert (Hsub' : forall x a, nth_error (sigma :: G) x = Some a -> has_type (sigma :: G2) (up_tm sub x) a).
    { intros [|x] a Hnth; simpl in *;
        [inversion Hnth; subst; apply T_Var; [exact Hc2' | reflexivity] | apply has_type_weaken; auto; apply Hsub; exact Hnth]. }
    pose proof (IHtait_prv (sigma :: G2) (up_tm sub) Hc2' Hi2' Hsub') as Hstep.
    simpl in Hstep.
    assert (Hmap_eq : map (nnf_subst (up_tm sub)) (map (nnf_ren S) Gamma) =
                      map (nnf_ren S) (map (nnf_subst sub) Gamma)).
    { rewrite !map_map; apply map_ext; intro X.
      rewrite !nnf_ren_as_subst, !nnf_subst_comp; apply nnf_subst_ext; intro x; simpl.
      unfold tm_shift; rewrite tm_ren_as_subst; reflexivity. }
    rewrite Hmap_eq in Hstep.
    apply T_Forall with (sigma := sigma) (A := nnf_subst (up_tm sub) A);
      [ exact Hwf2 | exact H0 | exact H1
      | change (NForall sigma (nnf_subst (up_tm sub) A)) with (nnf_subst sub (NForall sigma A)); apply in_map; exact H2
      | exact Hstep ].
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H Hc2 Hi2 Hsub; induction H; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    pose proof (has_type_subst G G2 sub t sigma H1 Hc2 Hsub) as Ht2.
    pose proof (IHtait_prv G2 sub Hc2 Hi2 Hsub) as Hstep; simpl in Hstep.
    assert (Hsub0_eq : nnf_subst sub (nnf_subst0 t A) = nnf_subst0 (tm_subst sub t) (nnf_subst (up_tm sub) A)).
    { unfold nnf_subst0; rewrite !nnf_subst_comp; apply nnf_subst_ext; intros [|x]; simpl; [reflexivity |].
      change (tm_subst (scons (tm_subst sub t) TmVar) (tm_shift (sub x)))
        with (tm_subst0 (tm_subst sub t) (tm_shift (sub x))).
      symmetry; apply tm_subst0_shift. }
    rewrite Hsub0_eq in Hstep.
    apply T_Exists with (sigma := sigma) (A := nnf_subst (up_tm sub) A) (t := tm_subst sub t);
      [ exact Hwf2
      | change (NExists sigma (nnf_subst (up_tm sub) A)) with (nnf_subst sub (NExists sigma A)); apply in_map; exact H0
      | exact Ht2 | exact Hstep ].
  - assert (Hwf2 : Forall (wf_nnf G2) (map (nnf_subst sub) Gamma))
      by (clear -H Hc2 Hi2 Hsub; induction H; simpl; constructor; [eapply wf_nnf_subst; eauto | auto]).
    pose proof (wf_nnf_subst C G G2 sub H0 Hc2 Hi2 Hsub) as HwC2.
    pose proof (IHtait_prv1 G2 sub Hc2 Hi2 Hsub) as H1'; simpl in H1'.
    pose proof (IHtait_prv2 G2 sub Hc2 Hi2 Hsub) as H2'; simpl in H2'; rewrite nnf_neg_subst in H2'.
    apply T_Cut with (C := nnf_subst sub C);
      [exact Hwf2 | exact HwC2 | rewrite nnf_rk_subst; exact H1 | exact H1' | exact H2'].
Qed.

Lemma tait_ren : forall rk d G1 Gamma,
  tait_prv rk d G1 Gamma ->
  forall G2 xi,
    wf_ctx G2 = true ->
    forallb is_inhabited G2 = true ->
    (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
    tait_prv rk d G2 (map (nnf_ren xi) Gamma).
Proof.
  intros rk d G1 Gamma H G2 xi Hc2 Hi2 Hxi.
  replace (map (nnf_ren xi) Gamma) with (map (nnf_subst (fun x => TmVar (xi x))) Gamma)
    by (apply map_ext; intro X; symmetry; apply nnf_ren_as_subst).
  apply (tait_subst rk d G1 Gamma H G2 (fun x => TmVar (xi x)) Hc2 Hi2).
  intros x a Hnth; apply T_Var; [exact Hc2 | apply Hxi; exact Hnth].
Qed.

(** *** Depth-Preserving Tait Inversions *)

Lemma tait_inv_bot : forall rk d G Gamma0,
  tait_prv rk d G Gamma0 ->
  forall Gamma,
    Forall (wf_nnf G) Gamma ->
    (forall X, In X Gamma0 -> X = NBot \/ In X Gamma) ->
    tait_prv rk d G Gamma.
Proof.
  intros rk d G Gamma0 H; induction H; intros Gamma' Hwf' Hincl.
  - apply T_LitAx; auto.
    eapply H_MP; [exact H2 | apply disj_lits_incl; auto].
    intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin'].
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate | apply T_Top; auto].
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
    destruct HwOr as [HwA HwB].
    apply T_Or with (A := A) (B := B); auto.
    apply IHtait_prv; [constructor; [exact HwA | constructor; [exact HwB | exact Hwf']] |].
    intros X [<- | [<- | HX]]; [right; left; reflexivity | right; right; left; reflexivity |].
    destruct (Hincl X HX) as [-> | HX']; [left; reflexivity | right; right; right; exact HX'].
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
    destruct HwAnd as [HwA HwB].
    apply T_And with (A := A) (B := B); auto.
    + apply IHtait_prv1; [constructor; auto | intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); auto; right; right; auto]].
    + apply IHtait_prv2; [constructor; auto | intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); auto; right; right; auto]].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    apply T_Forall with (sigma := sigma) (A := A); auto.
    apply IHtait_prv; [constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto] |].
    intros X [<- | HX]; [right; left; reflexivity |].
    apply in_map_iff in HX as [Y [<- HY]].
    destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY'].
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin']; [discriminate |].
    assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
    apply IHtait_prv; [constructor; [eapply wf_nnf_subst0; eauto | exact Hwf'] |].
    intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); auto; right; right; auto].
  - apply T_Cut with (C := C); auto.
    + apply IHtait_prv1; [constructor; auto | intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); auto; right; right; auto]].
    + apply IHtait_prv2; [constructor; [apply wf_nnf_neg; auto | exact Hwf'] | intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); auto; right; right; auto]].
Qed.

Lemma tait_inv_or_gen : forall rk d G Gamma0,
  tait_prv rk d G Gamma0 ->
  forall A0 B0 Gamma,
    Forall (wf_nnf G) Gamma ->
    In A0 Gamma ->
    In B0 Gamma ->
    (forall X, In X Gamma0 -> X = NOr A0 B0 \/ In X Gamma) ->
    tait_prv rk d G Gamma.
Proof.
  intros rk d G Gamma0 H; induction H; intros A0 B0 Gamma' Hwf' HinA0 HinB0 Hincl.
  - apply T_LitAx; [exact H | exact H0 | exact Hwf' |].
    eapply H_MP; [exact H2 | apply disj_lits_incl; auto].
    intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin'].
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate | apply T_Top; auto].
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin'].
    + inversion Heq; subst A B.
      apply (tait_depth_mono rk d G Gamma'); [| lia].
      apply (IHtait_prv A0 B0 Gamma' Hwf' HinA0 HinB0).
      intros X [<- | [<- | HX]]; [right; exact HinA0 | right; exact HinB0 | apply Hincl; exact HX].
    + assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
      destruct HwOr as [HwA HwB].
      apply T_Or with (A := A) (B := B); auto.
      apply (IHtait_prv A0 B0 (A :: B :: Gamma'));
        [ constructor; [exact HwA | constructor; [exact HwB | exact Hwf']]
        | right; right; exact HinA0 | right; right; exact HinB0 |].
      intros X [<- | [<- | HX]]; [right; left; reflexivity | right; right; left; reflexivity |].
      destruct (Hincl X HX) as [-> | HX']; [left; reflexivity | right; right; right; exact HX'].
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
    destruct HwAnd as [HwA HwB].
    apply T_And with (A := A) (B := B); auto.
    + apply (IHtait_prv1 A0 B0 (A :: Gamma')); [constructor; auto | right; auto | right; auto |].
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
    + apply (IHtait_prv2 A0 B0 (B :: Gamma')); [constructor; auto | right; auto | right; auto |].
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    apply T_Forall with (sigma := sigma) (A := A); auto.
    apply (IHtait_prv (nnf_ren S A0) (nnf_ren S B0) (A :: map (nnf_ren S) Gamma'));
      [ constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto]
      | right; apply in_map; exact HinA0
      | right; apply in_map; exact HinB0 |].
    intros X [<- | HX]; [right; left; reflexivity |].
    apply in_map_iff in HX as [Y [<- HY]].
    destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY'].
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin']; [discriminate |].
    assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
    apply (IHtait_prv A0 B0 (nnf_subst0 t A :: Gamma'));
      [constructor; [eapply wf_nnf_subst0; eauto | exact Hwf'] | right; auto | right; auto |].
    intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
  - apply T_Cut with (C := C); auto.
    + apply (IHtait_prv1 A0 B0 (C :: Gamma')); [constructor; auto | right; auto | right; auto |].
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
    + apply (IHtait_prv2 A0 B0 (nnf_neg C :: Gamma'));
        [constructor; [apply wf_nnf_neg; auto | exact Hwf'] | right; auto | right; auto |].
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
Qed.

Lemma tait_inv_or : forall rk d G A B Gamma,
  tait_prv rk d G (NOr A B :: Gamma) ->
  tait_prv rk d G (A :: B :: Gamma).
Proof.
  intros rk d G A B Gamma H.
  destruct (tait_wf _ _ _ _ H) as [_ [_ Hwf]].
  inversion Hwf as [|? ? HwAB HwfG]; subst; destruct HwAB as [HwA HwB].
  apply (tait_inv_or_gen rk d G (NOr A B :: Gamma) H A B (A :: B :: Gamma));
    [ constructor; [exact HwA | constructor; [exact HwB | exact HwfG]]
    | left; reflexivity | right; left; reflexivity
    | intros X [<- | HX]; [left; reflexivity | right; right; right; exact HX] ].
Qed.

Lemma tait_inv_and_gen : forall rk d G Gamma0,
  tait_prv rk d G Gamma0 ->
  forall A0 B0 Gamma,
    Forall (wf_nnf G) Gamma ->
    (forall X, In X Gamma0 -> X = NAnd A0 B0 \/ In X Gamma) ->
    (In A0 Gamma -> tait_prv rk d G Gamma) /\
    (In B0 Gamma -> tait_prv rk d G Gamma).
Proof.
  intros rk d G Gamma0 H; induction H; intros A0 B0 Gamma' Hwf' Hincl.
  - assert (Hbase : tait_prv rk d G Gamma').
    { apply T_LitAx; [exact H | exact H0 | exact Hwf' |].
      eapply H_MP; [exact H2 | apply disj_lits_incl; auto].
      intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin']. }
    split; intro; exact Hbase.
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate |].
    split; intro; apply T_Top; auto.
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
    destruct HwOr as [HwA HwB].
    assert (HwfAB : Forall (wf_nnf G) (A :: B :: Gamma'))
      by (constructor; [exact HwA | constructor; [exact HwB | exact Hwf']]).
    assert (HinclAB : forall X, In X (A :: B :: Gamma) -> X = NAnd A0 B0 \/ In X (A :: B :: Gamma')).
    { intros X [<- | [<- | HX]]; [right; left; reflexivity | right; right; left; reflexivity |].
      destruct (Hincl X HX) as [-> | HX']; [left; reflexivity | right; right; right; exact HX']. }
    destruct (IHtait_prv A0 B0 (A :: B :: Gamma') HwfAB HinclAB) as [IHL IHR].
    split; intro Hin0; apply T_Or with (A := A) (B := B); auto;
      [apply IHL; right; right; exact Hin0 | apply IHR; right; right; exact Hin0].
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin'].
    + inversion Heq; subst A B.
      split; intro Hin0; apply (tait_depth_mono rk d G Gamma'); try lia.
      * apply (proj1 (IHtait_prv1 A0 B0 Gamma' Hwf'
                  (fun X HX => match HX with or_introl E => or_intror (eq_ind _ (fun Y => In Y Gamma') Hin0 _ E)
                                           | or_intror HX' => Hincl X HX' end))); exact Hin0.
      * apply (proj2 (IHtait_prv2 A0 B0 Gamma' Hwf'
                  (fun X HX => match HX with or_introl E => or_intror (eq_ind _ (fun Y => In Y Gamma') Hin0 _ E)
                                           | or_intror HX' => Hincl X HX' end))); exact Hin0.
    + assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
      destruct HwAnd as [HwA HwB].
      destruct (IHtait_prv1 A0 B0 (A :: Gamma') (Forall_cons _ HwA Hwf')
                  (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                           | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [IH1L IH1R].
      destruct (IHtait_prv2 A0 B0 (B :: Gamma') (Forall_cons _ HwB Hwf')
                  (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                           | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [IH2L IH2R].
      split; intro Hin0; apply T_And with (A := A) (B := B); auto;
        [apply IH1L; right; exact Hin0 | apply IH2L; right; exact Hin0 | apply IH1R; right; exact Hin0 | apply IH2R; right; exact Hin0].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    assert (HwfF : Forall (wf_nnf (sigma :: G)) (A :: map (nnf_ren S) Gamma'))
      by (constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto]).
    assert (HinclF : forall X, In X (A :: map (nnf_ren S) Gamma) ->
                     X = NAnd (nnf_ren S A0) (nnf_ren S B0) \/ In X (A :: map (nnf_ren S) Gamma')).
    { intros X [<- | HX]; [right; left; reflexivity |].
      apply in_map_iff in HX as [Y [<- HY]].
      destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY']. }
    destruct (IHtait_prv (nnf_ren S A0) (nnf_ren S B0) _ HwfF HinclF) as [IHL IHR].
    split; intro Hin0; apply T_Forall with (sigma := sigma) (A := A); auto;
      [apply IHL; right; apply in_map; exact Hin0 | apply IHR; right; apply in_map; exact Hin0].
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin']; [discriminate |].
    assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    assert (HwfE : Forall (wf_nnf G) (nnf_subst0 t A :: Gamma'))
      by (constructor; [eapply wf_nnf_subst0; eauto | exact Hwf']).
    destruct (IHtait_prv A0 B0 (nnf_subst0 t A :: Gamma') HwfE
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [IHL IHR].
    split; intro Hin0; apply T_Exists with (sigma := sigma) (A := A) (t := t); auto;
      [apply IHL; right; exact Hin0 | apply IHR; right; exact Hin0].
  - destruct (IHtait_prv1 A0 B0 (C :: Gamma') (Forall_cons _ H0 Hwf')
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [IH1L IH1R].
    destruct (IHtait_prv2 A0 B0 (nnf_neg C :: Gamma') (Forall_cons _ (wf_nnf_neg C G H0) Hwf')
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [IH2L IH2R].
    split; intro Hin0; apply T_Cut with (C := C); auto;
      [apply IH1L; right; exact Hin0 | apply IH2L; right; exact Hin0 | apply IH1R; right; exact Hin0 | apply IH2R; right; exact Hin0].
Qed.

Lemma tait_inv_and : forall rk d G A B Gamma,
  tait_prv rk d G (NAnd A B :: Gamma) ->
  tait_prv rk d G (A :: Gamma) /\ tait_prv rk d G (B :: Gamma).
Proof.
  intros rk d G A B Gamma H.
  destruct (tait_wf _ _ _ _ H) as [_ [_ Hwf]].
  inversion Hwf as [|? ? HwAB HwfG]; subst; destruct HwAB as [HwA HwB].
  split.
  - apply (proj1 (tait_inv_and_gen rk d G (NAnd A B :: Gamma) H A B (A :: Gamma)
                    (Forall_cons _ HwA HwfG)
                    (fun X HX => match HX with or_introl E => or_introl (eq_sym E) | or_intror HY => or_intror (or_intror HY) end))).
    left; reflexivity.
  - apply (proj2 (tait_inv_and_gen rk d G (NAnd A B :: Gamma) H A B (B :: Gamma)
                    (Forall_cons _ HwB HwfG)
                    (fun X HX => match HX with or_introl E => or_introl (eq_sym E) | or_intror HY => or_intror (or_intror HY) end))).
    left; reflexivity.
Qed.

Lemma tait_inv_forall_gen : forall rk n,
  forall d G Gamma0,
    d <= n ->
    tait_prv rk d G Gamma0 ->
    forall s0 A0 t0 Gamma,
      has_type G t0 s0 ->
      Forall (wf_nnf G) Gamma ->
      In (nnf_subst0 t0 A0) Gamma ->
      (forall X, In X Gamma0 -> X = NForall s0 A0 \/ In X Gamma) ->
      tait_prv rk d G Gamma.
Proof.
  intros rk n; induction n as [|n' IHn]; intros d G Gamma0 Hdn Hprv s0 A0 t0 Gamma' Ht0 Hwf' Hin0 Hincl.
  - assert (Hd0 : d = 0) by lia; subst d.
    inversion Hprv as [? ? ? Hc Hi Hwf Hdisj | ? ? ? Hc Hi Hwf Hin | | | | |]; subst.
    + apply T_LitAx; auto.
      eapply H_MP; [exact Hdisj | apply disj_lits_incl; auto].
      intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin'].
    + destruct (Hincl NTop Hin) as [Heq | Hin']; [discriminate | apply T_Top; auto].
  - destruct d as [|d1].
    + apply (IHn 0 G Gamma0 ltac:(lia) Hprv s0 A0 t0 Gamma' Ht0 Hwf' Hin0 Hincl).
    + inversion Hprv as
        [ ? ? ? Hc Hi Hwf Hdisj
        | ? ? ? Hc Hi Hwf Hin
        | ? ? ? A B Hwf Hin Hprem
        | ? ? ? A B Hwf Hin Hprem1 Hprem2
        | ? ? ? sigma A Hwf Hcs His Hin Hprem
        | ? ? ? sigma A t Hwf Hin Ht Hprem
        | ? ? ? C Hwf HwC HrkC Hprem1 Hprem2 ]; subst.
      * apply T_LitAx; auto.
        eapply H_MP; [exact Hdisj | apply disj_lits_incl; auto].
        intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin'].
      * destruct (Hincl NTop Hin) as [Heq | Hin']; [discriminate | apply T_Top; auto].
      * destruct (Hincl (NOr A B) Hin) as [Heq | Hin']; [discriminate |].
        assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
        destruct HwOr as [HwA HwB].
        apply T_Or with (A := A) (B := B); auto.
        apply (IHn d1 G (A :: B :: Gamma0) ltac:(lia) Hprem s0 A0 t0 (A :: B :: Gamma') Ht0
                 (Forall_cons _ HwA (Forall_cons _ HwB Hwf')) (or_intror (or_intror Hin0))).
        intros X [<- | [<- | HX]]; [right; left; reflexivity | right; right; left; reflexivity |].
        destruct (Hincl X HX) as [-> | HX']; [left; reflexivity | right; right; right; exact HX'].
      * destruct (Hincl (NAnd A B) Hin) as [Heq | Hin']; [discriminate |].
        assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
        destruct HwAnd as [HwA HwB].
        apply T_And with (A := A) (B := B); auto.
        -- apply (IHn d1 G (A :: Gamma0) ltac:(lia) Hprem1 s0 A0 t0 (A :: Gamma') Ht0
                    (Forall_cons _ HwA Hwf') (or_intror Hin0)).
           intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
        -- apply (IHn d1 G (B :: Gamma0) ltac:(lia) Hprem2 s0 A0 t0 (B :: Gamma') Ht0
                    (Forall_cons _ HwB Hwf') (or_intror Hin0)).
           intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
      * destruct (Hincl (NForall sigma A) Hin) as [Heq | Hin'].
        -- inversion Heq; subst sigma A.
           destruct (tait_wf _ _ _ _ Hprem) as [Hc1 [Hi1 _]].
           unfold wf_ctx in Hc1; simpl in Hc1, Hi1.
           apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
           assert (Hsub0 : forall x a, nth_error (s0 :: G) x = Some a -> has_type G (scons t0 TmVar x) a)
             by (intros [|x] a Hnth; simpl in *; [inversion Hnth; subst; exact Ht0 | apply T_Var; auto]).
           pose proof (tait_subst rk d1 (s0 :: G) (A0 :: map (nnf_ren S) Gamma0) Hprem G (scons t0 TmVar) HcG HiG Hsub0) as Hinst.
           simpl in Hinst; rewrite map_map in Hinst.
           replace (map (fun x => nnf_subst (scons t0 TmVar) (nnf_ren S x)) Gamma0) with Gamma0 in Hinst
             by (symmetry; transitivity (map (fun x => x) Gamma0); [apply map_ext; intro X; apply nnf_subst0_ren_S | apply map_id]).
           apply (tait_depth_mono rk d1 G Gamma'); [| lia].
           apply (IHn d1 G (nnf_subst (scons t0 TmVar) A0 :: Gamma0) ltac:(lia) Hinst s0 A0 t0 Gamma' Ht0 Hwf' Hin0).
           intros X [<- | HX]; [right; exact Hin0 | apply Hincl; exact HX].
        -- destruct (tait_wf _ _ _ _ Hprem) as [Hc1 [Hi1 Hwf_prem]].
           unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
           inversion Hwf_prem as [|? ? HwA _]; subst.
           apply T_Forall with (sigma := sigma) (A := A); auto.
           assert (Ht0_sh : has_type (sigma :: G) (tm_shift t0) s0) by (apply has_type_weaken; auto).
           assert (Hsub_sh : nnf_ren S (nnf_subst0 t0 A0) = nnf_subst0 (tm_shift t0) (nnf_ren (up_ren S) A0)).
           { unfold nnf_subst0, tm_shift; rewrite !nnf_ren_as_subst, !nnf_subst_comp;
             apply nnf_subst_ext; intros [|x]; simpl; [rewrite tm_ren_as_subst; reflexivity | reflexivity]. }
           apply (IHn d1 (sigma :: G) (A :: map (nnf_ren S) Gamma0) ltac:(lia) Hprem
                    s0 (nnf_ren (up_ren S) A0) (tm_shift t0) (A :: map (nnf_ren S) Gamma') Ht0_sh
                    (Forall_cons _ HwA (Forall_wf_nnf_map_ren_S G sigma Gamma' HcG HiG Hcs His Hwf'))).
           ++ right; rewrite <- Hsub_sh; apply in_map; exact Hin0.
           ++ intros X [<- | HX]; [right; left; reflexivity |].
              apply in_map_iff in HX as [Y [<- HY]].
              destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY'].
      * destruct (Hincl (NExists sigma A) Hin) as [Heq | Hin']; [discriminate |].
        assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
        destruct HwEx as [_ [_ [_ [_ HwA]]]].
        apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
        apply (IHn d1 G (nnf_subst0 t A :: Gamma0) ltac:(lia) Hprem s0 A0 t0 (nnf_subst0 t A :: Gamma') Ht0
                 (Forall_cons _ (wf_nnf_subst0 G sigma t A Ht HwA) Hwf') (or_intror Hin0)).
        intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
      * apply T_Cut with (C := C); auto.
        -- apply (IHn d1 G (C :: Gamma0) ltac:(lia) Hprem1 s0 A0 t0 (C :: Gamma') Ht0
                    (Forall_cons _ HwC Hwf') (or_intror Hin0)).
           intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
        -- apply (IHn d1 G (nnf_neg C :: Gamma0) ltac:(lia) Hprem2 s0 A0 t0 (nnf_neg C :: Gamma') Ht0
                    (Forall_cons _ (wf_nnf_neg C G HwC) Hwf') (or_intror Hin0)).
           intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
Qed.

Lemma tait_inv_forall : forall rk d G sigma A t Gamma,
  has_type G t sigma ->
  tait_prv rk d G (NForall sigma A :: Gamma) ->
  tait_prv rk d G (nnf_subst0 t A :: Gamma).
Proof.
  intros rk d G sigma A t Gamma Ht H.
  destruct (tait_wf _ _ _ _ H) as [_ [_ Hwf]].
  inversion Hwf as [|? ? HwF HwfG]; subst; destruct HwF as [_ [_ [_ [_ HwA]]]].
  apply (tait_inv_forall_gen rk d d G (NForall sigma A :: Gamma) (Nat.le_refl d) H
           sigma A t (nnf_subst0 t A :: Gamma) Ht
           (Forall_cons _ (wf_nnf_subst0 G sigma t A Ht HwA) HwfG)
           (or_introl eq_refl)).
  intros X [<- | HX]; [left; reflexivity | right; right; exact HX].
Qed.

(** *** Rank-0 Literal Cut and Full Cut-Elimination *)

Local Lemma tait_elim_pos_with_clause : forall rk d G Gamma0,
  tait_prv rk d G Gamma0 ->
  forall s u1 u2 Gamma,
    has_type G u1 s ->
    has_type G u2 s ->
    Forall (wf_nnf G) Gamma ->
    muIPV_prv G (FmImp (FmEq s u1 u2) (disj_lits Gamma)) ->
    (forall X, In X Gamma0 -> X = NLitPos s u1 u2 \/ In X Gamma) ->
    tait_prv rk d G Gamma.
Proof.
  intros rk d G Gamma0 H; induction H; intros s0 u1 u2 Gamma' Hu1 Hu2 Hwf' Himp Hincl.
  - apply T_LitAx; [exact H | exact H0 | exact Hwf' |].
    pose proof (wf_fm_disj_lits G Gamma' H Hwf') as HwG'.
    assert (HwEq : wf_fm G (FmEq s0 u1 u2)) by (apply WF_Eq; auto).
    assert (Hstep : muIPV_prv G (FmImp (disj_lits Gamma) (disj_lits Gamma'))).
    { clear -H H1 Hwf' HwG' HwEq Himp Hincl.
      induction H1 as [|X rest HwX H1' IH]; simpl; [apply H_BotE; exact HwG' |].
      assert (HIH : muIPV_prv G (FmImp (disj_lits rest) (disj_lits Gamma')))
        by (apply IH; intros Y HY; apply Hincl; right; exact HY).
      destruct (is_lit X) eqn:EX; [| exact HIH].
      pose proof (wf_fm_disj_lits G rest H H1') as HwRest.
      destruct (Hincl X (or_introl eq_refl)) as [-> | HinX].
      - simpl; eapply H_MP; [exact HIH | eapply H_MP; [exact Himp | apply H_OrE; [exact HwEq | exact HwRest | exact HwG']]].
      - pose proof (lit_in_disj_lits G X Gamma' H Hwf' EX HinX) as HX.
        assert (HwX_fm : wf_fm G (lit_to_fm X))
          by (destruct X; try discriminate; simpl in *; destruct HwX as [_ [_ [_ [_ [Ha Hb]]]]]; [apply WF_Eq; auto | apply wf_fm_Not, WF_Eq; auto]).
        eapply H_MP; [exact HIH | eapply H_MP; [exact HX | apply H_OrE; [exact HwX_fm | exact HwRest | exact HwG']]]. }
    eapply H_MP; [exact H2 | exact Hstep].
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate | apply T_Top; auto].
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
    destruct HwOr as [HwA HwB].
    destruct (tait_wf _ _ _ _ H1) as [HcG _].
    assert (HwfAB : Forall (wf_nnf G) (A :: B :: Gamma'))
      by (constructor; [exact HwA | constructor; [exact HwB | exact Hwf']]).
    assert (HimpAB : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (A :: B :: Gamma')))).
    { eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfAB | intros L _ HL; right; right; exact HL]]. }
    apply T_Or with (A := A) (B := B); auto.
    apply (IHtait_prv s0 u1 u2 (A :: B :: Gamma') Hu1 Hu2 HwfAB HimpAB).
    intros X [<- | [<- | HX]]; [right; left; reflexivity | right; right; left; reflexivity |].
    destruct (Hincl X HX) as [-> | HX']; [left; reflexivity | right; right; right; exact HX'].
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
    destruct HwAnd as [HwA HwB].
    destruct (tait_wf _ _ _ _ H1) as [HcG _].
    apply T_And with (A := A) (B := B); auto.
    + assert (HwfA : Forall (wf_nnf G) (A :: Gamma')) by (constructor; auto).
      assert (HimpA : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (A :: Gamma'))))
        by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfA | intros L _ HL; right; exact HL]]).
      apply (IHtait_prv1 s0 u1 u2 (A :: Gamma') Hu1 Hu2 HwfA HimpA).
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
    + assert (HwfB : Forall (wf_nnf G) (B :: Gamma')) by (constructor; auto).
      assert (HimpB : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (B :: Gamma'))))
        by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfB | intros L _ HL; right; exact HL]]).
      apply (IHtait_prv2 s0 u1 u2 (B :: Gamma') Hu1 Hu2 HwfB HimpB).
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    assert (HwfF : Forall (wf_nnf (sigma :: G)) (A :: map (nnf_ren S) Gamma'))
      by (constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto]).
    pose proof (H_Weak Intuitionistic _ G sigma _ H0 Himp) as Himp_sh.
    change (fm_shift (FmImp (FmEq s0 u1 u2) (disj_lits Gamma')))
      with (FmImp (FmEq s0 (tm_shift u1) (tm_shift u2)) (fm_ren S (disj_lits Gamma'))) in Himp_sh.
    rewrite fm_ren_disj_lits in Himp_sh.
    assert (HimpF : muIPV_prv (sigma :: G) (FmImp (FmEq s0 (tm_shift u1) (tm_shift u2)) (disj_lits (A :: map (nnf_ren S) Gamma')))).
    { eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic));
        [ exact Himp_sh
        | apply disj_lits_incl; [apply wf_ctx_cons; auto | apply Forall_wf_nnf_map_ren_S; auto | exact HwfF | intros L _ HL; right; exact HL] ]. }
    apply T_Forall with (sigma := sigma) (A := A); auto.
    apply (IHtait_prv s0 (tm_shift u1) (tm_shift u2) (A :: map (nnf_ren S) Gamma')
             (has_type_weaken G sigma u1 s0 H0 Hu1) (has_type_weaken G sigma u2 s0 H0 Hu2) HwfF HimpF).
    intros X [<- | HX]; [right; left; reflexivity |].
    apply in_map_iff in HX as [Y [<- HY]].
    destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY'].
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin']; [discriminate |].
    assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    destruct (tait_wf _ _ _ _ H2) as [HcG _].
    assert (HwfE : Forall (wf_nnf G) (nnf_subst0 t A :: Gamma'))
      by (constructor; [eapply wf_nnf_subst0; eauto | exact Hwf']).
    assert (HimpE : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (nnf_subst0 t A :: Gamma'))))
      by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfE | intros L _ HL; right; exact HL]]).
    apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
    apply (IHtait_prv s0 u1 u2 (nnf_subst0 t A :: Gamma') Hu1 Hu2 HwfE HimpE).
    intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
  - destruct (tait_wf _ _ _ _ H2) as [HcG _].
    apply T_Cut with (C := C); auto.
    + assert (HwfC : Forall (wf_nnf G) (C :: Gamma')) by (constructor; auto).
      assert (HimpC : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (C :: Gamma'))))
        by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfC | intros L _ HL; right; exact HL]]).
      apply (IHtait_prv1 s0 u1 u2 (C :: Gamma') Hu1 Hu2 HwfC HimpC).
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
    + assert (HwfNC : Forall (wf_nnf G) (nnf_neg C :: Gamma')) by (constructor; [apply wf_nnf_neg; auto | exact Hwf']).
      assert (HimpNC : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits (nnf_neg C :: Gamma'))))
        by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Himp | apply disj_lits_incl; [exact HcG | exact Hwf' | exact HwfNC | intros L _ HL; right; exact HL]]).
      apply (IHtait_prv2 s0 u1 u2 (nnf_neg C :: Gamma') Hu1 Hu2 HwfNC HimpNC).
      intros X [<- | HX]; [right; left; reflexivity | destruct (Hincl X HX); [left; auto | right; right; auto]].
Qed.

Lemma tait_cut_lit_gen : forall rk d2 G Gamma0,
  tait_prv rk d2 G Gamma0 ->
  forall d1 s u1 u2 Gamma,
    has_type G u1 s ->
    has_type G u2 s ->
    Forall (wf_nnf G) Gamma ->
    tait_prv rk d1 G (NLitPos s u1 u2 :: Gamma) ->
    (forall X, In X Gamma0 -> X = NLitNeg s u1 u2 \/ In X Gamma) ->
    exists d, tait_prv rk d G Gamma.
Proof.
  intros rk d2 G Gamma0 H; induction H; intros d1 s0 u1 u2 Gamma' Hu1 Hu2 Hwf' Hpos Hincl.
  - pose proof (wf_fm_disj_lits G Gamma' H Hwf') as HwG'.
    assert (HwEq : wf_fm G (FmEq s0 u1 u2)) by (apply WF_Eq; auto).
    assert (Hor : muIPV_prv G (FmOr (FmNot (FmEq s0 u1 u2)) (disj_lits Gamma'))).
    { assert (Hstep : muIPV_prv G (FmImp (disj_lits Gamma) (FmOr (FmNot (FmEq s0 u1 u2)) (disj_lits Gamma')))).
      { clear -H H1 Hwf' HwG' HwEq Hincl.
        set (Target := FmOr (FmNot (FmEq s0 u1 u2)) (disj_lits Gamma')).
        assert (HwT : wf_fm G Target) by (apply WF_Or; [apply wf_fm_Not; exact HwEq | exact HwG']).
        induction H1 as [|X rest HwX H1' IH]; simpl; [apply H_BotE; exact HwT |].
        assert (HIH : muIPV_prv G (FmImp (disj_lits rest) Target))
          by (apply IH; intros Y HY; apply Hincl; right; exact HY).
        destruct (is_lit X) eqn:EX; [| exact HIH].
        pose proof (wf_fm_disj_lits G rest H H1') as HwRest.
        destruct (Hincl X (or_introl eq_refl)) as [-> | HinX].
        - simpl; eapply H_MP; [exact HIH | eapply H_MP; [apply H_OrI1; [apply wf_fm_Not; exact HwEq | exact HwG'] | apply H_OrE; [apply wf_fm_Not; exact HwEq | exact HwRest | exact HwT]]].
        - pose proof (lit_in_disj_lits G X Gamma' H Hwf' EX HinX) as HX.
          assert (HwX_fm : wf_fm G (lit_to_fm X))
            by (destruct X; try discriminate; simpl in *; destruct HwX as [_ [_ [_ [_ [Ha Hb]]]]]; [apply WF_Eq; auto | apply wf_fm_Not, WF_Eq; auto]).
          assert (HXT : muIPV_prv G (FmImp (lit_to_fm X) Target))
            by (eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact HX | apply H_OrI2; [apply wf_fm_Not; exact HwEq | exact HwG']]).
          eapply H_MP; [exact HIH | eapply H_MP; [exact HXT | apply H_OrE; [exact HwX_fm | exact HwRest | exact HwT]]]. }
      eapply H_MP; [exact H2 | exact Hstep]. }
    assert (Himp : muIPV_prv G (FmImp (FmEq s0 u1 u2) (disj_lits Gamma'))).
    { apply ipv_to_prv, ND_ImpI; [exact HwEq |].
      set (Del := [FmEq s0 u1 u2]); assert (HDel : Forall (wf_fm G) Del) by (constructor; [exact HwEq | constructor]).
      eapply ND_OrE; [apply prv_to_ipv; [exact HDel | exact Hor] | |].
      - apply ND_BotE; [exact HwG' | eapply ND_ImpE; [apply ND_Hyp; [exact H | constructor; [apply wf_fm_Not; exact HwEq | exact HDel] | left; reflexivity] | apply ND_Hyp; [exact H | constructor; [apply wf_fm_Not; exact HwEq | exact HDel] | right; left; reflexivity]]].
      - apply ND_Hyp; [exact H | constructor; [exact HwG' | exact HDel] | left; reflexivity]. }
    exists d1.
    apply (tait_elim_pos_with_clause rk d1 G (NLitPos s0 u1 u2 :: Gamma') Hpos s0 u1 u2 Gamma' Hu1 Hu2 Hwf' Himp).
    intros X [<- | HX]; [left; reflexivity | right; exact HX].
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate | exists 0; apply T_Top; auto].
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
    destruct HwOr as [HwA HwB].
    destruct (tait_wf _ _ _ _ Hpos) as [_ [_ HwfPos]]; inversion HwfPos as [|? ? HwLit _]; subst.
    assert (HwfAB : Forall (wf_nnf G) (A :: B :: Gamma')) by (constructor; [exact HwA | constructor; [exact HwB | exact Hwf']]).
    assert (HposAB : tait_prv rk d1 G (NLitPos s0 u1 u2 :: A :: B :: Gamma'))
      by (apply (tait_subseq rk d1 G _ Hpos); [constructor; [exact HwLit | exact HwfAB] | intros X [<- | HX]; [left; reflexivity | right; right; right; exact HX]]).
    destruct (IHtait_prv d1 s0 u1 u2 (A :: B :: Gamma') Hu1 Hu2 HwfAB HposAB
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror (or_introl E) => or_intror (or_intror (or_introl E))
                                         | or_intror (or_intror HX') => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror (or_intror HY)) end end)) as [d0 Hd0].
    exists (S d0); apply T_Or with (A := A) (B := B); auto.
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
    destruct HwAnd as [HwA HwB].
    destruct (tait_wf _ _ _ _ Hpos) as [_ [_ HwfPos]]; inversion HwfPos as [|? ? HwLit _]; subst.
    assert (HposA : tait_prv rk d1 G (NLitPos s0 u1 u2 :: A :: Gamma'))
      by (apply (tait_subseq rk d1 G _ Hpos); [constructor; [exact HwLit | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HposB : tait_prv rk d1 G (NLitPos s0 u1 u2 :: B :: Gamma'))
      by (apply (tait_subseq rk d1 G _ Hpos); [constructor; [exact HwLit | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    destruct (IHtait_prv1 d1 s0 u1 u2 (A :: Gamma') Hu1 Hu2 (Forall_cons _ HwA Hwf') HposA
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [da Hda].
    destruct (IHtait_prv2 d1 s0 u1 u2 (B :: Gamma') Hu1 Hu2 (Forall_cons _ HwB Hwf') HposB
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [db Hdb].
    exists (S (Nat.max da db)); apply T_And with (A := A) (B := B); auto;
      [apply (tait_depth_mono rk da); [exact Hda | lia] | apply (tait_depth_mono rk db); [exact Hdb | lia]].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    assert (HwfF : Forall (wf_nnf (sigma :: G)) (A :: map (nnf_ren S) Gamma'))
      by (constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto]).
    pose proof (tait_ren rk d1 G (NLitPos s0 u1 u2 :: Gamma') Hpos (sigma :: G) S
                  (wf_ctx_cons sigma G H0 HcG) (ltac:(simpl; rewrite H1, HiG; reflexivity))
                  (fun k a Hnth => Hnth)) as Hpos_sh.
    simpl in Hpos_sh.
    destruct (tait_wf _ _ _ _ Hpos_sh) as [_ [_ HwfPos1]]; inversion HwfPos1 as [|? ? HwLit1 _]; subst.
    assert (HposF : tait_prv rk d1 (sigma :: G) (NLitPos s0 (tm_ren S u1) (tm_ren S u2) :: A :: map (nnf_ren S) Gamma'))
      by (apply (tait_subseq rk d1 _ _ Hpos_sh); [constructor; [exact HwLit1 | exact HwfF] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HinclF : forall X, In X (A :: map (nnf_ren S) Gamma) ->
                     X = NLitNeg s0 (tm_ren S u1) (tm_ren S u2) \/ In X (A :: map (nnf_ren S) Gamma')).
    { intros X [<- | HX]; [right; left; reflexivity |].
      apply in_map_iff in HX as [Y [<- HY]].
      destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY']. }
    destruct (IHtait_prv d1 s0 (tm_ren S u1) (tm_ren S u2) (A :: map (nnf_ren S) Gamma')
                (has_type_weaken G sigma u1 s0 H0 Hu1) (has_type_weaken G sigma u2 s0 H0 Hu2)
                HwfF HposF HinclF) as [d0 Hd0].
    exists (S d0); apply T_Forall with (sigma := sigma) (A := A); auto.
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin']; [discriminate |].
    assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
    destruct HwEx as [_ [_ [_ [_ HwA]]]].
    destruct (tait_wf _ _ _ _ Hpos) as [_ [_ HwfPos]]; inversion HwfPos as [|? ? HwLit _]; subst.
    assert (HwfE : Forall (wf_nnf G) (nnf_subst0 t A :: Gamma'))
      by (constructor; [eapply wf_nnf_subst0; eauto | exact Hwf']).
    assert (HposE : tait_prv rk d1 G (NLitPos s0 u1 u2 :: nnf_subst0 t A :: Gamma'))
      by (apply (tait_subseq rk d1 _ _ Hpos); [constructor; [exact HwLit | exact HwfE] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    destruct (IHtait_prv d1 s0 u1 u2 (nnf_subst0 t A :: Gamma') Hu1 Hu2 HwfE HposE
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [d0 Hd0].
    exists (S d0); apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
  - destruct (tait_wf _ _ _ _ Hpos) as [_ [_ HwfPos]]; inversion HwfPos as [|? ? HwLit _]; subst.
    assert (HposC : tait_prv rk d1 G (NLitPos s0 u1 u2 :: C :: Gamma'))
      by (apply (tait_subseq rk d1 _ _ Hpos); [constructor; [exact HwLit | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HposNC : tait_prv rk d1 G (NLitPos s0 u1 u2 :: nnf_neg C :: Gamma'))
      by (apply (tait_subseq rk d1 _ _ Hpos); [constructor; [exact HwLit | constructor; [apply wf_nnf_neg; auto | exact Hwf']] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    destruct (IHtait_prv1 d1 s0 u1 u2 (C :: Gamma') Hu1 Hu2 (Forall_cons _ H0 Hwf') HposC
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [da Hda].
    destruct (IHtait_prv2 d1 s0 u1 u2 (nnf_neg C :: Gamma') Hu1 Hu2 (Forall_cons _ (wf_nnf_neg C G H0) Hwf') HposNC
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [db Hdb].
    exists (S (Nat.max da db)); apply T_Cut with (C := C); auto;
      [apply (tait_depth_mono rk da); [exact Hda | lia] | apply (tait_depth_mono rk db); [exact Hdb | lia]].
Qed.

Lemma tait_cut_lit : forall rk d1 d2 G s u1 u2 Gamma,
  tait_prv rk d1 G (NLitPos s u1 u2 :: Gamma) ->
  tait_prv rk d2 G (NLitNeg s u1 u2 :: Gamma) ->
  exists d, tait_prv rk d G Gamma.
Proof.
  intros rk d1 d2 G s u1 u2 Gamma Hpos Hneg.
  destruct (tait_wf _ _ _ _ Hpos) as [_ [_ Hwf]].
  inversion Hwf as [|? ? HwL HwfG]; subst; destruct HwL as [_ [_ [_ [_ [Hu1 Hu2]]]]].
  apply (tait_cut_lit_gen rk d2 G (NLitNeg s u1 u2 :: Gamma) Hneg d1 s u1 u2 Gamma Hu1 Hu2 HwfG Hpos).
  intros X [<- | HX]; [left; reflexivity | right; exact HX].
Qed.

(** Existential-against-Universal Cut Reduction (reduces rank-[S k] quantifier cut to rank-[<= k] cuts). *)
Local Lemma tait_cut_exists_gen : forall k d1 G Gamma0,
  tait_prv (S k) d1 G Gamma0 ->
  forall d2 s0 A0 Gamma,
    nnf_rk A0 <= k ->
    Forall (wf_nnf G) Gamma ->
    tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: Gamma) ->
    (forall X, In X Gamma0 -> X = NExists s0 A0 \/ In X Gamma) ->
    exists d, tait_prv (S k) d G Gamma.
Proof.
  intros k d1 G Gamma0 H; induction H; intros d2 s0 A0 Gamma' HrkA Hwf' Hfa Hincl.
  - exists 0; apply T_LitAx; [exact H | exact H0 | exact Hwf' |].
    eapply H_MP; [exact H2 | apply disj_lits_incl; auto].
    intros L HL Hin; destruct (Hincl L Hin) as [-> | Hin']; [discriminate | exact Hin'].
  - destruct (Hincl NTop H2) as [Heq | Hin']; [discriminate | exists 0; apply T_Top; auto].
  - destruct (Hincl (NOr A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwOr : wf_nnf G (NOr A B)) by (eapply Forall_forall; eauto).
    destruct HwOr as [HwA HwB].
    destruct (tait_wf _ _ _ _ Hfa) as [_ [_ HwfFa]]; inversion HwfFa as [|? ? HwF0 _]; subst.
    assert (HwfAB : Forall (wf_nnf G) (A :: B :: Gamma')) by (constructor; [exact HwA | constructor; [exact HwB | exact Hwf']]).
    assert (HfaAB : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: A :: B :: Gamma'))
      by (apply (tait_subseq (S k) d2 G _ Hfa); [constructor; [exact HwF0 | exact HwfAB] | intros X [<- | HX]; [left; reflexivity | right; right; right; exact HX]]).
    destruct (IHtait_prv d2 s0 A0 (A :: B :: Gamma') HrkA HwfAB HfaAB
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror (or_introl E) => or_intror (or_intror (or_introl E))
                                         | or_intror (or_intror HX') => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror (or_intror HY)) end end)) as [d0 Hd0].
    exists (S d0); apply T_Or with (A := A) (B := B); auto.
  - destruct (Hincl (NAnd A B) H0) as [Heq | Hin']; [discriminate |].
    assert (HwAnd : wf_nnf G (NAnd A B)) by (eapply Forall_forall; eauto).
    destruct HwAnd as [HwA HwB].
    destruct (tait_wf _ _ _ _ Hfa) as [_ [_ HwfFa]]; inversion HwfFa as [|? ? HwF0 _]; subst.
    assert (HfaA : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: A :: Gamma'))
      by (apply (tait_subseq (S k) d2 G _ Hfa); [constructor; [exact HwF0 | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HfaB : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: B :: Gamma'))
      by (apply (tait_subseq (S k) d2 G _ Hfa); [constructor; [exact HwF0 | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    destruct (IHtait_prv1 d2 s0 A0 (A :: Gamma') HrkA (Forall_cons _ HwA Hwf') HfaA
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [da Hda].
    destruct (IHtait_prv2 d2 s0 A0 (B :: Gamma') HrkA (Forall_cons _ HwB Hwf') HfaB
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [db Hdb].
    exists (S (Nat.max da db)); apply T_And with (A := A) (B := B); auto;
      [apply (tait_depth_mono (S k) da); [exact Hda | lia] | apply (tait_depth_mono (S k) db); [exact Hdb | lia]].
  - destruct (Hincl (NForall sigma A) H2) as [Heq | Hin']; [discriminate |].
    destruct (tait_wf _ _ _ _ H3) as [Hc1 [Hi1 Hwf_prem]].
    unfold wf_ctx in Hc1; simpl in Hc1, Hi1; apply andb_true_iff in Hc1 as [_ HcG]; apply andb_true_iff in Hi1 as [_ HiG].
    inversion Hwf_prem as [|? ? HwA _]; subst.
    assert (HwfF : Forall (wf_nnf (sigma :: G)) (A :: map (nnf_ren S) Gamma'))
      by (constructor; [exact HwA | apply Forall_wf_nnf_map_ren_S; auto]).
    pose proof (tait_ren (S k) d2 G (NForall s0 (nnf_neg A0) :: Gamma') Hfa (sigma :: G) S
                  (wf_ctx_cons sigma G H0 HcG) (ltac:(simpl; rewrite H1, HiG; reflexivity))
                  (fun n a Hnth => Hnth)) as Hfa_sh.
    simpl in Hfa_sh; rewrite nnf_neg_ren in Hfa_sh.
    destruct (tait_wf _ _ _ _ Hfa_sh) as [_ [_ HwfFa1]]; inversion HwfFa1 as [|? ? HwF1 _]; subst.
    assert (HfaF : tait_prv (S k) d2 (sigma :: G) (NForall s0 (nnf_neg (nnf_ren (up_ren S) A0)) :: A :: map (nnf_ren S) Gamma'))
      by (apply (tait_subseq (S k) d2 _ _ Hfa_sh); [constructor; [exact HwF1 | exact HwfF] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HinclF : forall X, In X (A :: map (nnf_ren S) Gamma) ->
                     X = NExists s0 (nnf_ren (up_ren S) A0) \/ In X (A :: map (nnf_ren S) Gamma')).
    { intros X [<- | HX]; [right; left; reflexivity |].
      apply in_map_iff in HX as [Y [<- HY]].
      destruct (Hincl Y HY) as [-> | HY']; [left; reflexivity | right; right; apply in_map; exact HY']. }
    assert (HrkA' : nnf_rk (nnf_ren (up_ren S) A0) <= k) by (rewrite nnf_rk_ren; exact HrkA).
    destruct (IHtait_prv d2 s0 (nnf_ren (up_ren S) A0) (A :: map (nnf_ren S) Gamma') HrkA' HwfF HfaF HinclF) as [d0 Hd0].
    exists (S d0); apply T_Forall with (sigma := sigma) (A := A); auto.
  - destruct (Hincl (NExists sigma A) H0) as [Heq | Hin'].
    + (* Principal existential witness t : s0! *)
      inversion Heq; subst sigma A.
      destruct (tait_wf _ _ _ _ Hfa) as [_ [_ HwfFa]]; inversion HwfFa as [|? ? HwF0 _]; subst.
      destruct HwF0 as [_ [_ [_ [_ HwNegA0]]]].
      assert (HwA0_t : wf_nnf G (nnf_subst0 t A0)).
      { rewrite <- (nnf_neg_invol A0); unfold nnf_subst0; rewrite nnf_neg_subst; apply wf_nnf_neg.
        exact (wf_nnf_subst0 G s0 t (nnf_neg A0) H1 HwNegA0). }
      assert (HwfSub : Forall (wf_nnf G) (nnf_subst0 t A0 :: Gamma')) by (constructor; auto).
      assert (HfaSub : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: nnf_subst0 t A0 :: Gamma'))
        by (apply (tait_subseq (S k) d2 _ _ Hfa); [constructor; [| exact HwfSub]; inversion HwfFa; assumption | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
      destruct (IHtait_prv d2 s0 A0 (nnf_subst0 t A0 :: Gamma') HrkA HwfSub HfaSub
                  (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                           | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [da Hda].
      pose proof (tait_inv_forall (S k) d2 G s0 (nnf_neg A0) t Gamma' H1 Hfa) as Hneg_t.
      unfold nnf_subst0 in Hneg_t; rewrite nnf_neg_subst in Hneg_t; fold (nnf_subst0 t A0) in Hneg_t.
      exists (S (Nat.max da d2)).
      apply T_Cut with (C := nnf_subst0 t A0);
        [ exact Hwf' | exact HwA0_t
        | unfold nnf_subst0; rewrite nnf_rk_subst; lia
        | apply (tait_depth_mono (S k) da); [exact Hda | lia]
        | apply (tait_depth_mono (S k) d2); [exact Hneg_t | lia] ].
    + assert (HwEx : wf_nnf G (NExists sigma A)) by (eapply Forall_forall; eauto).
      destruct HwEx as [_ [_ [_ [_ HwA]]]].
      destruct (tait_wf _ _ _ _ Hfa) as [_ [_ HwfFa]]; inversion HwfFa as [|? ? HwF0 _]; subst.
      assert (HwfE : Forall (wf_nnf G) (nnf_subst0 t A :: Gamma'))
        by (constructor; [eapply wf_nnf_subst0; eauto | exact Hwf']).
      assert (HfaE : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: nnf_subst0 t A :: Gamma'))
        by (apply (tait_subseq (S k) d2 _ _ Hfa); [constructor; [exact HwF0 | exact HwfE] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
      destruct (IHtait_prv d2 s0 A0 (nnf_subst0 t A :: Gamma') HrkA HwfE HfaE
                  (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                           | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [d0 Hd0].
      exists (S d0); apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
  - destruct (tait_wf _ _ _ _ Hfa) as [_ [_ HwfFa]]; inversion HwfFa as [|? ? HwF0 _]; subst.
    assert (HfaC : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: C :: Gamma'))
      by (apply (tait_subseq (S k) d2 _ _ Hfa); [constructor; [exact HwF0 | constructor; auto] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    assert (HfaNC : tait_prv (S k) d2 G (NForall s0 (nnf_neg A0) :: nnf_neg C :: Gamma'))
      by (apply (tait_subseq (S k) d2 _ _ Hfa); [constructor; [exact HwF0 | constructor; [apply wf_nnf_neg; auto | exact Hwf']] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
    destruct (IHtait_prv1 d2 s0 A0 (C :: Gamma') HrkA (Forall_cons _ H0 Hwf') HfaC
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [da Hda].
    destruct (IHtait_prv2 d2 s0 A0 (nnf_neg C :: Gamma') HrkA (Forall_cons _ (wf_nnf_neg C G H0) Hwf') HfaNC
                (fun X HX => match HX with or_introl E => or_intror (or_introl E)
                                         | or_intror HX' => match Hincl X HX' with or_introl E => or_introl E | or_intror HY => or_intror (or_intror HY) end end)) as [db Hdb].
    exists (S (Nat.max da db)); apply T_Cut with (C := C); auto;
      [apply (tait_depth_mono (S k) da); [exact Hda | lia] | apply (tait_depth_mono (S k) db); [exact Hdb | lia]].
Qed.

(** Eliminate a single cut on [C] with [nnf_rk C <= rk] inside [tait_prv rk]. *)
Lemma tait_cut_reduce_one : forall rk C d1 d2 G Gamma,
  Forall (wf_nnf G) Gamma ->
  wf_nnf G C ->
  nnf_rk C <= rk ->
  tait_prv rk d1 G (C :: Gamma) ->
  tait_prv rk d2 G (nnf_neg C :: Gamma) ->
  exists d, tait_prv rk d G Gamma.
Proof.
  intros rk C d1 d2 G Gamma HwfG HwC Hrk H1 H2.
  destruct (Nat.lt_ge_cases (nnf_rk C) rk) as [Hlt | Hge].
  - exists (S (Nat.max d1 d2)).
    apply T_Cut with (C := C); auto;
      [apply (tait_depth_mono rk d1); [exact H1 | lia] | apply (tait_depth_mono rk d2); [exact H2 | lia]].
  - assert (Heq_rk : nnf_rk C = rk) by lia; subst rk.
    destruct C as [| | s u1 u2 | s u1 u2 | A B | A B | s A | s A]; simpl in *.
    + exists d2; apply (tait_inv_bot 0 d2 G (NBot :: Gamma) H2 Gamma HwfG).
      intros X [<- | HX]; [left; reflexivity | right; exact HX].
    + exists d1; apply (tait_inv_bot 0 d1 G (NBot :: Gamma) H1 Gamma HwfG).
      intros X [<- | HX]; [left; reflexivity | right; exact HX].
    + exact (tait_cut_lit 0 d1 d2 G s u1 u2 Gamma H1 H2).
    + exact (tait_cut_lit 0 d2 d1 G s u1 u2 Gamma H2 H1).
    + destruct HwC as [HwA HwB].
      destruct (tait_inv_and _ d1 G A B Gamma H1) as [H1A H1B].
      pose proof (tait_inv_or _ d2 G (nnf_neg A) (nnf_neg B) Gamma H2) as H2AB.
      set (k := Nat.max (nnf_rk A) (nnf_rk B)).
      assert (HB_wk : tait_prv (S k) d1 G (B :: nnf_neg B :: Gamma))
        by (apply (tait_subseq (S k) d1 _ _ H1B); [constructor; [exact HwB | constructor; [apply wf_nnf_neg; exact HwB | exact HwfG]] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
      assert (HA_wk : tait_prv (S k) d1 G (A :: nnf_neg B :: Gamma))
        by (apply (tait_subseq (S k) d1 _ _ H1A); [constructor; [exact HwA | constructor; [apply wf_nnf_neg; exact HwB | exact HwfG]] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
      set (dm := Nat.max d1 d2).
      assert (HCutA : tait_prv (S k) (S dm) G (nnf_neg B :: Gamma)).
      { apply T_Cut with (C := A);
          [ constructor; [apply wf_nnf_neg; exact HwB | exact HwfG]
          | exact HwA | unfold k; lia
          | apply (tait_depth_mono (S k) d1); [exact HA_wk | unfold dm; lia]
          | apply (tait_depth_mono (S k) d2); [exact H2AB | unfold dm; lia] ]. }
      exists (S (S dm)); apply T_Cut with (C := B);
        [ exact HwfG | exact HwB | unfold k; lia
        | apply (tait_depth_mono (S k) d1); [exact H1B | unfold dm; lia]
        | exact HCutA ].
    + destruct HwC as [HwA HwB].
      pose proof (tait_inv_or _ d1 G A B Gamma H1) as H1AB.
      destruct (tait_inv_and _ d2 G (nnf_neg A) (nnf_neg B) Gamma H2) as [H2A H2B].
      set (k := Nat.max (nnf_rk A) (nnf_rk B)).
      assert (H2A_wk : tait_prv (S k) d2 G (nnf_neg A :: B :: Gamma))
        by (apply (tait_subseq (S k) d2 _ _ H2A); [constructor; [apply wf_nnf_neg; exact HwA | constructor; [exact HwB | exact HwfG]] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]]).
      set (dm := Nat.max d1 d2).
      assert (HCutA : tait_prv (S k) (S dm) G (B :: Gamma)).
      { apply T_Cut with (C := A);
          [ constructor; [exact HwB | exact HwfG]
          | exact HwA | unfold k; lia
          | apply (tait_depth_mono (S k) d1); [exact H1AB | unfold dm; lia]
          | apply (tait_depth_mono (S k) d2); [exact H2A_wk | unfold dm; lia] ]. }
      exists (S (S dm)); apply T_Cut with (C := B);
        [ exact HwfG | exact HwB | unfold k; lia
        | exact HCutA
        | apply (tait_depth_mono (S k) d2); [exact H2B | unfold dm; lia] ].
    + (* NForall s A vs NExists s (nnf_neg A) *)
      assert (H1' : tait_prv (S (nnf_rk A)) d1 G (NForall s (nnf_neg (nnf_neg A)) :: Gamma))
        by (rewrite nnf_neg_invol; exact H1).
      apply (tait_cut_exists_gen (nnf_rk A) d2 G (NExists s (nnf_neg A) :: Gamma) H2
               d1 s (nnf_neg A) Gamma (ltac:(rewrite nnf_rk_neg; lia)) HwfG H1').
      intros X [<- | HX]; [left; reflexivity | right; exact HX].
    + (* NExists s A vs NForall s (nnf_neg A) *)
      apply (tait_cut_exists_gen (nnf_rk A) d1 G (NExists s A :: Gamma) H1
               d2 s A Gamma (Nat.le_refl _) HwfG H2).
      intros X [<- | HX]; [left; reflexivity | right; exact HX].
Qed.

Lemma tait_elim_rk_step : forall rk d G Gamma,
  tait_prv (S rk) d G Gamma ->
  exists d0, tait_prv rk d0 G Gamma.
Proof.
  intros rk d G Gamma H; induction H.
  - exists 0; apply T_LitAx; auto.
  - exists 0; apply T_Top; auto.
  - destruct IHtait_prv as [d0 Hd0]; exists (S d0); apply T_Or with (A := A) (B := B); auto.
  - destruct IHtait_prv1 as [d1 Hd1], IHtait_prv2 as [d2 Hd2].
    exists (S (Nat.max d1 d2)); apply T_And with (A := A) (B := B); auto;
      [apply (tait_depth_mono rk d1); [exact Hd1 | lia] | apply (tait_depth_mono rk d2); [exact Hd2 | lia]].
  - destruct IHtait_prv as [d0 Hd0]; exists (S d0); apply T_Forall with (sigma := sigma) (A := A); auto.
  - destruct IHtait_prv as [d0 Hd0]; exists (S d0); apply T_Exists with (sigma := sigma) (A := A) (t := t); auto.
  - destruct IHtait_prv1 as [d1 Hd1], IHtait_prv2 as [d2 Hd2].
    apply (tait_cut_reduce_one rk C d1 d2 G Gamma H H0 ltac:(lia) Hd1 Hd2).
Qed.

Theorem tait_cut_elim : forall rk d G Gamma,
  tait_prv rk d G Gamma ->
  exists d0, tait_prv 0 d0 G Gamma.
Proof.
  induction rk as [|rk' IH]; intros d G Gamma H.
  - exists d; exact H.
  - destruct (tait_elim_rk_step rk' d G Gamma H) as [d1 Hd1].
    exact (IH d1 G Gamma Hd1).
Qed.

(* ========================================================================= *)
(** ** Part 3b: Embedding [\mu\mathsf{PV}] in Tait, Herbrand Extraction, and Theorem 5.3(b) *)
(* ========================================================================= *)

Fixpoint fm_to_nnf (psi : fm) : nnf :=
  match psi with
  | FmBot => NBot
  | FmTop => NTop
  | FmEq s t1 t2 => NLitPos s t1 t2
  | FmSub s tau t1 t2 =>
      if is_closed s && is_closed tau
      then NLitPos TyTwo (sub_tm s tau t1 t2) TmTrue
      else NBot
  | FmAnd a b => NAnd (fm_to_nnf a) (fm_to_nnf b)
  | FmOr a b => NOr (fm_to_nnf a) (fm_to_nnf b)
  | FmImp a b => NOr (nnf_neg (fm_to_nnf a)) (fm_to_nnf b)
  | FmForall s a => NForall s (fm_to_nnf a)
  | FmExists s a => NExists s (fm_to_nnf a)
  end.

Definition tr_nnf (psi : fm) : nnf :=
  fm_to_nnf (elim_empty_fm psi).

Lemma fm_to_nnf_ren : forall psi xi,
  fm_to_nnf (fm_ren xi psi) = nnf_ren xi (fm_to_nnf psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intro xi.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (fm_to_nnf (FmSub s tau (tm_ren xi t1) (tm_ren xi t2)) =
            nnf_ren xi (if is_closed s && is_closed tau then NLitPos TyTwo (sub_tm s tau t1 t2) TmTrue else NBot)).
    simpl fm_to_nnf.
    destruct (is_closed s) eqn:Hs; [destruct (is_closed tau) eqn:Ht |]; simpl; try reflexivity.
    change (NLitPos TyTwo (sub_tm s tau (tm_ren xi t1) (tm_ren xi t2)) TmTrue =
            NLitPos TyTwo (tm_ren xi (sub_tm s tau t1 t2)) TmTrue).
    rewrite (tm_ren_sub_tm s tau xi t1 t2 Hs Ht); reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb, nnf_neg_ren; reflexivity.
  - simpl; rewrite IHa; reflexivity.
  - simpl; rewrite IHa; reflexivity.
Qed.

Lemma fm_to_nnf_subst : forall psi sub,
  fm_to_nnf (fm_subst sub psi) = nnf_subst sub (fm_to_nnf psi).
Proof.
  induction psi as [| | s t1 t2 | s tau t1 t2 | a IHa b IHb | a IHa b IHb | a IHa b IHb | s a IHa | s a IHa];
    intro sub.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (fm_to_nnf (FmSub s tau (tm_subst sub t1) (tm_subst sub t2)) =
            nnf_subst sub (if is_closed s && is_closed tau then NLitPos TyTwo (sub_tm s tau t1 t2) TmTrue else NBot)).
    simpl fm_to_nnf.
    destruct (is_closed s) eqn:Hs; [destruct (is_closed tau) eqn:Ht |]; simpl; try reflexivity.
    change (NLitPos TyTwo (sub_tm s tau (tm_subst sub t1) (tm_subst sub t2)) TmTrue =
            NLitPos TyTwo (tm_subst sub (sub_tm s tau t1 t2)) TmTrue).
    rewrite (tm_subst_sub_tm s tau sub t1 t2 Hs Ht); reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb; reflexivity.
  - simpl; rewrite IHa, IHb, nnf_neg_subst; reflexivity.
  - simpl; rewrite IHa; reflexivity.
  - simpl; rewrite IHa; reflexivity.
Qed.

Lemma tr_nnf_ren : forall psi xi,
  tr_nnf (fm_ren xi psi) = nnf_ren xi (tr_nnf psi).
Proof.
  intros psi xi; unfold tr_nnf; rewrite elim_empty_fm_ren, fm_to_nnf_ren; reflexivity.
Qed.

Lemma tr_nnf_subst : forall psi sub,
  tr_nnf (fm_subst sub psi) = nnf_subst sub (tr_nnf psi).
Proof.
  intros psi sub; unfold tr_nnf; rewrite elim_empty_fm_subst, fm_to_nnf_subst; reflexivity.
Qed.

Lemma tr_nnf_subst0 : forall t psi,
  tr_nnf (fm_subst0 t psi) = nnf_subst0 t (tr_nnf psi).
Proof.
  intros t psi; apply tr_nnf_subst.
Qed.

Lemma wf_nnf_tr_nnf : forall G psi,
  wf_fm G psi ->
  forallb is_inhabited G = true ->
  wf_nnf G (tr_nnf psi).
Proof.
  intros G psi Hwf; induction Hwf; intro Hinh; unfold tr_nnf in *.
  - simpl; split; auto.
  - simpl; split; auto.
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    pose proof (has_type_closed _ _ _ H) as Hcs.
    pose proof (inhabited_ctx_no_empty_term G s sigma Hctx Hinh H) as His.
    simpl; repeat split; auto.
  - pose proof (has_type_wf_ctx _ _ _ H) as Hctx.
    pose proof (has_type_closed _ _ _ H) as Hcs.
    pose proof (has_type_closed _ _ _ H0) as Hct.
    simpl elim_empty_fm; rewrite Hcs, Hct; simpl.
    repeat split; auto; [apply has_type_sub_tm; auto | apply has_type_True; exact Hctx].
  - simpl; split; auto.
  - simpl; split; auto.
  - simpl; split; [apply wf_nnf_neg; auto | auto].
  - pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx1.
    unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ Hctx].
    simpl elim_empty_fm; destruct (is_inhabited sigma) eqn:His; simpl.
    + repeat split; auto.
      apply IHHwf; simpl; rewrite His, Hinh; reflexivity.
    + split; auto.
  - pose proof (wf_fm_wf_ctx _ _ Hwf) as Hctx1.
    unfold wf_ctx in Hctx1; simpl in Hctx1; apply andb_true_iff in Hctx1 as [_ Hctx].
    simpl elim_empty_fm; destruct (is_inhabited sigma) eqn:His; simpl.
    + repeat split; auto.
      apply IHHwf; simpl; rewrite His, Hinh; reflexivity.
    + split; auto.
Qed.

(** *** Syntactic Size of NNF Formulas, Cut-Free Identity, and Equality Replacement *)

Fixpoint nnf_sz (A : nnf) : nat :=
  match A with
  | NTop | NBot | NLitPos _ _ _ | NLitNeg _ _ _ => 1
  | NAnd A1 A2 | NOr A1 A2 => 1 + nnf_sz A1 + nnf_sz A2
  | NForall _ A1 | NExists _ A1 => 1 + nnf_sz A1
  end.

Lemma nnf_sz_ren : forall A xi, nnf_sz (nnf_ren xi A) = nnf_sz A.
Proof.
  induction A; intro xi; simpl; auto.
Qed.

Lemma wf_nnf_ctx_inh : forall G A,
  wf_nnf G A -> wf_ctx G = true /\ forallb is_inhabited G = true.
Proof.
  intros G A; revert G; induction A; intros G Hw; simpl in Hw;
    try solve [exact Hw];
    try solve [destruct Hw as [Hc [Hi _]]; split; auto];
    try solve [destruct Hw as [H1 _]; exact (IHA1 G H1)].
Qed.

Lemma tait_id : forall A G Gamma,
  wf_nnf G A ->
  Forall (wf_nnf G) Gamma ->
  exists d, tait_prv 0 d G (A :: nnf_neg A :: Gamma).
Proof.
  induction A as [| | s t1 t2 | s t1 t2 | A1 IHA1 A2 IHA2 | A1 IHA1 A2 IHA2 | s A1 IHA1 | s A1 IHA1];
    intros G Gamma HwA HwfG.
  - destruct (wf_nnf_ctx_inh G NTop HwA) as [Hc Hi].
    exists 0; apply T_Top; [exact Hc | exact Hi | repeat constructor; auto; apply wf_nnf_neg; auto | left; reflexivity].
  - destruct (wf_nnf_ctx_inh G NBot HwA) as [Hc Hi].
    exists 0; apply T_Top; [exact Hc | exact Hi | repeat constructor; auto; apply wf_nnf_neg; auto | right; left; reflexivity].
  - destruct HwA as [Hc [Hi [Hs [His [Ht1 Ht2]]]]].
    assert (HwfAll : Forall (wf_nnf G) (NLitPos s t1 t2 :: NLitNeg s t1 t2 :: Gamma))
      by (constructor; [simpl; repeat split; auto | constructor; [simpl; repeat split; auto | exact HwfG]]).
    exists 0; apply T_LitAx; [exact Hc | exact Hi | exact HwfAll |].
    simpl; pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
    assert (HwEq : wf_fm G (FmEq s t1 t2)) by (apply WF_Eq; auto).
    pose proof (thm_5_2_lem_Delta0 (FmEq s t1 t2) G (D0_Eq s t1 t2) HwEq) as Hlem.
    apply ipv_to_prv.
    eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hlem] | |].
    + apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEq | exact HwL] |].
      apply ND_Hyp; [exact Hc | constructor; [exact HwEq | constructor] | left; reflexivity].
    + apply ND_OrI2; [exact HwEq | apply ND_OrI1; [exact HwL |]].
      apply ND_Hyp; [exact Hc | constructor; [apply wf_fm_Not; exact HwEq | constructor] | left; reflexivity].
  - destruct HwA as [Hc [Hi [Hs [His [Ht1 Ht2]]]]].
    assert (HwfAll : Forall (wf_nnf G) (NLitNeg s t1 t2 :: NLitPos s t1 t2 :: Gamma))
      by (constructor; [simpl; repeat split; auto | constructor; [simpl; repeat split; auto | exact HwfG]]).
    exists 0; apply T_LitAx; [exact Hc | exact Hi | exact HwfAll |].
    simpl; pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
    assert (HwEq : wf_fm G (FmEq s t1 t2)) by (apply WF_Eq; auto).
    pose proof (thm_5_2_lem_Delta0 (FmEq s t1 t2) G (D0_Eq s t1 t2) HwEq) as Hlem.
    apply ipv_to_prv.
    eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hlem] | |].
    + apply ND_OrI2; [apply wf_fm_Not; exact HwEq | apply ND_OrI1; [exact HwL |]].
      apply ND_Hyp; [exact Hc | constructor; [exact HwEq | constructor] | left; reflexivity].
    + apply ND_OrI1; [apply WF_Or; [exact HwEq | exact HwL] |].
      apply ND_Hyp; [exact Hc | constructor; [apply wf_fm_Not; exact HwEq | constructor] | left; reflexivity].
  - destruct HwA as [Hw1 Hw2].
    set (G0 := NAnd A1 A2 :: NOr (nnf_neg A1) (nnf_neg A2) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [split; auto | constructor; [split; apply wf_nnf_neg; auto | exact HwfG]]).
    destruct (IHA1 G (nnf_neg A2 :: G0) Hw1 (Forall_cons _ (wf_nnf_neg _ _ Hw2) Hwf0)) as [d1 Hd1].
    destruct (IHA2 G (nnf_neg A1 :: G0) Hw2 (Forall_cons _ (wf_nnf_neg _ _ Hw1) Hwf0)) as [d2 Hd2].
    set (dm := Nat.max d1 d2).
    exists (S (S dm)).
    apply T_Or with (A := nnf_neg A1) (B := nnf_neg A2); [exact Hwf0 | right; left; reflexivity |].
    apply T_And with (A := A1) (B := A2);
      [ constructor; [apply wf_nnf_neg; auto | constructor; [apply wf_nnf_neg; auto | exact Hwf0]]
      | right; right; left; reflexivity | |].
    + apply (tait_depth_mono 0 d1 _ _ (tait_subseq 0 d1 _ _ Hd1 _
               (Forall_cons _ Hw1 (Forall_cons _ (wf_nnf_neg _ _ Hw1) (Forall_cons _ (wf_nnf_neg _ _ Hw2) Hwf0)))
               (fun X HX => match HX with
                            | or_introl E => or_introl E
                            | or_intror (or_introl E) => or_intror (or_introl E)
                            | or_intror (or_intror (or_introl E)) => or_intror (or_intror (or_introl E))
                            | or_intror (or_intror (or_intror HY)) => or_intror (or_intror (or_intror HY))
                            end)) dm ltac:(unfold dm; lia)).
    + apply (tait_depth_mono 0 d2 _ _ (tait_subseq 0 d2 _ _ Hd2 _
               (Forall_cons _ Hw2 (Forall_cons _ (wf_nnf_neg _ _ Hw1) (Forall_cons _ (wf_nnf_neg _ _ Hw2) Hwf0)))
               (fun X HX => match HX with
                            | or_introl E => or_introl E
                            | or_intror (or_introl E) => or_intror (or_intror (or_introl E))
                            | or_intror (or_intror (or_introl E)) => or_intror (or_introl E)
                            | or_intror (or_intror (or_intror HY)) => or_intror (or_intror (or_intror HY))
                            end)) dm ltac:(unfold dm; lia)).
  - destruct HwA as [Hw1 Hw2].
    set (G0 := NOr A1 A2 :: NAnd (nnf_neg A1) (nnf_neg A2) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [split; auto | constructor; [split; apply wf_nnf_neg; auto | exact HwfG]]).
    destruct (IHA1 G (A2 :: G0) Hw1 (Forall_cons _ Hw2 Hwf0)) as [d1 Hd1].
    destruct (IHA2 G (A1 :: G0) Hw2 (Forall_cons _ Hw1 Hwf0)) as [d2 Hd2].
    set (dm := Nat.max d1 d2).
    exists (S (S dm)).
    apply T_Or with (A := A1) (B := A2); [exact Hwf0 | left; reflexivity |].
    apply T_And with (A := nnf_neg A1) (B := nnf_neg A2);
      [ constructor; [exact Hw1 | constructor; [exact Hw2 | exact Hwf0]]
      | right; right; right; left; reflexivity | |].
    + apply (tait_depth_mono 0 d1 _ _ (tait_subseq 0 d1 _ _ Hd1 _
               (Forall_cons _ (wf_nnf_neg _ _ Hw1) (Forall_cons _ Hw1 (Forall_cons _ Hw2 Hwf0)))
               (fun X HX => match HX with
                            | or_introl E => or_intror (or_introl E)
                            | or_intror (or_introl E) => or_introl E
                            | or_intror (or_intror (or_introl E)) => or_intror (or_intror (or_introl E))
                            | or_intror (or_intror (or_intror HY)) => or_intror (or_intror (or_intror HY))
                            end)) dm ltac:(unfold dm; lia)).
    + apply (tait_depth_mono 0 d2 _ _ (tait_subseq 0 d2 _ _ Hd2 _
               (Forall_cons _ (wf_nnf_neg _ _ Hw2) (Forall_cons _ Hw1 (Forall_cons _ Hw2 Hwf0)))
               (fun X HX => match HX with
                            | or_introl E => or_intror (or_intror (or_introl E))
                            | or_intror (or_introl E) => or_introl E
                            | or_intror (or_intror (or_introl E)) => or_intror (or_introl E)
                            | or_intror (or_intror (or_intror HY)) => or_intror (or_intror (or_intror HY))
                            end)) dm ltac:(unfold dm; lia)).
  - destruct HwA as [Hc [Hi [Hs [His Hw1]]]].
    set (G0 := NForall s A1 :: NExists s (nnf_neg A1) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto | constructor; [simpl; repeat split; auto; apply wf_nnf_neg; auto | exact HwfG]]).
    assert (Hwf1 : Forall (wf_nnf (s :: G)) (map (nnf_ren S) G0))
      by (apply Forall_wf_nnf_map_ren_S; auto).
    destruct (IHA1 (s :: G) (map (nnf_ren S) G0) Hw1 Hwf1) as [d1 Hd1].
    exists (S (S d1)).
    apply T_Forall with (sigma := s) (A := A1); [exact Hwf0 | exact Hs | exact His | left; reflexivity |].
    apply T_Exists with (sigma := s) (A := nnf_ren (up_ren S) (nnf_neg A1)) (t := TmVar 0);
      [ constructor; [exact Hw1 | exact Hwf1]
      | right; right; left; reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] |].
    assert (Hsub0_eq : nnf_subst0 (TmVar 0) (nnf_ren (up_ren S) (nnf_neg A1)) = nnf_neg A1).
    { unfold nnf_subst0; rewrite nnf_ren_as_subst, nnf_subst_comp.
      transitivity (nnf_subst TmVar (nnf_neg A1)); [apply nnf_subst_ext; intros [|k]; reflexivity | apply nnf_subst_id]. }
    rewrite Hsub0_eq.
    apply (tait_subseq 0 d1 _ _ Hd1 _
             (Forall_cons _ (wf_nnf_neg _ _ Hw1) (Forall_cons _ Hw1 Hwf1))).
    intros X [<- | [<- | HX]]; [right; left; reflexivity | left; reflexivity | right; right; exact HX].
  - destruct HwA as [Hc [Hi [Hs [His Hw1]]]].
    set (G0 := NExists s A1 :: NForall s (nnf_neg A1) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto | constructor; [simpl; repeat split; auto; apply wf_nnf_neg; auto | exact HwfG]]).
    assert (Hwf1 : Forall (wf_nnf (s :: G)) (map (nnf_ren S) G0))
      by (apply Forall_wf_nnf_map_ren_S; auto).
    destruct (IHA1 (s :: G) (map (nnf_ren S) G0) Hw1 Hwf1) as [d1 Hd1].
    exists (S (S d1)).
    apply T_Forall with (sigma := s) (A := nnf_neg A1); [exact Hwf0 | exact Hs | exact His | right; left; reflexivity |].
    apply T_Exists with (sigma := s) (A := nnf_ren (up_ren S) A1) (t := TmVar 0);
      [ constructor; [apply wf_nnf_neg; exact Hw1 | exact Hwf1]
      | right; left; reflexivity
      | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] |].
    assert (Hsub0_eq : nnf_subst0 (TmVar 0) (nnf_ren (up_ren S) A1) = A1).
    { unfold nnf_subst0; rewrite nnf_ren_as_subst, nnf_subst_comp.
      transitivity (nnf_subst TmVar A1); [apply nnf_subst_ext; intros [|k]; reflexivity | apply nnf_subst_id]. }
    rewrite Hsub0_eq.
    apply (tait_subseq 0 d1 _ _ Hd1 _
             (Forall_cons _ Hw1 (Forall_cons _ (wf_nnf_neg _ _ Hw1) Hwf1))).
    intros X [<- | [<- | HX]]; [left; reflexivity | right; left; reflexivity | right; right; exact HX].
Qed.

Local Definition swap01_ren (k : nat) : nat :=
  match k with
  | 0 => 1
  | 1 => 0
  | S (S k') => S (S k')
  end.

Lemma tait_eq_repl_sz : forall n A G sigma s t Gamma,
  nnf_sz A <= n ->
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s sigma ->
  has_type G t sigma ->
  wf_nnf (sigma :: G) A ->
  Forall (wf_nnf G) Gamma ->
  exists d, tait_prv 0 d G (NLitNeg sigma s t :: nnf_neg (nnf_subst0 s A) :: nnf_subst0 t A :: Gamma).
Proof.
  induction n as [|n' IHn]; intros A G sigma s t Gamma Hsz Hcs His Hs Ht HwA HwfG.
  - destruct A; simpl in Hsz; lia.
  - pose proof (has_type_wf_ctx _ _ _ Hs) as Hc.
    destruct (wf_nnf_ctx_inh (sigma :: G) A HwA) as [_ Hi1].
    simpl in Hi1; apply andb_true_iff in Hi1 as [_ Hi].
    assert (HwLit : wf_nnf G (NLitNeg sigma s t)) by (simpl; repeat split; auto).
    assert (HwAs : wf_nnf G (nnf_neg (nnf_subst0 s A))) by (apply wf_nnf_neg; eapply wf_nnf_subst0; eauto).
    assert (HwAt : wf_nnf G (nnf_subst0 t A)) by (eapply wf_nnf_subst0; eauto).
    assert (HwfBase : Forall (wf_nnf G) (NLitNeg sigma s t :: nnf_neg (nnf_subst0 s A) :: nnf_subst0 t A :: Gamma))
      by (constructor; [exact HwLit | constructor; [exact HwAs | constructor; [exact HwAt | exact HwfG]]]).
    destruct A as [| | r u1 u2 | r u1 u2 | A1 A2 | A1 A2 | r A1 | r A1].
    + exists 0; apply T_Top; [exact Hc | exact Hi | exact HwfBase | right; right; left; reflexivity].
    + exists 0; apply T_Top; [exact Hc | exact Hi | exact HwfBase | right; left; reflexivity].
    + simpl in HwA; destruct HwA as [_ [_ [Hr [Hir [Hu1 Hu2]]]]].
      exists 0; apply T_LitAx; [exact Hc | exact Hi | exact HwfBase |].
      unfold nnf_subst0; simpl.
      pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
      assert (HwEst : wf_fm G (FmEq sigma s t)) by (apply WF_Eq; auto).
      assert (Hu1s : has_type G (tm_subst0 s u1) r) by (eapply has_type_subst0; eauto).
      assert (Hu2s : has_type G (tm_subst0 s u2) r) by (eapply has_type_subst0; eauto).
      assert (Hu1t : has_type G (tm_subst0 t u1) r) by (eapply has_type_subst0; eauto).
      assert (Hu2t : has_type G (tm_subst0 t u2) r) by (eapply has_type_subst0; eauto).
      assert (HwEs : wf_fm G (FmEq r (tm_subst0 s u1) (tm_subst0 s u2))) by (apply WF_Eq; auto).
      assert (HwEt : wf_fm G (FmEq r (tm_subst0 t u1) (tm_subst0 t u2))) by (apply WF_Eq; auto).
      pose proof (thm_5_2_lem_Delta0 _ G (D0_Eq sigma s t) HwEst) as Hlem1.
      pose proof (thm_5_2_lem_Delta0 _ G (D0_Eq r (tm_subst0 s u1) (tm_subst0 s u2)) HwEs) as Hlem2.
      pose proof (H_EqRepl Intuitionistic (muPV_axiom Intuitionistic) G sigma s t (FmEq r u1 u2) Hs Ht (WF_Eq _ r u1 u2 Hu1 Hu2)) as Hrepl.
      change (fm_subst0 s (FmEq r u1 u2)) with (FmEq r (tm_subst0 s u1) (tm_subst0 s u2)) in Hrepl.
      change (fm_subst0 t (FmEq r u1 u2)) with (FmEq r (tm_subst0 t u1) (tm_subst0 t u2)) in Hrepl.
      apply ipv_to_prv.
      eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hlem1] | |].
      * set (D1 := [FmEq sigma s t]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwEst | constructor]).
        eapply ND_OrE; [apply prv_to_ipv; [exact HD1 | exact Hlem2] | |].
        -- set (D2 := FmEq r (tm_subst0 s u1) (tm_subst0 s u2) :: D1).
           assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
           apply ND_OrI2; [apply wf_fm_Not; exact HwEst | apply ND_OrI2; [apply wf_fm_Not; exact HwEs | apply ND_OrI1; [exact HwL |]]].
           eapply ND_ImpE;
             [ eapply ND_ImpE; [apply prv_to_ipv; [exact HD2 | exact Hrepl] | apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity]]
             | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity] ].
        -- set (D2 := FmNot (FmEq r (tm_subst0 s u1) (tm_subst0 s u2)) :: D1).
           assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
           apply ND_OrI2; [apply wf_fm_Not; exact HwEst | apply ND_OrI1; [apply WF_Or; [exact HwEt | exact HwL] |]].
           apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity].
      * set (D1 := [FmNot (FmEq sigma s t)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | constructor]).
        apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEs | apply WF_Or; [exact HwEt | exact HwL]] |].
        apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity].
    + simpl in HwA; destruct HwA as [_ [_ [Hr [Hir [Hu1 Hu2]]]]].
      exists 0; apply T_LitAx; [exact Hc | exact Hi | exact HwfBase |].
      unfold nnf_subst0; simpl.
      pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
      assert (HwEst : wf_fm G (FmEq sigma s t)) by (apply WF_Eq; auto).
      assert (Hu1s : has_type G (tm_subst0 s u1) r) by (eapply has_type_subst0; eauto).
      assert (Hu2s : has_type G (tm_subst0 s u2) r) by (eapply has_type_subst0; eauto).
      assert (Hu1t : has_type G (tm_subst0 t u1) r) by (eapply has_type_subst0; eauto).
      assert (Hu2t : has_type G (tm_subst0 t u2) r) by (eapply has_type_subst0; eauto).
      assert (HwEs : wf_fm G (FmEq r (tm_subst0 s u1) (tm_subst0 s u2))) by (apply WF_Eq; auto).
      assert (HwEt : wf_fm G (FmEq r (tm_subst0 t u1) (tm_subst0 t u2))) by (apply WF_Eq; auto).
      pose proof (thm_5_2_lem_Delta0 _ G (D0_Eq sigma s t) HwEst) as Hlem1.
      pose proof (thm_5_2_lem_Delta0 _ G (D0_Eq r (tm_subst0 t u1) (tm_subst0 t u2)) HwEt) as Hlem2.
      pose proof (H_EqRepl Intuitionistic (muPV_axiom Intuitionistic) G sigma t s (FmEq r u1 u2) Ht Hs (WF_Eq _ r u1 u2 Hu1 Hu2)) as Hrepl.
      change (fm_subst0 s (FmEq r u1 u2)) with (FmEq r (tm_subst0 s u1) (tm_subst0 s u2)) in Hrepl.
      change (fm_subst0 t (FmEq r u1 u2)) with (FmEq r (tm_subst0 t u1) (tm_subst0 t u2)) in Hrepl.
      apply ipv_to_prv.
      eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hlem1] | |].
      * set (D1 := [FmEq sigma s t]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwEst | constructor]).
        eapply ND_OrE; [apply prv_to_ipv; [exact HD1 | exact Hlem2] | |].
        -- set (D2 := FmEq r (tm_subst0 t u1) (tm_subst0 t u2) :: D1).
           assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
           apply ND_OrI2; [apply wf_fm_Not; exact HwEst | apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEt | exact HwL] |]].
           assert (Hts : muIPV_nd G D2 (FmEq sigma t s))
             by (apply ipv_eq_sym, ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity]).
           eapply ND_ImpE;
             [ eapply ND_ImpE; [apply prv_to_ipv; [exact HD2 | exact Hrepl] | exact Hts]
             | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity] ].
        -- set (D2 := FmNot (FmEq r (tm_subst0 t u1) (tm_subst0 t u2)) :: D1).
           assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
           apply ND_OrI2; [apply wf_fm_Not; exact HwEst | apply ND_OrI2; [exact HwEs | apply ND_OrI1; [exact HwL |]]].
           apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity].
      * set (D1 := [FmNot (FmEq sigma s t)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | constructor]).
        apply ND_OrI1; [apply WF_Or; [exact HwEs | apply WF_Or; [apply wf_fm_Not; exact HwEt | exact HwL]] |].
        apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity].
    + (* NAnd A1 A2 *)
      simpl in HwA, Hsz; destruct HwA as [Hw1 Hw2].
      set (G0 := NLitNeg sigma s t :: NOr (nnf_neg (nnf_subst0 s A1)) (nnf_neg (nnf_subst0 s A2)) :: NAnd (nnf_subst0 t A1) (nnf_subst0 t A2) :: Gamma).
      assert (Hwf0 : Forall (wf_nnf G) G0) by exact HwfBase.
      assert (Hw1s : wf_nnf G (nnf_neg (nnf_subst0 s A1))) by (apply wf_nnf_neg; eapply wf_nnf_subst0; eauto).
      assert (Hw2s : wf_nnf G (nnf_neg (nnf_subst0 s A2))) by (apply wf_nnf_neg; eapply wf_nnf_subst0; eauto).
      assert (Hw1t : wf_nnf G (nnf_subst0 t A1)) by (eapply wf_nnf_subst0; eauto).
      assert (Hw2t : wf_nnf G (nnf_subst0 t A2)) by (eapply wf_nnf_subst0; eauto).
      destruct (IHn A1 G sigma s t (nnf_neg (nnf_subst0 s A2) :: G0) ltac:(lia) Hcs His Hs Ht Hw1 (Forall_cons _ Hw2s Hwf0)) as [d1 Hd1].
      destruct (IHn A2 G sigma s t (nnf_neg (nnf_subst0 s A1) :: G0) ltac:(lia) Hcs His Hs Ht Hw2 (Forall_cons _ Hw1s Hwf0)) as [d2 Hd2].
      set (dm := Nat.max d1 d2).
      exists (S (S dm)).
      change (tait_prv 0 (S (S dm)) G G0).
      apply T_Or with (A := nnf_neg (nnf_subst0 s A1)) (B := nnf_neg (nnf_subst0 s A2)); [exact Hwf0 | right; left; reflexivity |].
      apply T_And with (A := nnf_subst0 t A1) (B := nnf_subst0 t A2);
        [ constructor; [exact Hw1s | constructor; [exact Hw2s | exact Hwf0]]
        | right; right; right; right; left; reflexivity | |].
      * apply (tait_depth_mono 0 d1 _ _ (tait_subseq 0 d1 _ _ Hd1 _
                 (Forall_cons _ Hw1t (Forall_cons _ Hw1s (Forall_cons _ Hw2s Hwf0)))
                 (fun X HX => match HX with
                              | or_introl E => or_intror (or_intror (or_intror (or_introl E)))
                              | or_intror (or_introl E) => or_intror (or_introl E)
                              | or_intror (or_intror (or_introl E)) => or_introl E
                              | or_intror (or_intror (or_intror (or_introl E))) => or_intror (or_intror (or_introl E))
                              | or_intror (or_intror (or_intror (or_intror HY))) => or_intror (or_intror (or_intror HY))
                              end)) dm ltac:(unfold dm; lia)).
      * apply (tait_depth_mono 0 d2 _ _ (tait_subseq 0 d2 _ _ Hd2 _
                 (Forall_cons _ Hw2t (Forall_cons _ Hw1s (Forall_cons _ Hw2s Hwf0)))
                 (fun X HX => match HX with
                              | or_introl E => or_intror (or_intror (or_intror (or_introl E)))
                              | or_intror (or_introl E) => or_intror (or_intror (or_introl E))
                              | or_intror (or_intror (or_introl E)) => or_introl E
                              | or_intror (or_intror (or_intror (or_introl E))) => or_intror (or_introl E)
                              | or_intror (or_intror (or_intror (or_intror HY))) => or_intror (or_intror (or_intror HY))
                              end)) dm ltac:(unfold dm; lia)).
    + (* NOr A1 A2 *)
      simpl in HwA, Hsz; destruct HwA as [Hw1 Hw2].
      set (G0 := NLitNeg sigma s t :: NAnd (nnf_neg (nnf_subst0 s A1)) (nnf_neg (nnf_subst0 s A2)) :: NOr (nnf_subst0 t A1) (nnf_subst0 t A2) :: Gamma).
      assert (Hwf0 : Forall (wf_nnf G) G0) by exact HwfBase.
      assert (Hw1s : wf_nnf G (nnf_neg (nnf_subst0 s A1))) by (apply wf_nnf_neg; eapply wf_nnf_subst0; eauto).
      assert (Hw2s : wf_nnf G (nnf_neg (nnf_subst0 s A2))) by (apply wf_nnf_neg; eapply wf_nnf_subst0; eauto).
      assert (Hw1t : wf_nnf G (nnf_subst0 t A1)) by (eapply wf_nnf_subst0; eauto).
      assert (Hw2t : wf_nnf G (nnf_subst0 t A2)) by (eapply wf_nnf_subst0; eauto).
      destruct (IHn A1 G sigma s t (nnf_subst0 t A2 :: G0) ltac:(lia) Hcs His Hs Ht Hw1 (Forall_cons _ Hw2t Hwf0)) as [d1 Hd1].
      destruct (IHn A2 G sigma s t (nnf_subst0 t A1 :: G0) ltac:(lia) Hcs His Hs Ht Hw2 (Forall_cons _ Hw1t Hwf0)) as [d2 Hd2].
      set (dm := Nat.max d1 d2).
      exists (S (S dm)).
      change (tait_prv 0 (S (S dm)) G G0).
      apply T_Or with (A := nnf_subst0 t A1) (B := nnf_subst0 t A2); [exact Hwf0 | right; right; left; reflexivity |].
      apply T_And with (A := nnf_neg (nnf_subst0 s A1)) (B := nnf_neg (nnf_subst0 s A2));
        [ constructor; [exact Hw1t | constructor; [exact Hw2t | exact Hwf0]]
        | right; right; right; left; reflexivity | |].
      * apply (tait_depth_mono 0 d1 _ _ (tait_subseq 0 d1 _ _ Hd1 _
                 (Forall_cons _ Hw1s (Forall_cons _ Hw1t (Forall_cons _ Hw2t Hwf0)))
                 (fun X HX => match HX with
                              | or_introl E => or_intror (or_intror (or_intror (or_introl E)))
                              | or_intror (or_introl E) => or_introl E
                              | or_intror (or_intror (or_introl E)) => or_intror (or_introl E)
                              | or_intror (or_intror (or_intror (or_introl E))) => or_intror (or_intror (or_introl E))
                              | or_intror (or_intror (or_intror (or_intror HY))) => or_intror (or_intror (or_intror HY))
                              end)) dm ltac:(unfold dm; lia)).
      * apply (tait_depth_mono 0 d2 _ _ (tait_subseq 0 d2 _ _ Hd2 _
                 (Forall_cons _ Hw2s (Forall_cons _ Hw1t (Forall_cons _ Hw2t Hwf0)))
                 (fun X HX => match HX with
                              | or_introl E => or_intror (or_intror (or_intror (or_introl E)))
                              | or_intror (or_introl E) => or_introl E
                              | or_intror (or_intror (or_introl E)) => or_intror (or_intror (or_introl E))
                              | or_intror (or_intror (or_intror (or_introl E))) => or_intror (or_introl E)
                              | or_intror (or_intror (or_intror (or_intror HY))) => or_intror (or_intror (or_intror HY))
                              end)) dm ltac:(unfold dm; lia)).
    + (* NForall r A1 *)
      simpl in HwA, Hsz; destruct HwA as [_ [_ [Hr [Hir Hw1]]]].
      set (G0 := NLitNeg sigma s t :: NExists r (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)) ::
                 NForall r (nnf_subst (up_tm (scons t TmVar)) A1) :: Gamma).
      assert (Hwf0 : Forall (wf_nnf G) G0) by exact HwfBase.
      assert (Hwf1 : Forall (wf_nnf (r :: G)) (map (nnf_ren S) G0))
        by (apply Forall_wf_nnf_map_ren_S; auto).
      set (A1_sw := nnf_ren swap01_ren A1).
      assert (Hw_sw : wf_nnf (sigma :: r :: G) A1_sw).
      { apply (wf_nnf_ren A1 (r :: sigma :: G) (sigma :: r :: G) swap01_ren Hw1);
          [ repeat (apply wf_ctx_cons; auto)
          | simpl; rewrite His, Hir, Hi; reflexivity
          | intros [|[|k]] a Hnth; simpl in *; exact Hnth ]. }
      assert (Hsw_eq : forall u, nnf_subst0 (tm_shift u) A1_sw = nnf_subst (up_tm (scons u TmVar)) A1).
      { intro u; unfold nnf_subst0, A1_sw; rewrite nnf_ren_as_subst, nnf_subst_comp.
        apply nnf_subst_ext; intros [|[|k]]; reflexivity. }
      destruct (IHn A1_sw (r :: G) sigma (tm_shift s) (tm_shift t) (map (nnf_ren S) G0)
                  ltac:(unfold A1_sw; rewrite nnf_sz_ren; lia) Hcs His
                  (has_type_weaken _ _ _ _ Hr Hs) (has_type_weaken _ _ _ _ Hr Ht)
                  Hw_sw Hwf1) as [d1 Hd1].
      rewrite !Hsw_eq in Hd1.
      exists (S (S d1)).
      change (tait_prv 0 (S (S d1)) G G0).
      apply T_Forall with (sigma := r) (A := nnf_subst (up_tm (scons t TmVar)) A1);
        [exact Hwf0 | exact Hr | exact Hir | right; right; left; reflexivity |].
      assert (HwAt1 : wf_nnf (r :: G) (nnf_subst (up_tm (scons t TmVar)) A1))
        by (rewrite <- (Hsw_eq t); exact (wf_nnf_subst0 (r :: G) sigma (tm_shift t) A1_sw (has_type_weaken G r t sigma Hr Ht) Hw_sw)).
      assert (HwAs1 : wf_nnf (r :: G) (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)))
        by (rewrite <- (Hsw_eq s); apply wf_nnf_neg; exact (wf_nnf_subst0 (r :: G) sigma (tm_shift s) A1_sw (has_type_weaken G r s sigma Hr Hs) Hw_sw)).
      apply T_Exists with (sigma := r)
                          (A := nnf_ren (up_ren S) (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)))
                          (t := TmVar 0);
        [ constructor; [exact HwAt1 | exact Hwf1]
        | right; right; left; reflexivity
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] |].
      assert (Hsub0_eq : nnf_subst0 (TmVar 0) (nnf_ren (up_ren S) (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1))) =
                         nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)).
      { unfold nnf_subst0; rewrite nnf_ren_as_subst, nnf_subst_comp.
        transitivity (nnf_subst TmVar (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)));
          [apply nnf_subst_ext; intros [|k]; reflexivity | apply nnf_subst_id]. }
      rewrite Hsub0_eq.
      apply (tait_subseq 0 d1 _ _ Hd1 _
               (Forall_cons _ HwAs1 (Forall_cons _ HwAt1 Hwf1))).
      intros X [<- | [<- | [<- | HX]]];
        [ right; right; left; reflexivity
        | left; reflexivity
        | right; left; reflexivity
        | right; right; exact HX ].
    + (* NExists r A1 *)
      simpl in HwA, Hsz; destruct HwA as [_ [_ [Hr [Hir Hw1]]]].
      set (G0 := NLitNeg sigma s t :: NForall r (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)) ::
                 NExists r (nnf_subst (up_tm (scons t TmVar)) A1) :: Gamma).
      assert (Hwf0 : Forall (wf_nnf G) G0) by exact HwfBase.
      assert (Hwf1 : Forall (wf_nnf (r :: G)) (map (nnf_ren S) G0))
        by (apply Forall_wf_nnf_map_ren_S; auto).
      set (A1_sw := nnf_ren swap01_ren A1).
      assert (Hw_sw : wf_nnf (sigma :: r :: G) A1_sw).
      { apply (wf_nnf_ren A1 (r :: sigma :: G) (sigma :: r :: G) swap01_ren Hw1);
          [ repeat (apply wf_ctx_cons; auto)
          | simpl; rewrite His, Hir, Hi; reflexivity
          | intros [|[|k]] a Hnth; simpl in *; exact Hnth ]. }
      assert (Hsw_eq : forall u, nnf_subst0 (tm_shift u) A1_sw = nnf_subst (up_tm (scons u TmVar)) A1).
      { intro u; unfold nnf_subst0, A1_sw; rewrite nnf_ren_as_subst, nnf_subst_comp.
        apply nnf_subst_ext; intros [|[|k]]; reflexivity. }
      destruct (IHn A1_sw (r :: G) sigma (tm_shift s) (tm_shift t) (map (nnf_ren S) G0)
                  ltac:(unfold A1_sw; rewrite nnf_sz_ren; lia) Hcs His
                  (has_type_weaken _ _ _ _ Hr Hs) (has_type_weaken _ _ _ _ Hr Ht)
                  Hw_sw Hwf1) as [d1 Hd1].
      rewrite !Hsw_eq in Hd1.
      exists (S (S d1)).
      change (tait_prv 0 (S (S d1)) G G0).
      apply T_Forall with (sigma := r) (A := nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1));
        [exact Hwf0 | exact Hr | exact Hir | right; left; reflexivity |].
      assert (HwAt1 : wf_nnf (r :: G) (nnf_subst (up_tm (scons t TmVar)) A1))
        by (rewrite <- (Hsw_eq t); exact (wf_nnf_subst0 (r :: G) sigma (tm_shift t) A1_sw (has_type_weaken G r t sigma Hr Ht) Hw_sw)).
      assert (HwAs1 : wf_nnf (r :: G) (nnf_neg (nnf_subst (up_tm (scons s TmVar)) A1)))
        by (rewrite <- (Hsw_eq s); apply wf_nnf_neg; exact (wf_nnf_subst0 (r :: G) sigma (tm_shift s) A1_sw (has_type_weaken G r s sigma Hr Hs) Hw_sw)).
      apply T_Exists with (sigma := r)
                          (A := nnf_ren (up_ren S) (nnf_subst (up_tm (scons t TmVar)) A1))
                          (t := TmVar 0);
        [ constructor; [exact HwAs1 | exact Hwf1]
        | right; right; right; left; reflexivity
        | apply T_Var; [apply wf_ctx_cons; auto | reflexivity] |].
      assert (Hsub0_eq : nnf_subst0 (TmVar 0) (nnf_ren (up_ren S) (nnf_subst (up_tm (scons t TmVar)) A1)) =
                         nnf_subst (up_tm (scons t TmVar)) A1).
      { unfold nnf_subst0; rewrite nnf_ren_as_subst, nnf_subst_comp.
        transitivity (nnf_subst TmVar (nnf_subst (up_tm (scons t TmVar)) A1));
          [apply nnf_subst_ext; intros [|k]; reflexivity | apply nnf_subst_id]. }
      rewrite Hsub0_eq.
      apply (tait_subseq 0 d1 _ _ Hd1 _
               (Forall_cons _ HwAt1 (Forall_cons _ HwAs1 Hwf1))).
      intros X [<- | [<- | [<- | HX]]];
        [ right; right; left; reflexivity
        | right; left; reflexivity
        | left; reflexivity
        | right; right; exact HX ].
Qed.

Lemma tait_eq_repl : forall A G sigma s t Gamma,
  is_closed sigma = true ->
  is_inhabited sigma = true ->
  has_type G s sigma ->
  has_type G t sigma ->
  wf_nnf (sigma :: G) A ->
  Forall (wf_nnf G) Gamma ->
  exists d, tait_prv 0 d G (NLitNeg sigma s t :: nnf_neg (nnf_subst0 s A) :: nnf_subst0 t A :: Gamma).
Proof.
  intros A G sigma s t Gamma; exact (tait_eq_repl_sz (nnf_sz A) A G sigma s t Gamma (Nat.le_refl _)).
Qed.

(** *** Bounded-Existential Skolem Witness Term and Cut-Free [\Delta^{\sqsubset}_0] Embedding *)

Definition wit_bexists (G : ctx) (s tau : ty) (u : tm) (body : fm) : tm :=
  TmCase (find_tm s tau u (chi_Delta0 body)) (tm_shift (def_tm_in G s)) (TmVar 0).

Lemma has_type_wit_bexists : forall G s tau u body,
  is_closed s = true ->
  is_closed tau = true ->
  is_inhabited s = true ->
  has_type G u tau ->
  is_Delta0 body ->
  wf_fm (s :: G) body ->
  has_type G (wit_bexists G s tau u body) s.
Proof.
  intros G s tau u body Hs Ht His Hu HD0 Hwb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  unfold wit_bexists.
  eapply T_Case.
  - apply has_type_find_tm; [exact Hs | exact Ht | exact Hu | apply has_type_chi_Delta0; auto].
  - apply has_type_weaken; [reflexivity | apply has_type_def_tm_in; auto].
  - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
Qed.

Lemma wit_bexists_spec : forall G s tau u body,
  is_closed s = true ->
  is_closed tau = true ->
  is_inhabited s = true ->
  has_type G u tau ->
  is_Delta0 body ->
  wf_fm (s :: G) body ->
  muIPV_prv G
    (FmImp (FmBExistsSub s tau u body)
           (FmAnd (FmSub s tau (wit_bexists G s tau u body) u)
                  (fm_subst0 (wit_bexists G s tau u body) body))).
Proof.
  intros G s tau u body Hs Ht His Hu HD0 Hwb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  pose proof (has_type_wit_bexists G s tau u body Hs Ht His Hu HD0 Hwb) as Hw.
  set (w := wit_bexists G s tau u body).
  set (c := chi_Delta0 body).
  assert (Hc : has_type (s :: G) c TyTwo) by (apply has_type_chi_Delta0; auto).
  set (r := find_tm s tau u c).
  assert (Hr : has_type G r (TySum TyOne s)) by (apply has_type_find_tm; auto).
  assert (Hcsum : is_closed (TySum TyOne s) = true) by (unfold is_closed in *; simpl; exact Hs).
  set (Goal := FmAnd (FmSub s tau w u) (fm_subst0 w body)).
  assert (HwEx : wf_fm G (FmBExistsSub s tau u body)) by (eapply wf_fm_BExistsSub; eauto).
  assert (HwGoal : wf_fm G Goal)
    by (apply WF_And; [apply WF_Sub; auto | eapply wf_fm_subst0; eauto]).
  apply ipv_to_prv, ND_ImpI; [exact HwEx |].
  set (D0 := [FmBExistsSub s tau u body]).
  assert (HD0_wf : Forall (wf_fm G) D0) by (constructor; [exact HwEx | constructor]).
  eapply ND_OrE; [exact (opt_exhaust_nd s G D0 r Hs HD0_wf Hr) | |].
  - (* Case r = inl () -> contradicts FmBExistsSub *)
    set (El := FmEq (TySum TyOne s) r (TmInl TyOne s TmUnit)).
    assert (HwEl : wf_fm G El) by (apply WF_Eq; [exact Hr | apply T_Inl; [exact Hs | apply T_Unit; exact Hctx]]).
    set (D1 := El :: D0); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    apply ND_BotE; [exact HwGoal |].
    pose proof (bexists_sub_find_iff_nd s tau G D1 u body c Hs Ht HD1 Hu Hwb Hc
                  (fun D' HD' => prv_to_ipv _ _ _ HD' (thm_5_2_char_iff body (s :: G) HD0 Hwb))) as Hiff_ex.
    pose proof (nd_iff_l _ _ _ _ _ _ Hiff_ex
                  (ND_Hyp Intuitionistic _ _ _ _ Hctx HD1 (or_intror (or_introl eq_refl)))) as Hch_t.
    assert (Hf_case : has_type (TySum TyOne s :: G) (TmCase (TmVar 0) TmFalse TmTrue) TyTwo)
      by (eapply T_Case; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_False; repeat (apply wf_ctx_cons; auto) | apply has_type_True; repeat (apply wf_ctx_cons; auto)]).
    pose proof (ipv_eq_cong G D1 (TySum TyOne s) TyTwo _ _ _ Hf_case
                  (ND_Hyp Intuitionistic _ _ _ _ Hctx HD1 (or_introl eq_refl))) as Hc1.
    unfold tm_subst0, TmTrue, TmFalse in Hc1; cbn [tm_subst scons] in Hc1; fold TmTrue TmFalse r in Hc1.
    assert (HbL : muIPV_nd G D1 (FmEq TyTwo (TmCase (TmInl TyOne s TmUnit) TmFalse TmTrue) TmFalse))
      by (apply ND_Ax; [exact HD1 | apply (Ax_D3_BetaL Intuitionistic G TyOne s TyTwo TmUnit TmFalse TmTrue Hs (T_Unit G Hctx) (has_type_False _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_True _ (wf_ctx_cons s G Hs Hctx)))]).
    assert (Hch_f : muIPV_nd G D1 (FmEq TyTwo (TmCase r TmFalse TmTrue) TmFalse))
      by (eapply ipv_eq_trans; [exact Hc1 | exact HbL]).
    eapply nd_not_elim; [apply false_neq_true_nd; [exact Hctx | exact HD1] |].
    eapply ipv_eq_trans; [apply ipv_eq_sym; exact Hch_f | exact Hch_t].
  - (* Case exists z : s, tm_shift r = inr z *)
    set (ExR := FmExists s (FmEq (TySum TyOne s) (tm_shift r) (TmInr TyOne s (TmVar 0)))).
    assert (HwExR : wf_fm G ExR)
      by (apply WF_Exists; [exact Hs | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [apply wf_ctx_cons; auto | reflexivity]]]]).
    set (D1 := ExR :: D0); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
    eapply (ND_ExistsE _ _ G D1 s (FmEq (TySum TyOne s) (tm_shift r) (TmInr TyOne s (TmVar 0))) Goal);
      [exact HwGoal | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] |].
    set (G1 := s :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
    set (Er := FmEq (TySum TyOne s) (tm_shift r) (TmInr TyOne s (TmVar 0))).
    assert (Hz0 : has_type G1 (TmVar 0) s) by (apply T_Var; [exact Hctx1 | reflexivity]).
    assert (Hr1 : has_type G1 (tm_shift r) (TySum TyOne s)) by (apply has_type_weaken; auto).
    assert (HwEr : wf_fm G1 Er) by (apply WF_Eq; [exact Hr1 | apply T_Inr; [reflexivity | exact Hz0]]).
    set (D2 := Er :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G1) D2)
      by (constructor; [exact HwEr | apply Forall_map_fm_shift; auto]).
    (* 1. tm_shift w = TmVar 0 *)
    assert (Hdef1 : has_type (TyOne :: G1) (tm_ren (up_ren S) (tm_shift (def_tm_in G s))) s)
      by (apply (has_type_ren (TyOne :: G) (TyOne :: G1) (up_ren S));
            [apply has_type_weaken; [reflexivity | apply has_type_def_tm_in; auto] | repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]).
    assert (Hf_w : has_type (TySum TyOne s :: G1) (TmCase (TmVar 0) (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift (def_tm_in G s)))) (TmVar 0)) s).
    { eapply T_Case.
      - apply T_Var; [apply wf_ctx_cons; auto | reflexivity].
      - apply (has_type_ren (TyOne :: G1) (TyOne :: TySum TyOne s :: G1) (up_ren S) _ _ Hdef1);
          [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk].
      - apply T_Var; [repeat (apply wf_ctx_cons; auto) | reflexivity]. }
    pose proof (ipv_eq_cong G1 D2 (TySum TyOne s) s _ _ _ Hf_w
                  (ND_Hyp Intuitionistic _ _ _ _ Hctx1 HD2 (or_introl eq_refl))) as Hw_cong.
    assert (Hsub_wL : tm_subst0 (tm_shift r) (TmCase (TmVar 0) (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift (def_tm_in G s)))) (TmVar 0)) = tm_shift w).
    { unfold w, wit_bexists, tm_subst0, tm_shift; simpl; f_equal.
      rewrite !tm_ren_as_subst, !tm_subst_comp; apply tm_subst_ext; intros [|k]; reflexivity. }
    assert (Hsub_wR : tm_subst0 (TmInr TyOne s (TmVar 0)) (TmCase (TmVar 0) (tm_ren (up_ren S) (tm_ren (up_ren S) (tm_shift (def_tm_in G s)))) (TmVar 0)) =
                      TmCase (TmInr TyOne s (TmVar 0)) (tm_ren (up_ren S) (tm_shift (def_tm_in G s))) (TmVar 0)).
    { unfold tm_subst0; simpl; f_equal.
      rewrite !tm_ren_as_subst, !tm_subst_comp; apply tm_subst_ext; intros [|k]; reflexivity. }
    rewrite Hsub_wL, Hsub_wR in Hw_cong.
    assert (HbR : muIPV_nd G1 D2 (FmEq s (TmCase (TmInr TyOne s (TmVar 0)) (tm_ren (up_ren S) (tm_shift (def_tm_in G s))) (TmVar 0)) (TmVar 0)))
      by (apply ND_Ax; [exact HD2 | apply (Ax_D3_BetaR Intuitionistic G1 TyOne s s (TmVar 0) _ (TmVar 0) eq_refl Hz0 Hdef1 (T_Var (s :: G1) 0 s (wf_ctx_cons s G1 Hs Hctx1) eq_refl))]).
    assert (Hz_eq_w : muIPV_nd G1 D2 (FmEq s (TmVar 0) (tm_shift w)))
      by (apply ipv_eq_sym; eapply ipv_eq_trans; [exact Hw_cong | exact HbR]).
    (* 2. lemma_5_1_b_find_some_nd gives (TmVar 0 <= tm_shift u) /\ body *)
    assert (Hr1_eq : tm_shift r = find_tm s tau (tm_shift u) (tm_ren (up_ren S) c))
      by (unfold r, tm_shift; rewrite (tm_ren_find_tm s tau S u c Hs Ht); reflexivity).
    assert (Hc_up : has_type (s :: G1) (tm_ren (up_ren S) c) TyTwo)
      by (apply (has_type_ren (s :: G) (s :: G1) (up_ren S) c TyTwo Hc); [repeat (apply wf_ctx_cons; auto) | intros [|k] a Hk; exact Hk]).
    assert (Her_find : muIPV_nd G1 D2 (FmEq (TySum TyOne s) (find_tm s tau (tm_shift u) (tm_ren (up_ren S) c)) (TmInr TyOne s (TmVar 0))))
      by (rewrite <- Hr1_eq; apply ND_Hyp; [exact Hctx1 | exact HD2 | left; reflexivity]).
    pose proof (ND_ImpE _ _ _ _ _ _
                  (lemma_5_1_b_find_some_nd s tau G1 D2 (tm_shift u) (tm_ren (up_ren S) c) (TmVar 0)
                     Hs Ht HD2 (has_type_weaken _ _ _ _ Hs Hu) Hc_up Hz0)
                  Her_find) as Hsome.
    assert (Hc0_eq : tm_subst0 (TmVar 0) (tm_ren (up_ren S) c) = c)
      by (unfold tm_subst0; rewrite tm_subst_ren; transitivity (tm_subst TmVar c); [apply tm_subst_ext; intros [|k]; reflexivity | apply tm_subst_id]).
    pose proof (ND_AndE1 _ _ _ _ _ _ Hsome) as Hz_sub.
    pose proof (ND_AndE2 _ _ _ _ _ _ Hsome) as Hct; rewrite Hc0_eq in Hct.
    pose proof (nd_iff_r _ _ _ _ _ _ (prv_to_ipv _ _ _ HD2 (thm_5_2_char_iff body G1 HD0 Hwb)) Hct) as Hbody0.
    (* 3. Replace TmVar 0 with tm_shift w to obtain fm_shift Goal *)
    set (M := FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) body).
    assert (HwM_up : wf_fm (s :: G1) (fm_ren (up_ren S) M)).
    { apply (wf_fm_ren G1 (s :: G1) (up_ren S) M);
        [ apply WF_And; [apply WF_Sub; [exact Hz0 | apply has_type_weaken; auto] | exact Hwb]
        | apply wf_ctx_cons; auto
        | intros [|k] a Hk; exact Hk ]. }
    pose proof (H_EqRepl Intuitionistic (muPV_axiom Intuitionistic) G1 s (TmVar 0) (tm_shift w)
                  (fm_ren (up_ren S) M) Hz0 (has_type_weaken _ _ _ _ Hs Hw) HwM_up) as Hrepl.
    assert (HM0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) M) = M)
      by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar M); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
    assert (HMw : fm_subst0 (tm_shift w) (fm_ren (up_ren S) M) = fm_shift Goal).
    { unfold M, Goal; clearbody w.
      unfold fm_subst0, fm_shift, tm_shift; rewrite !fm_ren_as_subst, !fm_subst_comp.
      simpl; f_equal.
      - f_equal; [rewrite tm_ren_as_subst; reflexivity |].
        rewrite !tm_ren_as_subst, !tm_subst_comp; apply tm_subst_ext; intro k; reflexivity.
      - rewrite fm_subst_comp; apply fm_subst_ext; intros [|k]; simpl; [rewrite tm_ren_as_subst; reflexivity | reflexivity]. }
    rewrite HM0, HMw in Hrepl.
    eapply ND_ImpE;
      [ eapply ND_ImpE; [apply prv_to_ipv; [exact HD2 | exact Hrepl] | exact Hz_eq_w]
      | apply ND_AndI; [exact Hz_sub | exact Hbody0] ].
Qed.

(** Syntactic connective/quantifier count of [fm], invariant under renaming and substitution. *)
Fixpoint fm_sz (A : fm) : nat :=
  match A with
  | FmBot | FmTop | FmEq _ _ _ | FmSub _ _ _ _ => 1
  | FmAnd a b | FmOr a b | FmImp a b => 1 + fm_sz a + fm_sz b
  | FmForall _ a | FmExists _ a => 1 + fm_sz a
  end.

Lemma fm_sz_ren : forall A xi, fm_sz (fm_ren xi A) = fm_sz A.
Proof.
  induction A; intro xi; simpl; auto.
Qed.

Lemma fm_sz_subst : forall A sub, fm_sz (fm_subst sub A) = fm_sz A.
Proof.
  induction A; intro sub; simpl; auto.
Qed.

Lemma fm_sz_subst0 : forall t A, fm_sz (fm_subst0 t A) = fm_sz A.
Proof.
  intros t A; apply fm_sz_subst.
Qed.

Local Lemma or_imp_l_muIPV : forall G A B L,
  wf_fm G A ->
  wf_fm G B ->
  wf_fm G L ->
  muIPV_prv G (FmImp A B) ->
  muIPV_prv G (FmOr A L) ->
  muIPV_prv G (FmOr B L).
Proof.
  intros G A B L HwA HwB HwL Himp Hor.
  pose proof (wf_fm_wf_ctx _ _ HwA) as Hctx.
  apply ipv_to_prv.
  eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor] | |].
  - set (D1 := [A]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwA | constructor]).
    apply ND_OrI1; [exact HwL |].
    eapply ND_ImpE; [apply prv_to_ipv; [exact HD1 | exact Himp] | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
  - set (D1 := [L]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [exact HwL | constructor]).
    apply ND_OrI2; [exact HwB | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
Qed.

Local Lemma or_bot_l_muIPV : forall G L,
  wf_fm G L ->
  muIPV_prv G (FmOr FmBot L) ->
  muIPV_prv G L.
Proof.
  intros G L HwL Hor.
  pose proof (wf_fm_wf_ctx _ _ HwL) as Hctx.
  apply ipv_to_prv.
  eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor] | |].
  - apply ND_BotE; [exact HwL | apply ND_Hyp; [exact Hctx | constructor; [apply WF_Bot; exact Hctx | constructor] | left; reflexivity]].
  - apply ND_Hyp; [exact Hctx | constructor; [exact HwL | constructor] | left; reflexivity].
Qed.

(** Generic bounded/Delta0 quantifier reduction helpers for [Delta0_pos_neg_to_tait0]. *)
Local Lemma forall_Delta0_pos_step : forall G s M Gamma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  is_closed s = true ->
  wf_fm (s :: G) M ->
  Forall (wf_nnf G) Gamma ->
  (forall G' Gamma',
     wf_ctx G' = true -> forallb is_inhabited G' = true -> Forall (wf_nnf G') Gamma' ->
     muIPV_prv G' (FmOr M (disj_lits Gamma')) ->
     exists d, tait_prv 0 d G' (tr_nnf M :: Gamma')) ->
  muIPV_prv G (FmOr (FmForall s M) (disj_lits Gamma)) ->
  exists d, tait_prv 0 d G (tr_nnf (FmForall s M) :: Gamma).
Proof.
  intros G s M Gamma Hc Hi Hs HwM HwfG IHM Hor.
  unfold tr_nnf; simpl elim_empty_fm.
  destruct (is_inhabited s) eqn:His; simpl fm_to_nnf.
  - fold (tr_nnf M).
    set (G0 := NForall s (tr_nnf M) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto; apply wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity | exact HwfG]).
    assert (Hc1 : wf_ctx (s :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hi1 : forallb is_inhabited (s :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
    assert (Hwf1 : Forall (wf_nnf (s :: G)) (map (nnf_ren S) G0))
      by (apply Forall_wf_nnf_map_ren_S; auto).
    pose proof (H_Weak Intuitionistic _ G s _ Hs Hor) as Hor1.
    change (fm_shift (FmOr (FmForall s M) (disj_lits Gamma)))
      with (FmOr (FmForall s (fm_ren (up_ren S) M)) (fm_ren S (disj_lits Gamma))) in Hor1.
    rewrite fm_ren_disj_lits in Hor1.
    assert (HwM_up : wf_fm (s :: s :: G) (fm_ren (up_ren S) M))
      by (apply (wf_fm_ren (s :: G) (s :: s :: G) (up_ren S) M HwM (wf_ctx_cons s _ Hs Hc1)); intros [|k] a Hk; exact Hk).
    assert (HimpM : muIPV_prv (s :: G) (FmImp (FmForall s (fm_ren (up_ren S) M)) M)).
    { pose proof (H_ForallElim Intuitionistic (muPV_axiom Intuitionistic) (s :: G) s (fm_ren (up_ren S) M) (TmVar 0)
                    HwM_up (T_Var (s :: G) 0 s Hc1 eq_refl)) as Hfe.
      assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) M) = M)
        by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar M); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
      rewrite Heq0 in Hfe; exact Hfe. }
    assert (HorM : muIPV_prv (s :: G) (FmOr M (disj_lits (map (nnf_ren S) G0)))).
    { simpl disj_lits.
      apply (or_imp_l_muIPV (s :: G) (FmForall s (fm_ren (up_ren S) M)) M (disj_lits (map (nnf_ren S) Gamma)));
        [ apply WF_Forall; [exact Hs | exact HwM_up]
        | exact HwM
        | apply wf_fm_disj_lits; [exact Hc1 | apply Forall_wf_nnf_map_ren_S; auto]
        | exact HimpM | exact Hor1 ]. }
    destruct (IHM (s :: G) (map (nnf_ren S) G0) Hc1 Hi1 Hwf1 HorM) as [d0 Hd0].
    exists (S d0); apply T_Forall with (sigma := s) (A := tr_nnf M); [exact Hwf0 | exact Hs | exact His | left; reflexivity | exact Hd0].
  - exists 0; apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | left; reflexivity].
Qed.

Local Lemma exists_Delta0_neg_step : forall G s M Gamma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  is_closed s = true ->
  wf_fm (s :: G) M ->
  Forall (wf_nnf G) Gamma ->
  (forall G' Gamma',
     wf_ctx G' = true -> forallb is_inhabited G' = true -> Forall (wf_nnf G') Gamma' ->
     muIPV_prv G' (FmOr (FmNot M) (disj_lits Gamma')) ->
     exists d, tait_prv 0 d G' (nnf_neg (tr_nnf M) :: Gamma')) ->
  muIPV_prv G (FmOr (FmNot (FmExists s M)) (disj_lits Gamma)) ->
  exists d, tait_prv 0 d G (nnf_neg (tr_nnf (FmExists s M)) :: Gamma).
Proof.
  intros G s M Gamma Hc Hi Hs HwM HwfG IHM Hor.
  unfold tr_nnf; simpl elim_empty_fm.
  destruct (is_inhabited s) eqn:His; simpl fm_to_nnf; simpl nnf_neg.
  - fold (tr_nnf M).
    set (G0 := NForall s (nnf_neg (tr_nnf M)) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto; apply wf_nnf_neg, wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity | exact HwfG]).
    assert (Hc1 : wf_ctx (s :: G) = true) by (apply wf_ctx_cons; auto).
    assert (Hi1 : forallb is_inhabited (s :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
    assert (Hwf1 : Forall (wf_nnf (s :: G)) (map (nnf_ren S) G0))
      by (apply Forall_wf_nnf_map_ren_S; auto).
    pose proof (H_Weak Intuitionistic _ G s _ Hs Hor) as Hor1.
    change (fm_shift (FmOr (FmNot (FmExists s M)) (disj_lits Gamma)))
      with (FmOr (FmNot (FmExists s (fm_ren (up_ren S) M))) (fm_ren S (disj_lits Gamma))) in Hor1.
    rewrite fm_ren_disj_lits in Hor1.
    assert (HwM_up : wf_fm (s :: s :: G) (fm_ren (up_ren S) M))
      by (apply (wf_fm_ren (s :: G) (s :: s :: G) (up_ren S) M HwM (wf_ctx_cons s _ Hs Hc1)); intros [|k] a Hk; exact Hk).
    assert (HimpN : muIPV_prv (s :: G) (FmImp (FmNot (FmExists s (fm_ren (up_ren S) M))) (FmNot M))).
    { pose proof (H_ExistsIntro Intuitionistic (muPV_axiom Intuitionistic) (s :: G) s (fm_ren (up_ren S) M) (TmVar 0)
                    HwM_up (T_Var (s :: G) 0 s Hc1 eq_refl)) as Hei.
      assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) M) = M)
        by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar M); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
      rewrite Heq0 in Hei.
      apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not, WF_Exists; auto |].
      apply ND_ImpI; [exact HwM |].
      set (D2 := [M; FmNot (FmExists s (fm_ren (up_ren S) M))]).
      assert (HD2 : Forall (wf_fm (s :: G)) D2)
        by (constructor; [exact HwM | constructor; [apply wf_fm_Not, WF_Exists; auto | constructor]]).
      eapply ND_ImpE;
        [ apply ND_Hyp; [exact Hc1 | exact HD2 | right; left; reflexivity]
        | eapply ND_ImpE; [apply prv_to_ipv; [exact HD2 | exact Hei] | apply ND_Hyp; [exact Hc1 | exact HD2 | left; reflexivity]] ]. }
    assert (HorN : muIPV_prv (s :: G) (FmOr (FmNot M) (disj_lits (map (nnf_ren S) G0)))).
    { simpl disj_lits.
      apply (or_imp_l_muIPV (s :: G) (FmNot (FmExists s (fm_ren (up_ren S) M))) (FmNot M) (disj_lits (map (nnf_ren S) Gamma)));
        [ apply wf_fm_Not, WF_Exists; auto
        | apply wf_fm_Not; exact HwM
        | apply wf_fm_disj_lits; [exact Hc1 | apply Forall_wf_nnf_map_ren_S; auto]
        | exact HimpN | exact Hor1 ]. }
    destruct (IHM (s :: G) (map (nnf_ren S) G0) Hc1 Hi1 Hwf1 HorN) as [d0 Hd0].
    exists (S d0); apply T_Forall with (sigma := s) (A := nnf_neg (tr_nnf M)); [exact Hwf0 | exact Hs | exact His | left; reflexivity | exact Hd0].
  - exists 0; apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | left; reflexivity].
Qed.

Local Lemma exists_Delta0_pos_step : forall G s M Gamma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  is_closed s = true ->
  wf_fm (s :: G) M ->
  Forall (wf_nnf G) Gamma ->
  (is_inhabited s = true ->
     exists w, has_type G w s /\
       muIPV_prv G (FmImp (FmExists s M) (fm_subst0 w M)) /\
       (muIPV_prv G (FmOr (fm_subst0 w M) (disj_lits Gamma)) ->
        exists d, tait_prv 0 d G (tr_nnf (fm_subst0 w M) :: Gamma))) ->
  muIPV_prv G (FmOr (FmExists s M) (disj_lits Gamma)) ->
  exists d, tait_prv 0 d G (tr_nnf (FmExists s M) :: Gamma).
Proof.
  intros G s M Gamma Hc Hi Hs HwM HwfG Hwit Hor.
  pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
  unfold tr_nnf; simpl elim_empty_fm.
  destruct (is_inhabited s) eqn:His; simpl fm_to_nnf.
  - fold (tr_nnf M).
    destruct (Hwit eq_refl) as [w [Hw [Himp HIHz]]].
    assert (HwMw : wf_fm G (fm_subst0 w M)) by (eapply wf_fm_subst0; eauto).
    pose proof (or_imp_l_muIPV G (FmExists s M) (fm_subst0 w M) (disj_lits Gamma)
                  (WF_Exists G s M Hs HwM) HwMw HwL Himp Hor) as Hor_w.
    destruct (HIHz Hor_w) as [d0 Hd0].
    rewrite tr_nnf_subst0 in Hd0.
    set (G0 := NExists s (tr_nnf M) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto; apply wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity | exact HwfG]).
    exists (S d0); apply T_Exists with (sigma := s) (A := tr_nnf M) (t := w);
      [ exact Hwf0 | left; reflexivity | exact Hw
      | apply (tait_subseq 0 d0 _ _ Hd0);
          [ constructor; [eapply wf_nnf_subst0; [exact Hw | apply wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity] | exact Hwf0]
          | intros X [<- | HX]; [left; reflexivity | right; right; exact HX] ] ].
  - (* Uninhabited s: FmExists s M -> FmBot in muIPV *)
    assert (Hemp : muIPV_prv G (FmImp (FmExists s M) FmBot)).
    { apply H_ExistsElim; [exact Hs | apply WF_Bot; exact Hc |].
      pose proof (emp_tm_typed s G Hs His Hc) as Ht0.
      pose proof (H_Ax Intuitionistic (muPV_axiom Intuitionistic) (s :: G) FmBot
                    (Ax_D1_Zero Intuitionistic (s :: G) (emp_tm s) Ht0)) as Hbot.
      eapply H_MP; [exact Hbot | apply H_K; [apply WF_Bot; apply wf_ctx_cons; auto | exact HwM]]. }
    pose proof (or_bot_l_muIPV G (disj_lits Gamma) HwL
                  (or_imp_l_muIPV G (FmExists s M) FmBot (disj_lits Gamma)
                     (WF_Exists G s M Hs HwM) (WF_Bot G Hc) HwL Hemp Hor)) as HL.
    exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | exact HL].
Qed.

Local Lemma forall_Delta0_neg_step : forall G s M Gamma,
  wf_ctx G = true ->
  forallb is_inhabited G = true ->
  is_closed s = true ->
  wf_fm (s :: G) M ->
  Forall (wf_nnf G) Gamma ->
  (is_inhabited s = true ->
     exists w, has_type G w s /\
       muIPV_prv G (FmImp (FmNot (FmForall s M)) (FmNot (fm_subst0 w M))) /\
       (muIPV_prv G (FmOr (FmNot (fm_subst0 w M)) (disj_lits Gamma)) ->
        exists d, tait_prv 0 d G (nnf_neg (tr_nnf (fm_subst0 w M)) :: Gamma))) ->
  muIPV_prv G (FmOr (FmNot (FmForall s M)) (disj_lits Gamma)) ->
  exists d, tait_prv 0 d G (nnf_neg (tr_nnf (FmForall s M)) :: Gamma).
Proof.
  intros G s M Gamma Hc Hi Hs HwM HwfG Hwit Hor.
  pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
  unfold tr_nnf; simpl elim_empty_fm.
  destruct (is_inhabited s) eqn:His; simpl fm_to_nnf; simpl nnf_neg.
  - fold (tr_nnf M).
    destruct (Hwit eq_refl) as [w [Hw [Himp HIHz]]].
    assert (HwMw : wf_fm G (fm_subst0 w M)) by (eapply wf_fm_subst0; eauto).
    pose proof (or_imp_l_muIPV G (FmNot (FmForall s M)) (FmNot (fm_subst0 w M)) (disj_lits Gamma)
                  (wf_fm_Not _ _ (WF_Forall G s M Hs HwM)) (wf_fm_Not _ _ HwMw) HwL Himp Hor) as Hor_w.
    destruct (HIHz Hor_w) as [d0 Hd0].
    rewrite tr_nnf_subst0 in Hd0.
    unfold nnf_subst0 in Hd0; rewrite <- nnf_neg_subst in Hd0; fold (nnf_subst0 w (nnf_neg (tr_nnf M))) in Hd0.
    set (G0 := NExists s (nnf_neg (tr_nnf M)) :: Gamma).
    assert (Hwf0 : Forall (wf_nnf G) G0)
      by (constructor; [simpl; repeat split; auto; apply wf_nnf_neg, wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity | exact HwfG]).
    exists (S d0); apply T_Exists with (sigma := s) (A := nnf_neg (tr_nnf M)) (t := w);
      [ exact Hwf0 | left; reflexivity | exact Hw
      | apply (tait_subseq 0 d0 _ _ Hd0);
          [ constructor; [eapply wf_nnf_subst0; [exact Hw | apply wf_nnf_neg, wf_nnf_tr_nnf; auto; simpl; rewrite His, Hi; reflexivity] | exact Hwf0]
          | intros X [<- | HX]; [left; reflexivity | right; right; exact HX] ] ].
  - (* Uninhabited s: FmForall s M holds in muIPV, so ~(FmForall s M) -> FmBot *)
    assert (Hfa : muIPV_prv G (FmForall s M)).
    { pose proof (emp_tm_typed s G Hs His Hc) as Ht0.
      pose proof (H_Ax Intuitionistic (muPV_axiom Intuitionistic) (s :: G) FmBot
                    (Ax_D1_Zero Intuitionistic (s :: G) (emp_tm s) Ht0)) as Hbot.
      assert (HtopM : muIPV_prv (s :: G) (FmImp (fm_shift FmTop) M)).
      { eapply H_MP; [eapply H_MP; [exact Hbot | apply H_BotE; exact HwM] | apply H_K; [exact HwM | apply WF_Top; apply wf_ctx_cons; auto]]. }
      eapply H_MP; [apply H_Top; exact Hc | apply H_ForallGen; [exact Hs | apply WF_Top; exact Hc | exact HtopM]]. }
    assert (HimpB : muIPV_prv G (FmImp (FmNot (FmForall s M)) FmBot)).
    { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not, WF_Forall; auto |].
      set (D1 := [FmNot (FmForall s M)]).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not, WF_Forall; auto | constructor]).
      eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] | apply prv_to_ipv; [exact HD1 | exact Hfa]]. }
    pose proof (or_bot_l_muIPV G (disj_lits Gamma) HwL
                  (or_imp_l_muIPV G (FmNot (FmForall s M)) FmBot (disj_lits Gamma)
                     (wf_fm_Not _ _ (WF_Forall G s M Hs HwM)) (WF_Bot G Hc) HwL HimpB Hor)) as HL.
    exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | exact HL].
Qed.

(** De Morgan witness-preparation lemmas in [\mu\mathsf{IPV}] for bounded quantifiers. *)
Local Lemma not_bforall_to_bexists_not_muIPV : forall G s tau u body,
  is_closed s = true ->
  has_type G u tau ->
  is_Delta0 body ->
  wf_fm (s :: G) body ->
  muIPV_prv G (FmImp (FmNot (FmBForallSub s tau u body))
                     (FmBExistsSub s tau u (FmNot body))).
Proof.
  intros G s tau u body Hs Hu HD0 Hwb.
  pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
  assert (HwFa : wf_fm G (FmBForallSub s tau u body)) by (eapply wf_fm_BForallSub; eauto).
  assert (HwEx : wf_fm G (FmBExistsSub s tau u (FmNot body)))
    by (eapply wf_fm_BExistsSub; [exact Hs | exact Hu | apply wf_fm_Not; exact Hwb]).
  pose proof (thm_5_2_dne_Delta0 (FmBExistsSub s tau u (FmNot body)) G
                (D0_BExistsSub s tau u _ (is_Delta0_Not body HD0)) HwEx) as HdneEx.
  apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwFa |].
  set (D1 := [FmNot (FmBForallSub s tau u body)]).
  assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwFa | constructor]).
  eapply ND_ImpE; [apply prv_to_ipv; [exact HD1 | exact HdneEx] |].
  apply ND_ImpI; [apply wf_fm_Not; exact HwEx |].
  set (D2 := FmNot (FmBExistsSub s tau u (FmNot body)) :: D1).
  assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; exact HwEx | exact HD1]).
  eapply ND_ImpE; [apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity] |].
  apply (nd_bforall_sub_intro Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hs | exact Hu | exact HD2 |].
  set (G1 := s :: G); assert (Hctx1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
  set (D3 := FmSub s tau (TmVar 0) (tm_shift u) :: map fm_shift D2).
  assert (Hx0 : has_type G1 (TmVar 0) s) by (apply T_Var; [exact Hctx1 | reflexivity]).
  assert (Hu1 : has_type G1 (tm_shift u) tau) by (apply has_type_weaken; auto).
  assert (HD3 : Forall (wf_fm G1) D3)
    by (constructor; [apply WF_Sub; auto | apply Forall_map_fm_shift; auto]).
  eapply ND_ImpE; [apply prv_to_ipv; [exact HD3 | exact (thm_5_2_dne_Delta0 body G1 HD0 Hwb)] |].
  apply ND_ImpI; [apply wf_fm_Not; exact Hwb |].
  set (D4 := FmNot body :: D3); assert (HD4 : Forall (wf_fm G1) D4) by (constructor; [apply wf_fm_Not; exact Hwb | exact HD3]).
  assert (HnEx1 : muIPV_nd G1 D4 (fm_shift (FmNot (FmBExistsSub s tau u (FmNot body)))))
    by (apply ND_Hyp; [exact Hctx1 | exact HD4 | right; right; left; reflexivity]).
  change (fm_shift (FmNot (FmBExistsSub s tau u (FmNot body))))
    with (FmNot (FmExists s (fm_ren (up_ren S) (FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) (FmNot body))))) in HnEx1.
  eapply ND_ImpE; [exact HnEx1 |].
  assert (HwBody_up : wf_fm (s :: G1) (fm_ren (up_ren S) (FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) (FmNot body)))).
  { apply (wf_fm_ren G1 (s :: G1) (up_ren S) _);
      [ apply WF_And; [apply WF_Sub; auto | apply wf_fm_Not; exact Hwb]
      | apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk ]. }
  eapply (ND_ExistsI _ _ G1 D4 s _ (TmVar 0) HwBody_up Hx0).
  assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) (FmNot body))) =
                 FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) (FmNot body))
    by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar (FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) (FmNot body)));
          [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
  rewrite Heq0.
  apply ND_AndI;
    [ apply ND_Hyp; [exact Hctx1 | exact HD4 | right; left; reflexivity]
    | apply ND_Hyp; [exact Hctx1 | exact HD4 | left; reflexivity] ].
Qed.

Local Lemma tm_subst_scons0_shift : forall w u,
  tm_subst (scons w TmVar) (tm_shift u) = u.
Proof.
  intros w u; change (tm_subst0 w (tm_shift u) = u); apply tm_subst0_shift.
Qed.

Local Lemma Delta0_pos_neg_to_tait0 : forall n A,
  fm_sz A <= n ->
  is_Delta0 A ->
  forall G Gamma,
    wf_ctx G = true ->
    forallb is_inhabited G = true ->
    wf_fm G A ->
    Forall (wf_nnf G) Gamma ->
    (muIPV_prv G (FmOr A (disj_lits Gamma)) ->
       exists d, tait_prv 0 d G (tr_nnf A :: Gamma)) /\
    (muIPV_prv G (FmOr (FmNot A) (disj_lits Gamma)) ->
       exists d, tait_prv 0 d G (nnf_neg (tr_nnf A) :: Gamma)).
Proof.
  induction n as [|n' IHn]; intros A Hsz HD0 G Gamma Hc Hi HwA HwfG.
  - destruct A; simpl in Hsz; lia.
  - pose proof (wf_fm_disj_lits G Gamma Hc HwfG) as HwL.
    destruct HD0 as
      [ | | s t1 t2 | s tau t1 t2 | a b HD0a HD0b | a b HD0a HD0b | a b HD0a HD0b
      | s tau u body HD0b | s tau u body HD0b | s tau u body HD0b | s tau u body HD0b ].
    + (* D0_Bot *)
      split; intro Hor.
      * exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | exact (or_bot_l_muIPV G _ HwL Hor)].
      * exists 0; apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | left; reflexivity].
    + (* D0_Top *)
      split; intro Hor.
      * exists 0; apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] | left; reflexivity].
      * assert (Hnt : muIPV_prv G (FmImp (FmNot FmTop) FmBot)).
        { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not, WF_Top; exact Hc |].
          eapply ND_ImpE;
            [ apply ND_Hyp; [exact Hc | constructor; [apply wf_fm_Not, WF_Top; exact Hc | constructor] | left; reflexivity]
            | apply ND_TopI; [exact Hc | constructor; [apply wf_fm_Not, WF_Top; exact Hc | constructor]] ]. }
        exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [simpl; split; auto | exact HwfG] |].
        exact (or_bot_l_muIPV G _ HwL (or_imp_l_muIPV G _ _ _ (wf_fm_Not _ _ (WF_Top G Hc)) (WF_Bot G Hc) HwL Hnt Hor)).
    + (* D0_Eq *)
      pose proof (wf_nnf_tr_nnf G (FmEq s t1 t2) HwA Hi) as HwnA.
      split; intro Hor.
      * exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [exact HwnA | exact HwfG] | exact Hor].
      * exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [apply wf_nnf_neg; exact HwnA | exact HwfG] | exact Hor].
    + (* D0_Sub *)
      destruct (wf_fm_sub_inv _ _ _ _ _ HwA) as [Ht1 Ht2].
      pose proof (has_type_closed _ _ _ Ht1) as Hcs.
      pose proof (has_type_closed _ _ _ Ht2) as Hct.
      pose proof (wf_nnf_tr_nnf G (FmSub s tau t1 t2) HwA Hi) as HwnA.
      pose proof (thm_5_2_char_iff (FmSub s tau t1 t2) G (D0_Sub s tau t1 t2) HwA) as Hsub_iff.
      assert (HwEq : wf_fm G (FmEq TyTwo (sub_tm s tau t1 t2) TmTrue))
        by (apply WF_Eq; [apply has_type_sub_tm; auto | apply has_type_True; exact Hc]).
      split; intro Hor.
      * exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [exact HwnA | exact HwfG] |].
        unfold tr_nnf; simpl elim_empty_fm; rewrite Hcs, Hct; simpl.
        apply (or_imp_l_muIPV G (FmSub s tau t1 t2) (FmEq TyTwo (sub_tm s tau t1 t2) TmTrue) (disj_lits Gamma) HwA HwEq HwL); [| exact Hor].
        eapply H_MP; [exact Hsub_iff | apply H_AndE1; [apply WF_Imp; auto | apply WF_Imp; auto]].
      * exists 0; apply T_LitAx; [exact Hc | exact Hi | constructor; [apply wf_nnf_neg; exact HwnA | exact HwfG] |].
        unfold tr_nnf; simpl elim_empty_fm; rewrite Hcs, Hct; simpl.
        apply (or_imp_l_muIPV G (FmNot (FmSub s tau t1 t2)) (FmNot (FmEq TyTwo (sub_tm s tau t1 t2) TmTrue)) (disj_lits Gamma)
                 (wf_fm_Not _ _ HwA) (wf_fm_Not _ _ HwEq) HwL); [| exact Hor].
        apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA | apply ND_ImpI; [exact HwEq |]].
        set (D2 := [FmEq TyTwo (sub_tm s tau t1 t2) TmTrue; FmNot (FmSub s tau t1 t2)]).
        assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact HwEq | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity]
          | eapply nd_iff_r; [apply prv_to_ipv; [exact HD2 | exact Hsub_iff] | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]] ].
    + (* D0_And a b *)
      destruct (wf_fm_and_inv _ _ _ HwA) as [Hwa Hwb]; simpl in Hsz.
      pose proof (wf_nnf_tr_nnf G a Hwa Hi) as Hwna.
      pose proof (wf_nnf_tr_nnf G b Hwb Hi) as Hwnb.
      split; intro Hor.
      * assert (Hora : muIPV_prv G (FmOr a (disj_lits Gamma)))
          by (apply (or_imp_l_muIPV G (FmAnd a b) a _ HwA Hwa HwL (H_AndE1 _ _ _ _ _ Hwa Hwb) Hor)).
        assert (Horb : muIPV_prv G (FmOr b (disj_lits Gamma)))
          by (apply (or_imp_l_muIPV G (FmAnd a b) b _ HwA Hwb HwL (H_AndE2 _ _ _ _ _ Hwa Hwb) Hor)).
        destruct (proj1 (IHn a ltac:(lia) HD0a G Gamma Hc Hi Hwa HwfG) Hora) as [da Hda].
        destruct (proj1 (IHn b ltac:(lia) HD0b G Gamma Hc Hi Hwb HwfG) Horb) as [db Hdb].
        set (G0 := NAnd (tr_nnf a) (tr_nnf b) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; auto | exact HwfG]).
        exists (S (Nat.max da db)); apply T_And with (A := tr_nnf a) (B := tr_nnf b);
          [ exact Hwf0 | left; reflexivity
          | apply (tait_depth_mono 0 da); [apply (tait_subseq 0 da _ _ Hda); [constructor; auto | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia]
          | apply (tait_depth_mono 0 db); [apply (tait_subseq 0 db _ _ Hdb); [constructor; auto | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia] ].
      * (* ~(a /\ b) -> NOr (nnf_neg (tr_nnf a)) (nnf_neg (tr_nnf b)) via tait_cut_lit on chi_Delta0 b = TmTrue *)
        set (cb := chi_Delta0 b).
        assert (Hcb : has_type G cb TyTwo) by (apply has_type_chi_Delta0; auto).
        set (LP := NLitPos TyTwo cb TmTrue); set (LN := NLitNeg TyTwo cb TmTrue).
        assert (HwLP : wf_nnf G LP) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwLN : wf_nnf G LN) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwEqB : wf_fm G (FmEq TyTwo cb TmTrue)) by (apply WF_Eq; [exact Hcb | apply has_type_True; exact Hc]).
        pose proof (thm_5_2_char_iff b G HD0b Hwb) as Hiff_b.
        pose proof (thm_5_2_lem_Delta0 (FmEq TyTwo cb TmTrue) G (D0_Eq _ _ _) HwEqB) as Hlem_cb.
        assert (Hora_LN : muIPV_prv G (FmOr (FmNot a) (disj_lits (LN :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor] | |].
          - set (D1 := [FmNot (FmAnd a b)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwA | constructor]).
            eapply ND_OrE; [apply prv_to_ipv; [exact HD1 | exact Hlem_cb] | |].
            + set (D2 := FmEq TyTwo cb TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
              apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEqB | exact HwL] | apply ND_ImpI; [exact Hwa |]].
              set (D3 := a :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
              eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD3 | right; right; left; reflexivity] |].
              apply ND_AndI; [apply ND_Hyp; [exact Hc | exact HD3 | left; reflexivity] |].
              eapply nd_iff_r; [apply prv_to_ipv; [exact HD3 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD3 | right; left; reflexivity]].
            + set (D2 := FmNot (FmEq TyTwo cb TmTrue) :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
              apply ND_OrI2; [apply wf_fm_Not; exact Hwa | apply ND_OrI1; [exact HwL | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]]].
          - set (D1 := [disj_lits Gamma]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI2; [apply wf_fm_Not; exact Hwa | apply ND_OrI2; [apply wf_fm_Not; exact HwEqB | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]]. }
        assert (Horb_LP : muIPV_prv G (FmOr (FmNot b) (disj_lits (LP :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact (thm_5_2_lem_Delta0 b G HD0b Hwb)] | |].
          - set (D1 := [b]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI2; [apply wf_fm_Not; exact Hwb | apply ND_OrI1; [exact HwL |]].
            eapply nd_iff_l; [apply prv_to_ipv; [exact HD1 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]].
          - set (D1 := [FmNot b]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | constructor]).
            apply ND_OrI1; [apply WF_Or; [exact HwEqB | exact HwL] | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]. }
        destruct (proj2 (IHn a ltac:(lia) HD0a G (LN :: Gamma) Hc Hi Hwa (Forall_cons _ HwLN HwfG)) Hora_LN) as [da Hda].
        destruct (proj2 (IHn b ltac:(lia) HD0b G (LP :: Gamma) Hc Hi Hwb (Forall_cons _ HwLP HwfG)) Horb_LP) as [db Hdb].
        set (G0 := NOr (nnf_neg (tr_nnf a)) (nnf_neg (tr_nnf b)) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; apply wf_nnf_neg; auto | exact HwfG]).
        assert (HwfMid : Forall (wf_nnf G) (nnf_neg (tr_nnf a) :: nnf_neg (tr_nnf b) :: G0))
          by (constructor; [apply wf_nnf_neg; auto | constructor; [apply wf_nnf_neg; auto | exact Hwf0]]).
        assert (Hpos_wk : tait_prv 0 db G (LP :: nnf_neg (tr_nnf a) :: nnf_neg (tr_nnf b) :: G0))
          by (apply (tait_subseq 0 db _ _ Hdb); [constructor; [exact HwLP | exact HwfMid] | intros X [<- | [<- | HX]]; [right; right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        assert (Hneg_wk : tait_prv 0 da G (LN :: nnf_neg (tr_nnf a) :: nnf_neg (tr_nnf b) :: G0))
          by (apply (tait_subseq 0 da _ _ Hda); [constructor; [exact HwLN | exact HwfMid] | intros X [<- | [<- | HX]]; [right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        destruct (tait_cut_lit 0 db da G TyTwo cb TmTrue _ Hpos_wk Hneg_wk) as [dc Hdc].
        exists (S dc); apply T_Or with (A := nnf_neg (tr_nnf a)) (B := nnf_neg (tr_nnf b)); [exact Hwf0 | left; reflexivity | exact Hdc].
    + (* D0_Or a b *)
      destruct (wf_fm_or_inv _ _ _ HwA) as [Hwa Hwb]; simpl in Hsz.
      pose proof (wf_nnf_tr_nnf G a Hwa Hi) as Hwna.
      pose proof (wf_nnf_tr_nnf G b Hwb Hi) as Hwnb.
      split; intro Hor.
      * set (cb := chi_Delta0 b).
        assert (Hcb : has_type G cb TyTwo) by (apply has_type_chi_Delta0; auto).
        set (LP := NLitPos TyTwo cb TmTrue); set (LN := NLitNeg TyTwo cb TmTrue).
        assert (HwLP : wf_nnf G LP) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwLN : wf_nnf G LN) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwEqB : wf_fm G (FmEq TyTwo cb TmTrue)) by (apply WF_Eq; [exact Hcb | apply has_type_True; exact Hc]).
        pose proof (thm_5_2_char_iff b G HD0b Hwb) as Hiff_b.
        assert (Hora_LP : muIPV_prv G (FmOr a (disj_lits (LP :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor] | |].
          - set (D1 := [FmOr a b]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            eapply ND_OrE; [apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity] | |].
            + apply ND_OrI1; [apply WF_Or; [exact HwEqB | exact HwL] | apply ND_Hyp; [exact Hc | constructor; auto | left; reflexivity]].
            + set (D2 := b :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
              apply ND_OrI2; [exact Hwa | apply ND_OrI1; [exact HwL |]].
              eapply nd_iff_l; [apply prv_to_ipv; [exact HD2 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]].
          - set (D1 := [disj_lits Gamma]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI2; [exact Hwa | apply ND_OrI2; [exact HwEqB | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]]. }
        assert (Horb_LN : muIPV_prv G (FmOr b (disj_lits (LN :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact (thm_5_2_lem_Delta0 (FmEq TyTwo cb TmTrue) G (D0_Eq _ _ _) HwEqB)] | |].
          - set (D1 := [FmEq TyTwo cb TmTrue]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEqB | exact HwL] |].
            eapply nd_iff_r; [apply prv_to_ipv; [exact HD1 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]].
          - set (D1 := [FmNot (FmEq TyTwo cb TmTrue)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | constructor]).
            apply ND_OrI2; [exact Hwb | apply ND_OrI1; [exact HwL | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]]. }
        destruct (proj1 (IHn a ltac:(lia) HD0a G (LP :: Gamma) Hc Hi Hwa (Forall_cons _ HwLP HwfG)) Hora_LP) as [da Hda].
        destruct (proj1 (IHn b ltac:(lia) HD0b G (LN :: Gamma) Hc Hi Hwb (Forall_cons _ HwLN HwfG)) Horb_LN) as [db Hdb].
        set (G0 := NOr (tr_nnf a) (tr_nnf b) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; auto | exact HwfG]).
        assert (HwfMid : Forall (wf_nnf G) (tr_nnf a :: tr_nnf b :: G0))
          by (constructor; [exact Hwna | constructor; [exact Hwnb | exact Hwf0]]).
        assert (Hpos_wk : tait_prv 0 da G (LP :: tr_nnf a :: tr_nnf b :: G0))
          by (apply (tait_subseq 0 da _ _ Hda); [constructor; [exact HwLP | exact HwfMid] | intros X [<- | [<- | HX]]; [right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        assert (Hneg_wk : tait_prv 0 db G (LN :: tr_nnf a :: tr_nnf b :: G0))
          by (apply (tait_subseq 0 db _ _ Hdb); [constructor; [exact HwLN | exact HwfMid] | intros X [<- | [<- | HX]]; [right; right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        destruct (tait_cut_lit 0 da db G TyTwo cb TmTrue _ Hpos_wk Hneg_wk) as [dc Hdc].
        exists (S dc); apply T_Or with (A := tr_nnf a) (B := tr_nnf b); [exact Hwf0 | left; reflexivity | exact Hdc].
      * assert (Himp1 : muIPV_prv G (FmImp (FmNot (FmOr a b)) (FmNot a))).
        { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA | apply ND_ImpI; [exact Hwa |]].
          set (D2 := [a; FmNot (FmOr a b)]); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwa | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
          eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity] | apply ND_OrI1; [exact Hwb | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]]]. }
        assert (Himp2 : muIPV_prv G (FmImp (FmNot (FmOr a b)) (FmNot b))).
        { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA | apply ND_ImpI; [exact Hwb |]].
          set (D2 := [b; FmNot (FmOr a b)]); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwb | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
          eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity] | apply ND_OrI2; [exact Hwa | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]]]. }
        destruct (proj2 (IHn a ltac:(lia) HD0a G Gamma Hc Hi Hwa HwfG)
                    (or_imp_l_muIPV G _ _ _ (wf_fm_Not _ _ HwA) (wf_fm_Not _ _ Hwa) HwL Himp1 Hor)) as [da Hda].
        destruct (proj2 (IHn b ltac:(lia) HD0b G Gamma Hc Hi Hwb HwfG)
                    (or_imp_l_muIPV G _ _ _ (wf_fm_Not _ _ HwA) (wf_fm_Not _ _ Hwb) HwL Himp2 Hor)) as [db Hdb].
        set (G0 := NAnd (nnf_neg (tr_nnf a)) (nnf_neg (tr_nnf b)) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; apply wf_nnf_neg; auto | exact HwfG]).
        exists (S (Nat.max da db)); apply T_And with (A := nnf_neg (tr_nnf a)) (B := nnf_neg (tr_nnf b));
          [ exact Hwf0 | left; reflexivity
          | apply (tait_depth_mono 0 da); [apply (tait_subseq 0 da _ _ Hda); [constructor; [apply wf_nnf_neg; auto | exact Hwf0] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia]
          | apply (tait_depth_mono 0 db); [apply (tait_subseq 0 db _ _ Hdb); [constructor; [apply wf_nnf_neg; auto | exact Hwf0] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia] ].
    + (* D0_Imp a b *)
      destruct (wf_fm_imp_inv _ _ _ HwA) as [Hwa Hwb]; simpl in Hsz.
      pose proof (wf_nnf_tr_nnf G a Hwa Hi) as Hwna.
      pose proof (wf_nnf_tr_nnf G b Hwb Hi) as Hwnb.
      split; intro Hor.
      * set (cb := chi_Delta0 b).
        assert (Hcb : has_type G cb TyTwo) by (apply has_type_chi_Delta0; auto).
        set (LP := NLitPos TyTwo cb TmTrue); set (LN := NLitNeg TyTwo cb TmTrue).
        assert (HwLP : wf_nnf G LP) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwLN : wf_nnf G LN) by (simpl; repeat split; auto; apply has_type_True; exact Hc).
        assert (HwEqB : wf_fm G (FmEq TyTwo cb TmTrue)) by (apply WF_Eq; [exact Hcb | apply has_type_True; exact Hc]).
        pose proof (thm_5_2_char_iff b G HD0b Hwb) as Hiff_b.
        assert (Hora_LP : muIPV_prv G (FmOr (FmNot a) (disj_lits (LP :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor] | |].
          - set (D1 := [FmImp a b]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            eapply ND_OrE; [apply prv_to_ipv; [exact HD1 | exact (thm_5_2_lem_Delta0 b G HD0b Hwb)] | |].
            + set (D2 := b :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
              apply ND_OrI2; [apply wf_fm_Not; exact Hwa | apply ND_OrI1; [exact HwL |]].
              eapply nd_iff_l; [apply prv_to_ipv; [exact HD2 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity]].
            + set (D2 := FmNot b :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; auto | exact HD1]).
              apply ND_OrI1; [apply WF_Or; [exact HwEqB | exact HwL] | apply ND_ImpI; [exact Hwa |]].
              set (D3 := a :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto).
              eapply ND_ImpE;
                [ apply ND_Hyp; [exact Hc | exact HD3 | right; left; reflexivity]
                | eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD3 | right; right; left; reflexivity] | apply ND_Hyp; [exact Hc | exact HD3 | left; reflexivity]] ].
          - set (D1 := [disj_lits Gamma]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI2; [apply wf_fm_Not; exact Hwa | apply ND_OrI2; [exact HwEqB | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]]. }
        assert (Horb_LN : muIPV_prv G (FmOr b (disj_lits (LN :: Gamma)))).
        { simpl disj_lits; apply ipv_to_prv.
          eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact (thm_5_2_lem_Delta0 (FmEq TyTwo cb TmTrue) G (D0_Eq _ _ _) HwEqB)] | |].
          - set (D1 := [FmEq TyTwo cb TmTrue]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
            apply ND_OrI1; [apply WF_Or; [apply wf_fm_Not; exact HwEqB | exact HwL] |].
            eapply nd_iff_r; [apply prv_to_ipv; [exact HD1 | exact Hiff_b] | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]].
          - set (D1 := [FmNot (FmEq TyTwo cb TmTrue)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | constructor]).
            apply ND_OrI2; [exact Hwb | apply ND_OrI1; [exact HwL | apply ND_Hyp; [exact Hc | exact HD1 | left; reflexivity]]]. }
        destruct (proj2 (IHn a ltac:(lia) HD0a G (LP :: Gamma) Hc Hi Hwa (Forall_cons _ HwLP HwfG)) Hora_LP) as [da Hda].
        destruct (proj1 (IHn b ltac:(lia) HD0b G (LN :: Gamma) Hc Hi Hwb (Forall_cons _ HwLN HwfG)) Horb_LN) as [db Hdb].
        set (G0 := NOr (nnf_neg (tr_nnf a)) (tr_nnf b) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; [apply wf_nnf_neg; auto | auto] | exact HwfG]).
        assert (HwfMid : Forall (wf_nnf G) (nnf_neg (tr_nnf a) :: tr_nnf b :: G0))
          by (constructor; [apply wf_nnf_neg; auto | constructor; [exact Hwnb | exact Hwf0]]).
        assert (Hpos_wk : tait_prv 0 da G (LP :: nnf_neg (tr_nnf a) :: tr_nnf b :: G0))
          by (apply (tait_subseq 0 da _ _ Hda); [constructor; [exact HwLP | exact HwfMid] | intros X [<- | [<- | HX]]; [right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        assert (Hneg_wk : tait_prv 0 db G (LN :: nnf_neg (tr_nnf a) :: tr_nnf b :: G0))
          by (apply (tait_subseq 0 db _ _ Hdb); [constructor; [exact HwLN | exact HwfMid] | intros X [<- | [<- | HX]]; [right; right; left; reflexivity | left; reflexivity | right; right; right; right; exact HX]]).
        destruct (tait_cut_lit 0 da db G TyTwo cb TmTrue _ Hpos_wk Hneg_wk) as [dc Hdc].
        exists (S dc); apply T_Or with (A := nnf_neg (tr_nnf a)) (B := tr_nnf b); [exact Hwf0 | left; reflexivity | exact Hdc].
      * assert (Himp1 : muIPV_prv G (FmImp (FmNot (FmImp a b)) a)).
        { pose proof (thm_5_2_dne_Delta0 a G HD0a Hwa) as Hdne.
          apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA |].
          set (D1 := [FmNot (FmImp a b)]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; exact HwA | constructor]).
          eapply ND_ImpE; [apply prv_to_ipv; [exact HD1 | exact Hdne] | apply ND_ImpI; [apply wf_fm_Not; exact Hwa |]].
          set (D2 := FmNot a :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply wf_fm_Not; exact Hwa | exact HD1]).
          eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity] | apply ND_ImpI; [exact Hwa |]].
          apply ND_BotE; [exact Hwb | eapply ND_ImpE; [apply ND_Hyp; [exact Hc | constructor; auto | right; left; reflexivity] | apply ND_Hyp; [exact Hc | constructor; auto | left; reflexivity]]]. }
        assert (Himp2 : muIPV_prv G (FmImp (FmNot (FmImp a b)) (FmNot b))).
        { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA | apply ND_ImpI; [exact Hwb |]].
          set (D2 := [b; FmNot (FmImp a b)]); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [exact Hwb | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
          eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity] | apply ND_ImpI; [exact Hwa | apply ND_Hyp; [exact Hc | constructor; auto | right; left; reflexivity]]]. }
        destruct (proj1 (IHn a ltac:(lia) HD0a G Gamma Hc Hi Hwa HwfG)
                    (or_imp_l_muIPV G _ _ _ (wf_fm_Not _ _ HwA) Hwa HwL Himp1 Hor)) as [da Hda].
        destruct (proj2 (IHn b ltac:(lia) HD0b G Gamma Hc Hi Hwb HwfG)
                    (or_imp_l_muIPV G _ _ _ (wf_fm_Not _ _ HwA) (wf_fm_Not _ _ Hwb) HwL Himp2 Hor)) as [db Hdb].
        change (nnf_neg (tr_nnf (FmImp a b))) with (NAnd (nnf_neg (nnf_neg (tr_nnf a))) (nnf_neg (tr_nnf b))).
        rewrite nnf_neg_invol.
        set (G0 := NAnd (tr_nnf a) (nnf_neg (tr_nnf b)) :: Gamma).
        assert (Hwf0 : Forall (wf_nnf G) G0) by (constructor; [split; [exact Hwna | apply wf_nnf_neg; exact Hwnb] | exact HwfG]).
        exists (S (Nat.max da db)); apply T_And with (A := tr_nnf a) (B := nnf_neg (tr_nnf b));
          [ exact Hwf0 | left; reflexivity
          | apply (tait_depth_mono 0 da); [apply (tait_subseq 0 da _ _ Hda); [constructor; auto | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia]
          | apply (tait_depth_mono 0 db); [apply (tait_subseq 0 db _ _ Hdb); [constructor; [apply wf_nnf_neg; auto | exact Hwf0] | intros X [<- | HX]; [left; reflexivity | right; right; exact HX]] | lia] ].
    + (* D0_BForallSub s tau u body *)
      destruct (wf_fm_BForallSub_inv _ _ _ _ _ HwA) as [Hs [Ht [Hu Hwb]]].
      set (M := FmImp (FmSub s tau (TmVar 0) (tm_shift u)) body).
      assert (HwM : wf_fm (s :: G) M)
        by (apply WF_Imp; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwb]).
      assert (HD0M : is_Delta0 M) by (apply D0_Imp; [apply D0_Sub | exact HD0b]).
      assert (HszM : fm_sz M <= n') by (unfold FmBForallSub in Hsz; simpl in Hsz; unfold M; simpl; lia).
      split; intro Hor.
      * apply (forall_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
        intros G' Gamma' Hc' Hi' HwfG' Hor'.
        assert (HwM' : wf_fm G' M).
        { pose proof (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hm _]; exact Hm. }
        exact (proj1 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
      * apply (forall_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
        intro His.
        set (w := wit_bexists G s tau u (FmNot body)).
        assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto; [apply is_Delta0_Not; exact HD0b | apply wf_fm_Not; exact Hwb]).
        exists w; repeat split; [exact Hw | |].
        -- pose proof (not_bforall_to_bexists_not_muIPV G s tau u body Hs Hu HD0b Hwb) as H1.
           pose proof (wit_bexists_spec G s tau u (FmNot body) Hs Ht His Hu (is_Delta0_Not _ HD0b) (wf_fm_Not _ _ Hwb)) as H2.
           fold w in H2.
           assert (H3 : muIPV_prv G (FmImp (FmAnd (FmSub s tau w u) (fm_subst0 w (FmNot body))) (FmNot (fm_subst0 w M)))).
           { assert (HeqM : fm_subst0 w M = FmImp (FmSub s tau w u) (fm_subst0 w body)).
             { unfold M, fm_subst0; simpl; rewrite tm_subst_scons0_shift; reflexivity. }
             rewrite HeqM; change (fm_subst0 w (FmNot body)) with (FmNot (fm_subst0 w body)).
             assert (HwSub : wf_fm G (FmSub s tau w u)) by (apply WF_Sub; auto).
             assert (HwBw : wf_fm G (fm_subst0 w body)) by (eapply wf_fm_subst0; eauto).
             apply ipv_to_prv, ND_ImpI; [apply WF_And; [exact HwSub | apply wf_fm_Not; exact HwBw] | apply ND_ImpI; [apply WF_Imp; auto |]].
             set (D2 := [FmImp (FmSub s tau w u) (fm_subst0 w body); FmAnd (FmSub s tau w u) (FmNot (fm_subst0 w body))]).
             assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Imp; auto | constructor; [apply WF_And; [exact HwSub | apply wf_fm_Not; exact HwBw] | constructor]]).
             eapply ND_ImpE;
               [ apply (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD2 (or_intror (or_introl eq_refl))))
               | eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity] | apply (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD2 (or_intror (or_introl eq_refl))))] ]. }
           eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H1 |].
           eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H2 | exact H3].
        -- apply (proj2 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
    + (* D0_BExistsSub s tau u body *)
      destruct (wf_fm_BExistsSub_inv _ _ _ _ _ HwA) as [Hs [Ht [Hu Hwb]]].
      set (M := FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) body).
      assert (HwM : wf_fm (s :: G) M)
        by (apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwb]).
      assert (HD0M : is_Delta0 M) by (apply D0_And; [apply D0_Sub | exact HD0b]).
      assert (HszM : fm_sz M <= n') by (unfold FmBExistsSub in Hsz; simpl in Hsz; unfold M; simpl; lia).
      split; intro Hor.
      * apply (exists_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
        intro His.
        set (w := wit_bexists G s tau u body).
        assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto).
        exists w; repeat split; [exact Hw | |].
        -- pose proof (wit_bexists_spec G s tau u body Hs Ht His Hu HD0b Hwb) as Hspec; fold w in Hspec.
           assert (HeqM : fm_subst0 w M = FmAnd (FmSub s tau w u) (fm_subst0 w body))
             by (unfold M, fm_subst0; simpl; rewrite tm_subst_scons0_shift; reflexivity).
           rewrite HeqM; exact Hspec.
        -- apply (proj1 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
      * apply (exists_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
        intros G' Gamma' Hc' Hi' HwfG' Hor'.
        assert (HwM' : wf_fm G' M).
        { pose proof (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hnm _].
          destruct (wf_fm_imp_inv _ _ _ Hnm) as [Hm _]; exact Hm. }
        exact (proj2 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
    + (* D0_BForallStrictSub s tau u body *)
      destruct (ty_eqb s tau) eqn:Est.
      * apply ty_eqb_eq in Est; subst tau.
        destruct (wf_fm_BForallStrictSub_same_inv _ _ _ _ HwA) as [Hs [Hu Hwb]].
        set (Neq := FmNot (FmEq s (TmVar 0) (tm_shift u))).
        set (M := FmImp (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) Neq) body).
        assert (HwNeq : wf_fm (s :: G) Neq)
          by (apply wf_fm_Not, WF_Eq; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        assert (HwM : wf_fm (s :: G) M)
          by (apply WF_Imp; [apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact HwNeq] | exact Hwb]).
        assert (HD0M : is_Delta0 M) by (apply D0_Imp; [apply D0_And; [apply D0_Sub | apply is_Delta0_Not, D0_Eq] | exact HD0b]).
        assert (HeqA : FmBForallStrictSub s s u body = FmForall s M)
          by (unfold FmBForallStrictSub, FmStrictSub; rewrite ty_eqb_refl; reflexivity).
        rewrite HeqA in Hsz, HwA |- *.
        assert (HszM : fm_sz M <= n') by (change (S (fm_sz M) <= S n') in Hsz; lia).
        split; intro Hor.
        -- apply (forall_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intros G' Gamma' Hc' Hi' HwfG' Hor'.
           assert (HwM' : wf_fm G' M)
             by (destruct (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hm _]; exact Hm).
           exact (proj1 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
        -- apply (forall_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intro His.
           set (body' := FmImp Neq body).
           assert (HD0b' : is_Delta0 body') by (apply D0_Imp; [apply is_Delta0_Not, D0_Eq | exact HD0b]).
           assert (Hwb' : wf_fm (s :: G) body') by (apply WF_Imp; auto).
           set (w := wit_bexists G s s u (FmNot body')).
           assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto; [apply is_Delta0_Not; exact HD0b' | apply wf_fm_Not; exact Hwb']).
           exists w; repeat split; [exact Hw | |].
           ++ assert (Hcur : muIPV_prv G (FmImp (FmNot (FmForall s M)) (FmNot (FmBForallSub s s u body')))).
              { apply ipv_to_prv, ND_ImpI; [apply wf_fm_Not; exact HwA | apply ND_ImpI; [eapply wf_fm_BForallSub; eauto |]].
                set (D2 := [FmBForallSub s s u body'; FmNot (FmForall s M)]).
                assert (HD2 : Forall (wf_fm G) D2) by (constructor; [eapply wf_fm_BForallSub; eauto | constructor; [apply wf_fm_Not; exact HwA | constructor]]).
                eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | right; left; reflexivity] |].
                apply ND_ForallI; [exact Hs | exact Hc | exact HD2 |].
                apply ND_ImpI; [apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact HwNeq] |].
                set (G1 := s :: G); set (D3 := FmAnd (FmSub s s (TmVar 0) (tm_shift u)) Neq :: map fm_shift D2).
                assert (HD3 : Forall (wf_fm G1) D3)
                  by (constructor; [apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact HwNeq] | apply Forall_map_fm_shift; auto]).
                assert (Hall1 : muIPV_nd G1 D3 (FmBForallSub s s (tm_shift u) (fm_ren (up_ren S) body')))
                  by (unfold tm_shift; rewrite <- fm_ren_BForallSub; apply ND_Hyp; [apply wf_ctx_cons; auto | exact HD3 | right; left; reflexivity]).
                pose proof (nd_bforall_sub_elim Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                              G1 D3 s s (TmVar 0) (tm_shift u) (fm_ren (up_ren S) body')
                              (T_Var G1 0 s (wf_ctx_cons s G Hs Hc) eq_refl) (has_type_weaken _ _ _ _ Hs Hu) Hall1
                              (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ (wf_ctx_cons s G Hs Hc) HD3 (or_introl eq_refl)))) as Hres.
                assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) body') = body')
                  by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar body'); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
                rewrite Heq0 in Hres.
                eapply ND_ImpE; [exact Hres | exact (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ (wf_ctx_cons s G Hs Hc) HD3 (or_introl eq_refl)))]. }
              pose proof (not_bforall_to_bexists_not_muIPV G s s u body' Hs Hu HD0b' Hwb') as H1.
              pose proof (wit_bexists_spec G s s u (FmNot body') Hs Hs His Hu (is_Delta0_Not _ HD0b') (wf_fm_Not _ _ Hwb')) as H2; fold w in H2.
              assert (H3 : muIPV_prv G (FmImp (FmAnd (FmSub s s w u) (fm_subst0 w (FmNot body'))) (FmNot (fm_subst0 w M)))).
              { assert (HeqM : fm_subst0 w M = FmImp (FmAnd (FmSub s s w u) (FmNot (FmEq s w u))) (fm_subst0 w body))
                  by (unfold M, Neq, fm_subst0; simpl; rewrite !tm_subst_scons0_shift; reflexivity).
                assert (HeqB : fm_subst0 w (FmNot body') = FmNot (FmImp (FmNot (FmEq s w u)) (fm_subst0 w body)))
                  by (unfold body', Neq, fm_subst0; simpl; rewrite !tm_subst_scons0_shift; reflexivity).
                rewrite HeqM, HeqB.
                assert (HwS : wf_fm G (FmSub s s w u)) by (apply WF_Sub; auto).
                assert (HwN : wf_fm G (FmNot (FmEq s w u))) by (apply wf_fm_Not, WF_Eq; auto).
                assert (HwBw : wf_fm G (fm_subst0 w body)) by (eapply wf_fm_subst0; eauto).
                apply ipv_to_prv, ND_ImpI; [apply WF_And; [exact HwS | apply wf_fm_Not, WF_Imp; auto] | apply ND_ImpI; [apply WF_Imp; [apply WF_And; auto | exact HwBw] |]].
                set (D2 := [FmImp (FmAnd (FmSub s s w u) (FmNot (FmEq s w u))) (fm_subst0 w body);
                            FmAnd (FmSub s s w u) (FmNot (FmImp (FmNot (FmEq s w u)) (fm_subst0 w body)))]).
                assert (HD2 : Forall (wf_fm G) D2)
                  by (constructor; [apply WF_Imp; [apply WF_And; auto | exact HwBw] | constructor; [apply WF_And; [exact HwS | apply wf_fm_Not, WF_Imp; auto] | constructor]]).
                eapply ND_ImpE;
                  [ apply (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD2 (or_intror (or_introl eq_refl))))
                  | apply ND_ImpI; [exact HwN |];
                    set (D3 := FmNot (FmEq s w u) :: D2); assert (HD3 : Forall (wf_fm G) D3) by (constructor; auto);
                    eapply ND_ImpE;
                      [ apply ND_Hyp; [exact Hc | exact HD3 | right; left; reflexivity]
                      | apply ND_AndI;
                          [ apply (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD3 (or_intror (or_intror (or_introl eq_refl)))))
                          | apply ND_Hyp; [exact Hc | exact HD3 | left; reflexivity] ] ] ]. }
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hcur |].
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H1 |].
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H2 | exact H3].
           ++ apply (proj2 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
      * (* s <> tau: FmBForallStrictSub = FmBForallSub *)
        rewrite (FmBForallStrictSub_diff s tau u body Est) in Hsz, HwA |- *.
        destruct (wf_fm_BForallSub_inv _ _ _ _ _ HwA) as [Hs [Ht [Hu Hwb]]].
        set (M := FmImp (FmSub s tau (TmVar 0) (tm_shift u)) body).
        assert (HwM : wf_fm (s :: G) M)
          by (apply WF_Imp; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwb]).
        assert (HD0M : is_Delta0 M) by (apply D0_Imp; [apply D0_Sub | exact HD0b]).
        assert (HszM : fm_sz M <= n') by (unfold FmBForallSub in Hsz; simpl in Hsz; unfold M; simpl; lia).
        split; intro Hor.
        -- apply (forall_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intros G' Gamma' Hc' Hi' HwfG' Hor'.
           assert (HwM' : wf_fm G' M)
             by (destruct (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hm _]; exact Hm).
           exact (proj1 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
        -- apply (forall_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intro His.
           set (w := wit_bexists G s tau u (FmNot body)).
           assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto; [apply is_Delta0_Not; exact HD0b | apply wf_fm_Not; exact Hwb]).
           exists w; repeat split; [exact Hw | |].
           ++ pose proof (not_bforall_to_bexists_not_muIPV G s tau u body Hs Hu HD0b Hwb) as H1.
              pose proof (wit_bexists_spec G s tau u (FmNot body) Hs Ht His Hu (is_Delta0_Not _ HD0b) (wf_fm_Not _ _ Hwb)) as H2; fold w in H2.
              assert (H3 : muIPV_prv G (FmImp (FmAnd (FmSub s tau w u) (fm_subst0 w (FmNot body))) (FmNot (fm_subst0 w M)))).
              { assert (HeqM : fm_subst0 w M = FmImp (FmSub s tau w u) (fm_subst0 w body))
                  by (unfold M, fm_subst0; simpl; rewrite tm_subst_scons0_shift; reflexivity).
                rewrite HeqM; change (fm_subst0 w (FmNot body)) with (FmNot (fm_subst0 w body)).
                assert (HwSub : wf_fm G (FmSub s tau w u)) by (apply WF_Sub; auto).
                assert (HwBw : wf_fm G (fm_subst0 w body)) by (eapply wf_fm_subst0; eauto).
                apply ipv_to_prv, ND_ImpI; [apply WF_And; [exact HwSub | apply wf_fm_Not; exact HwBw] | apply ND_ImpI; [apply WF_Imp; auto |]].
                set (D2 := [FmImp (FmSub s tau w u) (fm_subst0 w body); FmAnd (FmSub s tau w u) (FmNot (fm_subst0 w body))]).
                assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Imp; auto | constructor; [apply WF_And; [exact HwSub | apply wf_fm_Not; exact HwBw] | constructor]]).
                eapply ND_ImpE;
                  [ apply (ND_AndE2 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD2 (or_intror (or_introl eq_refl))))
                  | eapply ND_ImpE; [apply ND_Hyp; [exact Hc | exact HD2 | left; reflexivity] | apply (ND_AndE1 _ _ _ _ _ _ (ND_Hyp Intuitionistic _ _ _ _ Hc HD2 (or_intror (or_introl eq_refl))))] ]. }
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H1 |].
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact H2 | exact H3].
           ++ apply (proj2 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
    + (* D0_BExistsStrictSub s tau u body *)
      destruct (ty_eqb s tau) eqn:Est.
      * apply ty_eqb_eq in Est; subst tau.
        destruct (wf_fm_BExistsStrictSub_same_inv _ _ _ _ HwA) as [Hs [Hu Hwb]].
        set (Neq := FmNot (FmEq s (TmVar 0) (tm_shift u))).
        set (M := FmAnd (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) Neq) body).
        assert (HwNeq : wf_fm (s :: G) Neq)
          by (apply wf_fm_Not, WF_Eq; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto]).
        assert (HwM : wf_fm (s :: G) M)
          by (apply WF_And; [apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact HwNeq] | exact Hwb]).
        assert (HD0M : is_Delta0 M) by (apply D0_And; [apply D0_And; [apply D0_Sub | apply is_Delta0_Not, D0_Eq] | exact HD0b]).
        assert (HeqA : FmBExistsStrictSub s s u body = FmExists s M)
          by (unfold FmBExistsStrictSub, FmStrictSub; rewrite ty_eqb_refl; reflexivity).
        rewrite HeqA in Hsz, HwA |- *.
        assert (HszM : fm_sz M <= n') by (change (S (fm_sz M) <= S n') in Hsz; lia).
        split; intro Hor.
        -- apply (exists_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intro His.
           set (body' := FmAnd Neq body).
           assert (HD0b' : is_Delta0 body') by (apply D0_And; [apply is_Delta0_Not, D0_Eq | exact HD0b]).
           assert (Hwb' : wf_fm (s :: G) body') by (apply WF_And; auto).
           set (w := wit_bexists G s s u body').
           assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto).
           exists w; repeat split; [exact Hw | |].
           ++ assert (Hassoc1 : muIPV_prv G (FmImp (FmExists s M) (FmBExistsSub s s u body'))).
              { apply H_ExistsElim; [exact Hs | eapply wf_fm_BExistsSub; eauto |].
                set (G1 := s :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
                apply ipv_to_prv, ND_ImpI; [exact HwM |].
                set (D1 := [M]); assert (HD1 : Forall (wf_fm G1) D1) by (constructor; auto).
                pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hc1 HD1 (or_introl eq_refl)) as Hm.
                assert (HwUp : wf_fm (s :: G1) (fm_ren (up_ren S) (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) body')))
                  by (apply (wf_fm_ren G1 (s :: G1) (up_ren S) _); [apply WF_And; [apply WF_Sub; [apply T_Var; [exact Hc1 | reflexivity] | apply has_type_weaken; auto] | exact Hwb'] | apply wf_ctx_cons; auto | intros [|k] a Hk; exact Hk]).
                change (fm_shift (FmBExistsSub s s u body'))
                  with (FmExists s (fm_ren (up_ren S) (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) body'))).
                eapply (ND_ExistsI _ _ G1 D1 s _ (TmVar 0) HwUp (T_Var G1 0 s Hc1 eq_refl)).
                assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) body')) =
                               FmAnd (FmSub s s (TmVar 0) (tm_shift u)) body')
                  by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar (FmAnd (FmSub s s (TmVar 0) (tm_shift u)) body')); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
                rewrite Heq0.
                apply ND_AndI;
                  [ exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hm))
                  | apply ND_AndI; [exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE1 _ _ _ _ _ _ Hm)) | exact (ND_AndE2 _ _ _ _ _ _ Hm)] ]. }
              pose proof (wit_bexists_spec G s s u body' Hs Hs His Hu HD0b' Hwb') as Hspec; fold w in Hspec.
              assert (Hassoc2 : muIPV_prv G (FmImp (FmAnd (FmSub s s w u) (fm_subst0 w body')) (fm_subst0 w M))).
              { assert (HeqM : fm_subst0 w M = FmAnd (FmAnd (FmSub s s w u) (FmNot (FmEq s w u))) (fm_subst0 w body))
                  by (unfold M, Neq, fm_subst0; simpl; rewrite !tm_subst_scons0_shift; reflexivity).
                assert (HeqB : fm_subst0 w body' = FmAnd (FmNot (FmEq s w u)) (fm_subst0 w body))
                  by (unfold body', Neq, fm_subst0; simpl; rewrite !tm_subst_scons0_shift; reflexivity).
                rewrite HeqM, HeqB.
                assert (HwS : wf_fm G (FmSub s s w u)) by (apply WF_Sub; auto).
                assert (HwN : wf_fm G (FmNot (FmEq s w u))) by (apply wf_fm_Not, WF_Eq; auto).
                assert (HwBw : wf_fm G (fm_subst0 w body)) by (eapply wf_fm_subst0; eauto).
                apply ipv_to_prv, ND_ImpI; [apply WF_And; [exact HwS | apply WF_And; auto] |].
                set (D1 := [FmAnd (FmSub s s w u) (FmAnd (FmNot (FmEq s w u)) (fm_subst0 w body))]).
                assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_And; [exact HwS | apply WF_And; auto] | constructor]).
                pose proof (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hc HD1 (or_introl eq_refl)) as Hp.
                apply ND_AndI;
                  [ apply ND_AndI; [exact (ND_AndE1 _ _ _ _ _ _ Hp) | exact (ND_AndE1 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hp))]
                  | exact (ND_AndE2 _ _ _ _ _ _ (ND_AndE2 _ _ _ _ _ _ Hp)) ]. }
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hassoc1 |].
              eapply (h_imp_trans Intuitionistic _ (muPV_axiom_wf Intuitionistic)); [exact Hspec | exact Hassoc2].
           ++ apply (proj1 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
        -- apply (exists_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intros G' Gamma' Hc' Hi' HwfG' Hor'.
           assert (HwM' : wf_fm G' M).
           { destruct (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hnm _].
             destruct (wf_fm_imp_inv _ _ _ Hnm) as [Hm _]; exact Hm. }
           exact (proj2 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
      * (* s <> tau: FmBExistsStrictSub = FmBExistsSub *)
        rewrite (FmBExistsStrictSub_diff s tau u body Est) in Hsz, HwA |- *.
        destruct (wf_fm_BExistsSub_inv _ _ _ _ _ HwA) as [Hs [Ht [Hu Hwb]]].
        set (M := FmAnd (FmSub s tau (TmVar 0) (tm_shift u)) body).
        assert (HwM : wf_fm (s :: G) M)
          by (apply WF_And; [apply WF_Sub; [apply T_Var; [apply wf_ctx_cons; auto | reflexivity] | apply has_type_weaken; auto] | exact Hwb]).
        assert (HD0M : is_Delta0 M) by (apply D0_And; [apply D0_Sub | exact HD0b]).
        assert (HszM : fm_sz M <= n') by (unfold FmBExistsSub in Hsz; simpl in Hsz; unfold M; simpl; lia).
        split; intro Hor.
        -- apply (exists_Delta0_pos_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intro His.
           set (w := wit_bexists G s tau u body).
           assert (Hw : has_type G w s) by (apply has_type_wit_bexists; auto).
           exists w; repeat split; [exact Hw | |].
           ++ pose proof (wit_bexists_spec G s tau u body Hs Ht His Hu HD0b Hwb) as Hspec; fold w in Hspec.
              assert (HeqM : fm_subst0 w M = FmAnd (FmSub s tau w u) (fm_subst0 w body))
                by (unfold M, fm_subst0; simpl; rewrite tm_subst_scons0_shift; reflexivity).
              rewrite HeqM; exact Hspec.
           ++ apply (proj1 (IHn (fm_subst0 w M) ltac:(rewrite fm_sz_subst0; exact HszM) (is_Delta0_subst0 w M HD0M) G Gamma Hc Hi (wf_fm_subst0 G s w M HwM Hw) HwfG)).
        -- apply (exists_Delta0_neg_step G s M Gamma Hc Hi Hs HwM HwfG); [| exact Hor].
           intros G' Gamma' Hc' Hi' HwfG' Hor'.
           assert (HwM' : wf_fm G' M).
           { destruct (wf_fm_or_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Intuitionistic) Hor')) as [Hnm _].
             destruct (wf_fm_imp_inv _ _ _ Hnm) as [Hm _]; exact Hm. }
           exact (proj2 (IHn M HszM HD0M G' Gamma' Hc' Hi' HwM' HwfG') Hor').
Qed.

(** *** Embedding Classical [\mu\mathsf{PV}] Derivations into [tait_prv] *)

Local Ltac solve_in :=
  repeat ((left; reflexivity) || right).

Local Ltac solve_wf_nnf :=
  repeat match goal with
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) => apply Forall_cons
  | |- wf_nnf _ (NAnd _ _) => split
  | |- wf_nnf _ (NOr _ _) => split
  | |- wf_nnf _ (nnf_neg _) => apply wf_nnf_neg
  end; auto.

Local Lemma tait_id_in : forall A G Gamma,
  wf_nnf G A ->
  Forall (wf_nnf G) Gamma ->
  In A Gamma ->
  In (nnf_neg A) Gamma ->
  exists d, tait_prv 0 d G Gamma.
Proof.
  intros A G Gamma HwA HwfG HinA HinNA.
  destruct (tait_id A G Gamma HwA HwfG) as [d Hd].
  exists d; apply (tait_subseq 0 d _ _ Hd Gamma HwfG).
  intros X [<- | [<- | HX]]; auto.
Qed.

Local Lemma tait_or_step : forall rk G Gamma A B,
  Forall (wf_nnf G) Gamma ->
  In (NOr A B) Gamma ->
  (exists d, tait_prv rk d G (A :: B :: Gamma)) ->
  exists d, tait_prv rk d G Gamma.
Proof.
  intros rk G Gamma A B Hwf Hin [d Hd]; exists (S d); apply T_Or with (A := A) (B := B); auto.
Qed.

Local Lemma tait_and_step : forall rk G Gamma A B,
  Forall (wf_nnf G) Gamma ->
  In (NAnd A B) Gamma ->
  (exists d, tait_prv rk d G (A :: Gamma)) ->
  (exists d, tait_prv rk d G (B :: Gamma)) ->
  exists d, tait_prv rk d G Gamma.
Proof.
  intros rk G Gamma A B Hwf Hin [d1 Hd1] [d2 Hd2].
  exists (S (Nat.max d1 d2)); apply T_And with (A := A) (B := B); auto;
    [apply (tait_depth_mono rk d1); [exact Hd1 | lia] | apply (tait_depth_mono rk d2); [exact Hd2 | lia]].
Qed.

Lemma muPV_to_tait : forall G phi,
  muPV_prv G phi ->
  forallb is_inhabited G = true ->
  exists rk d, tait_prv rk d G [tr_nnf phi].
Proof.
  intros G phi Hprv; induction Hprv; intro Hi.
  - (* H_Ax *)
    pose proof (muPV_axiom_wf Classical G phi H) as Hwphi.
    pose proof (wf_fm_wf_ctx _ _ Hwphi) as Hc.
    pose proof (muPV_axiom_Delta0 Classical G phi H) as HD0.
    pose proof (muPV_classical_ax_in_muIPV G phi H) as Hipv.
    assert (Hor : muIPV_prv G (FmOr phi (disj_lits [])))
      by (eapply H_MP; [exact Hipv | apply H_OrI1; [exact Hwphi | apply WF_Bot; exact Hc]]).
    destruct (proj1 (Delta0_pos_neg_to_tait0 (fm_sz phi) phi (Nat.le_refl _) HD0 G [] Hc Hi Hwphi (Forall_nil _)) Hor) as [d Hd].
    exists 0, d; exact Hd.
  - (* H_Top *)
    exists 0, 0; apply T_Top; [exact H | exact Hi | constructor; [simpl; split; auto | constructor] | left; reflexivity].
  - (* H_BotE *)
    pose proof (wf_fm_wf_ctx _ _ H) as Hc.
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    exists 0, 1; change (tr_nnf (FmImp FmBot phi)) with (NOr NTop (tr_nnf phi)).
    apply T_Or with (A := NTop) (B := tr_nnf phi);
      [ constructor; [simpl; split; [split; auto | exact HwA] | constructor] | left; reflexivity
      | apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | constructor; [exact HwA | constructor; [simpl; split; [split; auto | exact HwA] | constructor]]] | left; reflexivity] ].
  - (* H_K *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp phi (FmImp psi phi))) with (NOr (nnf_neg A) (NOr (nnf_neg B) A)).
    apply tait_or_step with (A := nnf_neg A) (B := NOr (nnf_neg B) A); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg B) (B := A); [solve_wf_nnf | solve_in |].
    apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
  - (* H_S *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    pose proof (wf_nnf_tr_nnf G chi H1 Hi) as HwC.
    exists 0.
    change (tr_nnf (FmImp (FmImp phi (FmImp psi chi)) (FmImp (FmImp phi psi) (FmImp phi chi))))
      with (NOr (NAnd (nnf_neg (nnf_neg (tr_nnf phi))) (NAnd (nnf_neg (nnf_neg (tr_nnf psi))) (nnf_neg (tr_nnf chi))))
                (NOr (NAnd (nnf_neg (nnf_neg (tr_nnf phi))) (nnf_neg (tr_nnf psi)))
                     (NOr (nnf_neg (tr_nnf phi)) (tr_nnf chi)))).
    rewrite !nnf_neg_invol.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *; set (C := tr_nnf chi) in *.
    apply tait_or_step with (A := NAnd A (NAnd B (nnf_neg C))) (B := NOr (NAnd A (nnf_neg B)) (NOr (nnf_neg A) C)); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := NAnd A (nnf_neg B)) (B := NOr (nnf_neg A) C); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg A) (B := C); [solve_wf_nnf | solve_in |].
    apply tait_and_step with (A := A) (B := nnf_neg B); [solve_wf_nnf | solve_in | |].
    + apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
    + apply tait_and_step with (A := A) (B := NAnd B (nnf_neg C)); [solve_wf_nnf | solve_in | |].
      * apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
      * apply tait_and_step with (A := B) (B := nnf_neg C); [solve_wf_nnf | solve_in | |].
        -- apply (tait_id_in B); [exact HwB | solve_wf_nnf | solve_in | solve_in].
        -- apply (tait_id_in C); [exact HwC | solve_wf_nnf | solve_in | solve_in].
  - (* H_AndI *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp phi (FmImp psi (FmAnd phi psi))))
      with (NOr (nnf_neg A) (NOr (nnf_neg B) (NAnd A B))).
    apply tait_or_step with (A := nnf_neg A) (B := NOr (nnf_neg B) (NAnd A B)); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg B) (B := NAnd A B); [solve_wf_nnf | solve_in |].
    apply tait_and_step with (A := A) (B := B); [solve_wf_nnf | solve_in | |].
    + apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
    + apply (tait_id_in B); [exact HwB | solve_wf_nnf | solve_in | solve_in].
  - (* H_AndE1 *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp (FmAnd phi psi) phi))
      with (NOr (NOr (nnf_neg A) (nnf_neg B)) A).
    apply tait_or_step with (A := NOr (nnf_neg A) (nnf_neg B)) (B := A); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg A) (B := nnf_neg B); [solve_wf_nnf | solve_in |].
    apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
  - (* H_AndE2 *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp (FmAnd phi psi) psi))
      with (NOr (NOr (nnf_neg A) (nnf_neg B)) B).
    apply tait_or_step with (A := NOr (nnf_neg A) (nnf_neg B)) (B := B); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg A) (B := nnf_neg B); [solve_wf_nnf | solve_in |].
    apply (tait_id_in B); [exact HwB | solve_wf_nnf | solve_in | solve_in].
  - (* H_OrI1 *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp phi (FmOr phi psi)))
      with (NOr (nnf_neg A) (NOr A B)).
    apply tait_or_step with (A := nnf_neg A) (B := NOr A B); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := A) (B := B); [solve_wf_nnf | solve_in |].
    apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
  - (* H_OrI2 *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *.
    exists 0; change (tr_nnf (FmImp psi (FmOr phi psi)))
      with (NOr (nnf_neg B) (NOr A B)).
    apply tait_or_step with (A := nnf_neg B) (B := NOr A B); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := A) (B := B); [solve_wf_nnf | solve_in |].
    apply (tait_id_in B); [exact HwB | solve_wf_nnf | solve_in | solve_in].
  - (* H_OrE *)
    pose proof (wf_nnf_tr_nnf G phi H Hi) as HwA.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwB.
    pose proof (wf_nnf_tr_nnf G chi H1 Hi) as HwC.
    exists 0.
    change (tr_nnf (FmImp (FmImp phi chi) (FmImp (FmImp psi chi) (FmImp (FmOr phi psi) chi))))
      with (NOr (NAnd (nnf_neg (nnf_neg (tr_nnf phi))) (nnf_neg (tr_nnf chi)))
                (NOr (NAnd (nnf_neg (nnf_neg (tr_nnf psi))) (nnf_neg (tr_nnf chi)))
                     (NOr (NAnd (nnf_neg (tr_nnf phi)) (nnf_neg (tr_nnf psi))) (tr_nnf chi)))).
    rewrite !nnf_neg_invol.
    set (A := tr_nnf phi) in *; set (B := tr_nnf psi) in *; set (C := tr_nnf chi) in *.
    apply tait_or_step with (A := NAnd A (nnf_neg C)) (B := NOr (NAnd B (nnf_neg C)) (NOr (NAnd (nnf_neg A) (nnf_neg B)) C)); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := NAnd B (nnf_neg C)) (B := NOr (NAnd (nnf_neg A) (nnf_neg B)) C); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := NAnd (nnf_neg A) (nnf_neg B)) (B := C); [solve_wf_nnf | solve_in |].
    apply tait_and_step with (A := nnf_neg A) (B := nnf_neg B); [solve_wf_nnf | solve_in | |].
    + apply tait_and_step with (A := A) (B := nnf_neg C); [solve_wf_nnf | solve_in | |].
      * apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
      * apply (tait_id_in C); [exact HwC | solve_wf_nnf | solve_in | solve_in].
    + apply tait_and_step with (A := B) (B := nnf_neg C); [solve_wf_nnf | solve_in | |].
      * apply (tait_id_in B); [exact HwB | solve_wf_nnf | solve_in | solve_in].
      * apply (tait_id_in C); [exact HwC | solve_wf_nnf | solve_in | solve_in].
  - (* H_LEM *)
    pose proof (wf_fm_wf_ctx _ _ H0) as Hc.
    pose proof (wf_nnf_tr_nnf G phi H0 Hi) as HwA.
    set (A := tr_nnf phi) in *.
    assert (HwBot : wf_nnf G NBot) by (simpl; split; auto).
    exists 0; change (tr_nnf (FmOr phi (FmNot phi))) with (NOr A (NOr (nnf_neg A) NBot)).
    apply tait_or_step with (A := A) (B := NOr (nnf_neg A) NBot); [solve_wf_nnf | solve_in |].
    apply tait_or_step with (A := nnf_neg A) (B := NBot); [solve_wf_nnf | solve_in |].
    apply (tait_id_in A); [exact HwA | solve_wf_nnf | solve_in | solve_in].
  - (* H_ForallElim *)
    pose proof (has_type_wf_ctx _ _ _ H0) as Hc.
    pose proof (has_type_closed _ _ _ H0) as Hcs.
    pose proof (inhabited_ctx_no_empty_term G t sigma Hc Hi H0) as His.
    assert (Hi1 : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
    pose proof (wf_nnf_tr_nnf (sigma :: G) phi H Hi1) as HwA.
    pose proof (wf_nnf_subst0 G sigma t (tr_nnf phi) H0 HwA) as HwAt.
    exists 0.
    unfold tr_nnf at 1; simpl elim_empty_fm; rewrite His; simpl fm_to_nnf; simpl nnf_neg.
    fold (tr_nnf phi); fold (tr_nnf (fm_subst0 t phi)); rewrite tr_nnf_subst0.
    set (A := tr_nnf phi) in *.
    assert (HwEx : wf_nnf G (NExists sigma (nnf_neg A))) by (simpl; repeat split; auto; apply wf_nnf_neg; exact HwA).
    apply tait_or_step with (A := NExists sigma (nnf_neg A)) (B := nnf_subst0 t A); [solve_wf_nnf | solve_in |].
    assert (HsubN : nnf_subst0 t (nnf_neg A) = nnf_neg (nnf_subst0 t A)) by (unfold nnf_subst0; apply nnf_neg_subst).
    destruct (tait_id_in (nnf_subst0 t A) G
                (nnf_neg (nnf_subst0 t A) :: NExists sigma (nnf_neg A) :: nnf_subst0 t A :: NOr (NExists sigma (nnf_neg A)) (nnf_subst0 t A) :: [])
                HwAt ltac:(solve_wf_nnf) ltac:(solve_in) ltac:(solve_in)) as [d0 Hd0].
    exists (S d0); apply T_Exists with (sigma := sigma) (A := nnf_neg A) (t := t);
      [solve_wf_nnf | solve_in | exact H0 | rewrite HsubN; exact Hd0].
  - (* H_ExistsIntro *)
    pose proof (has_type_wf_ctx _ _ _ H0) as Hc.
    pose proof (has_type_closed _ _ _ H0) as Hcs.
    pose proof (inhabited_ctx_no_empty_term G t sigma Hc Hi H0) as His.
    assert (Hi1 : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
    pose proof (wf_nnf_tr_nnf (sigma :: G) phi H Hi1) as HwA.
    pose proof (wf_nnf_subst0 G sigma t (tr_nnf phi) H0 HwA) as HwAt.
    exists 0.
    unfold tr_nnf at 1; simpl elim_empty_fm; rewrite His; simpl fm_to_nnf.
    fold (tr_nnf phi); fold (tr_nnf (fm_subst0 t phi)); rewrite tr_nnf_subst0.
    set (A := tr_nnf phi) in *.
    assert (HwEx : wf_nnf G (NExists sigma A)) by (simpl; repeat split; auto).
    apply tait_or_step with (A := nnf_neg (nnf_subst0 t A)) (B := NExists sigma A); [solve_wf_nnf | solve_in |].
    destruct (tait_id_in (nnf_subst0 t A) G
                (nnf_subst0 t A :: nnf_neg (nnf_subst0 t A) :: NExists sigma A :: NOr (nnf_neg (nnf_subst0 t A)) (NExists sigma A) :: [])
                HwAt ltac:(solve_wf_nnf) ltac:(solve_in) ltac:(solve_in)) as [d0 Hd0].
    exists (S d0); apply T_Exists with (sigma := sigma) (A := A) (t := t);
      [solve_wf_nnf | solve_in | exact H0 | exact Hd0].
  - (* H_EqRefl *)
    pose proof (has_type_wf_ctx _ _ _ H) as Hc.
    pose proof (has_type_closed _ _ _ H) as Hcs.
    pose proof (inhabited_ctx_no_empty_term G t sigma Hc Hi H) as His.
    exists 0, 0; apply T_LitAx;
      [ exact Hc | exact Hi | constructor; [simpl; repeat split; auto | constructor]
      | simpl; eapply H_MP; [apply H_EqRefl; exact H | apply H_OrI1; [apply WF_Eq; auto | apply WF_Bot; exact Hc]] ].
  - (* H_EqRepl *)
    pose proof (has_type_wf_ctx _ _ _ H) as Hc.
    pose proof (has_type_closed _ _ _ H) as Hcs.
    pose proof (inhabited_ctx_no_empty_term G s sigma Hc Hi H) as His.
    assert (Hi1 : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
    pose proof (wf_nnf_tr_nnf (sigma :: G) phi H1 Hi1) as HwA.
    pose proof (wf_nnf_subst0 G sigma s (tr_nnf phi) H HwA) as HwAs.
    pose proof (wf_nnf_subst0 G sigma t (tr_nnf phi) H0 HwA) as HwAt.
    exists 0.
    change (tr_nnf (FmImp (FmEq sigma s t) (FmImp (fm_subst0 s phi) (fm_subst0 t phi))))
      with (NOr (NLitNeg sigma s t) (NOr (nnf_neg (tr_nnf (fm_subst0 s phi))) (tr_nnf (fm_subst0 t phi)))).
    rewrite !tr_nnf_subst0.
    assert (HwLit : wf_nnf G (NLitNeg sigma s t)) by (simpl; repeat split; auto).
    assert (HwNAs : wf_nnf G (nnf_neg (nnf_subst0 s (tr_nnf phi)))) by (apply wf_nnf_neg; exact HwAs).
    set (TopF := NOr (NLitNeg sigma s t) (NOr (nnf_neg (nnf_subst0 s (tr_nnf phi))) (nnf_subst0 t (tr_nnf phi)))).
    assert (HwTop : wf_nnf G TopF) by (split; [exact HwLit | split; [exact HwNAs | exact HwAt]]).
    apply tait_or_step with (A := NLitNeg sigma s t) (B := NOr (nnf_neg (nnf_subst0 s (tr_nnf phi))) (nnf_subst0 t (tr_nnf phi)));
      [constructor; [exact HwTop | constructor] | left; reflexivity |].
    apply tait_or_step with (A := nnf_neg (nnf_subst0 s (tr_nnf phi))) (B := nnf_subst0 t (tr_nnf phi));
      [ constructor; [exact HwLit | constructor; [split; [exact HwNAs | exact HwAt] | constructor; [exact HwTop | constructor]]]
      | right; left; reflexivity |].
    destruct (tait_eq_repl (tr_nnf phi) G sigma s t [TopF] Hcs His H H0 HwA (Forall_cons _ HwTop (Forall_nil _))) as [d0 Hd0].
    exists d0; apply (tait_subseq 0 d0 _ _ Hd0);
      [ constructor; [exact HwNAs | constructor; [exact HwAt | constructor; [exact HwLit | constructor; [split; [exact HwNAs | exact HwAt] | constructor; [exact HwTop | constructor]]]]]
      | intros X [<- | [<- | [<- | [<- | []]]]];
          [ right; right; left; reflexivity
          | left; reflexivity
          | right; left; reflexivity
          | right; right; right; right; left; reflexivity ] ].
  - (* H_Weak *)
    simpl in Hi; apply andb_true_iff in Hi as [Hirho HiG].
    destruct (IHHprv HiG) as [rk [d Hd]].
    destruct (tait_wf _ _ _ _ Hd) as [HcG _].
    exists rk, d.
    unfold fm_shift; rewrite tr_nnf_ren.
    exact (tait_ren rk d G [tr_nnf phi] Hd (rho :: G) S (wf_ctx_cons rho G H HcG)
             (ltac:(simpl; rewrite Hirho, HiG; reflexivity)) (fun k a Hnth => Hnth)).
  - (* H_MP *)
    destruct (IHHprv1 Hi) as [rk1 [d1 Hd1]].
    destruct (IHHprv2 Hi) as [rk2 [d2 Hd2]].
    change (tr_nnf (FmImp phi psi)) with (NOr (nnf_neg (tr_nnf phi)) (tr_nnf psi)) in Hd2.
    pose proof (tait_inv_or rk2 d2 G (nnf_neg (tr_nnf phi)) (tr_nnf psi) [] Hd2) as Hd2'.
    destruct (tait_wf _ _ _ _ Hd1) as [_ [_ Hwf1]]; inversion Hwf1 as [|? ? HwA _]; subst.
    destruct (tait_wf _ _ _ _ Hd2') as [_ [_ Hwf2]]; inversion Hwf2 as [|? ? _ Hwf2']; inversion Hwf2' as [|? ? HwB _]; subst.
    set (rk := S (Nat.max rk1 (Nat.max rk2 (nnf_rk (tr_nnf phi))))).
    set (dm := Nat.max d1 d2).
    exists rk, (S dm).
    apply T_Cut with (C := tr_nnf phi);
      [ constructor; [exact HwB | constructor]
      | exact HwA
      | unfold rk; lia
      | apply (tait_depth_mono rk d1 _ _ (tait_rk_mono rk1 rk d1 _ _ ltac:(unfold rk; lia)
                 (tait_subseq rk1 d1 _ _ Hd1 [tr_nnf phi; tr_nnf psi]
                    (Forall_cons _ HwA (Forall_cons _ HwB (Forall_nil _)))
                    (fun X HX => match HX with or_introl E => or_introl E | or_intror Hnil => False_rect _ Hnil end))) dm ltac:(unfold dm; lia))
      | apply (tait_depth_mono rk d2 _ _ (tait_rk_mono rk2 rk d2 _ _ ltac:(unfold rk; lia) Hd2') dm ltac:(unfold dm; lia)) ].
  - (* H_ForallGen *)
    pose proof (wf_fm_wf_ctx _ _ H0) as Hc.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwPsi.
    unfold tr_nnf at 1; simpl elim_empty_fm; destruct (is_inhabited sigma) eqn:His; simpl fm_to_nnf.
    + fold (tr_nnf psi); fold (tr_nnf phi).
      assert (Hi1 : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
      destruct (IHHprv Hi1) as [rk [d Hd]].
      change (tr_nnf (FmImp (fm_shift psi) phi)) with (NOr (nnf_neg (tr_nnf (fm_shift psi))) (tr_nnf phi)) in Hd.
      unfold fm_shift in Hd; rewrite tr_nnf_ren in Hd.
      pose proof (tait_inv_or rk d (sigma :: G) (nnf_neg (nnf_ren S (tr_nnf psi))) (tr_nnf phi) [] Hd) as Hd'.
      destruct (tait_wf _ _ _ _ Hd') as [_ [_ Hwf']]; inversion Hwf' as [|? ? _ Hwf'']; inversion Hwf'' as [|? ? HwPhi _]; subst.
      set (TopF := NOr (nnf_neg (tr_nnf psi)) (NForall sigma (tr_nnf phi))).
      assert (HwFa : wf_nnf G (NForall sigma (tr_nnf phi))) by (simpl; repeat split; auto).
      assert (HwTop : wf_nnf G TopF) by (split; [apply wf_nnf_neg; exact HwPsi | exact HwFa]).
      exists rk, (S (S d)).
      apply T_Or with (A := nnf_neg (tr_nnf psi)) (B := NForall sigma (tr_nnf phi));
        [ constructor; [exact HwTop | constructor] | left; reflexivity |].
      set (G0 := nnf_neg (tr_nnf psi) :: NForall sigma (tr_nnf phi) :: TopF :: []).
      assert (Hwf0 : Forall (wf_nnf G) G0)
        by (constructor; [apply wf_nnf_neg; exact HwPsi | constructor; [exact HwFa | constructor; [exact HwTop | constructor]]]).
      apply T_Forall with (sigma := sigma) (A := tr_nnf phi);
        [ exact Hwf0 | exact H | exact His | right; left; reflexivity |].
      apply (tait_subseq rk d _ _ Hd');
        [ constructor; [exact HwPhi | apply Forall_wf_nnf_map_ren_S; auto]
        | intros X [<- | [<- | []]];
            [ right; left; rewrite nnf_neg_ren; reflexivity
            | left; reflexivity ] ].
    + fold (tr_nnf psi).
      set (TopF := NOr (nnf_neg (tr_nnf psi)) NTop).
      assert (HwTop : wf_nnf G TopF) by (split; [apply wf_nnf_neg; exact HwPsi | simpl; split; auto]).
      exists 0, 1; apply T_Or with (A := nnf_neg (tr_nnf psi)) (B := NTop);
        [ constructor; [exact HwTop | constructor] | left; reflexivity
        | apply T_Top; [exact Hc | exact Hi | constructor; [apply wf_nnf_neg; exact HwPsi | constructor; [simpl; split; auto | constructor; [exact HwTop | constructor]]] | right; left; reflexivity] ].
  - (* H_ExistsElim *)
    pose proof (wf_fm_wf_ctx _ _ H0) as Hc.
    pose proof (wf_nnf_tr_nnf G psi H0 Hi) as HwPsi.
    unfold tr_nnf at 1; simpl elim_empty_fm; destruct (is_inhabited sigma) eqn:His; simpl fm_to_nnf; simpl nnf_neg.
    + fold (tr_nnf psi); fold (tr_nnf phi).
      assert (Hi1 : forallb is_inhabited (sigma :: G) = true) by (simpl; rewrite His, Hi; reflexivity).
      destruct (IHHprv Hi1) as [rk [d Hd]].
      change (tr_nnf (FmImp phi (fm_shift psi))) with (NOr (nnf_neg (tr_nnf phi)) (tr_nnf (fm_shift psi))) in Hd.
      unfold fm_shift in Hd; rewrite tr_nnf_ren in Hd.
      pose proof (tait_inv_or rk d (sigma :: G) (nnf_neg (tr_nnf phi)) (nnf_ren S (tr_nnf psi)) [] Hd) as Hd'.
      destruct (tait_wf _ _ _ _ Hd') as [_ [_ Hwf']]; inversion Hwf' as [|? ? HwNPhi _]; subst.
      set (TopF := NOr (NForall sigma (nnf_neg (tr_nnf phi))) (tr_nnf psi)).
      assert (HwFa : wf_nnf G (NForall sigma (nnf_neg (tr_nnf phi)))) by (simpl; repeat split; auto).
      assert (HwTop : wf_nnf G TopF) by (split; [exact HwFa | exact HwPsi]).
      exists rk, (S (S d)).
      apply T_Or with (A := NForall sigma (nnf_neg (tr_nnf phi))) (B := tr_nnf psi);
        [ constructor; [exact HwTop | constructor] | left; reflexivity |].
      set (G0 := NForall sigma (nnf_neg (tr_nnf phi)) :: tr_nnf psi :: TopF :: []).
      assert (Hwf0 : Forall (wf_nnf G) G0)
        by (constructor; [exact HwFa | constructor; [exact HwPsi | constructor; [exact HwTop | constructor]]]).
      apply T_Forall with (sigma := sigma) (A := nnf_neg (tr_nnf phi));
        [ exact Hwf0 | exact H | exact His | left; reflexivity |].
      apply (tait_subseq rk d _ _ Hd');
        [ constructor; [exact HwNPhi | apply Forall_wf_nnf_map_ren_S; auto]
        | intros X [<- | [<- | []]];
            [ left; reflexivity
            | right; right; left; reflexivity ] ].
    + fold (tr_nnf psi).
      set (TopF := NOr NTop (tr_nnf psi)).
      assert (HwTop : wf_nnf G TopF) by (split; [simpl; split; auto | exact HwPsi]).
      exists 0, 1; apply T_Or with (A := NTop) (B := tr_nnf psi);
        [ constructor; [exact HwTop | constructor] | left; reflexivity
        | apply T_Top; [exact Hc | exact Hi | constructor; [simpl; split; auto | constructor; [exact HwPsi | constructor; [exact HwTop | constructor]]] | left; reflexivity] ].
Qed.

(** *** Herbrand Disjunction Extraction from Cut-Free [tait_prv 0] and Boolean Selector *)

Definition target_ex (B : ty) (c_psi : tm) : nnf :=
  NExists B (NLitPos TyTwo c_psi TmTrue).

Fixpoint disj_insts (c_psi : tm) (ts : list tm) : fm :=
  match ts with
  | [] => FmBot
  | t :: rest => FmOr (FmEq TyTwo (tm_subst0 t c_psi) TmTrue) (disj_insts c_psi rest)
  end.

Lemma wf_fm_disj_insts : forall G B c_psi ts,
  wf_ctx G = true ->
  has_type (B :: G) c_psi TyTwo ->
  Forall (fun t => has_type G t B) ts ->
  wf_fm G (disj_insts c_psi ts).
Proof.
  intros G B c_psi ts Hctx Hc Hfa; induction Hfa as [|t rest Ht _ IH]; simpl;
    [apply WF_Bot; exact Hctx | apply WF_Or; [apply WF_Eq; [eapply has_type_subst0; eauto | apply has_type_True; exact Hctx] | exact IH]].
Qed.

Lemma tait_herbrand_extract : forall d G B c_psi Gamma,
  has_type (B :: G) c_psi TyTwo ->
  tait_prv 0 d G Gamma ->
  (forall X, In X Gamma -> is_lit X = true \/ X = target_ex B c_psi) ->
  exists ts,
    Forall (fun t => has_type G t B) ts /\
    muIPV_prv G (FmOr (disj_lits Gamma) (disj_insts c_psi ts)).
Proof.
  intros d G B c_psi Gamma Hc Hprv.
  remember 0 as rk eqn:Erk.
  revert B c_psi Hc Erk; induction Hprv; intros B0 c_psi Hc Erk Hshape; subst.
  - exists []; split; [constructor |].
    eapply H_MP; [exact H2 | apply H_OrI1; [apply wf_fm_disj_lits; auto | apply WF_Bot; exact H]].
  - destruct (Hshape NTop H2) as [Hlit | Heq]; discriminate.
  - destruct (Hshape (NOr A B) H0) as [Hlit | Heq]; discriminate.
  - destruct (Hshape (NAnd A B) H0) as [Hlit | Heq]; discriminate.
  - destruct (Hshape (NForall sigma A) H2) as [Hlit | Heq]; discriminate.
  - destruct (Hshape (NExists sigma A) H0) as [Hlit | Heq]; [discriminate |].
    unfold target_ex in Heq; inversion Heq; subst sigma A.
    assert (Hshape1 : forall X, In X (nnf_subst0 t (NLitPos TyTwo c_psi TmTrue) :: Gamma) ->
                      is_lit X = true \/ X = target_ex B0 c_psi)
      by (intros X [<- | HX]; [left; reflexivity | apply Hshape; exact HX]).
    destruct (IHHprv B0 c_psi Hc eq_refl Hshape1) as [ts [Hts Hor1]].
    exists (t :: ts); split; [constructor; auto |].
    destruct (tait_wf _ _ _ _ Hprv) as [Hctx [_ Hwf1]].
    inversion Hwf1 as [|? ? _ HwfG]; subst.
    pose proof (wf_fm_disj_lits G Gamma Hctx HwfG) as HwL.
    pose proof (wf_fm_disj_insts G B0 c_psi ts Hctx Hc Hts) as HwD.
    assert (HwEt : wf_fm G (FmEq TyTwo (tm_subst0 t c_psi) TmTrue))
      by (apply WF_Eq; [eapply has_type_subst0; eauto | apply has_type_True; exact Hctx]).
    change (disj_lits (nnf_subst0 t (NLitPos TyTwo c_psi TmTrue) :: Gamma))
      with (FmOr (FmEq TyTwo (tm_subst0 t c_psi) TmTrue) (disj_lits Gamma)) in Hor1.
    simpl disj_insts; apply ipv_to_prv.
    eapply ND_OrE; [apply prv_to_ipv; [exact (Forall_nil _) | exact Hor1] | |].
    + set (D1 := [FmOr (FmEq TyTwo (tm_subst0 t c_psi) TmTrue) (disj_lits Gamma)]).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Or; auto | constructor]).
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity] | |].
      * apply ND_OrI2; [exact HwL | apply ND_OrI1; [exact HwD | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]]].
      * apply ND_OrI1; [apply WF_Or; auto | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity]].
    + set (D1 := [disj_insts c_psi ts]); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      apply ND_OrI2; [exact HwL | apply ND_OrI2; [exact HwEt | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]]].
  - lia.
Qed.

Fixpoint select_witness (G : ctx) (B : ty) (c_psi : tm) (ts : list tm) : tm :=
  match ts with
  | [] => def_tm_in G B
  | t :: rest => TmIfB (tm_subst0 t c_psi) t (select_witness G B c_psi rest)
  end.

Lemma has_type_select_witness : forall G B c_psi ts,
  wf_ctx G = true ->
  is_closed B = true ->
  is_inhabited B = true ->
  has_type (B :: G) c_psi TyTwo ->
  Forall (fun t => has_type G t B) ts ->
  has_type G (select_witness G B c_psi ts) B.
Proof.
  intros G B c_psi ts Hctx HB HiB Hc Hfa; induction Hfa as [|t rest Ht _ IH]; simpl.
  - apply has_type_def_tm_in; auto.
  - apply has_type_IfB; [eapply has_type_subst0; eauto | exact Ht | exact IH].
Qed.

Lemma select_witness_spec : forall G B c_psi ts,
  wf_ctx G = true ->
  is_closed B = true ->
  is_inhabited B = true ->
  has_type (B :: G) c_psi TyTwo ->
  Forall (fun t => has_type G t B) ts ->
  muIPV_prv G (FmImp (disj_insts c_psi ts)
                     (FmEq TyTwo (tm_subst0 (select_witness G B c_psi ts) c_psi) TmTrue)).
Proof.
  intros G B c_psi ts Hctx HB HiB Hc Hfa; induction Hfa as [|t rest Ht Hrest IH]; simpl.
  - apply H_BotE, WF_Eq;
      [eapply has_type_subst0; [exact Hc | apply has_type_def_tm_in; auto] | apply has_type_True; exact Hctx].
  - pose proof (has_type_select_witness G B c_psi rest Hctx HB HiB Hc Hrest) as Hr.
    set (r := select_witness G B c_psi rest).
    set (b := tm_subst0 t c_psi).
    assert (Hb : has_type G b TyTwo) by (eapply has_type_subst0; eauto).
    set (w := TmIfB b t r).
    assert (Hw : has_type G w B) by (apply has_type_IfB; auto).
    pose proof (wf_fm_disj_insts G B c_psi rest Hctx Hc Hrest) as HwRest.
    assert (HwBt : wf_fm G (FmEq TyTwo b TmTrue)) by (apply WF_Eq; [exact Hb | apply has_type_True; exact Hctx]).
    assert (HwGoal : wf_fm G (FmEq TyTwo (tm_subst0 w c_psi) TmTrue))
      by (apply WF_Eq; [eapply has_type_subst0; eauto | apply has_type_True; exact Hctx]).
    apply ipv_to_prv, ND_ImpI; [apply WF_Or; [exact HwBt | exact HwRest] |].
    set (D0 := [FmOr (FmEq TyTwo b TmTrue) (disj_insts c_psi rest)]).
    assert (HD0 : Forall (wf_fm G) D0) by (constructor; [apply WF_Or; auto | constructor]).
    eapply ND_OrE; [apply prv_to_ipv; [exact HD0 | exact (thm_5_2_lem_Delta0 (FmEq TyTwo b TmTrue) G (D0_Eq _ _ _) HwBt)] | |].
    + (* Case b = TmTrue -> w = t -> c_psi[w] = c_psi[t] = b = TmTrue *)
      set (D1 := FmEq TyTwo b TmTrue :: D0); assert (HD1 : Forall (wf_fm G) D1) by (constructor; auto).
      assert (Hw_eq_t : muIPV_nd G D1 (FmEq B w t)).
      { eapply ipv_eq_trans.
        - apply (ipv_ifB_cong_nd G D1 B b TmTrue t t r r Hb (has_type_True G Hctx) Ht Ht Hr Hr
                   (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))
                   (prv_to_ipv _ _ _ HD1 (H_EqRefl _ _ _ _ _ Ht))
                   (prv_to_ipv _ _ _ HD1 (H_EqRefl _ _ _ _ _ Hr))).
        - exact (ifB_true_nd G D1 B t r HD1 Ht Hr). }
      pose proof (ipv_eq_cong G D1 B TyTwo c_psi w t Hc Hw_eq_t) as Hcw_ct.
      eapply ipv_eq_trans; [exact Hcw_ct | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]].
    + (* Case ~(b = TmTrue) -> b = TmFalse -> w = r and disj_insts c_psi rest holds *)
      set (D1 := FmNot (FmEq TyTwo b TmTrue) :: D0).
      assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply wf_fm_Not; auto | exact HD0]).
      pose proof (nd_iff_l _ _ _ _ _ _ (not_true_iff_false_nd G D1 b HD1 Hb)
                    (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hctx HD1 (or_introl eq_refl))) as Hbf.
      assert (Hw_eq_r : muIPV_nd G D1 (FmEq B w r)).
      { eapply ipv_eq_trans.
        - apply (ipv_ifB_cong_nd G D1 B b TmFalse t t r r Hb (has_type_False G Hctx) Ht Ht Hr Hr
                   Hbf
                   (prv_to_ipv _ _ _ HD1 (H_EqRefl _ _ _ _ _ Ht))
                   (prv_to_ipv _ _ _ HD1 (H_EqRefl _ _ _ _ _ Hr))).
        - exact (ifB_false_nd G D1 B t r HD1 Ht Hr). }
      pose proof (ipv_eq_cong G D1 B TyTwo c_psi w r Hc Hw_eq_r) as Hcw_cr.
      eapply ND_OrE; [apply ND_Hyp; [exact Hctx | exact HD1 | right; left; reflexivity] | |].
      * set (D2 := FmEq TyTwo b TmTrue :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
        apply ND_BotE; [exact HwGoal |].
        eapply ND_ImpE;
          [ apply ND_Hyp; [exact Hctx | exact HD2 | right; left; reflexivity]
          | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity] ].
      * set (D2 := disj_insts c_psi rest :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; auto).
        eapply ipv_eq_trans;
          [ apply (nd_weaken1 _ _ (muPV_axiom_wf Intuitionistic)); [exact HwRest | exact Hcw_cr]
          | eapply ND_ImpE; [apply prv_to_ipv; [exact HD2 | exact IH] | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]] ].
Qed.

(** *** Single-Existential and Full Tuple Polynomial-Time Witnessing (Theorem 5.3(b)) *)

Lemma thm_5_3_b_single_exists : forall G B psi,
  is_Delta0 psi ->
  muPV_prv G (FmExists B psi) ->
  exists t_wit,
    has_type G t_wit B /\
    muIPV_prv G (fm_subst0 t_wit psi).
Proof.
  intros G B psi HD0 Hcl.
  pose proof (hilbert_wf Classical _ _ _ (muPV_axiom_wf Classical) Hcl) as HwEx.
  pose proof (wf_fm_wf_ctx _ _ HwEx) as Hctx.
  destruct (wf_fm_exists_inv _ _ _ HwEx) as [HB Hwpsi].
  destruct (forallb is_inhabited G) eqn:Einh.
  - pose proof (inhabited_ctx_muPV_exists_inh G B psi Hctx Einh Hcl) as HiB.
    set (c_psi := chi_Delta0 psi).
    assert (Hc : has_type (B :: G) c_psi TyTwo) by (apply has_type_chi_Delta0; auto).
    set (E := FmEq TyTwo c_psi TmTrue).
    assert (HwE : wf_fm (B :: G) E) by (apply WF_Eq; [exact Hc | apply has_type_True; apply wf_ctx_cons; auto]).
    pose proof (thm_5_2_char_iff psi (B :: G) HD0 Hwpsi) as Hiff_E.
    assert (Hcl_E : muPV_prv G (FmExists B E)).
    { assert (Hfwd : muIPV_prv G (FmImp (FmExists B psi) (FmExists B E))).
      { apply H_ExistsElim; [exact HB | apply WF_Exists; [exact HB | exact HwE] |].
        set (G1 := B :: G); assert (Hc1 : wf_ctx G1 = true) by (apply wf_ctx_cons; auto).
        apply ipv_to_prv, ND_ImpI; [exact Hwpsi |].
        set (D1 := [psi]); assert (HD1 : Forall (wf_fm G1) D1) by (constructor; auto).
        pose proof (nd_iff_l _ _ _ _ _ _ (prv_to_ipv _ _ _ HD1 Hiff_E)
                      (ND_Hyp Intuitionistic (muPV_axiom Intuitionistic) _ _ _ Hc1 HD1 (or_introl eq_refl))) as HE0.
        assert (HwE_up : wf_fm (B :: G1) (fm_ren (up_ren S) E))
          by (apply (wf_fm_ren G1 (B :: G1) (up_ren S) E HwE (wf_ctx_cons B G1 HB Hc1)); intros [|k] a Hk; exact Hk).
        eapply (ND_ExistsI _ _ G1 D1 B (fm_ren (up_ren S) E) (TmVar 0) HwE_up (T_Var G1 0 B Hc1 eq_refl)).
        assert (Heq0 : fm_subst0 (TmVar 0) (fm_ren (up_ren S) E) = E)
          by (unfold fm_subst0; rewrite fm_subst_ren; transitivity (fm_subst TmVar E); [apply fm_subst_ext; intros [|k]; reflexivity | apply fm_subst_id]).
        rewrite Heq0; exact HE0. }
      eapply H_MP; [exact Hcl | exact (muIPV_to_muPV G _ Hfwd)]. }
    destruct (muPV_to_tait G (FmExists B E) Hcl_E Einh) as [rk [d Htait]].
    unfold tr_nnf in Htait; simpl elim_empty_fm in Htait; rewrite HiB in Htait; simpl fm_to_nnf in Htait.
    destruct (tait_cut_elim rk d G [NExists B (NLitPos TyTwo c_psi TmTrue)] Htait) as [d0 Hcut0].
    destruct (tait_herbrand_extract d0 G B c_psi [target_ex B c_psi] Hc Hcut0
                (fun X HX => match HX with or_introl E0 => or_intror (eq_sym E0) | or_intror Hnil => False_rect _ Hnil end))
      as [ts [Hts Hor_insts]].
    simpl disj_lits in Hor_insts.
    pose proof (wf_fm_disj_insts G B c_psi ts Hctx Hc Hts) as HwInsts.
    pose proof (or_bot_l_muIPV G _ HwInsts Hor_insts) as Hinsts.
    set (t_wit := select_witness G B c_psi ts).
    pose proof (has_type_select_witness G B c_psi ts Hctx HB HiB Hc Hts) as Ht_wit.
    pose proof (H_MP Intuitionistic _ G _ _ Hinsts
                  (select_witness_spec G B c_psi ts Hctx HB HiB Hc Hts)) as Hc_true.
    assert (Hsub0 : forall x a, nth_error (B :: G) x = Some a -> has_type G (scons t_wit TmVar x) a)
      by (intros [|x] a Hnth; simpl in *; [inversion Hnth; subst; exact Ht_wit | apply T_Var; auto]).
    pose proof (hilbert_subst Intuitionistic _ (muPV_axiom_wf Intuitionistic)
                  (B :: G) G (scons t_wit TmVar) _ Hiff_E Hctx Hsub0) as Hiff_sub.
    change (fm_subst (scons t_wit TmVar) (FmIff psi E))
      with (FmIff (fm_subst0 t_wit psi) (FmEq TyTwo (tm_subst0 t_wit c_psi) TmTrue)) in Hiff_sub.
    exists t_wit; split; [exact Ht_wit |].
    apply ipv_to_prv.
    eapply nd_iff_r;
      [ apply prv_to_ipv; [exact (Forall_nil _) | exact Hiff_sub]
      | apply prv_to_ipv; [exact (Forall_nil _) | exact Hc_true] ].
  - destruct (uninhabited_ctx_zero_tm G Hctx Einh) as [t0 Ht0].
    set (t_wit := TmAbsurd B t0).
    assert (Ht_wit : has_type G t_wit B) by (apply T_Absurd; auto).
    exists t_wit; split; [exact Ht_wit |].
    eapply H_MP;
      [ exact (uninhabited_ctx_proves_bot G Hctx Einh)
      | apply H_BotE; eapply wf_fm_subst0; eauto ].
Qed.

(** Theorem 5.3(b) (Open-Context Form):
    If [\mu\mathsf{PV} \vdash (\vec{x} : G \vdash \exists \vec{y} : \vec{\beta}.\,\varphi(\vec{x}, \vec{y}))]
    for [\varphi \in \Delta^{\sqsubset}_0], then there exist explicit [\mu\mathsf{PV}]-terms
    [t_1(\vec{x}) : \beta_1, \dots, t_k(\vec{x}) : \beta_k] in context [G] such that
    [\mu\mathsf{IPV} \vdash (\vec{x} : G \vdash \varphi(\vec{x}, t_1(\vec{x}), \dots, t_k(\vec{x})))]. *)
Theorem thm_5_3_b_polytime_witnessing_ctx : forall G betas phi,
  is_Delta0 phi ->
  muPV_prv G (exists_close betas phi) ->
  exists ts,
    Forall2 (has_type G) ts betas /\
    muIPV_prv G (fm_subst (prefix_sub ts) phi).
Proof.
  intros G betas phi HD0 Hcl.
  pose proof (hilbert_wf Classical _ _ _ (muPV_axiom_wf Classical) Hcl) as HwExs.
  destruct (wf_fm_exists_close_inv betas G phi HwExs) as [Hb Hwphi].
  pose proof (exists_close_iff_packed_muIPV betas G phi Hb Hwphi) as Hpack_iff.
  pose proof (muIPV_to_muPV G _ Hpack_iff) as Hpack_iff_cl.
  destruct (wf_fm_and_inv _ _ _ (hilbert_wf _ _ _ _ (muPV_axiom_wf Classical) Hpack_iff_cl)) as [HimpL HimpR].
  assert (Hcl_packed : muPV_prv G (FmExists (prod_ty betas) (pack_fm betas phi)))
    by (eapply H_MP; [exact Hcl | eapply H_MP; [exact Hpack_iff_cl | apply H_AndE1; [exact HimpL | exact HimpR]]]).
  destruct (thm_5_3_b_single_exists G (prod_ty betas) (pack_fm betas phi)
              (is_Delta0_pack_fm betas phi HD0) Hcl_packed) as [t_wit [Ht_wit Hipv_wit]].
  rewrite fm_subst0_pack_fm in Hipv_wit.
  exists (unpack_terms betas t_wit); split;
    [ exact (has_type_unpack_terms betas G t_wit Hb Ht_wit)
    | exact Hipv_wit ].
Qed.

(** Theorem 5.3(b) (Closed [\Pi^{\sqsubset}_2]-Sentence Form, Manuscript Statement):
    If [\mu\mathsf{PV} \vdash \forall x_1^{\alpha_1}\cdots\forall x_m^{\alpha_m}\,\exists y_1^{\beta_1}\cdots\exists y_k^{\beta_k}.\,\varphi(\vec{x},\vec{y})]
    with [\varphi \in \Delta^{\sqsubset}_0], then there exist explicit [\mu\mathsf{PV}]-terms
    [ts] typed in [rev alphas] against [rev betas] (each computing a polynomial-time function
    in [\mathfrak{M}] by [poly_size_soundness] and [poly_time_soundness]) such that
    [\mu\mathsf{IPV} \vdash (\vec{x} : \mathrm{rev}\;\vec{\alpha} \vdash \varphi[\vec{t}(\vec{x})/\vec{y}])]. *)
Theorem thm_5_3_b_polytime_witnessing : forall alphas betas phi,
  is_Delta0 phi ->
  muPV_prv [] (forall_list alphas (exists_list betas phi)) ->
  exists ts,
    Forall2 (has_type (rev alphas)) ts (rev betas) /\
    muIPV_prv (rev alphas) (fm_subst (prefix_sub ts) phi) /\
    Forall (fun t =>
      (exists p : mpoly, forall eta,
         val_size (eval_tm eta t) <= eval_mpoly (fun x => val_size (eta x)) p) /\
      (exists q : mpoly, forall eta,
         eval_cost eta t <= eval_mpoly (fun x => val_size (eta x)) q)) ts.
Proof.
  intros alphas betas phi HD0 Hcl.
  rewrite forall_list_eq_close_rev, exists_list_eq_close_rev in Hcl.
  apply (proj2 (hilbert_forall_close_iff Classical _ (rev alphas) [] _ (muPV_axiom_wf Classical))) in Hcl.
  rewrite app_nil_r in Hcl.
  destruct (thm_5_3_b_polytime_witnessing_ctx (rev alphas) (rev betas) phi HD0 Hcl) as [ts [Hts Hipv]].
  exists ts; split; [exact Hts | split; [exact Hipv |]].
  clear -Hts; induction Hts as [|t beta ts' betas' _ _ IH]; constructor; [| exact IH].
  split.
  - exists (size_poly t); intro eta; exact (poly_size_soundness t eta).
  - exists (cost_poly t); intro eta; exact (poly_time_soundness t eta).
Qed.
