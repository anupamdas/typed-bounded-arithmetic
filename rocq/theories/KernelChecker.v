(** * Phase 0: Computable Reference Checker for the Rust Kernel Bridge

    Provides a 100% constructive, axiom-free executable certificate checker
    over Natural Deduction proofs in [\mu\mathsf{IPV}], [\mu\mathsf{PV}],
    [\mu\mathsf{IS}^i_2], and [\mu\mathsf{S}^i_2] (Sections 2, 3, 7, Appendix A),
    together with a soundness theorem bridging checked certificates directly to
    [muIPV_prv], [muPV_prv], [muSi2_prv], and [muISi2_sub_prv]. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory.

(* ========================================================================= *)
(** ** Part 1: Annotated Kernel Terms ([ktm]) and Deterministic Type Inference *)
(* ========================================================================= *)

Inductive ktm : Type :=
| KTmVar    : nat -> ktm
| KTmAbsurd : ty -> ktm -> ktm
| KTmUnit   : ktm
| KTmPair   : ktm -> ktm -> ktm
| KTmFst    : ktm -> ktm
| KTmSnd    : ktm -> ktm
| KTmInl    : ty -> ty -> ktm -> ktm
| KTmInr    : ty -> ty -> ktm -> ktm
| KTmCase   : ktm -> ktm -> ktm -> ktm
| KTmIn     : ty -> ktm -> ktm
| KTmOut    : ktm -> ktm
| KTmMap    : ty -> list ty -> ktm -> list ktm -> ktm
| KTmNorm   : ktm -> ktm
| KTmAdd    : ktm -> ktm -> ktm
| KTmMul    : ktm -> ktm -> ktm
| KTmIter   : ty -> ty -> ktm -> ktm -> ktm -> ktm.

Section KTmIndFull.
  Variable P : ktm -> Prop.
  Hypothesis HVar    : forall x, P (KTmVar x).
  Hypothesis HAbsurd : forall s r, P r -> P (KTmAbsurd s r).
  Hypothesis HUnit   : P KTmUnit.
  Hypothesis HPair   : forall s t, P s -> P t -> P (KTmPair s t).
  Hypothesis HFst    : forall r, P r -> P (KTmFst r).
  Hypothesis HSnd    : forall r, P r -> P (KTmSnd r).
  Hypothesis HInl    : forall s1 s2 s, P s -> P (KTmInl s1 s2 s).
  Hypothesis HInr    : forall s1 s2 t, P t -> P (KTmInr s1 s2 t).
  Hypothesis HCase   : forall r u v, P r -> P u -> P v -> P (KTmCase r u v).
  Hypothesis HIn     : forall F t, P t -> P (KTmIn F t).
  Hypothesis HOut    : forall u, P u -> P (KTmOut u).
  Hypothesis HMap    : forall G alphas v bs, P v -> Forall P bs -> P (KTmMap G alphas v bs).
  Hypothesis HNorm   : forall t, P t -> P (KTmNorm t).
  Hypothesis HAdd    : forall m n, P m -> P n -> P (KTmAdd m n).
  Hypothesis HMul    : forall m n, P m -> P n -> P (KTmMul m n).
  Hypothesis HIter   : forall F s u t b, P u -> P t -> P b -> P (KTmIter F s u t b).

  Fixpoint ktm_ind_full (t : ktm) : P t :=
    let fix list_ind (bs : list ktm) : Forall P bs :=
      match bs with
      | [] => Forall_nil P
      | b :: bs' => Forall_cons b (ktm_ind_full b) (list_ind bs')
      end
    in
    match t with
    | KTmVar x => HVar x
    | KTmAbsurd s r => HAbsurd s r (ktm_ind_full r)
    | KTmUnit => HUnit
    | KTmPair s1 t1 => HPair s1 t1 (ktm_ind_full s1) (ktm_ind_full t1)
    | KTmFst r => HFst r (ktm_ind_full r)
    | KTmSnd r => HSnd r (ktm_ind_full r)
    | KTmInl s1 s2 s1' => HInl s1 s2 s1' (ktm_ind_full s1')
    | KTmInr s1 s2 t1' => HInr s1 s2 t1' (ktm_ind_full t1')
    | KTmCase r u v => HCase r u v (ktm_ind_full r) (ktm_ind_full u) (ktm_ind_full v)
    | KTmIn F t1 => HIn F t1 (ktm_ind_full t1)
    | KTmOut u => HOut u (ktm_ind_full u)
    | KTmMap G alphas v bs => HMap G alphas v bs (ktm_ind_full v) (list_ind bs)
    | KTmNorm t1 => HNorm t1 (ktm_ind_full t1)
    | KTmAdd m n => HAdd m n (ktm_ind_full m) (ktm_ind_full n)
    | KTmMul m n => HMul m n (ktm_ind_full m) (ktm_ind_full n)
    | KTmIter F s u t1 b => HIter F s u t1 b (ktm_ind_full u) (ktm_ind_full t1) (ktm_ind_full b)
    end.
End KTmIndFull.

Fixpoint erase_ktm (t : ktm) : tm :=
  match t with
  | KTmVar x => TmVar x
  | KTmAbsurd s r => TmAbsurd s (erase_ktm r)
  | KTmUnit => TmUnit
  | KTmPair s1 t1 => TmPair (erase_ktm s1) (erase_ktm t1)
  | KTmFst r => TmFst (erase_ktm r)
  | KTmSnd r => TmSnd (erase_ktm r)
  | KTmInl s1 s2 s0 => TmInl s1 s2 (erase_ktm s0)
  | KTmInr s1 s2 t0 => TmInr s1 s2 (erase_ktm t0)
  | KTmCase r u v => TmCase (erase_ktm r) (erase_ktm u) (erase_ktm v)
  | KTmIn F t0 => TmIn F (erase_ktm t0)
  | KTmOut u => TmOut (erase_ktm u)
  | KTmMap G _ v bs => TmMap G (erase_ktm v) (map erase_ktm bs)
  | KTmNorm t0 => TmNorm (erase_ktm t0)
  | KTmAdd m n => TmAdd (erase_ktm m) (erase_ktm n)
  | KTmMul m n => TmMul (erase_ktm m) (erase_ktm n)
  | KTmIter F sig u t0 b => TmIter F sig (erase_ktm u) (erase_ktm t0) (erase_ktm b)
  end.

Fixpoint infer_ktype (G : ctx) (t : ktm) {struct t} : option ty :=
  let fix go_branches (alphas : list ty) (bs : list ktm) {struct bs} : option (list ty) :=
    match alphas, bs with
    | [], [] => Some []
    | a :: al', b :: bs' =>
        match infer_ktype (a :: G) b, go_branches al' bs' with
        | Some beta, Some betas => Some (beta :: betas)
        | _, _ => None
        end
    | _, _ => None
    end
  in
  match t with
  | KTmVar x => nth_error G x
  | KTmAbsurd s r =>
      if is_closed s then
        match infer_ktype G r with
        | Some TyZero => Some s
        | _ => None
        end
      else None
  | KTmUnit => Some TyOne
  | KTmPair s1 t1 =>
      match infer_ktype G s1, infer_ktype G t1 with
      | Some sig, Some tau => Some (TyProd sig tau)
      | _, _ => None
      end
  | KTmFst r =>
      match infer_ktype G r with
      | Some (TyProd sig _) => Some sig
      | _ => None
      end
  | KTmSnd r =>
      match infer_ktype G r with
      | Some (TyProd _ tau) => Some tau
      | _ => None
      end
  | KTmInl sig tau s0 =>
      if is_closed tau then
        match infer_ktype G s0 with
        | Some sig' => if ty_eqb sig sig' then Some (TySum sig tau) else None
        | None => None
        end
      else None
  | KTmInr sig tau t0 =>
      if is_closed sig then
        match infer_ktype G t0 with
        | Some tau' => if ty_eqb tau tau' then Some (TySum sig tau) else None
        | None => None
        end
      else None
  | KTmCase r u v =>
      match infer_ktype G r with
      | Some (TySum sig tau) =>
          match infer_ktype (sig :: G) u, infer_ktype (tau :: G) v with
          | Some rho1, Some rho2 => if ty_eqb rho1 rho2 then Some rho1 else None
          | _, _ => None
          end
      | _ => None
      end
  | KTmIn F t0 =>
      if is_closed (TyMu F) then
        match infer_ktype G t0 with
        | Some s0 => if ty_eqb s0 (unfold_mu F) then Some (TyMu F) else None
        | None => None
        end
      else None
  | KTmOut u =>
      match infer_ktype G u with
      | Some (TyMu F) => Some (unfold_mu F)
      | _ => None
      end
  | KTmMap G_ty alphas v bs =>
      if wf_ty (length alphas) G_ty && forallb is_closed alphas then
        match infer_ktype G v, go_branches alphas bs with
        | Some v_ty, Some betas =>
            if ty_eqb v_ty (ty_inst alphas G_ty)
            then Some (ty_inst betas G_ty)
            else None
        | _, _ => None
        end
      else None
  | KTmNorm t0 =>
      match infer_ktype G t0 with
      | Some _ => Some TyN1
      | None => None
      end
  | KTmAdd m n =>
      match infer_ktype G m, infer_ktype G n with
      | Some sm, Some sn =>
          if ty_eqb sm TyN1 && ty_eqb sn TyN1 then Some TyN1 else None
      | _, _ => None
      end
  | KTmMul m n =>
      match infer_ktype G m, infer_ktype G n with
      | Some sm, Some sn =>
          if ty_eqb sm TyN1 && ty_eqb sn TyN1 then Some TyN1 else None
      | _, _ => None
      end
  | KTmIter F sig u t0 b =>
      if is_closed sig then
        match infer_ktype G u with
        | Some (TyMu F') =>
            if ty_eqb F F' then
              match infer_ktype (ty_subst0 sig F :: G) t0, infer_ktype G b with
              | Some sig', Some _ => if ty_eqb sig sig' then Some sig else None
              | _, _ => None
              end
            else None
        | _ => None
        end
      else None
  end.

Fixpoint infer_kbranches (G : ctx) (alphas : list ty) (bs : list ktm) : option (list ty) :=
  match alphas, bs with
  | [], [] => Some []
  | a :: al', b :: bs' =>
      match infer_ktype (a :: G) b, infer_kbranches G al' bs' with
      | Some beta, Some betas => Some (beta :: betas)
      | _, _ => None
      end
  | _, _ => None
  end.

Lemma has_type_branches_closed_len : forall G alphas betas bs,
  has_type_branches G alphas betas bs ->
  forallb is_closed betas = true /\ length alphas = length betas.
Proof.
  intros G alphas betas bs H.
  induction H; simpl; [split; reflexivity |].
  destruct IHhas_type_branches as [Hc Hlen].
  pose proof (has_type_closed _ _ _ H) as Hb.
  split; [rewrite Hb, Hc; reflexivity | lia].
Qed.

Lemma infer_kbranches_sound_gen : forall bs G alphas betas,
  wf_ctx G = true ->
  forallb is_closed alphas = true ->
  Forall (fun b => forall G0 s, wf_ctx G0 = true -> infer_ktype G0 b = Some s -> has_type G0 (erase_ktm b) s) bs ->
  infer_kbranches G alphas bs = Some betas ->
  has_type_branches G alphas betas (map erase_ktm bs).
Proof.
  induction bs as [| b bs' IH]; intros G [| a al'] betas Hctx Hal Hfa Hres; simpl in *.
  - inversion Hres; constructor.
  - discriminate.
  - discriminate.
  - apply andb_true_iff in Hal as [Ha Hal'].
    inversion Hfa; subst.
    destruct (infer_ktype (a :: G) b) as [beta|] eqn:Eb; try discriminate.
    destruct (infer_kbranches G al' bs') as [betas'|] eqn:Ebs; try discriminate.
    inversion Hres; subst.
    apply TB_Cons.
    + apply H1; [apply wf_ctx_cons; assumption | exact Eb].
    + apply IH; assumption.
Qed.

Theorem infer_ktype_sound : forall t G s,
  wf_ctx G = true ->
  infer_ktype G t = Some s ->
  has_type G (erase_ktm t) s.
Proof.
  intro t; pattern t; apply ktm_ind_full.
  - intros x G s Hctx Hres; simpl in *.
    apply T_Var; assumption.
  - intros s r IHr G s0 Hctx Hres; simpl in *.
    destruct (is_closed s) eqn:Hs; try discriminate.
    destruct (infer_ktype G r) as [sr|] eqn:Er; try discriminate.
    destruct sr; try discriminate.
    inversion Hres; subst.
    apply T_Absurd; [exact Hs | apply IHr; assumption].
  - intros G s Hctx Hres; simpl in *; inversion Hres; subst.
    apply T_Unit; exact Hctx.
  - intros s1 t1 IHs IHt G s0 Hctx Hres; simpl in *.
    destruct (infer_ktype G s1) as [sig|] eqn:Es; try discriminate.
    destruct (infer_ktype G t1) as [tau|] eqn:Et; try discriminate.
    inversion Hres; subst.
    apply T_Pair; [apply IHs | apply IHt]; assumption.
  - intros r IHr G s0 Hctx Hres; simpl in *.
    destruct (infer_ktype G r) as [sr|] eqn:Er; try discriminate.
    destruct sr; try discriminate.
    inversion Hres; subst.
    eapply T_Fst; apply IHr; eassumption.
  - intros r IHr G s0 Hctx Hres; simpl in *.
    destruct (infer_ktype G r) as [sr|] eqn:Er; try discriminate.
    destruct sr; try discriminate.
    inversion Hres; subst.
    eapply T_Snd; apply IHr; eassumption.
  - intros s1 s2 s0 IHs G rho Hctx Hres; simpl in *.
    destruct (is_closed s2) eqn:Hs2; try discriminate.
    destruct (infer_ktype G s0) as [s1'|] eqn:Es0; try discriminate.
    destruct (ty_eqb s1 s1') eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst s1'.
    inversion Hres; subst.
    apply T_Inl; [exact Hs2 | apply IHs; assumption].
  - intros s1 s2 t0 IHt G rho Hctx Hres; simpl in *.
    destruct (is_closed s1) eqn:Hs1; try discriminate.
    destruct (infer_ktype G t0) as [s2'|] eqn:Et0; try discriminate.
    destruct (ty_eqb s2 s2') eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst s2'.
    inversion Hres; subst.
    apply T_Inr; [exact Hs1 | apply IHt; assumption].
  - intros r u v IHr IHu IHv G rho Hctx Hres; simpl in *.
    destruct (infer_ktype G r) as [sr|] eqn:Er; try discriminate.
    destruct sr as [| | | sig tau | |]; try discriminate.
    pose proof (IHr G (TySum sig tau) Hctx Er) as Hr.
    pose proof (has_type_closed _ _ _ Hr) as Hsum.
    unfold is_closed in Hsum; simpl in Hsum.
    apply andb_true_iff in Hsum as [Hsig Htau].
    destruct (infer_ktype (sig :: G) u) as [rho1|] eqn:Eu; try discriminate.
    destruct (infer_ktype (tau :: G) v) as [rho2|] eqn:Ev; try discriminate.
    destruct (ty_eqb rho1 rho2) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst rho2.
    inversion Hres; subst.
    eapply T_Case; [exact Hr | apply IHu; [apply wf_ctx_cons; assumption | exact Eu] | apply IHv; [apply wf_ctx_cons; assumption | exact Ev]].
  - intros F t0 IHt G rho Hctx Hres; simpl in *.
    destruct (is_closed (TyMu F)) eqn:HF; try discriminate.
    destruct (infer_ktype G t0) as [st|] eqn:Et; try discriminate.
    destruct (ty_eqb st (unfold_mu F)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst st.
    inversion Hres; subst.
    apply T_In; [exact HF | apply IHt; assumption].
  - intros u IHu G rho Hctx Hres; simpl in *.
    destruct (infer_ktype G u) as [su|] eqn:Eu; try discriminate.
    destruct su as [| | | | | F]; try discriminate.
    inversion Hres; subst.
    apply T_Out; apply IHu; assumption.
  - intros G_ty alphas v bs IHv IHbs G rho Hctx Hres; simpl in *.
    destruct (wf_ty (length alphas) G_ty && forallb is_closed alphas) eqn:Hga; try discriminate.
    apply andb_true_iff in Hga as [HwfGty Hal].
    destruct (infer_ktype G v) as [v_ty|] eqn:Ev; try discriminate.
    assert (Hgo_eq : forall bs0 al0,
      (fix go_branches (alphas0 : list ty) (bs1 : list ktm) {struct bs1} : option (list ty) :=
         match alphas0, bs1 with
         | [], [] => Some []
         | a :: al', b :: bs' =>
             match infer_ktype (a :: G) b, go_branches al' bs' with
             | Some beta, Some betas => Some (beta :: betas)
             | _, _ => None
             end
         | _, _ => None
         end) al0 bs0 = infer_kbranches G al0 bs0).
    { induction bs0 as [| b0 bs0' IHb0]; intros [| a0 al0']; try reflexivity.
      simpl. rewrite IHb0; reflexivity. }
    rewrite Hgo_eq in Hres.
    destruct (infer_kbranches G alphas bs) as [betas|] eqn:Ebs; try discriminate.
    destruct (ty_eqb v_ty (ty_inst alphas G_ty)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst v_ty.
    inversion Hres; subst.
    pose proof (infer_kbranches_sound_gen bs G alphas betas Hctx Hal IHbs Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    eapply T_Map; eauto.
  - intros t0 IHt G rho Hctx Hres; simpl in *.
    destruct (infer_ktype G t0) as [st|] eqn:Et; try discriminate.
    inversion Hres; subst.
    eapply T_Norm; apply IHt; eassumption.
  - intros m n IHm IHn G rho Hctx Hres; simpl in *.
    destruct (infer_ktype G m) as [sm|] eqn:Em; try discriminate.
    destruct (infer_ktype G n) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sm TyN1 && ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [Em1 En1].
    apply ty_eqb_eq in Em1; apply ty_eqb_eq in En1; subst sm sn.
    inversion Hres; subst.
    apply T_Add; [apply IHm | apply IHn]; assumption.
  - intros m n IHm IHn G rho Hctx Hres; simpl in *.
    destruct (infer_ktype G m) as [sm|] eqn:Em; try discriminate.
    destruct (infer_ktype G n) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sm TyN1 && ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [Em1 En1].
    apply ty_eqb_eq in Em1; apply ty_eqb_eq in En1; subst sm sn.
    inversion Hres; subst.
    apply T_Mul; [apply IHm | apply IHn]; assumption.
  - intros F sig u t0 b IHu IHt IHb G rho Hctx Hres; simpl in *.
    destruct (is_closed sig) eqn:Hsig; try discriminate.
    destruct (infer_ktype G u) as [su|] eqn:Eu; try discriminate.
    destruct su as [| | | | | F']; try discriminate.
    destruct (ty_eqb F F') eqn:EF; try discriminate.
    apply ty_eqb_eq in EF; subst F'.
    pose proof (IHu G (TyMu F) Hctx Eu) as Hu.
    pose proof (has_type_closed _ _ _ Hu) as HcMu.
    assert (HcFsig : is_closed (ty_subst0 sig F) = true)
      by (apply is_closed_subst0; assumption).
    destruct (infer_ktype (ty_subst0 sig F :: G) t0) as [sig'|] eqn:Et; try discriminate.
    destruct (infer_ktype G b) as [tau|] eqn:Eb; try discriminate.
    destruct (ty_eqb sig sig') eqn:Esig; try discriminate.
    apply ty_eqb_eq in Esig; subst sig'.
    inversion Hres; subst.
    eapply T_Iter with (tau := tau);
      [ exact Hsig
      | exact Hu
      | apply IHt; [apply wf_ctx_cons; assumption | exact Et]
      | apply IHb; [exact Hctx | exact Eb] ].
Qed.

Lemma infer_kbranches_sound : forall G alphas bs betas,
  wf_ctx G = true ->
  forallb is_closed alphas = true ->
  infer_kbranches G alphas bs = Some betas ->
  has_type_branches G alphas betas (map erase_ktm bs).
Proof.
  intros G alphas bs betas Hctx Hal Hres.
  eapply infer_kbranches_sound_gen; try eassumption.
  rewrite Forall_forall; intros b _ G0 s0 Hctx0 Hinf.
  apply infer_ktype_sound; assumption.
Qed.

(* ========================================================================= *)
(** ** Part 2: Kernel Formulas ([kfm]) and Boolean PH Hierarchy Checkers *)
(* ========================================================================= *)

Inductive kfm : Type :=
| KFmBot    : kfm
| KFmTop    : kfm
| KFmEq     : ty -> ktm -> ktm -> kfm
| KFmSub    : ty -> ty -> ktm -> ktm -> kfm
| KFmAnd    : kfm -> kfm -> kfm
| KFmOr     : kfm -> kfm -> kfm
| KFmImp    : kfm -> kfm -> kfm
| KFmForall : ty -> kfm -> kfm
| KFmExists : ty -> kfm -> kfm.

Fixpoint erase_kfm (phi : kfm) : fm :=
  match phi with
  | KFmBot => FmBot
  | KFmTop => FmTop
  | KFmEq sig s t => FmEq sig (erase_ktm s) (erase_ktm t)
  | KFmSub sig tau s t => FmSub sig tau (erase_ktm s) (erase_ktm t)
  | KFmAnd a b => FmAnd (erase_kfm a) (erase_kfm b)
  | KFmOr a b => FmOr (erase_kfm a) (erase_kfm b)
  | KFmImp a b => FmImp (erase_kfm a) (erase_kfm b)
  | KFmForall sig a => FmForall sig (erase_kfm a)
  | KFmExists sig a => FmExists sig (erase_kfm a)
  end.

Fixpoint check_kfm (G : ctx) (phi : kfm) : bool :=
  match phi with
  | KFmBot | KFmTop => true
  | KFmEq sig s t =>
      match infer_ktype G s, infer_ktype G t with
      | Some sig1, Some sig2 => ty_eqb sig sig1 && ty_eqb sig sig2
      | _, _ => false
      end
  | KFmSub sig tau s t =>
      match infer_ktype G s, infer_ktype G t with
      | Some sig1, Some tau1 => ty_eqb sig sig1 && ty_eqb tau tau1
      | _, _ => false
      end
  | KFmAnd a b | KFmOr a b | KFmImp a b => check_kfm G a && check_kfm G b
  | KFmForall sig a | KFmExists sig a => is_closed sig && check_kfm (sig :: G) a
  end.

Theorem check_kfm_sound : forall phi G,
  wf_ctx G = true ->
  check_kfm G phi = true ->
  wf_fm G (erase_kfm phi).
Proof.
  induction phi; intros G Hctx Hchk; simpl in *.
  - apply WF_Bot; exact Hctx.
  - apply WF_Top; exact Hctx.
  - destruct (infer_ktype G k) as [s1|] eqn:Ek1; try discriminate.
    destruct (infer_ktype G k0) as [s2|] eqn:Ek2; try discriminate.
    apply andb_true_iff in Hchk as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2; subst s1 s2.
    apply WF_Eq; apply infer_ktype_sound; assumption.
  - destruct (infer_ktype G k) as [s1|] eqn:Ek1; try discriminate.
    destruct (infer_ktype G k0) as [t1|] eqn:Ek2; try discriminate.
    apply andb_true_iff in Hchk as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2; subst s1 t1.
    apply WF_Sub; apply infer_ktype_sound; assumption.
  - apply andb_true_iff in Hchk as [H1 H2].
    apply WF_And; [apply IHphi1 | apply IHphi2]; assumption.
  - apply andb_true_iff in Hchk as [H1 H2].
    apply WF_Or; [apply IHphi1 | apply IHphi2]; assumption.
  - apply andb_true_iff in Hchk as [H1 H2].
    apply WF_Imp; [apply IHphi1 | apply IHphi2]; assumption.
  - apply andb_true_iff in Hchk as [Hsig Ha].
    apply WF_Forall; [exact Hsig | apply IHphi; [apply wf_ctx_cons; assumption | exact Ha]].
  - apply andb_true_iff in Hchk as [Hsig Ha].
    apply WF_Exists; [exact Hsig | apply IHphi; [apply wf_ctx_cons; assumption | exact Ha]].
Qed.

(** Positive prenex classes [\Sigma^{\prec,+}_i, \Pi^{\prec,+}_i] (Remark 7.12) *)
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

Lemma is_PH_mono_S :
  (forall i phi, is_SigmaPrec i phi -> is_SigmaPrec (S i) phi) /\
  (forall i phi, is_PiPrec i phi -> is_PiPrec (S i) phi).
Proof.
  split; [apply SP_FromPrevSigma | apply PP_FromPrevPi].
Qed.

Lemma is_SigmaPrec_mono : forall i j phi,
  i <= j ->
  is_SigmaPrec i phi ->
  is_SigmaPrec j phi.
Proof.
  intros i j phi Hle H.
  induction Hle; [exact H | apply SP_FromPrevSigma; exact IHHle].
Qed.

Lemma is_SigmaPrecPos_mono : forall i j phi,
  i <= j ->
  is_SigmaPrecPos i phi ->
  is_SigmaPrecPos j phi.
Proof.
  intros i j phi Hle H.
  induction Hle; [exact H | apply SPP_FromPrevSigma; exact IHHle].
Qed.

(** Computable boolean checkers for [\Sigma^{\prec}_i] and [\Pi^{\prec}_i] *)
Fixpoint sig_step_with (prev_sig prev_pi : fm -> bool) (phi : fm) {struct phi} : bool :=
  if prev_sig phi || prev_pi phi then true else
  match phi with
  | FmAnd a b | FmOr a b => sig_step_with prev_sig prev_pi a && sig_step_with prev_sig prev_pi b
  | FmImp a b => pi_step_with prev_sig prev_pi a && sig_step_with prev_sig prev_pi b
  | FmForall sig body =>
      match body with
      | FmImp (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && sig_step_with prev_sig prev_pi psi
      | _ => false
      end
  | FmExists sig body =>
      match body with
      | FmAnd (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && sig_step_with prev_sig prev_pi psi
      | FmAnd (FmSub n1a n1b (TmNorm (TmVar 0)) (TmNorm u)) psi =>
          ty_eqb n1a TyN1 && ty_eqb n1b TyN1 && negb (uses_var 0 u) && sig_step_with prev_sig prev_pi psi
      | _ => false
      end
  | _ => false
  end
with pi_step_with (prev_sig prev_pi : fm -> bool) (phi : fm) {struct phi} : bool :=
  if prev_sig phi || prev_pi phi then true else
  match phi with
  | FmAnd a b | FmOr a b => pi_step_with prev_sig prev_pi a && pi_step_with prev_sig prev_pi b
  | FmImp a b => sig_step_with prev_sig prev_pi a && pi_step_with prev_sig prev_pi b
  | FmForall sig body =>
      match body with
      | FmImp (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && pi_step_with prev_sig prev_pi psi
      | FmImp (FmSub n1a n1b (TmNorm (TmVar 0)) (TmNorm u)) psi =>
          ty_eqb n1a TyN1 && ty_eqb n1b TyN1 && negb (uses_var 0 u) && pi_step_with prev_sig prev_pi psi
      | _ => false
      end
  | FmExists sig body =>
      match body with
      | FmAnd (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && pi_step_with prev_sig prev_pi psi
      | _ => false
      end
  | _ => false
  end.

Fixpoint ph_level_b (i : nat) : (fm -> bool) * (fm -> bool) :=
  match i with
  | 0 => (is_Delta0_b, is_Delta0_b)
  | S i' =>
      let '(prev_sig, prev_pi) := ph_level_b i' in
      (sig_step_with prev_sig prev_pi, pi_step_with prev_sig prev_pi)
  end.

Definition is_SigmaPrec_b (i : nat) (phi : fm) : bool := fst (ph_level_b i) phi.
Definition is_PiPrec_b (i : nat) (phi : fm) : bool := snd (ph_level_b i) phi.

Lemma ph_step_with_sound : forall i prev_sig prev_pi,
  (forall phi, prev_sig phi = true -> is_SigmaPrec i phi) ->
  (forall phi, prev_pi phi = true -> is_PiPrec i phi) ->
  forall n phi, fm_size phi <= n ->
    (sig_step_with prev_sig prev_pi phi = true -> is_SigmaPrec (S i) phi) /\
    (pi_step_with prev_sig prev_pi phi = true -> is_PiPrec (S i) phi).
Proof.
  intros i prev_sig prev_pi IHs IHp.
  induction n as [| n IHn]; intros phi Hsz; [destruct phi; simpl in Hsz; lia |].
  split; intro Hchk.
  - destruct (prev_sig phi || prev_pi phi) eqn:Ep.
    + apply orb_true_iff in Ep as [Hs | Hp];
        [apply SP_FromPrevSigma, IHs; exact Hs | apply SP_FromPrevPi, IHp; exact Hp].
    + destruct phi as [| | | | a b | a b | a b | sig body | sig body];
        cbn [sig_step_with] in Hchk; rewrite Ep in Hchk; try discriminate; simpl in Hsz.
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply SP_And; [apply (proj1 (IHn a ltac:(lia))); exact Ha | apply (proj1 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply SP_Or; [apply (proj1 (IHn a ltac:(lia))); exact Ha | apply (proj1 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply SP_Imp; [apply (proj2 (IHn a ltac:(lia))); exact Ha | apply (proj1 (IHn b ltac:(lia))); exact Hb].
      * destruct body as [| | | | | | g psi | |]; try discriminate.
        destruct g as [| | | sig1 tau1 v0 u | | | | |]; try discriminate.
        destruct v0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
        destruct vidx; try discriminate.
        apply andb_true_iff in Hchk as [H12 Hpsi].
        apply andb_true_iff in H12 as [Es Hnu].
        apply ty_eqb_eq in Es; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply SP_BForallSub, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
      * destruct body as [| | | | g psi | | | |]; try discriminate.
        destruct g as [| | | sig1 tau1 lhs rhs | | | | |]; try discriminate.
        destruct lhs as [vidx| | | | | | | | | | | | t0 | | |]; try discriminate.
        -- destruct vidx; try discriminate.
           apply andb_true_iff in Hchk as [H12 Hpsi].
           apply andb_true_iff in H12 as [Es Hnu].
           apply ty_eqb_eq in Es; subst sig1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 rhs Hnu).
           apply SP_BExistsSub, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
        -- destruct t0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
           destruct vidx; try discriminate.
           destruct rhs as [| | | | | | | | | | | | u | | |]; try discriminate.
           apply andb_true_iff in Hchk as [H123 Hpsi].
           apply andb_true_iff in H123 as [H12 Hnu].
           apply andb_true_iff in H12 as [En1 En2].
           apply ty_eqb_eq in En1; apply ty_eqb_eq in En2; subst sig1 tau1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 u Hnu).
           apply SP_BExistsPrec, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
  - destruct (prev_sig phi || prev_pi phi) eqn:Ep.
    + apply orb_true_iff in Ep as [Hs | Hp];
        [apply PP_FromPrevSigma, IHs; exact Hs | apply PP_FromPrevPi, IHp; exact Hp].
    + destruct phi as [| | | | a b | a b | a b | sig body | sig body];
        cbn [pi_step_with] in Hchk; rewrite Ep in Hchk; try discriminate; simpl in Hsz.
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply PP_And; [apply (proj2 (IHn a ltac:(lia))); exact Ha | apply (proj2 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply PP_Or; [apply (proj2 (IHn a ltac:(lia))); exact Ha | apply (proj2 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply PP_Imp; [apply (proj1 (IHn a ltac:(lia))); exact Ha | apply (proj2 (IHn b ltac:(lia))); exact Hb].
      * destruct body as [| | | | | | g psi | |]; try discriminate.
        destruct g as [| | | sig1 tau1 lhs rhs | | | | |]; try discriminate.
        destruct lhs as [vidx| | | | | | | | | | | | t0 | | |]; try discriminate.
        -- destruct vidx; try discriminate.
           apply andb_true_iff in Hchk as [H12 Hpsi].
           apply andb_true_iff in H12 as [Es Hnu].
           apply ty_eqb_eq in Es; subst sig1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 rhs Hnu).
           apply PP_BForallSub, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
        -- destruct t0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
           destruct vidx; try discriminate.
           destruct rhs as [| | | | | | | | | | | | u | | |]; try discriminate.
           apply andb_true_iff in Hchk as [H123 Hpsi].
           apply andb_true_iff in H123 as [H12 Hnu].
           apply andb_true_iff in H12 as [En1 En2].
           apply ty_eqb_eq in En1; apply ty_eqb_eq in En2; subst sig1 tau1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 u Hnu).
           apply PP_BForallPrec, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
      * destruct body as [| | | | g psi | | | |]; try discriminate.
        destruct g as [| | | sig1 tau1 v0 u | | | | |]; try discriminate.
        destruct v0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
        destruct vidx; try discriminate.
        apply andb_true_iff in Hchk as [H12 Hpsi].
        apply andb_true_iff in H12 as [Es Hnu].
        apply ty_eqb_eq in Es; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply PP_BExistsSub, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
Qed.

Lemma ph_level_b_sound : forall i,
  (forall phi, is_SigmaPrec_b i phi = true -> is_SigmaPrec i phi) /\
  (forall phi, is_PiPrec_b i phi = true -> is_PiPrec i phi).
Proof.
  induction i as [| i' [IHs IHp]].
  - split; intros phi H; simpl in *.
    + apply SP_Zero, is_Delta0_b_iff; exact H.
    + apply PP_Zero, is_Delta0_b_iff; exact H.
  - unfold is_SigmaPrec_b, is_PiPrec_b in *.
    simpl ph_level_b.
    destruct (ph_level_b i') as [prev_sig prev_pi] eqn:Eprev.
    simpl in *.
    split; intro phi;
      [ exact (proj1 (ph_step_with_sound i' prev_sig prev_pi IHs IHp (fm_size phi) phi (le_n _)))
      | exact (proj2 (ph_step_with_sound i' prev_sig prev_pi IHs IHp (fm_size phi) phi (le_n _))) ].
Qed.

Theorem is_SigmaPrec_b_sound : forall i phi,
  is_SigmaPrec_b i phi = true -> is_SigmaPrec i phi.
Proof.
  intro i; exact (proj1 (ph_level_b_sound i)).
Qed.

(** Computable boolean checkers for positive prenex [\Sigma^{\prec,+}_i, \Pi^{\prec,+}_i] *)
Fixpoint sig_pos_step_with (prev_sig prev_pi : fm -> bool) (phi : fm) {struct phi} : bool :=
  if prev_sig phi || prev_pi phi then true else
  match phi with
  | FmAnd a b | FmOr a b => sig_pos_step_with prev_sig prev_pi a && sig_pos_step_with prev_sig prev_pi b
  | FmForall sig body =>
      match body with
      | FmImp (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && sig_pos_step_with prev_sig prev_pi psi
      | _ => false
      end
  | FmExists sig body =>
      match body with
      | FmAnd (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && sig_pos_step_with prev_sig prev_pi psi
      | FmAnd (FmSub n1a n1b (TmNorm (TmVar 0)) (TmNorm u)) psi =>
          ty_eqb n1a TyN1 && ty_eqb n1b TyN1 && negb (uses_var 0 u) && sig_pos_step_with prev_sig prev_pi psi
      | _ => false
      end
  | _ => false
  end.

Fixpoint pi_pos_step_with (prev_sig prev_pi : fm -> bool) (phi : fm) {struct phi} : bool :=
  if prev_sig phi || prev_pi phi then true else
  match phi with
  | FmAnd a b | FmOr a b => pi_pos_step_with prev_sig prev_pi a && pi_pos_step_with prev_sig prev_pi b
  | FmForall sig body =>
      match body with
      | FmImp (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && pi_pos_step_with prev_sig prev_pi psi
      | FmImp (FmSub n1a n1b (TmNorm (TmVar 0)) (TmNorm u)) psi =>
          ty_eqb n1a TyN1 && ty_eqb n1b TyN1 && negb (uses_var 0 u) && pi_pos_step_with prev_sig prev_pi psi
      | _ => false
      end
  | FmExists sig body =>
      match body with
      | FmAnd (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sig sig1 && negb (uses_var 0 u) && pi_pos_step_with prev_sig prev_pi psi
      | _ => false
      end
  | _ => false
  end.

Fixpoint ph_pos_level_b (i : nat) : (fm -> bool) * (fm -> bool) :=
  match i with
  | 0 => (is_Delta0_b, is_Delta0_b)
  | S i' =>
      let '(prev_sig, prev_pi) := ph_pos_level_b i' in
      (sig_pos_step_with prev_sig prev_pi, pi_pos_step_with prev_sig prev_pi)
  end.

Definition is_SigmaPrecPos_b (i : nat) (phi : fm) : bool := fst (ph_pos_level_b i) phi.
Definition is_PiPrecPos_b (i : nat) (phi : fm) : bool := snd (ph_pos_level_b i) phi.

Lemma ph_pos_step_with_sound : forall i prev_sig prev_pi,
  (forall phi, prev_sig phi = true -> is_SigmaPrecPos i phi) ->
  (forall phi, prev_pi phi = true -> is_PiPrecPos i phi) ->
  forall n phi, fm_size phi <= n ->
    (sig_pos_step_with prev_sig prev_pi phi = true -> is_SigmaPrecPos (S i) phi) /\
    (pi_pos_step_with prev_sig prev_pi phi = true -> is_PiPrecPos (S i) phi).
Proof.
  intros i prev_sig prev_pi IHs IHp.
  induction n as [| n IHn]; intros phi Hsz; [destruct phi; simpl in Hsz; lia |].
  split; intro Hchk.
  - destruct (prev_sig phi || prev_pi phi) eqn:Ep.
    + apply orb_true_iff in Ep as [Hs | Hp];
        [apply SPP_FromPrevSigma, IHs; exact Hs | apply SPP_FromPrevPi, IHp; exact Hp].
    + destruct phi as [| | | | a b | a b | a b | sig body | sig body];
        cbn [sig_pos_step_with] in Hchk; rewrite Ep in Hchk; try discriminate; simpl in Hsz.
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply SPP_And; [apply (proj1 (IHn a ltac:(lia))); exact Ha | apply (proj1 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply SPP_Or; [apply (proj1 (IHn a ltac:(lia))); exact Ha | apply (proj1 (IHn b ltac:(lia))); exact Hb].
      * destruct body as [| | | | | | g psi | |]; try discriminate.
        destruct g as [| | | sig1 tau1 v0 u | | | | |]; try discriminate.
        destruct v0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
        destruct vidx; try discriminate.
        apply andb_true_iff in Hchk as [H12 Hpsi].
        apply andb_true_iff in H12 as [Es Hnu].
        apply ty_eqb_eq in Es; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply SPP_BForallSub, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
      * destruct body as [| | | | g psi | | | |]; try discriminate.
        destruct g as [| | | sig1 tau1 lhs rhs | | | | |]; try discriminate.
        destruct lhs as [vidx| | | | | | | | | | | | t0 | | |]; try discriminate.
        -- destruct vidx; try discriminate.
           apply andb_true_iff in Hchk as [H12 Hpsi].
           apply andb_true_iff in H12 as [Es Hnu].
           apply ty_eqb_eq in Es; subst sig1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 rhs Hnu).
           apply SPP_BExistsSub, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
        -- destruct t0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
           destruct vidx; try discriminate.
           destruct rhs as [| | | | | | | | | | | | u | | |]; try discriminate.
           apply andb_true_iff in Hchk as [H123 Hpsi].
           apply andb_true_iff in H123 as [H12 Hnu].
           apply andb_true_iff in H12 as [En1 En2].
           apply ty_eqb_eq in En1; apply ty_eqb_eq in En2; subst sig1 tau1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 u Hnu).
           apply SPP_BExistsPrec, (proj1 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
  - destruct (prev_sig phi || prev_pi phi) eqn:Ep.
    + apply orb_true_iff in Ep as [Hs | Hp];
        [apply PPP_FromPrevSigma, IHs; exact Hs | apply PPP_FromPrevPi, IHp; exact Hp].
    + destruct phi as [| | | | a b | a b | a b | sig body | sig body];
        cbn [pi_pos_step_with] in Hchk; rewrite Ep in Hchk; try discriminate; simpl in Hsz.
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply PPP_And; [apply (proj2 (IHn a ltac:(lia))); exact Ha | apply (proj2 (IHn b ltac:(lia))); exact Hb].
      * apply andb_true_iff in Hchk as [Ha Hb].
        apply PPP_Or; [apply (proj2 (IHn a ltac:(lia))); exact Ha | apply (proj2 (IHn b ltac:(lia))); exact Hb].
      * destruct body as [| | | | | | g psi | |]; try discriminate.
        destruct g as [| | | sig1 tau1 lhs rhs | | | | |]; try discriminate.
        destruct lhs as [vidx| | | | | | | | | | | | t0 | | |]; try discriminate.
        -- destruct vidx; try discriminate.
           apply andb_true_iff in Hchk as [H12 Hpsi].
           apply andb_true_iff in H12 as [Es Hnu].
           apply ty_eqb_eq in Es; subst sig1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 rhs Hnu).
           apply PPP_BForallSub, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
        -- destruct t0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
           destruct vidx; try discriminate.
           destruct rhs as [| | | | | | | | | | | | u | | |]; try discriminate.
           apply andb_true_iff in Hchk as [H123 Hpsi].
           apply andb_true_iff in H123 as [H12 Hnu].
           apply andb_true_iff in H12 as [En1 En2].
           apply ty_eqb_eq in En1; apply ty_eqb_eq in En2; subst sig1 tau1.
           apply negb_true_iff in Hnu.
           rewrite <- (tm_shift_unshift0 u Hnu).
           apply PPP_BForallPrec, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
      * destruct body as [| | | | g psi | | | |]; try discriminate.
        destruct g as [| | | sig1 tau1 v0 u | | | | |]; try discriminate.
        destruct v0 as [vidx| | | | | | | | | | | | | | |]; try discriminate.
        destruct vidx; try discriminate.
        apply andb_true_iff in Hchk as [H12 Hpsi].
        apply andb_true_iff in H12 as [Es Hnu].
        apply ty_eqb_eq in Es; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply PPP_BExistsSub, (proj2 (IHn psi ltac:(simpl in Hsz; lia))); exact Hpsi.
Qed.

Lemma ph_pos_level_b_sound : forall i,
  (forall phi, is_SigmaPrecPos_b i phi = true -> is_SigmaPrecPos i phi) /\
  (forall phi, is_PiPrecPos_b i phi = true -> is_PiPrecPos i phi).
Proof.
  induction i as [| i' [IHs IHp]].
  - split; intros phi H; simpl in *.
    + apply SPP_Zero, is_Delta0_b_iff; exact H.
    + apply PPP_Zero, is_Delta0_b_iff; exact H.
  - unfold is_SigmaPrecPos_b, is_PiPrecPos_b in *.
    simpl ph_pos_level_b.
    destruct (ph_pos_level_b i') as [prev_sig prev_pi] eqn:Eprev.
    simpl in *.
    split; intro phi;
      [ exact (proj1 (ph_pos_step_with_sound i' prev_sig prev_pi IHs IHp (fm_size phi) phi (le_n _)))
      | exact (proj2 (ph_pos_step_with_sound i' prev_sig prev_pi IHs IHp (fm_size phi) phi (le_n _))) ].
Qed.

Theorem is_SigmaPrecPos_b_sound : forall i phi,
  is_SigmaPrecPos_b i phi = true -> is_SigmaPrecPos i phi.
Proof.
  intro i; exact (proj1 (ph_pos_level_b_sound i)).
Qed.

(* ========================================================================= *)
(** ** Part 3: Theory Footprint Lattice and Subtheory Monotonicity *)
(* ========================================================================= *)

Inductive ind_tier : Type :=
| Tier_Delta0 : ind_tier
| Tier_Si2    : nat -> ind_tier.

Definition norm_tier (t : ind_tier) : ind_tier :=
  match t with
  | Tier_Delta0 => Tier_Delta0
  | Tier_Si2 0 => Tier_Delta0
  | Tier_Si2 (S k) => Tier_Si2 (S k)
  end.

Definition tier_rank (t : ind_tier) : nat :=
  match t with
  | Tier_Delta0 => 0
  | Tier_Si2 i => i
  end.

Definition mode_le (m1 m2 : mode) : bool :=
  match m1, m2 with
  | Intuitionistic, _ => true
  | Classical, Classical => true
  | Classical, Intuitionistic => false
  end.

Definition mode_join (m1 m2 : mode) : mode :=
  match m1, m2 with
  | Intuitionistic, Intuitionistic => Intuitionistic
  | _, _ => Classical
  end.

Definition tier_join (t1 t2 : ind_tier) : ind_tier :=
  let r := Nat.max (tier_rank t1) (tier_rank t2) in
  match r with
  | 0 => Tier_Delta0
  | S k => Tier_Si2 (S k)
  end.

Record kfootprint : Type := {
  kfp_mode : mode;
  kfp_tier : ind_tier
}.

Definition fp_base : kfootprint :=
  {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

Definition fp_join (fp1 fp2 : kfootprint) : kfootprint :=
  {| kfp_mode := mode_join (kfp_mode fp1) (kfp_mode fp2);
     kfp_tier := tier_join (kfp_tier fp1) (kfp_tier fp2) |}.

Definition fp_le (fp1 fp2 : kfootprint) : bool :=
  mode_le (kfp_mode fp1) (kfp_mode fp2) &&
  Nat.leb (tier_rank (kfp_tier fp1)) (tier_rank (kfp_tier fp2)).

Lemma fp_le_refl : forall fp, fp_le fp fp = true.
Proof.
  intros [[|] t]; unfold fp_le; simpl; apply Nat.leb_refl.
Qed.

Lemma fp_join_le_l : forall fp1 fp2, fp_le fp1 (fp_join fp1 fp2) = true.
Proof.
  intros [[|] t1] [[|] t2]; unfold fp_le, fp_join, tier_join; simpl;
    apply Nat.leb_le; destruct (Nat.max (tier_rank t1) (tier_rank t2)) eqn:E;
    simpl; lia.
Qed.

Lemma fp_join_le_r : forall fp1 fp2, fp_le fp2 (fp_join fp1 fp2) = true.
Proof.
  intros [[|] t1] [[|] t2]; unfold fp_le, fp_join, tier_join; simpl;
    apply Nat.leb_le; destruct (Nat.max (tier_rank t1) (tier_rank t2)) eqn:E;
    simpl; lia.
Qed.

(** Intuitionistic substructure-induction axioms for positive prenex [\Sigma^{\prec,+}_i] *)
Inductive muISi2_sub_axiom (i : nat) : ctx -> fm -> Prop :=
| Ax_ISi2Sub_Base : forall G phi,
    muPV_axiom Intuitionistic G phi ->
    muISi2_sub_axiom i G phi
| Ax_ISi2Sub_Ind : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    is_SigmaPrecPos i phi ->
    muISi2_sub_axiom i G (SubInd_fm Intuitionistic tau rho u phi).

Lemma muISi2_sub_axiom_wf : forall i G phi,
  muISi2_sub_axiom i G phi -> wf_fm G phi.
Proof.
  intros i G phi [G0 phi0 Hb | G0 tau rho u phi0 Htau Hu Hwf _].
  - exact (muPV_axiom_wf Intuitionistic G0 phi0 Hb).
  - exact (wf_fm_SubInd Intuitionistic G0 tau rho u phi0 Htau Hu Hwf).
Qed.

Definition fp_axiom (fp : kfootprint) : ctx -> fm -> Prop :=
  match kfp_mode fp, norm_tier (kfp_tier fp) with
  | Intuitionistic, Tier_Delta0 => muPV_axiom Intuitionistic
  | Classical, Tier_Delta0      => muPV_axiom Classical
  | Intuitionistic, Tier_Si2 i  => muISi2_sub_axiom i
  | Classical, Tier_Si2 i       => muSi2_axiom i
  end.

Lemma fp_axiom_wf : forall fp G phi,
  fp_axiom fp G phi -> wf_fm G phi.
Proof.
  intros [[|] t] G phi H; unfold fp_axiom in H; simpl in H.
  - destruct t as [|[|k]]; simpl in H;
      [apply muPV_axiom_wf with (m := Intuitionistic); exact H
      | apply muPV_axiom_wf with (m := Intuitionistic); exact H
      | eapply muISi2_sub_axiom_wf; exact H].
  - destruct t as [|[|k]]; simpl in H;
      [apply muPV_axiom_wf with (m := Classical); exact H
      | apply muPV_axiom_wf with (m := Classical); exact H
      | eapply muSi2_axiom_wf; exact H].
Qed.

Definition fp_prv (fp : kfootprint) (G : ctx) (phi : fm) : Prop :=
  match kfp_mode fp, norm_tier (kfp_tier fp) with
  | Intuitionistic, Tier_Delta0 => muIPV_prv G phi
  | Classical, Tier_Delta0      => muPV_prv G phi
  | Intuitionistic, Tier_Si2 i  => hilbert_prv Intuitionistic (muISi2_sub_axiom i) G phi
  | Classical, Tier_Si2 i       => muSi2_prv i G phi
  end.

Lemma nd_prv_to_fp_prv : forall fp G phi,
  nd_prv (kfp_mode fp) (fp_axiom fp) G [] phi ->
  fp_prv fp G phi.
Proof.
  intros [[|] t] G phi H; unfold fp_prv, fp_axiom in *; simpl in *.
  - destruct t as [|[|k]]; simpl in *.
    + exact (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) G phi) H).
    + exact (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) G phi) H).
    + exact (proj1 (prop_A_2_hilbert_nd_nil Intuitionistic (muISi2_sub_axiom (S k)) (muISi2_sub_axiom_wf (S k)) G phi) H).
  - destruct t as [|[|k]]; simpl in *.
    + exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G phi) H).
    + exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muPV_axiom Classical) (muPV_axiom_wf Classical) G phi) H).
    + exact (proj1 (prop_A_2_hilbert_nd_nil Classical (muSi2_axiom (S k)) (muSi2_axiom_wf (S k)) G phi) H).
Qed.

Lemma nd_upgrade : forall m1 m2 (Ax1 Ax2 : ctx -> fm -> Prop),
  mode_le m1 m2 = true ->
  (forall G0 psi, Ax1 G0 psi -> nd_prv m2 Ax2 G0 [] psi) ->
  (forall G0 psi, Ax2 G0 psi -> wf_fm G0 psi) ->
  forall G Delta phi,
    nd_prv m1 Ax1 G Delta phi ->
    nd_prv m2 Ax2 G Delta phi.
Proof.
  intros m1 m2 Ax1 Ax2 Hm Hax Hwf2 G Delta phi Hprv.
  induction Hprv.
  - eapply ND_WeakHyp with (Delta1 := []); [exact H | intros _ [] | apply Hax; exact H0].
  - apply ND_Hyp; assumption.
  - apply ND_Weak; assumption.
  - apply ND_TopI; assumption.
  - apply ND_BotE; assumption.
  - apply ND_AndI; assumption.
  - eapply ND_AndE1; exact IHHprv.
  - eapply ND_AndE2; exact IHHprv.
  - apply ND_OrI1; assumption.
  - apply ND_OrI2; assumption.
  - eapply ND_OrE; eassumption.
  - apply ND_ImpI; assumption.
  - eapply ND_ImpE; eassumption.
  - apply ND_ForallI; assumption.
  - eapply ND_ForallE; eassumption.
  - eapply ND_ExistsI; eassumption.
  - eapply ND_ExistsE; eassumption.
  - apply ND_EqI; assumption.
  - eapply ND_EqE; eassumption.
  - destruct m1, m2; simpl in Hm; try discriminate.
    apply ND_LEM; [reflexivity | exact H0 | exact H1].
  - eapply ND_WeakHyp; eassumption.
Qed.

(** Classical derivation of [SubInd_fm Intuitionistic] from [SubInd_fm Classical]
    for any axiom set extending [muPV_axiom Classical] *)
Section ClassicalStrictSub.
  Variable Ax : ctx -> fm -> Prop.
  Hypothesis HAx_wf : forall G0 psi, Ax G0 psi -> wf_fm G0 psi.
  Hypothesis HAx_cl : forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi.

  Local Ltac solve_kctx :=
    unfold wf_ctx in *; simpl in *;
    repeat match goal with
    | H : _ = true |- _ => rewrite H
    end;
    try reflexivity.

  Local Definition kc_notb (b : tm) : tm :=
    TmCase b TmTT TmFF.

  Local Lemma has_type_kc_ff : forall G, wf_ctx G = true -> has_type G TmFF TyTwo.
  Proof.
    intros G Hctx; apply T_Inl; [reflexivity | apply T_Unit; exact Hctx].
  Qed.

  Local Lemma has_type_kc_tt : forall G, wf_ctx G = true -> has_type G TmTT TyTwo.
  Proof.
    intros G Hctx; apply T_Inr; [reflexivity | apply T_Unit; exact Hctx].
  Qed.

  Local Lemma has_type_kc_notb : forall G b, has_type G b TyTwo -> has_type G (kc_notb b) TyTwo.
  Proof.
    intros G b Hb; pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
    eapply T_Case; [exact Hb | apply has_type_kc_tt; solve_kctx | apply has_type_kc_ff; solve_kctx].
  Qed.

  Local Lemma cl_ax_sub_refl_n1 : forall G Delta n,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    nd_prv Classical Ax G Delta (FmSub TyN1 TyN1 n n).
  Proof.
    intros G Delta n HDel Hn.
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    assert (Hout : has_type G (TmOut n) (unfold_mu FN1)) by (apply T_Out; exact Hn).
    assert (Hio : has_type G (TmIn FN1 (TmOut n)) TyN1) by (apply T_In; [reflexivity | exact Hout]).
    assert (Heta : nd_prv Classical Ax G Delta (FmEq TyN1 (TmIn FN1 (TmOut n)) n))
      by (apply ND_Ax; [exact HDel | apply HAx_cl, Ax_D4_Eta; exact Hn]).
    assert (HS4 : nd_prv Classical Ax G Delta
      (FmIff (FmSub TyN1 TyN1 n (TmIn FN1 (TmOut n)))
             (FmOr (FmGuardEq TyN1 TyN1 (FmEq TyN1 n (TmIn FN1 (TmOut n))))
                   (FmSub TyN1 (unfold_mu FN1) n (TmOut n)))))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_S4 Classical G TyN1 FN1 n (TmOut n) eq_refl Hn Hout)]).
    rewrite FmGuardEq_same in HS4.
    assert (Heta_sym : nd_prv Classical Ax G Delta (FmEq TyN1 n (TmIn FN1 (TmOut n))))
      by (eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hio | exact Hn | exact Heta]).
    assert (Hn_sub_io : nd_prv Classical Ax G Delta (FmSub TyN1 TyN1 n (TmIn FN1 (TmOut n)))).
    { eapply (nd_iff_r Classical Ax); [exact HS4 |].
      apply ND_OrI1; [apply WF_Sub; auto | exact Heta_sym]. }
    eapply (nd_sub_eq_r Classical Ax HAx_wf); [exact Hn | exact Hio | exact Hn | exact Heta | exact Hn_sub_io].
  Qed.

  Local Lemma cl_ax_two_exhaust : forall G Delta b,
    Forall (wf_fm G) Delta ->
    has_type G b TyTwo ->
    nd_prv Classical Ax G Delta (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)).
  Proof.
    intros G Delta b HDel Hb.
    pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
    assert (Hexh : nd_prv Classical Ax G Delta
      (FmOr (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))))
            (FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))))))
      by (apply ND_Ax; [exact HDel | apply HAx_cl, Ax_D3_Exhaust; exact Hb]).
    assert (HwGoal : wf_fm G (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
      by (apply WF_Or; apply WF_Eq; [exact Hb | apply has_type_kc_ff; auto | exact Hb | apply has_type_kc_tt; auto]).
    eapply ND_OrE; [exact Hexh | |].
    - set (ExL := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0)))).
      assert (HwExL : wf_fm G ExL)
        by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Classical Ax HAx_wf
                G (ExL :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
        [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
      set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_kctx.
      set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
                 :: FmEq TyTwo (tm_shift b) (TmInl TyOne TyOne (TmVar 0))
                 :: map fm_shift (ExL :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
      assert (Hu : nd_prv Classical Ax G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD1 | apply HAx_cl, Ax_D1_One; exact Hu0]).
      assert (Hf : has_type (TyOne :: G1) (TmInl TyOne TyOne (TmVar 0)) TyTwo)
        by (apply T_Inl; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G1 D1 TyOne TyTwo _ _ _ Hf Hu0 (T_Unit G1 Hctx1) Hu) as Hc;
        unfold tm_subst0 in Hc; simpl in Hc.
      change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
        with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
      apply ND_OrI1; [apply WF_Eq; [exact Hb1 | apply has_type_kc_tt; exact Hctx1] |].
      eapply (nd_eq_trans Classical Ax HAx_wf);
        [exact Hb1 | apply T_Inl; [reflexivity | exact Hu0] | apply has_type_kc_ff; exact Hctx1 | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
    - set (ExR := FmBExistsSub TyOne TyTwo b (FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0)))).
      assert (HwExR : wf_fm G ExR)
        by (eapply wf_fm_BExistsSub; [reflexivity | exact Hb | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]]).
      eapply (nd_bexists_sub_elim Classical Ax HAx_wf
                G (ExR :: Delta) TyOne TyTwo b _ (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)));
        [exact HwGoal | exact Hb | apply ND_Hyp; [exact Hctx | constructor; auto | left; reflexivity] |].
      set (G1 := TyOne :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_kctx.
      set (D1 := FmSub TyOne TyTwo (TmVar 0) (tm_shift b)
                 :: FmEq TyTwo (tm_shift b) (TmInr TyOne TyOne (TmVar 0))
                 :: map fm_shift (ExR :: Delta)).
      assert (Hu0 : has_type G1 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hb1 : has_type G1 (tm_shift b) TyTwo) by (apply has_type_weaken; auto).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; auto]]]).
      assert (Hu : nd_prv Classical Ax G1 D1 (FmEq TyOne (TmVar 0) TmUnit))
        by (apply ND_Ax; [exact HD1 | apply HAx_cl, Ax_D1_One; exact Hu0]).
      assert (Hf : has_type (TyOne :: G1) (TmInr TyOne TyOne (TmVar 0)) TyTwo)
        by (apply T_Inr; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G1 D1 TyOne TyTwo _ _ _ Hf Hu0 (T_Unit G1 Hctx1) Hu) as Hc;
        unfold tm_subst0 in Hc; simpl in Hc.
      change (fm_shift (FmOr (FmEq TyTwo b TmFF) (FmEq TyTwo b TmTT)))
        with (FmOr (FmEq TyTwo (tm_shift b) TmFF) (FmEq TyTwo (tm_shift b) TmTT)).
      apply ND_OrI2; [apply WF_Eq; [exact Hb1 | apply has_type_kc_ff; exact Hctx1] |].
      eapply (nd_eq_trans Classical Ax HAx_wf);
        [exact Hb1 | apply T_Inr; [reflexivity | exact Hu0] | apply has_type_kc_tt; exact Hctx1 | apply ND_Hyp; [exact Hctx1 | exact HD1 | right; left; reflexivity] | exact Hc].
  Qed.

  Local Lemma cl_ax_norm_two_le_true : forall G Delta b,
    Forall (wf_fm G) Delta ->
    has_type G b TyTwo ->
    nd_prv Classical Ax G Delta (FmSub TyN1 TyN1 (TmNorm b) (TmNorm TmTT)).
  Proof.
    intros G Delta b HDel Hb.
    pose proof (has_type_wf_ctx _ _ _ Hb) as Hctx.
    assert (Htt : has_type G TmTT TyTwo) by (apply has_type_kc_tt; exact Hctx).
    assert (Hff : has_type G TmFF TyTwo) by (apply has_type_kc_ff; exact Hctx).
    assert (Hf_n : has_type (TyTwo :: G) (TmNorm (TmVar 0)) TyN1)
      by (eapply T_Norm; apply T_Var; [solve_kctx | reflexivity]).
    assert (Hntt : has_type G (TmNorm TmTT) TyN1) by (eapply T_Norm; exact Htt).
    assert (Hrefl : nd_prv Classical Ax G Delta (FmSub TyN1 TyN1 (TmNorm TmTT) (TmNorm TmTT)))
      by (apply cl_ax_sub_refl_n1; [exact HDel | exact Hntt]).
    eapply ND_OrE; [exact (cl_ax_two_exhaust G Delta b HDel Hb) | |].
    - set (D1 := FmEq TyTwo b TmFF :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G D1 TyTwo TyN1 _ b TmFF Hf_n Hb Hff
                    (ND_Hyp Classical Ax _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnb_nf;
        unfold tm_subst0 in Hnb_nf; simpl in Hnb_nf.
      assert (Hnf : nd_prv Classical Ax G D1 (FmEq TyN1 (TmNorm TmFF) (TmSucc (TmNorm TmUnit))))
        by (apply ND_Ax; [exact HD1 | apply HAx_cl; exact (Ax_N2_Inl Classical G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
      assert (Hnt : nd_prv Classical Ax G D1 (FmEq TyN1 (TmNorm TmTT) (TmSucc (TmNorm TmUnit))))
        by (apply ND_Ax; [exact HD1 | apply HAx_cl; exact (Ax_N2_Inr Classical G TyOne TyOne TmUnit eq_refl (T_Unit G Hctx))]).
      assert (Hnb_nt : nd_prv Classical Ax G D1 (FmEq TyN1 (TmNorm b) (TmNorm TmTT))).
      { eapply (nd_eq_trans Classical Ax HAx_wf);
          [ eapply T_Norm; exact Hb | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx | exact Hntt
          | eapply (nd_eq_trans Classical Ax HAx_wf);
              [ eapply T_Norm; exact Hb | eapply T_Norm; exact Hff | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx
              | exact Hnb_nf | exact Hnf ]
          | eapply (nd_eq_sym Classical Ax HAx_wf);
              [ exact Hntt | apply has_type_Succ; eapply T_Norm; apply T_Unit; exact Hctx | exact Hnt ] ]. }
      eapply (nd_sub_eq_l Classical Ax HAx_wf);
        [ exact Hntt | eapply T_Norm; exact Hb | exact Hntt
        | eapply (nd_eq_sym Classical Ax HAx_wf); [eapply T_Norm; exact Hb | exact Hntt | exact Hnb_nt]
        | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; auto | exact Hrefl] ].
    - set (D1 := FmEq TyTwo b TmTT :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G D1 TyTwo TyN1 _ b TmTT Hf_n Hb Htt
                    (ND_Hyp Classical Ax _ _ _ Hctx HD1 (or_introl eq_refl))) as Hnb_nt;
        unfold tm_subst0 in Hnb_nt; simpl in Hnb_nt.
      eapply (nd_sub_eq_l Classical Ax HAx_wf);
        [ exact Hntt | eapply T_Norm; exact Hb | exact Hntt
        | eapply (nd_eq_sym Classical Ax HAx_wf); [eapply T_Norm; exact Hb | exact Hntt | exact Hnb_nt]
        | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; auto | exact Hrefl] ].
  Qed.

  Local Definition kc_pstep : tm := TmCase (TmVar 0) TmFF (kc_notb (TmVar 0)).
  Local Definition kc_par (t : tm) : tm := TmIter FN1 TyTwo t kc_pstep TmTT.

  Local Lemma has_type_kc_pstep : forall G,
    wf_ctx G = true ->
    has_type (ty_subst0 TyTwo FN1 :: G) kc_pstep TyTwo.
  Proof.
    intros G Hctx; change (ty_subst0 TyTwo FN1) with (TySum TyOne TyTwo).
    unfold kc_pstep; eapply T_Case;
      [ apply T_Var; [solve_kctx | reflexivity]
      | apply has_type_kc_ff; solve_kctx
      | apply has_type_kc_notb, T_Var; [solve_kctx | reflexivity] ].
  Qed.

  Local Lemma has_type_kc_par : forall G t,
    has_type G t TyN1 -> has_type G (kc_par t) TyTwo.
  Proof.
    intros G t Ht; pose proof (has_type_wf_ctx _ _ _ Ht) as Hctx.
    unfold kc_par; eapply T_Iter;
      [ reflexivity | exact Ht | apply has_type_kc_pstep; exact Hctx | apply has_type_kc_tt; exact Hctx ].
  Qed.

  Local Lemma cl_ax_parity_neq_succ : forall G Delta n,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    nd_prv Classical Ax G Delta (FmNot (FmEq TyN1 n (TmSucc n))).
  Proof.
    intros G Delta n HDel Hn.
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    assert (Hsn : has_type G (TmSucc n) TyN1) by (apply has_type_Succ; exact Hn).
    assert (Hpn : has_type G (kc_par n) TyTwo) by (apply has_type_kc_par; exact Hn).
    assert (Hv : has_type G (TmInr TyOne TyN1 n) (unfold_mu FN1))
      by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hn]).
    assert (Hst : has_type (ty_subst0 TyTwo FN1 :: G) kc_pstep TyTwo) by (apply has_type_kc_pstep; exact Hctx).
    assert (Htt : has_type G TmTT TyTwo) by (apply has_type_kc_tt; exact Hctx).
    set (cand := iter_step_cand FN1 TyTwo (TmInr TyOne TyN1 n) kc_pstep TmTT).
    assert (Hcand_t : has_type G cand TyTwo)
      by (eapply has_type_iter_step_cand; [reflexivity | reflexivity | exact Hv | exact Hst | exact Htt]).
    assert (HI1 : nd_prv Classical Ax G Delta
      (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm TmTT)) (FmEq TyTwo (kc_par (TmSucc n)) cand)))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_I1 Classical G FN1 TyTwo TyTwo (TmInr TyOne TyN1 n) kc_pstep TmTT eq_refl eq_refl Hv Hst Htt)]).
    pose proof (ND_ImpE _ _ _ _ _ _ HI1 (cl_ax_norm_two_le_true G Delta cand HDel Hcand_t)) as Hpar_cand.
    assert (Hbr : has_type_branches G [TyN1] [TyTwo] [kc_par (TmVar 0)])
      by (apply TB_Cons; [apply has_type_kc_par, T_Var; [solve_kctx | reflexivity] | apply TB_Nil]).
    assert (Hmap_sum : nd_prv Classical Ax G Delta
      (FmEq (TySum TyOne TyTwo) (TmMap (TySum TyOne (TyVar 0)) (TmInr TyOne TyN1 n) [kc_par (TmVar 0)])
            (TmInr TyOne TyTwo (TmMap (TyVar 0) n [kc_par (TmVar 0)]))))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_D5_SumR Classical G TyOne (TyVar 0) [TyN1] [TyTwo] [kc_par (TmVar 0)] n Hctx eq_refl eq_refl eq_refl eq_refl eq_refl Hbr Hn)]).
    assert (Hmap_var : nd_prv Classical Ax G Delta
      (FmEq TyTwo (TmMap (TyVar 0) n [kc_par (TmVar 0)]) (kc_par n))).
    { change (kc_par n) with (tm_subst0 n (kc_par (TmVar 0))).
      apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_D5_Var Classical G [TyN1] [TyTwo] [kc_par (TmVar 0)] 0 TyN1 TyTwo (kc_par (TmVar 0)) n Hctx eq_refl eq_refl eq_refl Hbr eq_refl eq_refl eq_refl Hn)]. }
    assert (Hf_inr2 : has_type (TyTwo :: G) (TmInr TyOne TyTwo (TmVar 0)) (TySum TyOne TyTwo))
      by (apply T_Inr; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]).
    assert (Hmv_t : has_type G (TmMap (TyVar 0) n [kc_par (TmVar 0)]) TyTwo)
      by (change TyTwo with (ty_inst [TyTwo] (TyVar 0)); apply (T_Map G (TyVar 0) [TyN1] [TyTwo] n [kc_par (TmVar 0)] Hctx eq_refl eq_refl eq_refl eq_refl Hn Hbr)).
    pose proof (nd_eq_cong Classical Ax HAx_wf G Delta TyTwo (TySum TyOne TyTwo) _ _ _ Hf_inr2 Hmv_t Hpn Hmap_var) as Hinr_mv;
      unfold tm_subst0 in Hinr_mv; simpl in Hinr_mv.
    assert (Hms_t : has_type G (TmMap FN1 (TmInr TyOne TyN1 n) [kc_par (TmVar 0)]) (TySum TyOne TyTwo))
      by (change (TySum TyOne TyTwo) with (ty_inst [TyTwo] FN1); apply (T_Map G FN1 [TyN1] [TyTwo] (TmInr TyOne TyN1 n) [kc_par (TmVar 0)] Hctx eq_refl eq_refl eq_refl eq_refl Hv Hbr)).
    assert (Hmap_eq : nd_prv Classical Ax G Delta
      (FmEq (TySum TyOne TyTwo) (TmMap FN1 (TmInr TyOne TyN1 n) [kc_par (TmVar 0)]) (TmInr TyOne TyTwo (kc_par n)))).
    { eapply (nd_eq_trans Classical Ax HAx_wf);
        [exact Hms_t | apply T_Inr; [reflexivity | exact Hmv_t] | apply T_Inr; [reflexivity | exact Hpn] | exact Hmap_sum | exact Hinr_mv]. }
    pose proof (nd_eq_cong Classical Ax HAx_wf G Delta (TySum TyOne TyTwo) TyTwo kc_pstep _ _ Hst Hms_t (T_Inr G TyOne TyTwo (kc_par n) eq_refl Hpn) Hmap_eq) as Hcand_inr.
    change (tm_subst0 (TmMap FN1 (TmInr TyOne TyN1 n) [kc_par (TmVar 0)]) kc_pstep) with cand in Hcand_inr.
    change (tm_subst0 (TmInr TyOne TyTwo (kc_par n)) kc_pstep)
      with (TmCase (TmInr TyOne TyTwo (kc_par n)) TmFF (kc_notb (TmVar 0))) in Hcand_inr.
    assert (HbR : nd_prv Classical Ax G Delta
      (FmEq TyTwo (TmCase (TmInr TyOne TyTwo (kc_par n)) TmFF (kc_notb (TmVar 0))) (kc_notb (kc_par n)))).
    { change (kc_notb (kc_par n)) with (tm_subst0 (kc_par n) (kc_notb (TmVar 0))).
      apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_D3_BetaR Classical G TyOne TyTwo TyTwo (kc_par n) TmFF (kc_notb (TmVar 0)) eq_refl Hpn (has_type_kc_ff _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_kc_notb _ _ (T_Var (TyTwo :: G) 0 TyTwo (wf_ctx_cons TyTwo G eq_refl Hctx) eq_refl)))]. }
    assert (Htc_inr : has_type G (TmCase (TmInr TyOne TyTwo (kc_par n)) TmFF (kc_notb (TmVar 0))) TyTwo)
      by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hpn) | apply has_type_kc_ff; solve_kctx | apply has_type_kc_notb, T_Var; [solve_kctx | reflexivity]]).
    assert (Hpar_succ : nd_prv Classical Ax G Delta (FmEq TyTwo (kc_par (TmSucc n)) (kc_notb (kc_par n)))).
    { eapply (nd_eq_trans Classical Ax HAx_wf);
        [ apply has_type_kc_par; exact Hsn | exact Hcand_t | apply has_type_kc_notb; exact Hpn
        | exact Hpar_cand
        | eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hcand_t | exact Htc_inr | apply has_type_kc_notb; exact Hpn
            | exact Hcand_inr | exact HbR ] ]. }
    apply ND_ImpI; [apply WF_Eq; auto |].
    set (D1 := FmEq TyN1 n (TmSucc n) :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
    assert (Hf_par : has_type (TyN1 :: G) (kc_par (TmVar 0)) TyTwo)
      by (apply has_type_kc_par, T_Var; [solve_kctx | reflexivity]).
    pose proof (nd_eq_cong Classical Ax HAx_wf G D1 TyN1 TyTwo (kc_par (TmVar 0)) n (TmSucc n) Hf_par Hn Hsn
                  (ND_Hyp Classical Ax _ _ _ Hctx HD1 (or_introl eq_refl))) as Hp_eq;
      change (tm_subst0 n (kc_par (TmVar 0))) with (kc_par n) in Hp_eq;
      change (tm_subst0 (TmSucc n) (kc_par (TmVar 0))) with (kc_par (TmSucc n)) in Hp_eq.
    assert (Hp_not : nd_prv Classical Ax G D1 (FmEq TyTwo (kc_par n) (kc_notb (kc_par n)))).
    { eapply (nd_eq_trans Classical Ax HAx_wf);
        [ exact Hpn | apply has_type_kc_par; exact Hsn | apply has_type_kc_notb; exact Hpn
        | exact Hp_eq | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; auto | exact Hpar_succ] ]. }
    assert (Hf_nb : has_type (TyTwo :: G) (kc_notb (TmVar 0)) TyTwo)
      by (apply has_type_kc_notb, T_Var; [solve_kctx | reflexivity]).
    eapply ND_OrE; [exact (cl_ax_two_exhaust G D1 (kc_par n) HD1 Hpn) | |].
    - set (D2 := FmEq TyTwo (kc_par n) TmFF :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hpn | apply has_type_kc_ff; exact Hctx] | exact HD1]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G D2 TyTwo TyTwo (kc_notb (TmVar 0)) (kc_par n) TmFF Hf_nb Hpn (has_type_kc_ff G Hctx)
                    (ND_Hyp Classical Ax _ _ _ Hctx HD2 (or_introl eq_refl))) as Hn1;
        unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hb0 : nd_prv Classical Ax G D2 (FmEq TyTwo (kc_notb TmFF) TmTT))
        by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D3_BetaL Classical G TyOne TyOne TyTwo TmUnit TmTT TmFF eq_refl (T_Unit G Hctx) (has_type_kc_tt _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_kc_ff _ (wf_ctx_cons TyOne G eq_refl Hctx)))]).
      assert (Hdisj : nd_prv Classical Ax G D2 (FmNot (FmEq TyTwo TmFF TmTT)))
        by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D3_Disj Classical G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))]).
      eapply ND_ImpE; [exact Hdisj |].
      eapply (nd_eq_trans Classical Ax HAx_wf);
        [ apply has_type_kc_ff; exact Hctx | exact Hpn | apply has_type_kc_tt; exact Hctx
        | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hpn | apply has_type_kc_ff; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]]
        | eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hpn | apply has_type_kc_notb; exact Hpn | apply has_type_kc_tt; exact Hctx
            | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; [exact Hpn | apply has_type_kc_ff; exact Hctx] | exact Hp_not]
            | eapply (nd_eq_trans Classical Ax HAx_wf);
                [ apply has_type_kc_notb; exact Hpn | apply has_type_kc_notb, has_type_kc_ff; exact Hctx | apply has_type_kc_tt; exact Hctx
                | exact Hn1 | exact Hb0 ] ] ].
    - set (D2 := FmEq TyTwo (kc_par n) TmTT :: D1); assert (HD2 : Forall (wf_fm G) D2) by (constructor; [apply WF_Eq; [exact Hpn | apply has_type_kc_tt; exact Hctx] | exact HD1]).
      pose proof (nd_eq_cong Classical Ax HAx_wf G D2 TyTwo TyTwo (kc_notb (TmVar 0)) (kc_par n) TmTT Hf_nb Hpn (has_type_kc_tt G Hctx)
                    (ND_Hyp Classical Ax _ _ _ Hctx HD2 (or_introl eq_refl))) as Hn1;
        unfold tm_subst0 in Hn1; simpl in Hn1.
      assert (Hb0 : nd_prv Classical Ax G D2 (FmEq TyTwo (kc_notb TmTT) TmFF))
        by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D3_BetaR Classical G TyOne TyOne TyTwo TmUnit TmTT TmFF eq_refl (T_Unit G Hctx) (has_type_kc_tt _ (wf_ctx_cons TyOne G eq_refl Hctx)) (has_type_kc_ff _ (wf_ctx_cons TyOne G eq_refl Hctx)))]).
      assert (Hdisj : nd_prv Classical Ax G D2 (FmNot (FmEq TyTwo TmFF TmTT)))
        by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D3_Disj Classical G TyOne TyOne TmUnit TmUnit (T_Unit G Hctx) (T_Unit G Hctx))]).
      eapply ND_ImpE; [exact Hdisj |].
      eapply (nd_eq_sym Classical Ax HAx_wf); [apply has_type_kc_tt; exact Hctx | apply has_type_kc_ff; exact Hctx |].
      eapply (nd_eq_trans Classical Ax HAx_wf);
        [ apply has_type_kc_tt; exact Hctx | exact Hpn | apply has_type_kc_ff; exact Hctx
        | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hpn | apply has_type_kc_tt; exact Hctx | apply ND_Hyp; [exact Hctx | exact HD2 | left; reflexivity]]
        | eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hpn | apply has_type_kc_notb; exact Hpn | apply has_type_kc_ff; exact Hctx
            | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; [exact Hpn | apply has_type_kc_tt; exact Hctx] | exact Hp_not]
            | eapply (nd_eq_trans Classical Ax HAx_wf);
                [ apply has_type_kc_notb; exact Hpn | apply has_type_kc_notb, has_type_kc_tt; exact Hctx | apply has_type_kc_ff; exact Hctx
                | exact Hn1 | exact Hb0 ] ] ].
  Qed.

  Local Lemma cl_ax_n_sub_succ_n : forall G Delta m,
    Forall (wf_fm G) Delta ->
    has_type G m TyN1 ->
    nd_prv Classical Ax G Delta (FmSub TyN1 TyN1 m (TmSucc m)).
  Proof.
    intros G Delta m HDel Hm.
    assert (Hinr : has_type G (TmInr TyOne TyN1 m) (unfold_mu FN1))
      by (change (unfold_mu FN1) with (TySum TyOne TyN1); apply T_Inr; [reflexivity | exact Hm]).
    assert (HS3 : nd_prv Classical Ax G Delta
      (FmIff (FmSub TyN1 (TySum TyOne TyN1) m (TmInr TyOne TyN1 m))
             (FmOr FmBot (FmSub TyN1 TyN1 m m))))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_S3_R Classical G TyN1 TyOne TyN1 m m eq_refl Hm Hm)]).
    pose proof (nd_iff_r _ _ _ _ _ _ HS3
                  (ND_OrI2 _ _ _ _ _ _ (WF_Bot _ (has_type_wf_ctx _ _ _ Hm)) (cl_ax_sub_refl_n1 G Delta m HDel Hm))) as H1.
    assert (HS4 : nd_prv Classical Ax G Delta
      (FmIff (FmSub TyN1 TyN1 m (TmSucc m))
             (FmOr (FmEq TyN1 m (TmSucc m))
                   (FmSub TyN1 (unfold_mu FN1) m (TmInr TyOne TyN1 m)))))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_S4 Classical G TyN1 FN1 m (TmInr TyOne TyN1 m) eq_refl Hm Hinr)]).
    exact (nd_iff_r _ _ _ _ _ _ HS4 (ND_OrI2 _ _ _ _ _ _ (WF_Eq _ _ _ _ Hm (has_type_Succ _ _ Hm)) H1)).
  Qed.

  Local Lemma cl_ax_succ_not_sub_self : forall G Delta n,
    Forall (wf_fm G) Delta ->
    has_type G n TyN1 ->
    nd_prv Classical Ax G Delta (FmNot (FmSub TyN1 TyN1 (TmSucc n) n)).
  Proof.
    intros G Delta n HDel Hn.
    pose proof (has_type_wf_ctx _ _ _ Hn) as Hctx.
    set (phi := FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
    assert (Hwphi : wf_fm (TyN1 :: G) phi)
      by (apply wf_fm_Not, WF_Sub; [apply has_type_Succ, T_Var; [solve_kctx | reflexivity] | apply T_Var; [solve_kctx | reflexivity]]).
    assert (HD0 : is_Delta0 phi) by (apply is_Delta0_Not, D0_Sub).
    assert (Hax : nd_prv Classical Ax G Delta (SubInd_fm Classical TyN1 TyN1 n phi))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_SubInd Classical G TyN1 TyN1 n phi eq_refl Hn Hwphi HD0)]).
    assert (Hstep : nd_prv Classical Ax G Delta
      (FmBForallSub TyN1 TyN1 n (FmImp (ind_hyp_ante Classical TyN1 phi) phi))).
    { apply (nd_bforall_sub_intro Classical Ax HAx_wf); [reflexivity | exact Hn | exact HDel |].
      set (G1 := TyN1 :: G); assert (Hctx1 : wf_ctx G1 = true) by solve_kctx.
      assert (Hx : has_type G1 (TmVar 0) TyN1) by (apply T_Var; [exact Hctx1 | reflexivity]).
      assert (Hsx : has_type G1 (TmSucc (TmVar 0)) TyN1) by (apply has_type_Succ; exact Hx).
      assert (Hout : has_type G1 (TmOut (TmVar 0)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx).
      assert (HwIH : wf_fm G1 (ind_hyp_ante Classical TyN1 phi)).
      { simpl; eapply wf_fm_BForallStrictSub; [reflexivity | exact Hx |].
        apply (wf_fm_ren (TyN1 :: G) (TyN1 :: G1) (up_ren S) phi Hwphi);
          [solve_kctx | intros [|k] a Hk; exact Hk]. }
      apply ND_ImpI; [exact HwIH |].
      apply ND_ImpI; [apply WF_Sub; auto |].
      set (D1 := FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)
                 :: ind_hyp_ante Classical TyN1 phi
                 :: FmSub TyN1 TyN1 (TmVar 0) (tm_shift n)
                 :: map fm_shift Delta).
      assert (HD1 : Forall (wf_fm G1) D1)
        by (constructor; [apply WF_Sub; auto | constructor; [exact HwIH | constructor; [apply WF_Sub; [exact Hx | apply has_type_weaken; auto] | apply Forall_map_fm_shift; auto]]]).
      assert (Hexh : nd_prv Classical Ax G1 D1
        (FmOr (FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0))))
              (FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
        by (apply ND_Ax; [exact HD1 | apply HAx_cl; exact (Ax_D3_Exhaust Classical G1 TyOne TyN1 (TmOut (TmVar 0)) Hout)]).
      eapply ND_OrE; [exact Hexh | |].
      - set (ExL := FmBExistsSub TyOne (TySum TyOne TyN1) (TmOut (TmVar 0))
                      (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInl TyOne TyN1 (TmVar 0)))).
        eapply (nd_bexists_sub_elim Classical Ax HAx_wf
                  G1 (ExL :: D1) TyOne (TySum TyOne TyN1) (TmOut (TmVar 0)) _ FmBot);
          [ apply WF_Bot; exact Hctx1 | exact Hout
          | apply ND_Hyp; [exact Hctx1 | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]] | exact HD1] | left; reflexivity] |].
        set (G2 := TyOne :: G1); assert (Hctx2 : wf_ctx G2 = true) by solve_kctx.
        set (D2 := FmSub TyOne (TySum TyOne TyN1) (TmVar 0) (TmOut (TmVar 1))
                   :: FmEq (TySum TyOne TyN1) (TmOut (TmVar 1)) (TmInl TyOne TyN1 (TmVar 0))
                   :: map fm_shift (ExL :: D1)).
        assert (Hu0 : has_type G2 (TmVar 0) TyOne) by (apply T_Var; [exact Hctx2 | reflexivity]).
        assert (Hx2 : has_type G2 (TmVar 1) TyN1) by (apply T_Var; [exact Hctx2 | reflexivity]).
        assert (Hsx2 : has_type G2 (TmSucc (TmVar 1)) TyN1) by (apply has_type_Succ; exact Hx2).
        assert (Hout2 : has_type G2 (TmOut (TmVar 1)) (TySum TyOne TyN1)) by exact (T_Out _ FN1 _ Hx2).
        assert (HD2 : Forall (wf_fm G2) D2)
          by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inl; [reflexivity | exact Hu0]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inl; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]] | exact HD1]]]]).
        assert (Hu_u : nd_prv Classical Ax G2 D2 (FmEq TyOne (TmVar 0) TmUnit))
          by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D1_One Classical G2 (TmVar 0) Hu0)]).
        assert (Hf_in_inl : has_type (TyOne :: G2) (TmIn FN1 (TmInl TyOne TyN1 (TmVar 0))) TyN1)
          by (apply T_In; [reflexivity | apply T_Inl; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]).
        pose proof (nd_eq_cong Classical Ax HAx_wf G2 D2 TyOne TyN1 _ _ _ Hf_in_inl Hu0 (T_Unit G2 Hctx2) Hu_u) as H1;
          unfold tm_subst0 in H1; simpl in H1.
        assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
          by (apply T_In; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]).
        pose proof (nd_eq_cong Classical Ax HAx_wf G2 D2 (unfold_mu FN1) TyN1 _ _ _ Hf_in Hout2 (T_Inl G2 TyOne TyN1 (TmVar 0) eq_refl Hu0)
                      (ND_Hyp Classical Ax _ _ _ Hctx2 HD2 (or_intror (or_introl eq_refl)))) as H2;
          unfold tm_subst0 in H2; simpl in H2.
        assert (Heta : nd_prv Classical Ax G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
          by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D4_Eta Classical G2 FN1 (TmVar 1) Hx2)]).
        assert (Hx_z : nd_prv Classical Ax G2 D2 (FmEq TyN1 (TmVar 1) TmZeroN1)).
        { eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hx2 | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]] | apply has_type_ZeroN1; exact Hctx2
            | eapply (nd_eq_trans Classical Ax HAx_wf);
                [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | apply T_In; [reflexivity | apply T_Inl; [reflexivity | exact Hu0]]
                | eapply (nd_eq_sym Classical Ax HAx_wf); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
                | exact H2 ]
            | exact H1 ]. }
        assert (Hsx_sub_x : nd_prv Classical Ax G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1)))
          by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
        pose proof (nd_sub_eq_r Classical Ax HAx_wf G2 D2 TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1) TmZeroN1 Hsx2 Hx2 (has_type_ZeroN1 G2 Hctx2) Hx_z Hsx_sub_x) as Hsx_z.
        assert (HS4 : nd_prv Classical Ax G2 D2
          (FmIff (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) TmZeroN1)
                 (FmOr (FmEq TyN1 (TmSucc (TmVar 1)) TmZeroN1)
                       (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit)))))
          by (apply ND_Ax; [exact HD2 | apply HAx_cl; apply (Ax_S4 Classical G2 TyN1 FN1 (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit) eq_refl Hsx2 (T_Inl G2 TyOne TyN1 TmUnit eq_refl (T_Unit G2 Hctx2)))]).
        eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS4 Hsx_z) | |].
        + set (D3 := FmEq TyN1 (TmSucc (TmVar 1)) TmZeroN1 :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; [exact Hsx2 | apply has_type_ZeroN1; exact Hctx2] | exact HD2]).
          assert (Hf_out : has_type (TyN1 :: G2) (TmOut (TmVar 0)) (TySum TyOne TyN1))
            by (apply (T_Out _ FN1); apply T_Var; [solve_kctx | reflexivity]).
          pose proof (nd_eq_cong Classical Ax HAx_wf G2 D3 TyN1 (TySum TyOne TyN1) _ _ _ Hf_out Hsx2 (has_type_ZeroN1 G2 Hctx2)
                        (ND_Hyp Classical Ax _ _ _ Hctx2 HD3 (or_introl eq_refl))) as Ho;
            unfold tm_subst0 in Ho; simpl in Ho.
          assert (Ho1 : nd_prv Classical Ax G2 D3 (FmEq (unfold_mu FN1) (TmOut (TmSucc (TmVar 1))) (TmInr TyOne TyN1 (TmVar 1))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmVar 1)) eq_refl (T_Inr G2 TyOne TyN1 (TmVar 1) eq_refl Hx2))]).
          assert (Ho2 : nd_prv Classical Ax G2 D3 (FmEq (unfold_mu FN1) (TmOut TmZeroN1) (TmInl TyOne TyN1 TmUnit)))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; apply (Ax_D4_Beta Classical G2 FN1 (TmInl TyOne TyN1 TmUnit) eq_refl (T_Inl G2 TyOne TyN1 TmUnit eq_refl (T_Unit G2 Hctx2)))]).
          assert (Hdisj : nd_prv Classical Ax G2 D3 (FmNot (FmEq (TySum TyOne TyN1) (TmInl TyOne TyN1 TmUnit) (TmInr TyOne TyN1 (TmVar 1)))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; exact (Ax_D3_Disj Classical G2 TyOne TyN1 TmUnit (TmVar 1) (T_Unit G2 Hctx2) Hx2)]).
          eapply ND_ImpE; [exact Hdisj |].
          eapply (nd_eq_trans Classical Ax HAx_wf);
            [ apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2] | apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply T_Inr; [reflexivity | exact Hx2]
            | eapply (nd_eq_sym Classical Ax HAx_wf); [apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2] | exact Ho2]
            | eapply (nd_eq_trans Classical Ax HAx_wf);
                [ apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | apply (T_Out _ FN1); exact Hsx2 | apply T_Inr; [reflexivity | exact Hx2]
                | eapply (nd_eq_sym Classical Ax HAx_wf); [apply (T_Out _ FN1); exact Hsx2 | apply (T_Out _ FN1); apply has_type_ZeroN1; exact Hctx2 | exact Ho]
                | exact Ho1 ] ].
        + set (D3 := FmSub TyN1 (unfold_mu FN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit) :: D2).
          assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; [exact Hsx2 | apply T_Inl; [reflexivity | apply T_Unit; exact Hctx2]] | exact HD2]).
          assert (HS3 : nd_prv Classical Ax G2 D3
            (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmVar 1)) (TmInl TyOne TyN1 TmUnit))
                   (FmOr FmBot (FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; exact (Ax_S3_L Classical G2 TyN1 TyOne TyN1 (TmSucc (TmVar 1)) TmUnit eq_refl Hsx2 (T_Unit G2 Hctx2))]).
          eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp Classical Ax _ _ _ Hctx2 HD3 (or_introl eq_refl))) | |].
          * apply ND_Hyp; [exact Hctx2 | constructor; [apply WF_Bot; exact Hctx2 | exact HD3] | left; reflexivity].
          * set (D4 := FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit :: D3); assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Sub; [exact Hsx2 | apply T_Unit; exact Hctx2] | exact HD3]).
            assert (HS1 : nd_prv Classical Ax G2 D4 (FmIff (FmSub TyN1 TyOne (TmSucc (TmVar 1)) TmUnit) FmBot))
              by (apply ND_Ax; [exact HD4 | apply HAx_cl; exact (Ax_S1 Classical G2 TyN1 (TmSucc (TmVar 1)) Hsx2)]).
            exact (nd_iff_l _ _ _ _ _ _ HS1 (ND_Hyp Classical Ax _ _ _ Hctx2 HD4 (or_introl eq_refl))).
      - set (ExR := FmBExistsSub TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0))
                      (FmEq (TySum TyOne TyN1) (tm_shift (TmOut (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))).
        eapply (nd_bexists_sub_elim Classical Ax HAx_wf
                  G1 (ExR :: D1) TyN1 (TySum TyOne TyN1) (TmOut (TmVar 0)) _ FmBot);
          [ apply WF_Bot; exact Hctx1 | exact Hout
          | apply ND_Hyp; [exact Hctx1 | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]] | exact HD1] | left; reflexivity] |].
        set (G2 := TyN1 :: G1); assert (Hctx2 : wf_ctx G2 = true) by solve_kctx.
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
          by (constructor; [apply WF_Sub; auto | constructor; [apply WF_Eq; [exact Hout2 | apply T_Inr; [reflexivity | exact Hy]] | apply Forall_map_fm_shift; [reflexivity | constructor; [eapply wf_fm_BExistsSub; [reflexivity | exact Hout | apply WF_Eq; [apply has_type_weaken; auto | apply T_Inr; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]]] | exact HD1]]]]).
        assert (Hf_in : has_type (unfold_mu FN1 :: G2) (TmIn FN1 (TmVar 0)) TyN1)
          by (apply T_In; [reflexivity | apply T_Var; [solve_kctx | reflexivity]]).
        pose proof (nd_eq_cong Classical Ax HAx_wf G2 D2 (unfold_mu FN1) TyN1 _ _ _ Hf_in Hout2 (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy)
                      (ND_Hyp Classical Ax _ _ _ Hctx2 HD2 (or_intror (or_introl eq_refl)))) as Hin_eq;
          unfold tm_subst0 in Hin_eq; simpl in Hin_eq.
        assert (Heta : nd_prv Classical Ax G2 D2 (FmEq TyN1 (TmIn FN1 (TmOut (TmVar 1))) (TmVar 1)))
          by (apply ND_Ax; [exact HD2 | apply HAx_cl; exact (Ax_D4_Eta Classical G2 FN1 (TmVar 1) Hx2)]).
        assert (Hx_sy : nd_prv Classical Ax G2 D2 (FmEq TyN1 (TmVar 1) (TmSucc (TmVar 0)))).
        { eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hx2 | apply T_In; [reflexivity | exact Hout2] | exact Hsy
            | eapply (nd_eq_sym Classical Ax HAx_wf); [apply T_In; [reflexivity | exact Hout2] | exact Hx2 | exact Heta]
            | exact Hin_eq ]. }
        assert (Hy_sub_x : nd_prv Classical Ax G2 D2 (FmSub TyN1 TyN1 (TmVar 0) (TmVar 1))).
        { eapply (nd_sub_eq_r Classical Ax HAx_wf);
            [exact Hy | exact Hsy | exact Hx2 | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hx2 | exact Hsy | exact Hx_sy] | apply cl_ax_n_sub_succ_n; [exact HD2 | exact Hy]]. }
        assert (Hy_neq_x : nd_prv Classical Ax G2 D2 (FmNot (FmEq TyN1 (TmVar 0) (TmVar 1)))).
        { apply ND_ImpI; [apply WF_Eq; auto |].
          set (D3 := FmEq TyN1 (TmVar 0) (TmVar 1) :: D2); assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
          eapply ND_ImpE; [apply (cl_ax_parity_neq_succ G2 D3 (TmVar 0) HD3 Hy) |].
          eapply (nd_eq_trans Classical Ax HAx_wf);
            [ exact Hy | exact Hx2 | exact Hsy
            | apply ND_Hyp; [exact Hctx2 | exact HD3 | left; reflexivity]
            | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; auto | exact Hx_sy] ]. }
        assert (Hy_strict : nd_prv Classical Ax G2 D2 (FmStrictSub TyN1 TyN1 (TmVar 0) (TmVar 1)))
          by (apply ND_AndI; [exact Hy_sub_x | exact Hy_neq_x]).
        assert (HIH2 : nd_prv Classical Ax G2 D2 (fm_shift (ind_hyp_ante Classical TyN1 phi)))
          by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; right; left; reflexivity]).
        simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallStrictSub in HIH2; simpl tm_ren in HIH2.
        pose proof (nd_bforall_strict_elim Classical Ax HAx_wf
                      G2 D2 TyN1 TyN1 (TmVar 0) (TmVar 1) _ Hy Hx2 HIH2 Hy_strict) as Hnot_sy.
        change (nd_prv Classical Ax G2 D2 (FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)))) in Hnot_sy.
        assert (Hf_succ : has_type (TyN1 :: G2) (TmSucc (TmVar 0)) TyN1)
          by (apply has_type_Succ, T_Var; [solve_kctx | reflexivity]).
        pose proof (nd_eq_cong Classical Ax HAx_wf G2 D2 TyN1 TyN1 _ _ _ Hf_succ Hx2 Hsy Hx_sy) as Hsx_ssy;
          unfold tm_subst0 in Hsx_ssy; simpl in Hsx_ssy.
        assert (Hsx_sub_x : nd_prv Classical Ax G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmVar 1)) (TmVar 1)))
          by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; right; right; left; reflexivity]).
        assert (Hssy_sy : nd_prv Classical Ax G2 D2 (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))).
        { eapply (nd_sub_eq_r Classical Ax HAx_wf);
            [ exact Hssy | exact Hx2 | exact Hsy | exact Hx_sy
            | eapply (nd_sub_eq_l Classical Ax HAx_wf);
                [ exact Hsx2 | exact Hssy | exact Hx2 | exact Hsx_ssy | exact Hsx_sub_x ] ]. }
        assert (HS4 : nd_prv Classical Ax G2 D2
          (FmIff (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))
                 (FmOr (FmEq TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)))
                       (FmSub TyN1 (unfold_mu FN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))))
          by (apply ND_Ax; [exact HD2 | apply HAx_cl; apply (Ax_S4 Classical G2 TyN1 FN1 (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)) eq_refl Hssy (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy))]).
        eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS4 Hssy_sy) | |].
        + set (D3 := FmEq TyN1 (TmSucc (TmSucc (TmVar 0))) (TmSucc (TmVar 0)) :: D2).
          assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Eq; auto | exact HD2]).
          assert (Hf_prj : has_type (TyN1 :: G2) (TmCase (TmOut (TmVar 0)) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [apply (T_Out _ FN1); apply T_Var; [solve_kctx | reflexivity] | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          pose proof (nd_eq_cong Classical Ax HAx_wf G2 D3 TyN1 TyN1 _ _ _ Hf_prj Hssy Hsy
                        (ND_Hyp Classical Ax _ _ _ Hctx2 HD3 (or_introl eq_refl))) as Hp0;
            change (nd_prv Classical Ax G2 D3
                      (FmEq TyN1 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0))
                                 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))) in Hp0.
          assert (Hf_caseN : has_type (TySum TyOne TyN1 :: G2) (TmCase (TmVar 0) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [apply T_Var; [solve_kctx | reflexivity] | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          assert (Ho_ssy : nd_prv Classical Ax G2 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmSucc (TmVar 0)))) (TmInr TyOne TyN1 (TmSucc (TmVar 0)))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmSucc (TmVar 0))) eq_refl (T_Inr G2 TyOne TyN1 (TmSucc (TmVar 0)) eq_refl Hsy))]).
          assert (Ho_sy : nd_prv Classical Ax G2 D3 (FmEq (TySum TyOne TyN1) (TmOut (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; apply (Ax_D4_Beta Classical G2 FN1 (TmInr TyOne TyN1 (TmVar 0)) eq_refl (T_Inr G2 TyOne TyN1 (TmVar 0) eq_refl Hy))]).
          pose proof (nd_eq_cong Classical Ax HAx_wf G2 D3 (TySum TyOne TyN1) TyN1 _ _ _ Hf_caseN
                        (T_Out _ FN1 _ Hssy) (T_Inr G2 TyOne TyN1 _ eq_refl Hsy) Ho_ssy) as HcL;
            change (nd_prv Classical Ax G2 D3
                      (FmEq TyN1 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0))
                                 (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)))) in HcL.
          pose proof (nd_eq_cong Classical Ax HAx_wf G2 D3 (TySum TyOne TyN1) TyN1 _ _ _ Hf_caseN
                        (T_Out _ FN1 _ Hsy) (T_Inr G2 TyOne TyN1 _ eq_refl Hy) Ho_sy) as HcR;
            change (nd_prv Classical Ax G2 D3
                      (FmEq TyN1 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0))
                                 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)))) in HcR.
          assert (HbL : nd_prv Classical Ax G2 D3 (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) (TmSucc (TmVar 0))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; exact (Ax_D3_BetaR Classical G2 TyOne TyN1 TyN1 (TmSucc (TmVar 0)) TmZeroN1 (TmVar 0) eq_refl Hsy (has_type_ZeroN1 (TyOne :: G2) (wf_ctx_cons TyOne G2 eq_refl Hctx2)) (T_Var (TyN1 :: G2) 0 TyN1 (wf_ctx_cons TyN1 G2 eq_refl Hctx2) eq_refl))]).
          assert (HbR : nd_prv Classical Ax G2 D3 (FmEq TyN1 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) (TmVar 0)))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; exact (Ax_D3_BetaR Classical G2 TyOne TyN1 TyN1 (TmVar 0) TmZeroN1 (TmVar 0) eq_refl Hy (has_type_ZeroN1 (TyOne :: G2) (wf_ctx_cons TyOne G2 eq_refl Hctx2)) (T_Var (TyN1 :: G2) 0 TyN1 (wf_ctx_cons TyN1 G2 eq_refl Hctx2) eq_refl))]).
          assert (Htc_i_sy : has_type G2 (TmCase (TmInr TyOne TyN1 (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hsy) | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          assert (Htc_i_y : has_type G2 (TmCase (TmInr TyOne TyN1 (TmVar 0)) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [exact (T_Inr _ TyOne _ _ eq_refl Hy) | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          assert (Htc_o_ssy : has_type G2 (TmCase (TmOut (TmSucc (TmSucc (TmVar 0)))) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [exact (T_Out _ FN1 _ Hssy) | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          assert (Htc_o_sy : has_type G2 (TmCase (TmOut (TmSucc (TmVar 0))) TmZeroN1 (TmVar 0)) TyN1)
            by (eapply T_Case; [exact (T_Out _ FN1 _ Hsy) | apply has_type_ZeroN1; solve_kctx | apply T_Var; [solve_kctx | reflexivity]]).
          assert (Hsy_y : nd_prv Classical Ax G2 D3 (FmEq TyN1 (TmSucc (TmVar 0)) (TmVar 0))).
          { eapply (nd_eq_trans Classical Ax HAx_wf);
              [ exact Hsy | exact Htc_i_sy | exact Hy
              | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Htc_i_sy | exact Hsy | exact HbL]
              | eapply (nd_eq_trans Classical Ax HAx_wf);
                  [ exact Htc_i_sy | exact Htc_o_ssy | exact Hy
                  | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Htc_o_ssy | exact Htc_i_sy | exact HcL]
                  | eapply (nd_eq_trans Classical Ax HAx_wf);
                      [ exact Htc_o_ssy | exact Htc_o_sy | exact Hy
                      | exact Hp0
                      | eapply (nd_eq_trans Classical Ax HAx_wf);
                          [ exact Htc_o_sy | exact Htc_i_y | exact Hy
                          | exact HcR | exact HbR ] ] ] ]. }
          eapply ND_ImpE;
            [ apply (cl_ax_parity_neq_succ G2 D3 (TmVar 0) HD3 Hy)
            | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hsy | exact Hy | exact Hsy_y] ].
        + set (D3 := FmSub TyN1 (unfold_mu FN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)) :: D2).
          assert (HD3 : Forall (wf_fm G2) D3) by (constructor; [apply WF_Sub; [exact Hssy | apply T_Inr; [reflexivity | exact Hy]] | exact HD2]).
          assert (HS3 : nd_prv Classical Ax G2 D3
            (FmIff (FmSub TyN1 (TySum TyOne TyN1) (TmSucc (TmSucc (TmVar 0))) (TmInr TyOne TyN1 (TmVar 0)))
                   (FmOr FmBot (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0)))))
            by (apply ND_Ax; [exact HD3 | apply HAx_cl; exact (Ax_S3_R Classical G2 TyN1 TyOne TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0) eq_refl Hssy Hy)]).
          eapply ND_OrE; [exact (nd_iff_l _ _ _ _ _ _ HS3 (ND_Hyp Classical Ax _ _ _ Hctx2 HD3 (or_introl eq_refl))) | |].
          * apply ND_Hyp; [exact Hctx2 | constructor; [apply WF_Bot; exact Hctx2 | exact HD3] | left; reflexivity].
          * set (D4 := FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0) :: D3).
            assert (HD4 : Forall (wf_fm G2) D4) by (constructor; [apply WF_Sub; auto | exact HD3]).
            assert (Htr : nd_prv Classical Ax G2 D4
              (FmImp (FmAnd (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 0))))
                            (FmSub TyN1 TyN1 (TmSucc (TmSucc (TmVar 0))) (TmVar 0)))
                     (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))))
              by (apply ND_Ax; [exact HD4 | apply HAx_cl; exact (Ax_S5_Trans Classical G2 TyN1 TyN1 TyN1 (TmSucc (TmVar 0)) (TmSucc (TmSucc (TmVar 0))) (TmVar 0) Hsy Hssy Hy)]).
            assert (Hsy_sub_y : nd_prv Classical Ax G2 D4 (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0)))
              by (eapply ND_ImpE; [exact Htr | apply ND_AndI; [apply cl_ax_n_sub_succ_n; [exact HD4 | exact Hsy] | apply ND_Hyp; [exact Hctx2 | exact HD4 | left; reflexivity]]]).
            assert (Hnsy4 : nd_prv Classical Ax G2 D4 (FmNot (FmSub TyN1 TyN1 (TmSucc (TmVar 0)) (TmVar 0))))
              by (eapply ND_WeakHyp; [exact HD4 | intros q Hq; right; right; exact Hq | exact Hnot_sy]).
            eapply ND_ImpE; [exact Hnsy4 | exact Hsy_sub_y]. }
    pose proof (ND_ImpE _ _ _ _ _ _ Hax Hstep) as Hall.
    exact (nd_bforall_sub_elim Classical Ax HAx_wf G Delta TyN1 TyN1 n n phi Hn Hn Hall (cl_ax_sub_refl_n1 G Delta n HDel Hn)).
  Qed.

  Local Lemma cl_ax_not_in_sub_body : forall F G Delta z,
    is_closed (TyMu F) = true ->
    Forall (wf_fm G) Delta ->
    has_type G z (unfold_mu F) ->
    nd_prv Classical Ax G Delta (FmNot (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)).
  Proof.
    intros F G Delta z HcMu HDel Hz.
    pose proof (has_type_wf_ctx _ _ _ Hz) as Hctx.
    assert (Hinz : has_type G (TmIn F z) (TyMu F)) by (apply T_In; auto).
    assert (Hnz : has_type G (TmNorm z) TyN1) by (eapply T_Norm; exact Hz).
    assert (Hninz : has_type G (TmNorm (TmIn F z)) TyN1) by (eapply T_Norm; exact Hinz).
    apply ND_ImpI; [apply WF_Sub; auto |].
    set (D1 := FmSub (TyMu F) (unfold_mu F) (TmIn F z) z :: Delta).
    assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Sub; auto | exact HDel]).
    assert (Hmono : nd_prv Classical Ax G D1
                      (FmImp (FmSub (TyMu F) (unfold_mu F) (TmIn F z) z)
                             (FmSub TyN1 TyN1 (TmNorm (TmIn F z)) (TmNorm z))))
      by (apply ND_Ax; [exact HD1 | apply HAx_cl; exact (Ax_S5_NormMono Classical G (TyMu F) (unfold_mu F) (TmIn F z) z Hinz Hz)]).
    pose proof (ND_ImpE _ _ _ _ _ _ Hmono (ND_Hyp Classical Ax _ _ _ Hctx HD1 (or_introl eq_refl))) as Hn_sub.
    assert (HN2 : nd_prv Classical Ax G D1 (FmEq TyN1 (TmNorm (TmIn F z)) (TmSucc (TmNorm z))))
      by (apply ND_Ax; [exact HD1 | apply HAx_cl; exact (Ax_N2_In Classical G F z HcMu Hz)]).
    pose proof (nd_sub_eq_l Classical Ax HAx_wf G D1 TyN1 TyN1 _ _ _ Hninz (has_type_Succ _ _ Hnz) Hnz HN2 Hn_sub) as Hsn_sub.
    eapply ND_ImpE; [apply cl_ax_succ_not_sub_self; [exact HD1 | exact Hnz] | exact Hsn_sub].
  Qed.

  Local Lemma cl_ax_sub_out_implies_strict : forall F G Delta y x,
    is_closed (TyMu F) = true ->
    Forall (wf_fm G) Delta ->
    has_type G y (TyMu F) ->
    has_type G x (TyMu F) ->
    nd_prv Classical Ax G Delta (FmSub (TyMu F) (unfold_mu F) y (TmOut x)) ->
    nd_prv Classical Ax G Delta (FmStrictSub (TyMu F) (TyMu F) y x).
  Proof.
    intros F G Delta y x HcMu HDel Hy Hx Hsub_out.
    pose proof (has_type_wf_ctx _ _ _ Hy) as Hctx.
    assert (Hout : has_type G (TmOut x) (unfold_mu F)) by (apply T_Out; exact Hx).
    assert (Hio : has_type G (TmIn F (TmOut x)) (TyMu F)) by (apply T_In; auto).
    assert (Heta : nd_prv Classical Ax G Delta (FmEq (TyMu F) (TmIn F (TmOut x)) x))
      by (apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_D4_Eta Classical G F x Hx)]).
    assert (HS4 : nd_prv Classical Ax G Delta
      (FmIff (FmSub (TyMu F) (TyMu F) y (TmIn F (TmOut x)))
             (FmOr (FmEq (TyMu F) y (TmIn F (TmOut x)))
                   (FmSub (TyMu F) (unfold_mu F) y (TmOut x))))).
    { rewrite <- (FmGuardEq_same (TyMu F) (FmEq (TyMu F) y (TmIn F (TmOut x)))).
      apply ND_Ax; [exact HDel | apply HAx_cl; exact (Ax_S4 Classical G (TyMu F) F y (TmOut x) HcMu Hy Hout)]. }
    rewrite FmStrictSub_same.
    apply ND_AndI.
    - pose proof (nd_iff_r _ _ _ _ _ _ HS4 (ND_OrI2 _ _ _ _ _ _ (WF_Eq _ _ _ _ Hy Hio) Hsub_out)) as Hy_io.
      eapply (nd_sub_eq_r Classical Ax HAx_wf); [exact Hy | exact Hio | exact Hx | exact Heta | exact Hy_io].
    - apply ND_ImpI; [apply WF_Eq; auto |].
      set (D1 := FmEq (TyMu F) y x :: Delta); assert (HD1 : Forall (wf_fm G) D1) by (constructor; [apply WF_Eq; auto | exact HDel]).
      assert (Hy_io : nd_prv Classical Ax G D1 (FmEq (TyMu F) y (TmIn F (TmOut x)))).
      { eapply (nd_eq_trans Classical Ax HAx_wf);
          [ exact Hy | exact Hx | exact Hio
          | apply ND_Hyp; [exact Hctx | exact HD1 | left; reflexivity]
          | apply (nd_weaken1 Classical Ax HAx_wf); [apply WF_Eq; auto | eapply (nd_eq_sym Classical Ax HAx_wf); [exact Hio | exact Hx | exact Heta]] ]. }
      pose proof (nd_sub_eq_l Classical Ax HAx_wf G D1 (TyMu F) (unfold_mu F) y (TmIn F (TmOut x)) (TmOut x) Hy Hio Hout Hy_io
                    (nd_weaken1 Classical Ax HAx_wf _ _ _ _ (WF_Eq _ _ _ _ Hy Hx) Hsub_out)) as Hio_out.
      eapply ND_ImpE; [apply cl_ax_not_in_sub_body; [exact HcMu | exact HD1 | exact Hout] | exact Hio_out].
  Qed.

  Lemma cl_subind_classical_implies_intuit : forall G tau rho u phi,
    is_closed tau = true ->
    has_type G u rho ->
    wf_fm (tau :: G) phi ->
    nd_prv Classical Ax G [] (SubInd_fm Classical tau rho u phi) ->
    nd_prv Classical Ax G [] (SubInd_fm Intuitionistic tau rho u phi).
  Proof.
    intros G tau rho u phi Htau Hu Hphi Hax.
    destruct tau as [| | i | s1 s2 | s1 s2 | F]; try exact Hax.
    pose proof (has_type_wf_ctx _ _ _ Hu) as Hctx.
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
    eapply ND_ImpE; [apply (nd_weaken1 Classical Ax HAx_wf); [exact HwPrem | exact Hax] |].
    apply (nd_bforall_sub_intro Classical Ax HAx_wf);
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
    assert (HPrem1 : nd_prv Classical Ax G1 D1 (fm_shift Prem))
      by (apply ND_Hyp; [exact Hctx1 | exact HD1 | right; right; left; reflexivity]).
    unfold Prem, fm_shift in HPrem1; rewrite fm_ren_BForallSub in HPrem1.
    pose proof (nd_bforall_sub_elim Classical Ax HAx_wf
                  G1 D1 (TyMu F) rho (TmVar 0) (tm_shift u) _
                  Hx (has_type_weaken _ _ _ _ Htau Hu) HPrem1
                  (ND_Hyp _ _ _ _ _ Hctx1 HD1 (or_intror (or_introl eq_refl)))) as Hstep_x.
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
    apply (nd_bforall_sub_intro Classical Ax HAx_wf);
      [exact Htau | exact Hout | exact HD1 |].
    set (G2 := TyMu F :: G1); assert (Hctx2 : wf_ctx G2 = true) by (apply wf_ctx_cons; auto).
    assert (Hy : has_type G2 (TmVar 0) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    assert (Hx2 : has_type G2 (TmVar 1) (TyMu F)) by (apply T_Var; [exact Hctx2 | reflexivity]).
    set (D2 := FmSub (TyMu F) (unfold_mu F) (TmVar 0) (TmOut (TmVar 1)) :: map fm_shift D1).
    assert (HD2 : Forall (wf_fm G2) D2)
      by (constructor; [apply WF_Sub; [exact Hy | apply T_Out; exact Hx2] | apply Forall_map_fm_shift; auto]).
    pose proof (cl_ax_sub_out_implies_strict F G2 D2 (TmVar 0) (TmVar 1) Htau HD2 Hy Hx2
                  (ND_Hyp Classical Ax _ _ _ Hctx2 HD2 (or_introl eq_refl))) as Hy_strict.
    assert (HIH2 : nd_prv Classical Ax G2 D2 (fm_shift (ind_hyp_ante Classical (TyMu F) phi)))
      by (apply ND_Hyp; [exact Hctx2 | exact HD2 | right; left; reflexivity]).
    simpl ind_hyp_ante in HIH2; unfold fm_shift in HIH2; rewrite fm_ren_BForallStrictSub in HIH2; simpl tm_ren in HIH2.
    pose proof (nd_bforall_strict_elim Classical Ax HAx_wf
                  G2 D2 (TyMu F) (TyMu F) (TmVar 0) (TmVar 1) _
                  Hy Hx2 HIH2 Hy_strict) as Hres.
    unfold fm_subst0 in Hres; rewrite fm_ren_comp, fm_subst_ren in Hres.
    replace (fm_subst (fun x : nat => scons (TmVar 0) TmVar (up_ren S (up_ren S x))) phi)
      with (fm_ren (up_ren S) phi) in Hres; [exact Hres |].
    rewrite fm_ren_as_subst; apply fm_subst_ext; intros [|k]; reflexivity.
  Qed.

End ClassicalStrictSub.

Lemma muPV_axiom_intuit_to_classical_nd :
  forall (Ax : ctx -> fm -> Prop),
    (forall G0 psi, Ax G0 psi -> wf_fm G0 psi) ->
    (forall G0 psi, muPV_axiom Classical G0 psi -> Ax G0 psi) ->
    forall G0 psi,
      muPV_axiom Intuitionistic G0 psi ->
      nd_prv Classical Ax G0 [] psi.
Proof.
  intros Ax Hwf Hcl G0 psi Hax.
  destruct Hax; try (solve [ apply ND_Ax; [constructor | apply Hcl];
    match goal with
    | Hb : has_type_branches _ ?al ?be _ |- _ =>
        first [ eapply Ax_D5_Var with (alphas := al) (betas := be); eassumption
              | eapply Ax_D5_One with (alphas := al) (betas := be); eassumption
              | eapply Ax_D5_Prod with (alphas := al) (betas := be); eassumption
              | eapply Ax_D5_SumL with (alphas := al) (betas := be); eassumption
              | eapply Ax_D5_SumR with (alphas := al) (betas := be); eassumption
              | eapply Ax_D5_Mu with (alphas := al) (betas := be); eassumption ]
    | _ =>
        first [ eapply Ax_D1_Zero; eassumption
              | eapply Ax_D1_One; eassumption
              | eapply Ax_D2_Fst; eassumption
              | eapply Ax_D2_Snd; eassumption
              | eapply Ax_D2_Eta; eassumption
              | eapply Ax_D3_BetaL; eassumption
              | eapply Ax_D3_BetaR; eassumption
              | eapply Ax_D3_Disj; eassumption
              | eapply Ax_D3_Exhaust; eassumption
              | eapply Ax_D4_Beta; eassumption
              | eapply Ax_D4_Eta; eassumption
              | eapply Ax_S1; eassumption
              | eapply Ax_S2; eassumption
              | eapply Ax_S3_L; eassumption
              | eapply Ax_S3_R; eassumption
              | eapply Ax_S4; eassumption
              | eapply Ax_S5_Trans; eassumption
              | eapply Ax_S5_NormMono; eassumption
              | eapply Ax_N1_AddZero; eassumption
              | eapply Ax_N1_AddSucc; eassumption
              | eapply Ax_N1_MulZero; eassumption
              | eapply Ax_N1_MulSucc; eassumption
              | eapply Ax_N2_Unit; eassumption
              | eapply Ax_N2_Pair; eassumption
              | eapply Ax_N2_Inl; eassumption
              | eapply Ax_N2_Inr; eassumption
              | eapply Ax_N2_In; eassumption
              | eapply Ax_I1; eassumption ]
    end ]).
  apply (cl_subind_classical_implies_intuit Ax Hwf Hcl); auto.
  apply ND_Ax; [constructor | apply Hcl, Ax_SubInd; assumption].
Qed.

Theorem nd_fp_mono : forall fp1 fp2 G Delta phi,
  fp_le fp1 fp2 = true ->
  nd_prv (kfp_mode fp1) (fp_axiom fp1) G Delta phi ->
  nd_prv (kfp_mode fp2) (fp_axiom fp2) G Delta phi.
Proof.
  intros [m1 t1] [m2 t2] G Delta phi Hle Hprv.
  unfold fp_le in Hle; simpl in Hle.
  apply andb_true_iff in Hle as [Hm Ht].
  apply Nat.leb_le in Ht.
  eapply nd_upgrade; [exact Hm | | apply fp_axiom_wf | exact Hprv].
  intros G0 psi Hax.
  unfold fp_axiom in *; simpl in *.
  destruct m1, m2; simpl in Hm; try discriminate.
  - destruct t1 as [|[|k1]], t2 as [|[|k2]]; simpl in *; try lia;
      try (apply ND_Ax; [constructor | exact Hax]).
    + apply ND_Ax; [constructor | apply Ax_ISi2Sub_Base; exact Hax].
    + apply ND_Ax; [constructor | apply Ax_ISi2Sub_Base; exact Hax].
    + destruct Hax as [G1 p1 Hb | G1 tau rho u p1 Htau Hu Hwf Hp].
      * apply ND_Ax; [constructor | apply Ax_ISi2Sub_Base; exact Hb].
      * apply ND_Ax; [constructor | apply Ax_ISi2Sub_Ind; [exact Htau | exact Hu | exact Hwf | apply is_SigmaPrecPos_mono with (i := S k1); [lia | exact Hp]]].
  - destruct t1 as [|[|k1]], t2 as [|[|k2]]; simpl in *; try lia.
    + apply (muPV_axiom_intuit_to_classical_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ h => h)); exact Hax.
    + apply (muPV_axiom_intuit_to_classical_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ h => h)); exact Hax.
    + apply (muPV_axiom_intuit_to_classical_nd (muSi2_axiom (S k2)) (muSi2_axiom_wf (S k2)) (@Ax_Si2_Base (S k2))); exact Hax.
    + apply (muPV_axiom_intuit_to_classical_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ h => h)); exact Hax.
    + apply (muPV_axiom_intuit_to_classical_nd (muPV_axiom Classical) (muPV_axiom_wf Classical) (fun _ _ h => h)); exact Hax.
    + apply (muPV_axiom_intuit_to_classical_nd (muSi2_axiom (S k2)) (muSi2_axiom_wf (S k2)) (@Ax_Si2_Base (S k2))); exact Hax.
    + destruct Hax as [G1 p1 Hb | G1 tau rho u p1 Htau Hu Hwf Hp].
      * apply (muPV_axiom_intuit_to_classical_nd (muSi2_axiom (S k2)) (muSi2_axiom_wf (S k2)) (@Ax_Si2_Base (S k2))); exact Hb.
      * apply (cl_subind_classical_implies_intuit (muSi2_axiom (S k2)) (muSi2_axiom_wf (S k2)) (@Ax_Si2_Base (S k2))); auto.
        apply ND_Ax; [constructor |].
        apply Ax_Si2_Ind; [exact Htau | exact Hu | exact Hwf |].
        apply is_SigmaPrec_mono with (i := S k1); [lia | exact (proj1 PHPos_in_PH _ _ Hp)].
  - destruct t1 as [|[|k1]], t2 as [|[|k2]]; simpl in *; try lia;
      try (apply ND_Ax; [constructor | exact Hax]).
    + apply ND_Ax; [constructor | apply Ax_Si2_Base; exact Hax].
    + apply ND_Ax; [constructor | apply Ax_Si2_Base; exact Hax].
    + destruct Hax as [G1 p1 Hb | G1 tau rho u p1 Htau Hu Hwf Hp].
      * apply ND_Ax; [constructor | apply Ax_Si2_Base; exact Hb].
      * apply ND_Ax; [constructor | apply Ax_Si2_Ind; [exact Htau | exact Hu | exact Hwf | apply is_SigmaPrec_mono with (i := S k1); [lia | exact Hp]]].
Qed.

(* ========================================================================= *)
(** ** Part 4: Computable Axiom & Natural Deduction Proof Certificates *)
(* ========================================================================= *)

Inductive kaxiom : Type :=
| KAx_D1_Zero    : ktm -> kaxiom
| KAx_D1_One     : ktm -> kaxiom
| KAx_D2_Fst     : ktm -> ktm -> kaxiom
| KAx_D2_Snd     : ktm -> ktm -> kaxiom
| KAx_D2_Eta     : ktm -> kaxiom
| KAx_D3_BetaL   : ty -> ktm -> ktm -> ktm -> kaxiom
| KAx_D3_BetaR   : ty -> ktm -> ktm -> ktm -> kaxiom
| KAx_D3_Disj    : ktm -> ktm -> kaxiom
| KAx_D3_Exhaust : ktm -> kaxiom
| KAx_D4_Beta    : ty -> ktm -> kaxiom
| KAx_D4_Eta     : ktm -> kaxiom
| KAx_D5_Var     : list ty -> list ktm -> nat -> ktm -> kaxiom
| KAx_D5_One     : list ty -> list ktm -> kaxiom
| KAx_D5_Prod    : ty -> ty -> list ty -> list ktm -> ktm -> ktm -> kaxiom
| KAx_D5_SumL    : ty -> ty -> list ty -> list ktm -> ktm -> kaxiom
| KAx_D5_SumR    : ty -> ty -> list ty -> list ktm -> ktm -> kaxiom
| KAx_D5_Mu      : ty -> list ty -> list ktm -> ktm -> kaxiom
| KAx_S1         : ktm -> kaxiom
| KAx_S2         : ktm -> ktm -> ktm -> kaxiom
| KAx_S3_L       : ty -> ktm -> ktm -> kaxiom
| KAx_S3_R       : ty -> ktm -> ktm -> kaxiom
| KAx_S4         : ty -> ktm -> ktm -> kaxiom
| KAx_S5_Trans   : ktm -> ktm -> ktm -> kaxiom
| KAx_S5_NormMono: ktm -> ktm -> kaxiom
| KAx_N1_AddZero : ktm -> kaxiom
| KAx_N1_AddSucc : ktm -> ktm -> kaxiom
| KAx_N1_MulZero : ktm -> kaxiom
| KAx_N1_MulSucc : ktm -> ktm -> kaxiom
| KAx_N2_Unit    : kaxiom
| KAx_N2_Pair    : ktm -> ktm -> kaxiom
| KAx_N2_Inl     : ty -> ktm -> kaxiom
| KAx_N2_Inr     : ty -> ktm -> kaxiom
| KAx_N2_In      : ty -> ktm -> kaxiom
| KAx_I1         : ty -> ty -> ktm -> ktm -> ktm -> kaxiom
| KAx_SubInd     : mode -> ty -> ktm -> kfm -> kaxiom
| KAx_Si2_Ind    : nat -> ty -> ktm -> kfm -> kaxiom
| KAx_ISi2_Ind   : nat -> ty -> ktm -> kfm -> kaxiom.

Definition tier_of_nat (i : nat) : ind_tier :=
  match i with
  | 0 => Tier_Delta0
  | S k => Tier_Si2 (S k)
  end.

Definition check_kaxiom (G : ctx) (ax : kaxiom) : option (fm * kfootprint) :=
  match ax with
  | KAx_D1_Zero r =>
      match infer_ktype G r with
      | Some TyZero => Some (FmBot, fp_base)
      | _ => None
      end
  | KAx_D1_One r =>
      match infer_ktype G r with
      | Some TyOne => Some (FmEq TyOne (erase_ktm r) TmUnit, fp_base)
      | _ => None
      end
  | KAx_D2_Fst s t =>
      match infer_ktype G s, infer_ktype G t with
      | Some sig, Some _ =>
          let es := erase_ktm s in
          let et := erase_ktm t in
          Some (FmEq sig (TmFst (TmPair es et)) es, fp_base)
      | _, _ => None
      end
  | KAx_D2_Snd s t =>
      match infer_ktype G s, infer_ktype G t with
      | Some _, Some tau =>
          let es := erase_ktm s in
          let et := erase_ktm t in
          Some (FmEq tau (TmSnd (TmPair es et)) et, fp_base)
      | _, _ => None
      end
  | KAx_D2_Eta z =>
      match infer_ktype G z with
      | Some (TyProd sig tau) =>
          let ez := erase_ktm z in
          Some (FmEq (TyProd sig tau) ez (TmPair (TmFst ez) (TmSnd ez)), fp_base)
      | _ => None
      end
  | KAx_D3_BetaL tau s u v =>
      if is_closed tau then
        match infer_ktype G s with
        | Some sig =>
            match infer_ktype (sig :: G) u, infer_ktype (tau :: G) v with
            | Some rho1, Some rho2 =>
                if ty_eqb rho1 rho2 then
                  let es := erase_ktm s in
                  let eu := erase_ktm u in
                  let ev := erase_ktm v in
                  Some (FmEq rho1 (TmCase (TmInl sig tau es) eu ev) (tm_subst0 es eu), fp_base)
                else None
            | _, _ => None
            end
        | None => None
        end
      else None
  | KAx_D3_BetaR sig t u v =>
      if is_closed sig then
        match infer_ktype G t with
        | Some tau =>
            match infer_ktype (sig :: G) u, infer_ktype (tau :: G) v with
            | Some rho1, Some rho2 =>
                if ty_eqb rho1 rho2 then
                  let et := erase_ktm t in
                  let eu := erase_ktm u in
                  let ev := erase_ktm v in
                  Some (FmEq rho1 (TmCase (TmInr sig tau et) eu ev) (tm_subst0 et ev), fp_base)
                else None
            | _, _ => None
            end
        | None => None
        end
      else None
  | KAx_D3_Disj x y =>
      match infer_ktype G x, infer_ktype G y with
      | Some sig, Some tau =>
          Some (FmNot (FmEq (TySum sig tau)
                             (TmInl sig tau (erase_ktm x))
                             (TmInr sig tau (erase_ktm y))), fp_base)
      | _, _ => None
      end
  | KAx_D3_Exhaust z =>
      match infer_ktype G z with
      | Some (TySum sig tau) =>
          let ez := erase_ktm z in
          Some (FmOr
                  (FmBExistsSub sig (TySum sig tau) ez
                    (FmEq (TySum sig tau) (tm_shift ez) (TmInl sig tau (TmVar 0))))
                  (FmBExistsSub tau (TySum sig tau) ez
                    (FmEq (TySum sig tau) (tm_shift ez) (TmInr sig tau (TmVar 0)))), fp_base)
      | _ => None
      end
  | KAx_D4_Beta F v =>
      if is_closed (TyMu F) then
        match infer_ktype G v with
        | Some vt =>
            if ty_eqb vt (unfold_mu F) then
              let ev := erase_ktm v in
              Some (FmEq (unfold_mu F) (TmOut (TmIn F ev)) ev, fp_base)
            else None
        | None => None
        end
      else None
  | KAx_D4_Eta u =>
      match infer_ktype G u with
      | Some (TyMu F) =>
          let eu := erase_ktm u in
          Some (FmEq (TyMu F) (TmIn F (TmOut eu)) eu, fp_base)
      | _ => None
      end
  | KAx_D5_Var alphas bs i v =>
      if forallb is_closed alphas then
        match infer_kbranches G alphas bs with
        | Some betas =>
            match nth_error alphas i, nth_error betas i, nth_error bs i, infer_ktype G v with
            | Some ai, Some bi, Some si, Some vt =>
                if ty_eqb vt ai then
                  Some (FmEq bi
                             (TmMap (TyVar i) (erase_ktm v) (map erase_ktm bs))
                             (tm_subst0 (erase_ktm v) (erase_ktm si)), fp_base)
                else None
            | _, _, _, _ => None
            end
        | None => None
        end
      else None
  | KAx_D5_One alphas bs =>
      if forallb is_closed alphas then
        match infer_kbranches G alphas bs with
        | Some _ => Some (FmEq TyOne (TmMap TyOne TmUnit (map erase_ktm bs)) TmUnit, fp_base)
        | None => None
        end
      else None
  | KAx_D5_Prod G1 G2 alphas bs v1 v2 =>
      if wf_ty (length alphas) G1 && wf_ty (length alphas) G2 && forallb is_closed alphas then
        match infer_kbranches G alphas bs, infer_ktype G v1, infer_ktype G v2 with
        | Some betas, Some vt1, Some vt2 =>
            if ty_eqb vt1 (ty_inst alphas G1) && ty_eqb vt2 (ty_inst alphas G2) then
              let ebs := map erase_ktm bs in
              let ev1 := erase_ktm v1 in
              let ev2 := erase_ktm v2 in
              Some (FmEq (TyProd (ty_inst betas G1) (ty_inst betas G2))
                         (TmMap (TyProd G1 G2) (TmPair ev1 ev2) ebs)
                         (TmPair (TmMap G1 ev1 ebs) (TmMap G2 ev2 ebs)), fp_base)
            else None
        | _, _, _ => None
        end
      else None
  | KAx_D5_SumL G1 G2 alphas bs v1 =>
      if wf_ty (length alphas) G1 && wf_ty (length alphas) G2 && forallb is_closed alphas then
        match infer_kbranches G alphas bs, infer_ktype G v1 with
        | Some betas, Some vt1 =>
            if ty_eqb vt1 (ty_inst alphas G1) then
              let ebs := map erase_ktm bs in
              let ev1 := erase_ktm v1 in
              Some (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
                         (TmMap (TySum G1 G2) (TmInl (ty_inst alphas G1) (ty_inst alphas G2) ev1) ebs)
                         (TmInl (ty_inst betas G1) (ty_inst betas G2) (TmMap G1 ev1 ebs)), fp_base)
            else None
        | _, _ => None
        end
      else None
  | KAx_D5_SumR G1 G2 alphas bs v2 =>
      if wf_ty (length alphas) G1 && wf_ty (length alphas) G2 && forallb is_closed alphas then
        match infer_kbranches G alphas bs, infer_ktype G v2 with
        | Some betas, Some vt2 =>
            if ty_eqb vt2 (ty_inst alphas G2) then
              let ebs := map erase_ktm bs in
              let ev2 := erase_ktm v2 in
              Some (FmEq (TySum (ty_inst betas G1) (ty_inst betas G2))
                         (TmMap (TySum G1 G2) (TmInr (ty_inst alphas G1) (ty_inst alphas G2) ev2) ebs)
                         (TmInr (ty_inst betas G1) (ty_inst betas G2) (TmMap G2 ev2 ebs)), fp_base)
            else None
        | _, _ => None
        end
      else None
  | KAx_D5_Mu H alphas bs v =>
      if wf_ty (S (length alphas)) H && forallb is_closed alphas then
        match infer_kbranches G alphas bs, infer_ktype G v with
        | Some betas, Some vt =>
            if ty_eqb vt (unfold_mu (ty_subst (up_ty (list_ty_subst alphas)) H)) then
              let ebs := map erase_ktm bs in
              let ev := erase_ktm v in
              Some (FmEq (ty_inst betas (TyMu H))
                         (TmMap (TyMu H) (TmIn (ty_subst (up_ty (list_ty_subst alphas)) H) ev) ebs)
                         (TmIn (ty_subst (up_ty (list_ty_subst betas)) H)
                               (TmMap H ev (TmMap (TyMu H) (TmVar 0) (map (tm_ren (up_ren S)) ebs) :: ebs))),
                    fp_base)
            else None
        | _, _ => None
        end
      else None
  | KAx_S1 x =>
      match infer_ktype G x with
      | Some sig =>
          let ex := erase_ktm x in
          Some (FmIff (FmSub sig TyOne ex TmUnit)
                      (FmGuardEq sig TyOne (FmEq sig ex TmUnit)), fp_base)
      | None => None
      end
  | KAx_S2 x y1 y2 =>
      match infer_ktype G x, infer_ktype G y1, infer_ktype G y2 with
      | Some sig, Some tau1, Some tau2 =>
          let ex := erase_ktm x in
          let ey1 := erase_ktm y1 in
          let ey2 := erase_ktm y2 in
          Some (FmIff (FmSub sig (TyProd tau1 tau2) ex (TmPair ey1 ey2))
                      (FmOr (FmOr (FmGuardEq sig (TyProd tau1 tau2) (FmEq sig ex (TmPair ey1 ey2)))
                                  (FmSub sig tau1 ex ey1))
                            (FmSub sig tau2 ex ey2)), fp_base)
      | _, _, _ => None
      end
  | KAx_S3_L tau2 x y1 =>
      if is_closed tau2 then
        match infer_ktype G x, infer_ktype G y1 with
        | Some sig, Some tau1 =>
            let ex := erase_ktm x in
            let ey1 := erase_ktm y1 in
            Some (FmIff (FmSub sig (TySum tau1 tau2) ex (TmInl tau1 tau2 ey1))
                        (FmOr (FmGuardEq sig (TySum tau1 tau2) (FmEq sig ex (TmInl tau1 tau2 ey1)))
                              (FmSub sig tau1 ex ey1)), fp_base)
        | _, _ => None
        end
      else None
  | KAx_S3_R tau1 x y2 =>
      if is_closed tau1 then
        match infer_ktype G x, infer_ktype G y2 with
        | Some sig, Some tau2 =>
            let ex := erase_ktm x in
            let ey2 := erase_ktm y2 in
            Some (FmIff (FmSub sig (TySum tau1 tau2) ex (TmInr tau1 tau2 ey2))
                        (FmOr (FmGuardEq sig (TySum tau1 tau2) (FmEq sig ex (TmInr tau1 tau2 ey2)))
                              (FmSub sig tau2 ex ey2)), fp_base)
        | _, _ => None
        end
      else None
  | KAx_S4 F x z =>
      if is_closed (TyMu F) then
        match infer_ktype G x, infer_ktype G z with
        | Some sig, Some zt =>
            if ty_eqb zt (unfold_mu F) then
              let ex := erase_ktm x in
              let ez := erase_ktm z in
              Some (FmIff (FmSub sig (TyMu F) ex (TmIn F ez))
                          (FmOr (FmGuardEq sig (TyMu F) (FmEq sig ex (TmIn F ez)))
                                (FmSub sig (unfold_mu F) ex ez)), fp_base)
            else None
        | _, _ => None
        end
      else None
  | KAx_S5_Trans x y z =>
      match infer_ktype G x, infer_ktype G y, infer_ktype G z with
      | Some sig, Some rho, Some tau =>
          let ex := erase_ktm x in
          let ey := erase_ktm y in
          let ez := erase_ktm z in
          Some (FmImp (FmAnd (FmSub sig rho ex ey) (FmSub rho tau ey ez))
                      (FmSub sig tau ex ez), fp_base)
      | _, _, _ => None
      end
  | KAx_S5_NormMono x y =>
      match infer_ktype G x, infer_ktype G y with
      | Some sig, Some tau =>
          let ex := erase_ktm x in
          let ey := erase_ktm y in
          Some (FmImp (FmSub sig tau ex ey)
                      (FmSub TyN1 TyN1 (TmNorm ex) (TmNorm ey)), fp_base)
      | _, _ => None
      end
  | KAx_N1_AddZero n =>
      match infer_ktype G n with
      | Some sn =>
          if ty_eqb sn TyN1 then Some (FmEq TyN1 (TmAdd TmZeroN1 (erase_ktm n)) (erase_ktm n), fp_base) else None
      | None => None
      end
  | KAx_N1_AddSucc m0 n =>
      match infer_ktype G m0, infer_ktype G n with
      | Some sm, Some sn =>
          if ty_eqb sm TyN1 && ty_eqb sn TyN1 then
            let em := erase_ktm m0 in
            let en := erase_ktm n in
            Some (FmEq TyN1 (TmAdd (TmSucc em) en) (TmSucc (TmAdd em en)), fp_base)
          else None
      | _, _ => None
      end
  | KAx_N1_MulZero n =>
      match infer_ktype G n with
      | Some sn =>
          if ty_eqb sn TyN1 then Some (FmEq TyN1 (TmMul TmZeroN1 (erase_ktm n)) TmZeroN1, fp_base) else None
      | None => None
      end
  | KAx_N1_MulSucc m0 n =>
      match infer_ktype G m0, infer_ktype G n with
      | Some sm, Some sn =>
          if ty_eqb sm TyN1 && ty_eqb sn TyN1 then
            let em := erase_ktm m0 in
            let en := erase_ktm n in
            Some (FmEq TyN1 (TmMul (TmSucc em) en) (TmAdd en (TmMul em en)), fp_base)
          else None
      | _, _ => None
      end
  | KAx_N2_Unit =>
      Some (FmEq TyN1 (TmNorm TmUnit) (TmSucc TmZeroN1), fp_base)
  | KAx_N2_Pair x y =>
      match infer_ktype G x, infer_ktype G y with
      | Some _, Some _ =>
          let ex := erase_ktm x in
          let ey := erase_ktm y in
          Some (FmEq TyN1 (TmNorm (TmPair ex ey)) (TmSucc (TmAdd (TmNorm ex) (TmNorm ey))), fp_base)
      | _, _ => None
      end
  | KAx_N2_Inl sig2 x =>
      if is_closed sig2 then
        match infer_ktype G x with
        | Some sig1 =>
            let ex := erase_ktm x in
            Some (FmEq TyN1 (TmNorm (TmInl sig1 sig2 ex)) (TmSucc (TmNorm ex)), fp_base)
        | None => None
        end
      else None
  | KAx_N2_Inr sig1 x =>
      if is_closed sig1 then
        match infer_ktype G x with
        | Some sig2 =>
            let ex := erase_ktm x in
            Some (FmEq TyN1 (TmNorm (TmInr sig1 sig2 ex)) (TmSucc (TmNorm ex)), fp_base)
        | None => None
        end
      else None
  | KAx_N2_In F z =>
      if is_closed (TyMu F) then
        match infer_ktype G z with
        | Some zt =>
            if ty_eqb zt (unfold_mu F) then
              let ez := erase_ktm z in
              Some (FmEq TyN1 (TmNorm (TmIn F ez)) (TmSucc (TmNorm ez)), fp_base)
            else None
        | None => None
        end
      else None
  | KAx_I1 F sig v t b =>
      if is_closed (TyMu F) && is_closed sig then
        match infer_ktype G v with
        | Some vt =>
            if ty_eqb vt (unfold_mu F) then
              match infer_ktype (ty_subst0 sig F :: G) t, infer_ktype G b with
              | Some ts, Some _ =>
                  if ty_eqb ts sig then
                    let ev := erase_ktm v in
                    let et := erase_ktm t in
                    let eb := erase_ktm b in
                    let cand := iter_step_cand F sig ev et eb in
                    Some (FmImp (FmSub TyN1 TyN1 (TmNorm cand) (TmNorm eb))
                                (FmEq sig (TmIter F sig (TmIn F ev) et eb) cand), fp_base)
                  else None
              | _, _ => None
              end
            else None
        | None => None
        end
      else None
  | KAx_SubInd ind_mode tau u phi =>
      if is_closed tau then
        match infer_ktype G u with
        | Some rho =>
            let ephi := erase_kfm phi in
            if check_kfm (tau :: G) phi && is_Delta0_b ephi then
              Some (SubInd_fm ind_mode tau rho (erase_ktm u) ephi, fp_base)
            else None
        | None => None
        end
      else None
  | KAx_Si2_Ind i tau u phi =>
      if is_closed tau then
        match infer_ktype G u with
        | Some rho =>
            let ephi := erase_kfm phi in
            if check_kfm (tau :: G) phi && is_SigmaPrec_b i ephi then
              Some (SubInd_fm Classical tau rho (erase_ktm u) ephi,
                    {| kfp_mode := Classical; kfp_tier := tier_of_nat i |})
            else None
        | None => None
        end
      else None
  | KAx_ISi2_Ind i tau u phi =>
      if is_closed tau then
        match infer_ktype G u with
        | Some rho =>
            let ephi := erase_kfm phi in
            if check_kfm (tau :: G) phi && is_SigmaPrecPos_b i ephi then
              Some (SubInd_fm Intuitionistic tau rho (erase_ktm u) ephi,
                    {| kfp_mode := Intuitionistic; kfp_tier := tier_of_nat i |})
            else None
        | None => None
        end
      else None
  end.

Theorem check_kaxiom_sound : forall G ax phi fp,
  wf_ctx G = true ->
  check_kaxiom G ax = Some (phi, fp) ->
  nd_prv (kfp_mode fp) (fp_axiom fp) G [] phi.
Proof.
  intros G ax phi fp Hctx Hchk.
  destruct ax; simpl in Hchk.
  - destruct (infer_ktype G k) as [sr|] eqn:Ek; try discriminate.
    destruct sr; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_D1_Zero; apply infer_ktype_sound; eassumption].
  - destruct (infer_ktype G k) as [sr|] eqn:Ek; try discriminate.
    destruct sr; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D1_One; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [s1|] eqn:Ek1; try discriminate.
    destruct (infer_ktype G k0) as [s2|] eqn:Ek2; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_D2_Fst; apply infer_ktype_sound; eassumption].
  - destruct (infer_ktype G k) as [s1|] eqn:Ek1; try discriminate.
    destruct (infer_ktype G k0) as [s2|] eqn:Ek2; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_D2_Snd; apply infer_ktype_sound; eassumption].
  - destruct (infer_ktype G k) as [sz|] eqn:Ek; try discriminate.
    destruct sz as [| | | sig tau | |]; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D2_Eta; apply infer_ktype_sound; assumption].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [sig|] eqn:Es; try discriminate.
    pose proof (infer_ktype_sound _ _ _ Hctx Es) as Hs.
    pose proof (has_type_closed _ _ _ Hs) as Hsig.
    destruct (infer_ktype (sig :: G) k0) as [rho1|] eqn:Eu; try discriminate.
    destruct (infer_ktype (t :: G) k1) as [rho2|] eqn:Ev; try discriminate.
    destruct (ty_eqb rho1 rho2) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst rho2.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D3_BetaL; try assumption; apply infer_ktype_sound; try apply wf_ctx_cons; assumption].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [tau|] eqn:Et; try discriminate.
    pose proof (infer_ktype_sound _ _ _ Hctx Et) as Hkt.
    pose proof (has_type_closed _ _ _ Hkt) as Htau.
    destruct (infer_ktype (t :: G) k0) as [rho1|] eqn:Eu; try discriminate.
    destruct (infer_ktype (tau :: G) k1) as [rho2|] eqn:Ev; try discriminate.
    destruct (ty_eqb rho1 rho2) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst rho2.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D3_BetaR; try assumption; apply infer_ktype_sound; try apply wf_ctx_cons; assumption].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau|] eqn:Ey; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D3_Disj; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sz|] eqn:Ez; try discriminate.
    destruct sz as [| | | sig tau | |]; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D3_Exhaust; apply infer_ktype_sound; assumption].
  - destruct (is_closed (TyMu t)) eqn:HF; try discriminate.
    destruct (infer_ktype G k) as [vt|] eqn:Ev; try discriminate.
    destruct (ty_eqb vt (unfold_mu t)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst vt.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D4_Beta; [exact HF | apply infer_ktype_sound; assumption]].
  - destruct (infer_ktype G k) as [su|] eqn:Eu; try discriminate.
    destruct su as [| | | | | F]; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_D4_Eta; apply infer_ktype_sound; assumption].
  - destruct (forallb is_closed l) eqn:Hal; try discriminate.
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    destruct (nth_error l n) as [ai|] eqn:En1; try discriminate.
    destruct (nth_error betas n) as [bi|] eqn:En2; try discriminate.
    destruct (nth_error l0 n) as [si|] eqn:En3; try discriminate.
    destruct (infer_ktype G k) as [vt|] eqn:Ev; try discriminate.
    destruct (ty_eqb vt ai) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst vt.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_Var with (alphas := l) (betas := betas) (alpha_i := ai) (s_i := erase_ktm si); eauto].
    + rewrite nth_error_map, En3; reflexivity.
    + apply infer_ktype_sound; assumption.
  - destruct (forallb is_closed l) eqn:Hal; try discriminate.
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_One with (alphas := l) (betas := betas); eauto].
  - destruct (wf_ty (length l) t && wf_ty (length l) t0 && forallb is_closed l) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [H12 Hal].
    apply andb_true_iff in H12 as [Hw1 Hw2].
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    destruct (infer_ktype G k) as [vt1|] eqn:Ev1; try discriminate.
    destruct (infer_ktype G k0) as [vt2|] eqn:Ev2; try discriminate.
    destruct (ty_eqb vt1 (ty_inst l t) && ty_eqb vt2 (ty_inst l t0)) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2; subst vt1 vt2.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_Prod with (alphas := l) (betas := betas); eauto; apply infer_ktype_sound; assumption].
  - destruct (wf_ty (length l) t && wf_ty (length l) t0 && forallb is_closed l) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [H12 Hal].
    apply andb_true_iff in H12 as [Hw1 Hw2].
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    destruct (infer_ktype G k) as [vt1|] eqn:Ev1; try discriminate.
    destruct (ty_eqb vt1 (ty_inst l t)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst vt1.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_SumL with (alphas := l) (betas := betas); eauto; apply infer_ktype_sound; assumption].
  - destruct (wf_ty (length l) t && wf_ty (length l) t0 && forallb is_closed l) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [H12 Hal].
    apply andb_true_iff in H12 as [Hw1 Hw2].
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    destruct (infer_ktype G k) as [vt2|] eqn:Ev2; try discriminate.
    destruct (ty_eqb vt2 (ty_inst l t0)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst vt2.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_SumR with (alphas := l) (betas := betas); eauto; apply infer_ktype_sound; assumption].
  - destruct (wf_ty (S (length l)) t && forallb is_closed l) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [HwH Hal].
    destruct (infer_kbranches G l l0) as [betas|] eqn:Ebs; try discriminate.
    destruct (infer_ktype G k) as [vt|] eqn:Ev; try discriminate.
    destruct (ty_eqb vt (unfold_mu (ty_subst (up_ty (list_ty_subst l)) t))) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst vt.
    inversion Hchk; subst; simpl.
    pose proof (infer_kbranches_sound G l l0 betas Hctx Hal Ebs) as Hbr.
    destruct (has_type_branches_closed_len _ _ _ _ Hbr) as [Hbet Hlen].
    apply ND_Ax; [constructor | eapply Ax_D5_Mu with (alphas := l) (betas := betas); eauto; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_S1; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau1|] eqn:Ey1; try discriminate.
    destruct (infer_ktype G k1) as [tau2|] eqn:Ey2; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_S2; apply infer_ktype_sound; assumption].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau1|] eqn:Ey1; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_S3_L; [exact Ht | apply infer_ktype_sound; assumption | apply infer_ktype_sound; assumption]].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau2|] eqn:Ey2; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_S3_R; [exact Ht | apply infer_ktype_sound; assumption | apply infer_ktype_sound; assumption]].
  - destruct (is_closed (TyMu t)) eqn:HF; try discriminate.
    destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [zt|] eqn:Ez; try discriminate.
    destruct (ty_eqb zt (unfold_mu t)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst zt.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_S4; [exact HF | apply infer_ktype_sound; assumption | apply infer_ktype_sound; assumption]].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [rho|] eqn:Ey; try discriminate.
    destruct (infer_ktype G k1) as [tau|] eqn:Ez; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_S5_Trans; apply infer_ktype_sound; eassumption].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau|] eqn:Ey; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_S5_NormMono; apply infer_ktype_sound; eassumption].
  - destruct (infer_ktype G k) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst sn.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_AddZero; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sm|] eqn:Em; try discriminate.
    destruct (infer_ktype G k0) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sm TyN1 && ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [Em1 En1].
    apply ty_eqb_eq in Em1; apply ty_eqb_eq in En1; subst sm sn.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_AddSucc; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst sn.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_MulZero; apply infer_ktype_sound; assumption].
  - destruct (infer_ktype G k) as [sm|] eqn:Em; try discriminate.
    destruct (infer_ktype G k0) as [sn|] eqn:En; try discriminate.
    destruct (ty_eqb sm TyN1 && ty_eqb sn TyN1) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [Em1 En1].
    apply ty_eqb_eq in Em1; apply ty_eqb_eq in En1; subst sm sn.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N1_MulSucc; apply infer_ktype_sound; assumption].
  - inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N2_Unit; exact Hctx].
  - destruct (infer_ktype G k) as [sig|] eqn:Ex; try discriminate.
    destruct (infer_ktype G k0) as [tau|] eqn:Ey; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_N2_Pair; apply infer_ktype_sound; eassumption].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [sig1|] eqn:Ex; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_N2_Inl; [exact Ht | apply infer_ktype_sound; eassumption]].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (infer_ktype G k) as [sig2|] eqn:Ex; try discriminate.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_N2_Inr; [exact Ht | apply infer_ktype_sound; eassumption]].
  - destruct (is_closed (TyMu t)) eqn:HF; try discriminate.
    destruct (infer_ktype G k) as [zt|] eqn:Ez; try discriminate.
    destruct (ty_eqb zt (unfold_mu t)) eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst zt.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | apply Ax_N2_In; [exact HF | apply infer_ktype_sound; assumption]].
  - destruct (is_closed (TyMu t) && is_closed t0) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [HF Hsig].
    destruct (infer_ktype G k) as [vt|] eqn:Ev; try discriminate.
    destruct (ty_eqb vt (unfold_mu t)) eqn:Ev_eq; try discriminate.
    apply ty_eqb_eq in Ev_eq; subst vt.
    assert (HcFsig : is_closed (ty_subst0 t0 t) = true) by (apply is_closed_subst0; assumption).
    destruct (infer_ktype (ty_subst0 t0 t :: G) k0) as [ts|] eqn:Et; try discriminate.
    destruct (infer_ktype G k1) as [tau|] eqn:Eb; try discriminate.
    destruct (ty_eqb ts t0) eqn:Ets; try discriminate.
    apply ty_eqb_eq in Ets; subst ts.
    inversion Hchk; subst; simpl.
    apply ND_Ax; [constructor | eapply Ax_I1;
      [ exact HF | exact Hsig
      | apply infer_ktype_sound; eassumption
      | apply infer_ktype_sound; [apply wf_ctx_cons; assumption | exact Et]
      | apply infer_ktype_sound; eassumption ]].
  - destruct (is_closed t) eqn:Htau; try discriminate.
    destruct (infer_ktype G k) as [rho|] eqn:Eu; try discriminate.
    destruct (check_kfm (t :: G) k0 && is_Delta0_b (erase_kfm k0)) eqn:Hbody; try discriminate.
    apply andb_true_iff in Hbody as [Hwfphi HD0].
    apply is_Delta0_b_iff in HD0.
    inversion Hchk; subst; simpl.
    pose proof (infer_ktype_sound _ _ _ Hctx Eu) as Hu.
    pose proof (check_kfm_sound _ _ (wf_ctx_cons _ _ Htau Hctx) Hwfphi) as Hphi.
    destruct m.
    + apply ND_Ax; [constructor | apply Ax_SubInd; assumption].
    + apply (proj2 (prop_A_2_hilbert_nd_nil Intuitionistic (muPV_axiom Intuitionistic) (muPV_axiom_wf Intuitionistic) G _)).
      apply subind_classical_in_muIPV; assumption.
  - destruct (is_closed t) eqn:Htau; try discriminate.
    destruct (infer_ktype G k) as [rho|] eqn:Eu; try discriminate.
    destruct (check_kfm (t :: G) k0 && is_SigmaPrec_b n (erase_kfm k0)) eqn:Hbody; try discriminate.
    apply andb_true_iff in Hbody as [Hwfphi HSP].
    apply is_SigmaPrec_b_sound in HSP.
    inversion Hchk; subst; simpl.
    pose proof (infer_ktype_sound _ _ _ Hctx Eu) as Hu.
    pose proof (check_kfm_sound _ _ (wf_ctx_cons _ _ Htau Hctx) Hwfphi) as Hphi.
    destruct n as [| n'].
    + simpl. apply is_SigmaPrec_zero_iff in HSP.
      apply ND_Ax; [constructor | apply Ax_SubInd; assumption].
    + simpl. apply ND_Ax; [constructor | apply Ax_Si2_Ind; assumption].
  - destruct (is_closed t) eqn:Htau; try discriminate.
    destruct (infer_ktype G k) as [rho|] eqn:Eu; try discriminate.
    destruct (check_kfm (t :: G) k0 && is_SigmaPrecPos_b n (erase_kfm k0)) eqn:Hbody; try discriminate.
    apply andb_true_iff in Hbody as [Hwfphi HSP].
    apply is_SigmaPrecPos_b_sound in HSP.
    inversion Hchk; subst; simpl.
    pose proof (infer_ktype_sound _ _ _ Hctx Eu) as Hu.
    pose proof (check_kfm_sound _ _ (wf_ctx_cons _ _ Htau Hctx) Hwfphi) as Hphi.
    destruct n as [| n'].
    + simpl. inversion HSP; subst.
      apply ND_Ax; [constructor | apply Ax_SubInd; assumption].
    + simpl. apply ND_Ax; [constructor | apply Ax_ISi2Sub_Ind; assumption].
Qed.

(** Natural Deduction proof certificates *)
Inductive kproof : Type :=
| KP_Ax      : kaxiom -> kproof
| KP_Hyp     : nat -> kproof
| KP_Lemma   : nat -> list ktm -> kproof
| KP_TopI    : kproof
| KP_BotE    : kfm -> kproof -> kproof
| KP_AndI    : kproof -> kproof -> kproof
| KP_AndE1   : kproof -> kproof
| KP_AndE2   : kproof -> kproof
| KP_OrI1    : kproof -> kfm -> kproof
| KP_OrI2    : kfm -> kproof -> kproof
| KP_OrE     : kproof -> kproof -> kproof -> kproof
| KP_ImpI    : kfm -> kproof -> kproof
| KP_ImpE    : kproof -> kproof -> kproof
| KP_ForallI : ty -> kproof -> kproof
| KP_ForallE : kproof -> ktm -> kproof
| KP_ExistsI : ty -> kfm -> ktm -> kproof -> kproof
| KP_ExistsE : kfm -> kproof -> kproof -> kproof
| KP_EqI     : ktm -> kproof
| KP_EqE     : kfm -> kproof -> kproof -> kproof
| KP_LEM     : kfm -> kproof.

Definition list_tm_subst (args : list tm) (i : nat) : tm :=
  match nth_error args i with
  | Some t => t
  | None => TmVar (i - length args)
  end.

Fixpoint check_kargs (G : ctx) (args : list ktm) (G_lem : ctx) : bool :=
  match args, G_lem with
  | [], [] => true
  | arg :: args', sig :: G_lem' =>
      match infer_ktype G arg with
      | Some sig' => ty_eqb sig sig' && check_kargs G args' G_lem'
      | None => false
      end
  | _, _ => false
  end.

Lemma check_kargs_sound : forall G args G_lem,
  wf_ctx G = true ->
  check_kargs G args G_lem = true ->
  forall x a,
    nth_error G_lem x = Some a ->
    has_type G (list_tm_subst (map erase_ktm args) x) a.
Proof.
  intros G args; induction args as [| arg args' IH]; intros [| sig G_lem'] Hctx Hchk x a Hnth; simpl in *; try discriminate.
  - destruct x; discriminate.
  - destruct (infer_ktype G arg) as [sig'|] eqn:Earg; try discriminate.
    apply andb_true_iff in Hchk as [Esig Hrest].
    apply ty_eqb_eq in Esig; subst sig'.
    destruct x as [| x']; simpl in *.
    + inversion Hnth; subst; unfold list_tm_subst; simpl.
      apply infer_ktype_sound; assumption.
    + unfold list_tm_subst in *; simpl.
      apply IH with (G_lem := G_lem'); assumption.
Qed.

Fixpoint synth_proof
  (env : list (ctx * fm * kfootprint))
  (G : ctx) (Delta : list fm) (p : kproof) : option (fm * kfootprint) :=
  match p with
  | KP_Ax ax => check_kaxiom G ax
  | KP_Hyp idx =>
      match nth_error Delta idx with
      | Some phi => Some (phi, fp_base)
      | None => None
      end
  | KP_Lemma lid args =>
      match nth_error env lid with
      | Some (G_lem, phi_lem, fp_lem) =>
          if check_kargs G args G_lem then
            Some (fm_subst (list_tm_subst (map erase_ktm args)) phi_lem, fp_lem)
          else None
      | None => None
      end
  | KP_TopI => Some (FmTop, fp_base)
  | KP_BotE phi p0 =>
      if check_kfm G phi then
        match synth_proof env G Delta p0 with
        | Some (FmBot, fp) => Some (erase_kfm phi, fp)
        | _ => None
        end
      else None
  | KP_AndI p1 p2 =>
      match synth_proof env G Delta p1, synth_proof env G Delta p2 with
      | Some (phi1, fp1), Some (phi2, fp2) =>
          Some (FmAnd phi1 phi2, fp_join fp1 fp2)
      | _, _ => None
      end
  | KP_AndE1 p0 =>
      match synth_proof env G Delta p0 with
      | Some (FmAnd a _, fp) => Some (a, fp)
      | _ => None
      end
  | KP_AndE2 p0 =>
      match synth_proof env G Delta p0 with
      | Some (FmAnd _ b, fp) => Some (b, fp)
      | _ => None
      end
  | KP_OrI1 p0 psi =>
      if check_kfm G psi then
        match synth_proof env G Delta p0 with
        | Some (phi, fp) => Some (FmOr phi (erase_kfm psi), fp)
        | None => None
        end
      else None
  | KP_OrI2 phi p0 =>
      if check_kfm G phi then
        match synth_proof env G Delta p0 with
        | Some (psi, fp) => Some (FmOr (erase_kfm phi) psi, fp)
        | None => None
        end
      else None
  | KP_OrE p_or p_l p_r =>
      match synth_proof env G Delta p_or with
      | Some (FmOr phi psi, fp0) =>
          match synth_proof env G (phi :: Delta) p_l,
                synth_proof env G (psi :: Delta) p_r with
          | Some (chi1, fp1), Some (chi2, fp2) =>
              if fm_eqb chi1 chi2 then
                Some (chi1, fp_join fp0 (fp_join fp1 fp2))
              else None
          | _, _ => None
          end
      | _ => None
      end
  | KP_ImpI phi p0 =>
      if check_kfm G phi then
        let ephi := erase_kfm phi in
        match synth_proof env G (ephi :: Delta) p0 with
        | Some (psi, fp) => Some (FmImp ephi psi, fp)
        | None => None
        end
      else None
  | KP_ImpE p_imp p_arg =>
      match synth_proof env G Delta p_imp, synth_proof env G Delta p_arg with
      | Some (FmImp a b, fp1), Some (a', fp2) =>
          if fm_eqb a a' then Some (b, fp_join fp1 fp2) else None
      | _, _ => None
      end
  | KP_ForallI sig p0 =>
      if is_closed sig then
        match synth_proof env (sig :: G) (map fm_shift Delta) p0 with
        | Some (phi, fp) => Some (FmForall sig phi, fp)
        | None => None
        end
      else None
  | KP_ForallE p0 t =>
      match synth_proof env G Delta p0, infer_ktype G t with
      | Some (FmForall sig phi, fp), Some sig' =>
          if ty_eqb sig sig' then Some (fm_subst0 (erase_ktm t) phi, fp) else None
      | _, _ => None
      end
  | KP_ExistsI sig phi t p0 =>
      if is_closed sig && check_kfm (sig :: G) phi then
        match infer_ktype G t, synth_proof env G Delta p0 with
        | Some sig', Some (body_res, fp) =>
            let ephi := erase_kfm phi in
            let et := erase_ktm t in
            if ty_eqb sig sig' && fm_eqb body_res (fm_subst0 et ephi) then
              Some (FmExists sig ephi, fp)
            else None
        | _, _ => None
        end
      else None
  | KP_ExistsE psi p_ex p_body =>
      if check_kfm G psi then
        let epsi := erase_kfm psi in
        match synth_proof env G Delta p_ex with
        | Some (FmExists sig phi, fp1) =>
            match synth_proof env (sig :: G) (phi :: map fm_shift Delta) p_body with
            | Some (body_res, fp2) =>
                if fm_eqb body_res (fm_shift epsi) then
                  Some (epsi, fp_join fp1 fp2)
                else None
            | None => None
            end
        | _ => None
        end
      else None
  | KP_EqI t =>
      match infer_ktype G t with
      | Some sig =>
          let et := erase_ktm t in
          Some (FmEq sig et et, fp_base)
      | None => None
      end
  | KP_EqE phi p_eq p_sub =>
      match synth_proof env G Delta p_eq with
      | Some (FmEq sig s t, fp1) =>
          if check_kfm (sig :: G) phi then
            let ephi := erase_kfm phi in
            match synth_proof env G Delta p_sub with
            | Some (sub_res, fp2) =>
                if fm_eqb sub_res (fm_subst0 s ephi) then
                  Some (fm_subst0 t ephi, fp_join fp1 fp2)
                else None
            | None => None
            end
          else None
      | _ => None
      end
  | KP_LEM phi =>
      if check_kfm G phi then
        let ephi := erase_kfm phi in
        Some (FmOr ephi (FmNot ephi), {| kfp_mode := Classical; kfp_tier := Tier_Delta0 |})
      else None
  end.

Definition env_valid (env : list (ctx * fm * kfootprint)) : Prop :=
  Forall (fun '(G, phi, fp) => nd_prv (kfp_mode fp) (fp_axiom fp) G [] phi) env.

Theorem synth_proof_sound : forall env p G Delta phi fp,
  env_valid env ->
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  synth_proof env G Delta p = Some (phi, fp) ->
  nd_prv (kfp_mode fp) (fp_axiom fp) G Delta phi.
Proof.
  intros env p; revert env.
  induction p; intros env G Delta phi fp Henv Hctx HDel Hsyn; simpl in Hsyn.
  - pose proof (check_kaxiom_sound G k phi fp Hctx Hsyn) as Hax.
    eapply ND_WeakHyp with (Delta1 := []); [exact HDel | intros _ [] | exact Hax].
  - destruct (nth_error Delta n) as [psi|] eqn:Enth; try discriminate.
    inversion Hsyn; subst; simpl.
    apply ND_Hyp; [exact Hctx | exact HDel | eapply nth_error_In; exact Enth].
  - destruct (nth_error env n) as [[[G_lem phi_lem] fp_lem]|] eqn:En; try discriminate.
    destruct (check_kargs G l G_lem) eqn:Hargs; try discriminate.
    inversion Hsyn; subst.
    unfold env_valid in Henv.
    rewrite Forall_forall in Henv.
    pose proof (Henv _ (nth_error_In _ _ En)) as Hlem.
    pose proof (nd_subst (kfp_mode fp) (fp_axiom fp) (fp_axiom_wf fp)
                  G_lem G (list_tm_subst (map erase_ktm l)) [] phi_lem Hlem Hctx
                  (check_kargs_sound G l G_lem Hctx Hargs)) as Hsub.
    simpl in Hsub.
    eapply ND_WeakHyp with (Delta1 := []); [exact HDel | intros _ [] | exact Hsub].
  - inversion Hsyn; subst; simpl.
    apply ND_TopI; assumption.
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    destruct (synth_proof env G Delta p) as [[p0 fp0]|] eqn:Ep; try discriminate.
    destruct p0; try discriminate.
    inversion Hsyn; subst.
    apply ND_BotE; [apply check_kfm_sound; assumption | apply (IHp env); assumption].
  - destruct (synth_proof env G Delta p1) as [[phi1 fp1]|] eqn:Ep1; try discriminate.
    destruct (synth_proof env G Delta p2) as [[phi2 fp2]|] eqn:Ep2; try discriminate.
    inversion Hsyn; subst.
    apply ND_AndI.
    + apply nd_fp_mono with (fp1 := fp1); [apply fp_join_le_l | apply (IHp1 env); assumption].
    + apply nd_fp_mono with (fp1 := fp2); [apply fp_join_le_r | apply (IHp2 env); assumption].
  - destruct (synth_proof env G Delta p) as [[p0 fp0]|] eqn:Ep; try discriminate.
    destruct p0 as [| | | | a b | | | |]; try discriminate.
    inversion Hsyn; subst.
    eapply ND_AndE1; apply (IHp env); eassumption.
  - destruct (synth_proof env G Delta p) as [[p0 fp0]|] eqn:Ep; try discriminate.
    destruct p0 as [| | | | a b | | | |]; try discriminate.
    inversion Hsyn; subst.
    eapply ND_AndE2; apply (IHp env); eassumption.
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    destruct (synth_proof env G Delta p) as [[p0 fp0]|] eqn:Ep; try discriminate.
    inversion Hsyn; subst.
    apply ND_OrI1; [apply check_kfm_sound; assumption | apply (IHp env); assumption].
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    destruct (synth_proof env G Delta p) as [[p0 fp0]|] eqn:Ep; try discriminate.
    inversion Hsyn; subst.
    apply ND_OrI2; [apply check_kfm_sound; assumption | apply (IHp env); assumption].
  - destruct (synth_proof env G Delta p1) as [[por fp0]|] eqn:Ep1; try discriminate.
    destruct por as [| | | | | phi1 psi1 | | |]; try discriminate.
    pose proof (IHp1 env G Delta _ fp0 Henv Hctx HDel Ep1) as Hor.
    destruct (nd_wf _ _ _ _ _ (fp_axiom_wf fp0) Hor) as [_ [_ Hwor]].
    destruct (wf_fm_or_inv _ _ _ Hwor) as [Hw1 Hw2].
    destruct (synth_proof env G (phi1 :: Delta) p2) as [[chi1 fp1]|] eqn:Ep2; try discriminate.
    destruct (synth_proof env G (psi1 :: Delta) p3) as [[chi2 fp2]|] eqn:Ep3; try discriminate.
    destruct (fm_eqb chi1 chi2) eqn:Eeq; try discriminate.
    apply fm_eqb_eq in Eeq; subst chi2.
    inversion Hsyn; subst.
    assert (Hle1 : fp_le fp1 (fp_join fp0 (fp_join fp1 fp2)) = true).
    { destruct fp0 as [[|] t0], fp1 as [[|] t1], fp2 as [[|] t2];
        unfold fp_le, fp_join, tier_join; simpl; apply Nat.leb_le;
        destruct (Nat.max (tier_rank t1) (tier_rank t2)) eqn:E1; simpl;
        destruct (Nat.max (tier_rank t0) _) eqn:E2; simpl; lia. }
    assert (Hle2 : fp_le fp2 (fp_join fp0 (fp_join fp1 fp2)) = true).
    { destruct fp0 as [[|] t0], fp1 as [[|] t1], fp2 as [[|] t2];
        unfold fp_le, fp_join, tier_join; simpl; apply Nat.leb_le;
        destruct (Nat.max (tier_rank t1) (tier_rank t2)) eqn:E1; simpl;
        destruct (Nat.max (tier_rank t0) _) eqn:E2; simpl; lia. }
    eapply ND_OrE.
    + apply nd_fp_mono with (fp1 := fp0); [apply fp_join_le_l | exact Hor].
    + apply nd_fp_mono with (fp1 := fp1); [exact Hle1 | apply (IHp2 env); [exact Henv | exact Hctx | constructor; assumption | exact Ep2]].
    + apply nd_fp_mono with (fp1 := fp2); [exact Hle2 | apply (IHp3 env); [exact Henv | exact Hctx | constructor; assumption | exact Ep3]].
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    destruct (synth_proof env G (erase_kfm k :: Delta) p) as [[psi fp0]|] eqn:Ep; try discriminate.
    inversion Hsyn; subst.
    pose proof (check_kfm_sound k G Hctx Hk) as Hwk.
    apply ND_ImpI; [exact Hwk | apply (IHp env); [exact Henv | exact Hctx | constructor; assumption | exact Ep]].
  - destruct (synth_proof env G Delta p1) as [[pimp fp1]|] eqn:Ep1; try discriminate.
    destruct pimp as [| | | | | | a b | |]; try discriminate.
    destruct (synth_proof env G Delta p2) as [[a' fp2]|] eqn:Ep2; try discriminate.
    destruct (fm_eqb a a') eqn:Eeq; try discriminate.
    apply fm_eqb_eq in Eeq; subst a'.
    inversion Hsyn; subst.
    eapply ND_ImpE with (phi := a).
    + apply nd_fp_mono with (fp1 := fp1); [apply fp_join_le_l | apply (IHp1 env); assumption].
    + apply nd_fp_mono with (fp1 := fp2); [apply fp_join_le_r | apply (IHp2 env); assumption].
  - destruct (is_closed t) eqn:Ht; try discriminate.
    destruct (synth_proof env (t :: G) (map fm_shift Delta) p) as [[psi fp0]|] eqn:Ep; try discriminate.
    inversion Hsyn; subst.
    apply ND_ForallI; [exact Ht | exact Hctx | exact HDel |].
    apply (IHp env); [exact Henv | apply wf_ctx_cons; assumption | apply Forall_map_fm_shift; assumption | exact Ep].
  - destruct (synth_proof env G Delta p) as [[pfa fp0]|] eqn:Ep; try discriminate.
    destruct pfa as [| | | | | | | sig body |]; try discriminate.
    destruct (infer_ktype G k) as [sig'|] eqn:Et; try discriminate.
    destruct (ty_eqb sig sig') eqn:Eeq; try discriminate.
    apply ty_eqb_eq in Eeq; subst sig'.
    inversion Hsyn; subst.
    eapply ND_ForallE with (sigma := sig) (phi := body); [apply infer_ktype_sound; assumption | apply (IHp env); assumption].
  - destruct (is_closed t && check_kfm (t :: G) k) eqn:Hpre; try discriminate.
    apply andb_true_iff in Hpre as [Ht Hk].
    destruct (infer_ktype G k0) as [sig'|] eqn:Et; try discriminate.
    destruct (synth_proof env G Delta p) as [[bres fp0]|] eqn:Ep; try discriminate.
    destruct (ty_eqb t sig' && fm_eqb bres (fm_subst0 (erase_ktm k0) (erase_kfm k))) eqn:Eeq; try discriminate.
    apply andb_true_iff in Eeq as [Esig Efm].
    apply ty_eqb_eq in Esig; apply fm_eqb_eq in Efm; subst sig' bres.
    inversion Hsyn; subst.
    apply ND_ExistsI with (t := erase_ktm k0);
      [ apply check_kfm_sound; [apply wf_ctx_cons; assumption | exact Hk]
      | apply infer_ktype_sound; assumption
      | apply (IHp env); assumption ].
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    destruct (synth_proof env G Delta p1) as [[pex fp1]|] eqn:Ep1; try discriminate.
    destruct pex as [| | | | | | | | sig body]; try discriminate.
    pose proof (IHp1 env G Delta _ fp1 Henv Hctx HDel Ep1) as Hex.
    destruct (nd_wf _ _ _ _ _ (fp_axiom_wf fp1) Hex) as [_ [_ Hwex]].
    destruct (wf_fm_exists_inv _ _ _ Hwex) as [Hsig Hwbody].
    destruct (synth_proof env (sig :: G) (body :: map fm_shift Delta) p2) as [[bres fp2]|] eqn:Ep2; try discriminate.
    destruct (fm_eqb bres (fm_shift (erase_kfm k))) eqn:Eeq; try discriminate.
    apply fm_eqb_eq in Eeq; subst bres.
    inversion Hsyn; subst.
    eapply ND_ExistsE with (sigma := sig) (phi := body).
    + apply check_kfm_sound; assumption.
    + apply nd_fp_mono with (fp1 := fp1); [apply fp_join_le_l | exact Hex].
    + apply nd_fp_mono with (fp1 := fp2);
        [ apply fp_join_le_r
        | apply (IHp2 env);
          [ exact Henv
          | apply wf_ctx_cons; assumption
          | constructor; [exact Hwbody | apply Forall_map_fm_shift; assumption]
          | exact Ep2 ] ].
  - destruct (infer_ktype G k) as [sig|] eqn:Et; try discriminate.
    inversion Hsyn; subst; simpl.
    apply ND_EqI; [exact HDel | apply infer_ktype_sound; assumption].
  - destruct (synth_proof env G Delta p1) as [[peq fp1]|] eqn:Ep1; try discriminate.
    destruct peq as [| | sig s t | | | | | |]; try discriminate.
    pose proof (IHp1 env G Delta _ fp1 Henv Hctx HDel Ep1) as Heq.
    destruct (nd_wf _ _ _ _ _ (fp_axiom_wf fp1) Heq) as [_ [_ Hweq]].
    inversion Hweq; subst.
    pose proof (has_type_closed _ _ _ H2) as Hsig.
    destruct (check_kfm (sig :: G) k) eqn:Hk; try discriminate.
    destruct (synth_proof env G Delta p2) as [[sres fp2]|] eqn:Ep2; try discriminate.
    destruct (fm_eqb sres (fm_subst0 s (erase_kfm k))) eqn:Eeq; try discriminate.
    apply fm_eqb_eq in Eeq; subst sres.
    inversion Hsyn; subst.
    eapply ND_EqE with (sigma := sig) (s := s) (t := t) (phi := erase_kfm k).
    + apply check_kfm_sound; [apply wf_ctx_cons; assumption | exact Hk].
    + apply nd_fp_mono with (fp1 := fp1); [apply fp_join_le_l | exact Heq].
    + apply nd_fp_mono with (fp1 := fp2); [apply fp_join_le_r | apply (IHp2 env); assumption].
  - destruct (check_kfm G k) eqn:Hk; try discriminate.
    inversion Hsyn; subst; simpl.
    apply ND_LEM; [reflexivity | exact HDel | apply check_kfm_sound; assumption].
Qed.

(* ========================================================================= *)
(** ** Part 5: Module Checking and Top-Level Soundness Bridge *)
(* ========================================================================= *)

Record kthm_entry : Type := {
  kthm_ctx    : ctx;
  kthm_goal   : kfm;
  kthm_budget : option kfootprint;
  kthm_proof  : kproof
}.

Definition check_entry
  (env : list (ctx * fm * kfootprint))
  (e : kthm_entry) : option (ctx * fm * kfootprint) :=
  if wf_ctx (kthm_ctx e) && check_kfm (kthm_ctx e) (kthm_goal e) then
    let egoal := erase_kfm (kthm_goal e) in
    match synth_proof env (kthm_ctx e) [] (kthm_proof e) with
    | Some (res_phi, fp_actual) =>
        if fm_eqb res_phi egoal then
          match kthm_budget e with
          | None => Some (kthm_ctx e, egoal, fp_actual)
          | Some budget =>
              if fp_le fp_actual budget
              then Some (kthm_ctx e, egoal, budget)
              else None
          end
        else None
    | None => None
    end
  else None.

Fixpoint check_module_go
  (env : list (ctx * fm * kfootprint))
  (es : list kthm_entry) : bool :=
  match es with
  | [] => true
  | e :: es' =>
      match check_entry env e with
      | Some item => check_module_go (env ++ [item]) es'
      | None => false
      end
  end.

Definition check_module (es : list kthm_entry) : bool :=
  check_module_go [] es.

Definition entry_valid (e : kthm_entry) (fp : kfootprint) : Prop :=
  fp_prv fp (kthm_ctx e) (erase_kfm (kthm_goal e)).

Fixpoint module_valid_go (es : list kthm_entry) : Prop :=
  match es with
  | [] => True
  | e :: es' =>
      (match kthm_budget e with
       | Some b => entry_valid e b
       | None   => exists fp, entry_valid e fp
       end) /\ module_valid_go es'
  end.

Definition module_valid (es : list kthm_entry) : Prop :=
  module_valid_go es.

Lemma env_valid_app_one : forall env item,
  env_valid env ->
  (let '(G, phi, fp) := item in nd_prv (kfp_mode fp) (fp_axiom fp) G [] phi) ->
  env_valid (env ++ [item]).
Proof.
  intros env [[G phi] fp] Henv Hitem.
  unfold env_valid in *.
  apply Forall_app; split; [exact Henv | constructor; [exact Hitem | constructor]].
Qed.

Lemma check_entry_sound : forall env e item,
  env_valid env ->
  check_entry env e = Some item ->
  (let '(G, phi, fp) := item in nd_prv (kfp_mode fp) (fp_axiom fp) G [] phi) /\
  (match kthm_budget e with
   | Some b => entry_valid e b
   | None   => exists fp, entry_valid e fp
   end).
Proof.
  intros env [G goal budget prf] [[G' phi'] fp'] Henv Hchk.
  unfold check_entry in Hchk; simpl in Hchk.
  destruct (wf_ctx G && check_kfm G goal) eqn:Hwf; try discriminate.
  apply andb_true_iff in Hwf as [Hctx Hk].
  destruct (synth_proof env G [] prf) as [[res_phi fp_actual]|] eqn:Esyn; try discriminate.
  destruct (fm_eqb res_phi (erase_kfm goal)) eqn:Eeq; try discriminate.
  apply fm_eqb_eq in Eeq; subst res_phi.
  pose proof (synth_proof_sound env prf G [] (erase_kfm goal) fp_actual Henv Hctx (Forall_nil _) Esyn) as Hnd.
  destruct budget as [b|].
  - destruct (fp_le fp_actual b) eqn:Hle; try discriminate.
    pose proof (nd_fp_mono fp_actual b G [] (erase_kfm goal) Hle Hnd) as Hnd_b.
    inversion Hchk; subst.
    split; [exact Hnd_b | unfold entry_valid; simpl; apply nd_prv_to_fp_prv; exact Hnd_b].
  - inversion Hchk; subst.
    split; [exact Hnd | exists fp'; unfold entry_valid; simpl; apply nd_prv_to_fp_prv; exact Hnd].
Qed.

Lemma check_module_go_sound : forall es env,
  env_valid env ->
  check_module_go env es = true ->
  module_valid_go es.
Proof.
  induction es as [| e es' IH]; intros env Henv Hchk; simpl in *; [exact I |].
  destruct (check_entry env e) as [item|] eqn:Ee; try discriminate.
  destruct (check_entry_sound env e item Henv Ee) as [Hitem Hvalid].
  split; [exact Hvalid |].
  apply IH with (env := env ++ [item]); [apply env_valid_app_one; assumption | exact Hchk].
Qed.

Theorem check_module_sound : forall es,
  check_module es = true ->
  module_valid es.
Proof.
  intros es Hchk.
  apply check_module_go_sound with (env := []); [constructor | exact Hchk].
Qed.

(** ** Global Axiom-Freedom Audit *)

Print Assumptions infer_ktype_sound.
Print Assumptions is_SigmaPrec_b_sound.
Print Assumptions synth_proof_sound.
Print Assumptions check_module_sound.
