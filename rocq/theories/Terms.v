(** * Section 2.2: The First-Order Cobham-Bounded Term Calculus

    Mechanises Definition 2.6 and Figure 1 (well-typed terms [Gamma |- t : sigma]
    of [muPV]), parallel term renaming and substitution with typing preservation,
    Lemma 2.4(b)-(c) (constructive synthesis of canonical constructor witnesses
    [def_tm] for inhabited sorts and emptiness destructors [emp_tm] for
    uninhabited sorts), and Proposition 2.7 (unrestricted first-order [iter]
    without function types or [map] defines exponential words, iterated
    exponential towers, and exponential-size full binary trees). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types.

(** ** De Bruijn Term Syntax (Figure 1) *)

Inductive tm : Type :=
| TmVar    : nat -> tm
| TmAbsurd : ty -> tm -> tm
| TmUnit   : tm
| TmPair   : tm -> tm -> tm
| TmFst    : tm -> tm
| TmSnd    : tm -> tm
| TmInl    : ty -> ty -> tm -> tm
| TmInr    : ty -> ty -> tm -> tm
| TmCase   : tm -> tm -> tm -> tm          (** branches bind variable 0 *)
| TmIn     : ty -> tm -> tm                (** [TmIn F t : TyMu F] *)
| TmOut    : tm -> tm
| TmMap    : ty -> tm -> list tm -> tm     (** [TmMap G v [s_0; ...; s_{k-1}]] *)
| TmNorm   : tm -> tm
| TmAdd    : tm -> tm -> tm
| TmMul    : tm -> tm -> tm
| TmIter   : ty -> ty -> tm -> tm -> tm -> tm. (** [TmIter F sigma u t b : sigma] *)

(** Custom induction principle threading [Forall P] through [TmMap] branches *)

Section TmIndFull.
  Variable P : tm -> Prop.
  Hypothesis HVar    : forall x, P (TmVar x).
  Hypothesis HAbsurd : forall s r, P r -> P (TmAbsurd s r).
  Hypothesis HUnit   : P TmUnit.
  Hypothesis HPair   : forall s t, P s -> P t -> P (TmPair s t).
  Hypothesis HFst    : forall r, P r -> P (TmFst r).
  Hypothesis HSnd    : forall r, P r -> P (TmSnd r).
  Hypothesis HInl    : forall s1 s2 s, P s -> P (TmInl s1 s2 s).
  Hypothesis HInr    : forall s1 s2 t, P t -> P (TmInr s1 s2 t).
  Hypothesis HCase   : forall r u v, P r -> P u -> P v -> P (TmCase r u v).
  Hypothesis HIn     : forall F t, P t -> P (TmIn F t).
  Hypothesis HOut    : forall u, P u -> P (TmOut u).
  Hypothesis HMap    : forall G v bs, P v -> Forall P bs -> P (TmMap G v bs).
  Hypothesis HNorm   : forall t, P t -> P (TmNorm t).
  Hypothesis HAdd    : forall m n, P m -> P n -> P (TmAdd m n).
  Hypothesis HMul    : forall m n, P m -> P n -> P (TmMul m n).
  Hypothesis HIter   : forall F s u t b, P u -> P t -> P b -> P (TmIter F s u t b).

  Fixpoint tm_ind_full (t : tm) : P t :=
    let fix list_ind (bs : list tm) : Forall P bs :=
      match bs with
      | [] => Forall_nil P
      | b :: bs' => Forall_cons b (tm_ind_full b) (list_ind bs')
      end
    in
    match t with
    | TmVar x => HVar x
    | TmAbsurd s r => HAbsurd s r (tm_ind_full r)
    | TmUnit => HUnit
    | TmPair s1 t1 => HPair s1 t1 (tm_ind_full s1) (tm_ind_full t1)
    | TmFst r => HFst r (tm_ind_full r)
    | TmSnd r => HSnd r (tm_ind_full r)
    | TmInl s1 s2 s1' => HInl s1 s2 s1' (tm_ind_full s1')
    | TmInr s1 s2 t1' => HInr s1 s2 t1' (tm_ind_full t1')
    | TmCase r u v => HCase r u v (tm_ind_full r) (tm_ind_full u) (tm_ind_full v)
    | TmIn F t1 => HIn F t1 (tm_ind_full t1)
    | TmOut u => HOut u (tm_ind_full u)
    | TmMap G v bs => HMap G v bs (tm_ind_full v) (list_ind bs)
    | TmNorm t1 => HNorm t1 (tm_ind_full t1)
    | TmAdd m n => HAdd m n (tm_ind_full m) (tm_ind_full n)
    | TmMul m n => HMul m n (tm_ind_full m) (tm_ind_full n)
    | TmIter F s u t1 b => HIter F s u t1 b (tm_ind_full u) (tm_ind_full t1) (tm_ind_full b)
    end.
End TmIndFull.

(** ** Canonical Term Abbreviations (Section 2.2) *)

Definition FN1 : ty := TySum TyOne (TyVar 0).

Definition TmZeroN1 : tm :=
  TmIn FN1 (TmInl TyOne TyN1 TmUnit).

Definition TmSucc (n : tm) : tm :=
  TmIn FN1 (TmInr TyOne TyN1 n).

Fixpoint TmNat (k : nat) : tm :=
  match k with
  | 0 => TmZeroN1
  | S k' => TmSucc (TmNat k')
  end.

Definition TmFF : tm := TmInl TyOne TyOne TmUnit.
Definition TmTT : tm := TmInr TyOne TyOne TmUnit.

Definition FList (tau : ty) : ty :=
  TySum TyOne (TyProd (ty_shift tau) (TyVar 0)).

Definition TmNil (tau : ty) : tm :=
  TmIn (FList tau) (TmInl TyOne (TyProd tau (TyList tau)) TmUnit).

Definition TmCons (tau : ty) (hd tl : tm) : tm :=
  TmIn (FList tau) (TmInr TyOne (TyProd tau (TyList tau)) (TmPair hd tl)).

(** ** Parallel Term Renaming and Substitution *)

Fixpoint tm_ren (xi : nat -> nat) (t : tm) : tm :=
  match t with
  | TmVar x => TmVar (xi x)
  | TmAbsurd s r => TmAbsurd s (tm_ren xi r)
  | TmUnit => TmUnit
  | TmPair s1 t1 => TmPair (tm_ren xi s1) (tm_ren xi t1)
  | TmFst r => TmFst (tm_ren xi r)
  | TmSnd r => TmSnd (tm_ren xi r)
  | TmInl s1 s2 s0 => TmInl s1 s2 (tm_ren xi s0)
  | TmInr s1 s2 t0 => TmInr s1 s2 (tm_ren xi t0)
  | TmCase r u v =>
      TmCase (tm_ren xi r) (tm_ren (up_ren xi) u) (tm_ren (up_ren xi) v)
  | TmIn F t0 => TmIn F (tm_ren xi t0)
  | TmOut u => TmOut (tm_ren xi u)
  | TmMap G v bs =>
      TmMap G (tm_ren xi v) (map (tm_ren (up_ren xi)) bs)
  | TmNorm t0 => TmNorm (tm_ren xi t0)
  | TmAdd m n => TmAdd (tm_ren xi m) (tm_ren xi n)
  | TmMul m n => TmMul (tm_ren xi m) (tm_ren xi n)
  | TmIter F s u t0 b =>
      TmIter F s (tm_ren xi u) (tm_ren (up_ren xi) t0) (tm_ren xi b)
  end.

Definition up_tm (sigma : nat -> tm) : nat -> tm :=
  scons (TmVar 0) (fun i => tm_ren S (sigma i)).

Fixpoint tm_subst (sigma : nat -> tm) (t : tm) : tm :=
  match t with
  | TmVar x => sigma x
  | TmAbsurd s r => TmAbsurd s (tm_subst sigma r)
  | TmUnit => TmUnit
  | TmPair s1 t1 => TmPair (tm_subst sigma s1) (tm_subst sigma t1)
  | TmFst r => TmFst (tm_subst sigma r)
  | TmSnd r => TmSnd (tm_subst sigma r)
  | TmInl s1 s2 s0 => TmInl s1 s2 (tm_subst sigma s0)
  | TmInr s1 s2 t0 => TmInr s1 s2 (tm_subst sigma t0)
  | TmCase r u v =>
      TmCase (tm_subst sigma r) (tm_subst (up_tm sigma) u) (tm_subst (up_tm sigma) v)
  | TmIn F t0 => TmIn F (tm_subst sigma t0)
  | TmOut u => TmOut (tm_subst sigma u)
  | TmMap G v bs =>
      TmMap G (tm_subst sigma v) (map (tm_subst (up_tm sigma)) bs)
  | TmNorm t0 => TmNorm (tm_subst sigma t0)
  | TmAdd m n => TmAdd (tm_subst sigma m) (tm_subst sigma n)
  | TmMul m n => TmMul (tm_subst sigma m) (tm_subst sigma n)
  | TmIter F s u t0 b =>
      TmIter F s (tm_subst sigma u) (tm_subst (up_tm sigma) t0) (tm_subst sigma b)
  end.

Definition tm_shift (t : tm) : tm := tm_ren S t.

Definition tm_subst0 (arg body : tm) : tm :=
  tm_subst (scons arg TmVar) body.

(** *** Term Substitution Algebra *)

Lemma map_ext_Forall : forall {A B : Type} (f g : A -> B) (xs : list A),
  Forall (fun x => f x = g x) xs ->
  map f xs = map g xs.
Proof.
  intros A B f g xs H. induction H; simpl; congruence.
Qed.

Lemma tm_ren_ext : forall t xi1 xi2,
  (forall i, xi1 i = xi2 i) ->
  tm_ren xi1 t = tm_ren xi2 t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H1), (H0 xi1 xi2 H1); reflexivity.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - f_equal; [apply H; exact H2 | |];
      [ apply H0; intros [|i]; simpl; auto
      | apply H1; intros [|i]; simpl; auto ].
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - f_equal; [apply H; exact H1 |].
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; apply Hb. intros [|i]; simpl; auto.
  - rewrite (H xi1 xi2 H0); reflexivity.
  - rewrite (H xi1 xi2 H1), (H0 xi1 xi2 H1); reflexivity.
  - rewrite (H xi1 xi2 H1), (H0 xi1 xi2 H1); reflexivity.
  - f_equal; [apply H; exact H2 | | apply H1; exact H2].
    apply H0. intros [|i]; simpl; auto.
Qed.

Lemma tm_ren_id : forall t, tm_ren (fun i => i) t = t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; try congruence.
  - f_equal; [exact H | |];
      [ transitivity (tm_ren (fun i => i) u);
          [apply tm_ren_ext; intros [|i]; reflexivity | exact H0]
      | transitivity (tm_ren (fun i => i) v);
          [apply tm_ren_ext; intros [|i]; reflexivity | exact H1] ].
  - f_equal; [exact H |].
    induction H0; simpl; [reflexivity |].
    f_equal; [| exact IHForall].
    transitivity (tm_ren (fun i => i) x);
      [apply tm_ren_ext; intros [|i]; reflexivity | exact H0].
  - f_equal; [exact H | | exact H1].
    transitivity (tm_ren (fun i => i) t0);
      [apply tm_ren_ext; intros [|i]; reflexivity | exact H0].
Qed.

Lemma tm_ren_comp : forall t xi1 xi2,
  tm_ren xi2 (tm_ren xi1 t) = tm_ren (fun i => xi2 (xi1 i)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0, H1. f_equal; auto; apply tm_ren_ext; intros [|i]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, map_map. f_equal.
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; simpl in Hb. rewrite Hb.
    apply tm_ren_ext; intros [|i]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0, H1. f_equal; auto; apply tm_ren_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_subst_ext : forall t sigma1 sigma2,
  (forall i, sigma1 i = sigma2 i) ->
  tm_subst sigma1 t = tm_subst sigma2 t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H1), (H0 sigma1 sigma2 H1); reflexivity.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - f_equal; [apply H; exact H2 | |];
      [ apply H0; intros [|i]; simpl; [reflexivity | rewrite H2; reflexivity]
      | apply H1; intros [|i]; simpl; [reflexivity | rewrite H2; reflexivity] ].
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - f_equal; [apply H; exact H1 |].
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; apply Hb. intros [|i]; simpl; [reflexivity | rewrite H1; reflexivity].
  - rewrite (H sigma1 sigma2 H0); reflexivity.
  - rewrite (H sigma1 sigma2 H1), (H0 sigma1 sigma2 H1); reflexivity.
  - rewrite (H sigma1 sigma2 H1), (H0 sigma1 sigma2 H1); reflexivity.
  - f_equal; [apply H; exact H2 | | apply H1; exact H2].
    apply H0. intros [|i]; simpl; [reflexivity | rewrite H2; reflexivity].
Qed.

Lemma tm_subst_id : forall t, tm_subst TmVar t = t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; try congruence.
  - f_equal; [exact H | |];
      [ transitivity (tm_subst TmVar u);
          [apply tm_subst_ext; intros [|i]; reflexivity | exact H0]
      | transitivity (tm_subst TmVar v);
          [apply tm_subst_ext; intros [|i]; reflexivity | exact H1] ].
  - f_equal; [exact H |].
    induction H0; simpl; [reflexivity |].
    f_equal; [| exact IHForall].
    transitivity (tm_subst TmVar x);
      [apply tm_subst_ext; intros [|i]; reflexivity | exact H0].
  - f_equal; [exact H | | exact H1].
    transitivity (tm_subst TmVar t0);
      [apply tm_subst_ext; intros [|i]; reflexivity | exact H0].
Qed.

Lemma tm_ren_subst : forall t sigma xi,
  tm_ren xi (tm_subst sigma t) = tm_subst (fun i => tm_ren xi (sigma i)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0, H1. f_equal; auto;
      (apply tm_subst_ext; intros [|i]; simpl; [reflexivity | rewrite !tm_ren_comp; reflexivity]).
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, map_map. f_equal.
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; simpl in Hb. rewrite Hb.
    apply tm_subst_ext; intros [|i]; simpl; [reflexivity | rewrite !tm_ren_comp; reflexivity].
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0, H1. f_equal; auto;
      (apply tm_subst_ext; intros [|i]; simpl; [reflexivity | rewrite !tm_ren_comp; reflexivity]).
Qed.

Lemma tm_subst_ren : forall t xi sigma,
  tm_subst sigma (tm_ren xi t) = tm_subst (fun i => sigma (xi i)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0, H1. f_equal; auto; apply tm_subst_ext; intros [|i]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, map_map. f_equal.
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; simpl in Hb. rewrite Hb.
    apply tm_subst_ext; intros [|i]; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0, H1. f_equal; auto; apply tm_subst_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_subst_comp : forall t sigma1 sigma2,
  tm_subst sigma2 (tm_subst sigma1 t) =
  tm_subst (fun i => tm_subst sigma2 (sigma1 i)) t.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl; auto.
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, H0, H1. f_equal; auto;
      (apply tm_subst_ext; intros [|i]; simpl; [reflexivity | rewrite tm_ren_subst, tm_subst_ren; reflexivity]).
  - rewrite H; reflexivity.
  - rewrite H; reflexivity.
  - rewrite H, map_map. f_equal.
    apply map_ext_Forall. eapply Forall_impl; [| exact H0].
    intros b Hb; simpl in Hb. rewrite Hb.
    apply tm_subst_ext; intros [|i]; simpl;
      [reflexivity | rewrite tm_ren_subst, tm_subst_ren; reflexivity].
  - rewrite H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0, H1. f_equal; auto;
      (apply tm_subst_ext; intros [|i]; simpl; [reflexivity | rewrite tm_ren_subst, tm_subst_ren; reflexivity]).
Qed.

Lemma tm_subst0_shift : forall arg t,
  tm_subst0 arg (tm_shift t) = t.
Proof.
  intros arg t. unfold tm_subst0, tm_shift.
  rewrite tm_subst_ren; simpl. apply tm_subst_id.
Qed.

(** ** First-Order Term Typing Judgment (Definition 2.6, Figure 1) *)

Inductive has_type : ctx -> tm -> ty -> Prop :=
| T_Var : forall G x s,
    wf_ctx G = true ->
    nth_error G x = Some s ->
    has_type G (TmVar x) s
| T_Absurd : forall G s r,
    is_closed s = true ->
    has_type G r TyZero ->
    has_type G (TmAbsurd s r) s
| T_Unit : forall G,
    wf_ctx G = true ->
    has_type G TmUnit TyOne
| T_Pair : forall G s t sigma tau,
    has_type G s sigma ->
    has_type G t tau ->
    has_type G (TmPair s t) (TyProd sigma tau)
| T_Fst : forall G r sigma tau,
    has_type G r (TyProd sigma tau) ->
    has_type G (TmFst r) sigma
| T_Snd : forall G r sigma tau,
    has_type G r (TyProd sigma tau) ->
    has_type G (TmSnd r) tau
| T_Inl : forall G sigma tau s,
    is_closed tau = true ->
    has_type G s sigma ->
    has_type G (TmInl sigma tau s) (TySum sigma tau)
| T_Inr : forall G sigma tau t,
    is_closed sigma = true ->
    has_type G t tau ->
    has_type G (TmInr sigma tau t) (TySum sigma tau)
| T_Case : forall G r u v sigma tau rho,
    has_type G r (TySum sigma tau) ->
    has_type (sigma :: G) u rho ->
    has_type (tau :: G) v rho ->
    has_type G (TmCase r u v) rho
| T_In : forall G F t,
    is_closed (TyMu F) = true ->
    has_type G t (unfold_mu F) ->
    has_type G (TmIn F t) (TyMu F)
| T_Out : forall G F u,
    has_type G u (TyMu F) ->
    has_type G (TmOut u) (unfold_mu F)
| T_Map : forall G F alphas betas v bs,
    wf_ctx G = true ->
    wf_ty (length alphas) F = true ->
    forallb is_closed alphas = true ->
    forallb is_closed betas = true ->
    length alphas = length betas ->
    has_type G v (ty_inst alphas F) ->
    has_type_branches G alphas betas bs ->
    has_type G (TmMap F v bs) (ty_inst betas F)
| T_Norm : forall G t sigma,
    has_type G t sigma ->
    has_type G (TmNorm t) TyN1
| T_Add : forall G m n,
    has_type G m TyN1 ->
    has_type G n TyN1 ->
    has_type G (TmAdd m n) TyN1
| T_Mul : forall G m n,
    has_type G m TyN1 ->
    has_type G n TyN1 ->
    has_type G (TmMul m n) TyN1
| T_Iter : forall G F sigma tau u t b,
    is_closed sigma = true ->
    has_type G u (TyMu F) ->
    has_type (ty_subst0 sigma F :: G) t sigma ->
    has_type G b tau ->
    has_type G (TmIter F sigma u t b) sigma

with has_type_branches : ctx -> list ty -> list ty -> list tm -> Prop :=
| TB_Nil : forall G,
    has_type_branches G [] [] []
| TB_Cons : forall G a b s alphas betas bs,
    has_type (a :: G) s b ->
    has_type_branches G alphas betas bs ->
    has_type_branches G (a :: alphas) (b :: betas) (s :: bs).

Scheme has_type_mut := Induction for has_type Sort Prop
  with has_type_branches_mut := Induction for has_type_branches Sort Prop.
Combined Scheme has_type_comb from has_type_mut, has_type_branches_mut.

Lemma has_type_wf_ctx : forall G t s,
  has_type G t s ->
  wf_ctx G = true.
Proof.
  intros G t s H. induction H; auto.
Qed.

Lemma has_type_closed : forall G t s,
  has_type G t s ->
  is_closed s = true.
Proof.
  intros G t s H. induction H; try reflexivity; auto.
  - eapply wf_ctx_nth; eauto.
  - unfold is_closed in *; simpl. rewrite IHhas_type1, IHhas_type2; reflexivity.
  - unfold is_closed in *; simpl in *.
    apply andb_true_iff in IHhas_type as [H1 _]; exact H1.
  - unfold is_closed in *; simpl in *.
    apply andb_true_iff in IHhas_type as [_ H2]; exact H2.
  - unfold is_closed in *; simpl. rewrite IHhas_type, H; reflexivity.
  - unfold is_closed in *; simpl. rewrite H, IHhas_type; reflexivity.
  - apply is_closed_unfold_mu; exact IHhas_type.
  - apply is_closed_inst; [rewrite <- H3; exact H0 | exact H2].
Qed.

(** *** Typing Preservation under Renaming and Substitution *)

Lemma has_type_ren_mut :
  (forall G1 t s,
    has_type G1 t s ->
    forall G2 xi,
      wf_ctx G2 = true ->
      (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
      has_type G2 (tm_ren xi t) s) /\
  (forall G1 alphas betas bs,
    has_type_branches G1 alphas betas bs ->
    forall G2 xi,
      wf_ctx G2 = true ->
      forallb is_closed alphas = true ->
      (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
      has_type_branches G2 alphas betas (map (tm_ren (up_ren xi)) bs)).
Proof.
  apply has_type_comb.
  - intros G x s _ Hnth G2 xi Hwf2 Hxi; simpl.
    apply T_Var; [exact Hwf2 | apply Hxi; exact Hnth].
  - intros G s r Hcs _ IHr G2 xi Hwf2 Hxi; simpl.
    apply T_Absurd; [exact Hcs | apply IHr; auto].
  - intros G _ G2 xi Hwf2 _; simpl.
    apply T_Unit; exact Hwf2.
  - intros G s t sigma tau _ IHs _ IHt G2 xi Hwf2 Hxi; simpl.
    apply T_Pair; [apply IHs | apply IHt]; auto.
  - intros G r sigma tau _ IHr G2 xi Hwf2 Hxi; simpl.
    eapply T_Fst; apply IHr; auto.
  - intros G r sigma tau _ IHr G2 xi Hwf2 Hxi; simpl.
    eapply T_Snd; apply IHr; auto.
  - intros G sigma tau s Hctau _ IHs G2 xi Hwf2 Hxi; simpl.
    apply T_Inl; [exact Hctau | apply IHs; auto].
  - intros G sigma tau t Hcsig _ IHt G2 xi Hwf2 Hxi; simpl.
    apply T_Inr; [exact Hcsig | apply IHt; auto].
  - intros G r u v sigma tau rho Hr IHr _ IHu _ IHv G2 xi Hwf2 Hxi; simpl.
    pose proof (has_type_closed _ _ _ Hr) as Hcsum.
    unfold is_closed in Hcsum; simpl in Hcsum.
    apply andb_true_iff in Hcsum as [Hsig Htau].
    eapply T_Case; [apply IHr; auto | |].
    + apply IHu; [unfold wf_ctx in *; simpl; unfold is_closed in *; rewrite Hsig, Hwf2; reflexivity |].
      intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
    + apply IHv; [unfold wf_ctx in *; simpl; unfold is_closed in *; rewrite Htau, Hwf2; reflexivity |].
      intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
  - intros G F t HcMu _ IHt G2 xi Hwf2 Hxi; simpl.
    apply T_In; [exact HcMu | apply IHt; auto].
  - intros G F u _ IHu G2 xi Hwf2 Hxi; simpl.
    apply T_Out; apply IHu; auto.
  - intros G F alphas betas v bs _ HwfF Hcalp Hcbet Hlen _ IHv _ IHbs G2 xi Hwf2 Hxi; simpl.
    eapply T_Map; eauto.
  - intros G t sigma _ IHt G2 xi Hwf2 Hxi; simpl.
    eapply T_Norm; apply IHt; auto.
  - intros G m n _ IHm _ IHn G2 xi Hwf2 Hxi; simpl.
    apply T_Add; [apply IHm | apply IHn]; auto.
  - intros G m n _ IHm _ IHn G2 xi Hwf2 Hxi; simpl.
    apply T_Mul; [apply IHm | apply IHn]; auto.
  - intros G F sigma tau u t b Hcsig Hu IHu _ IHt _ IHb G2 xi Hwf2 Hxi; simpl.
    pose proof (has_type_closed _ _ _ Hu) as HcMu.
    assert (HFsig : is_closed (ty_subst0 sigma F) = true)
      by (apply is_closed_subst0; [exact Hcsig | exact HcMu]).
    eapply T_Iter; [exact Hcsig | apply IHu; auto | | apply IHb; auto].
    apply IHt; [unfold wf_ctx in *; simpl; rewrite HFsig, Hwf2; reflexivity |].
    intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
  - intros G G2 xi _ _ _; simpl; apply TB_Nil.
  - intros G a b s alphas betas bs _ IHs _ IHbs G2 xi Hwf2 Hcalp Hxi; simpl in *.
    apply andb_true_iff in Hcalp as [Ha Halphas].
    apply TB_Cons.
    + apply IHs; [unfold wf_ctx in *; simpl; rewrite Ha, Hwf2; reflexivity |].
      intros [|x] a0 Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
    + apply IHbs; auto.
Qed.

Lemma has_type_ren : forall G1 G2 xi t s,
  has_type G1 t s ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
  has_type G2 (tm_ren xi t) s.
Proof.
  intros G1 G2 xi t s Ht Hwf Hxi.
  eapply (proj1 has_type_ren_mut); eauto.
Qed.

Lemma has_type_weaken : forall G a t s,
  is_closed a = true ->
  has_type G t s ->
  has_type (a :: G) (tm_shift t) s.
Proof.
  intros G a t s Ha Ht.
  pose proof (has_type_wf_ctx _ _ _ Ht) as Hwf.
  apply (has_type_ren G (a :: G) S t s Ht).
  - unfold wf_ctx in *; simpl; rewrite Ha, Hwf; reflexivity.
  - intros x a0 Hnth; simpl; exact Hnth.
Qed.

Lemma has_type_subst_mut :
  (forall G1 t s,
    has_type G1 t s ->
    forall G2 sub,
      wf_ctx G2 = true ->
      (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
      has_type G2 (tm_subst sub t) s) /\
  (forall G1 alphas betas bs,
    has_type_branches G1 alphas betas bs ->
    forall G2 sub,
      wf_ctx G2 = true ->
      forallb is_closed alphas = true ->
      (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
      has_type_branches G2 alphas betas (map (tm_subst (up_tm sub)) bs)).
Proof.
  apply has_type_comb.
  - intros G x s _ Hnth G2 sub _ Hsub; simpl.
    apply Hsub; exact Hnth.
  - intros G s r Hcs _ IHr G2 sub Hwf2 Hsub; simpl.
    apply T_Absurd; [exact Hcs | apply IHr; auto].
  - intros G _ G2 sub Hwf2 _; simpl.
    apply T_Unit; exact Hwf2.
  - intros G s t sigma tau _ IHs _ IHt G2 sub Hwf2 Hsub; simpl.
    apply T_Pair; [apply IHs | apply IHt]; auto.
  - intros G r sigma tau _ IHr G2 sub Hwf2 Hsub; simpl.
    eapply T_Fst; apply IHr; auto.
  - intros G r sigma tau _ IHr G2 sub Hwf2 Hsub; simpl.
    eapply T_Snd; apply IHr; auto.
  - intros G sigma tau s Hctau _ IHs G2 sub Hwf2 Hsub; simpl.
    apply T_Inl; [exact Hctau | apply IHs; auto].
  - intros G sigma tau t Hcsig _ IHt G2 sub Hwf2 Hsub; simpl.
    apply T_Inr; [exact Hcsig | apply IHt; auto].
  - intros G r u v sigma tau rho Hr IHr _ IHu _ IHv G2 sub Hwf2 Hsub; simpl.
    pose proof (has_type_closed _ _ _ Hr) as Hcsum.
    unfold is_closed in Hcsum; simpl in Hcsum.
    apply andb_true_iff in Hcsum as [Hsig Htau].
    eapply T_Case; [apply IHr; auto | |].
    + assert (Hwf_s : wf_ctx (sigma :: G2) = true)
        by (unfold wf_ctx in *; simpl; unfold is_closed in *; rewrite Hsig, Hwf2; reflexivity).
      apply IHu; [exact Hwf_s |].
      intros [|x] a Hnth; simpl in *.
      * inversion Hnth; subst. apply T_Var; [exact Hwf_s | reflexivity].
      * apply has_type_weaken; [exact Hsig | apply Hsub; exact Hnth].
    + assert (Hwf_t : wf_ctx (tau :: G2) = true)
        by (unfold wf_ctx in *; simpl; unfold is_closed in *; rewrite Htau, Hwf2; reflexivity).
      apply IHv; [exact Hwf_t |].
      intros [|x] a Hnth; simpl in *.
      * inversion Hnth; subst. apply T_Var; [exact Hwf_t | reflexivity].
      * apply has_type_weaken; [exact Htau | apply Hsub; exact Hnth].
  - intros G F t HcMu _ IHt G2 sub Hwf2 Hsub; simpl.
    apply T_In; [exact HcMu | apply IHt; auto].
  - intros G F u _ IHu G2 sub Hwf2 Hsub; simpl.
    apply T_Out; apply IHu; auto.
  - intros G F alphas betas v bs _ HwfF Hcalp Hcbet Hlen _ IHv _ IHbs G2 sub Hwf2 Hsub; simpl.
    eapply T_Map; eauto.
  - intros G t sigma _ IHt G2 sub Hwf2 Hsub; simpl.
    eapply T_Norm; apply IHt; auto.
  - intros G m n _ IHm _ IHn G2 sub Hwf2 Hsub; simpl.
    apply T_Add; [apply IHm | apply IHn]; auto.
  - intros G m n _ IHm _ IHn G2 sub Hwf2 Hsub; simpl.
    apply T_Mul; [apply IHm | apply IHn]; auto.
  - intros G F sigma tau u t b Hcsig Hu IHu _ IHt _ IHb G2 sub Hwf2 Hsub; simpl.
    pose proof (has_type_closed _ _ _ Hu) as HcMu.
    assert (HFsig : is_closed (ty_subst0 sigma F) = true)
      by (apply is_closed_subst0; [exact Hcsig | exact HcMu]).
    assert (Hwf_z : wf_ctx (ty_subst0 sigma F :: G2) = true)
      by (unfold wf_ctx in *; simpl; rewrite HFsig, Hwf2; reflexivity).
    eapply T_Iter; [exact Hcsig | apply IHu; auto | | apply IHb; auto].
    apply IHt; [exact Hwf_z |].
    intros [|x] a Hnth; simpl in *.
    + inversion Hnth; subst. apply T_Var; [exact Hwf_z | reflexivity].
    + apply has_type_weaken; [exact HFsig | apply Hsub; exact Hnth].
  - intros G G2 sub _ _ _; simpl; apply TB_Nil.
  - intros G a b s alphas betas bs _ IHs _ IHbs G2 sub Hwf2 Hcalp Hsub; simpl in *.
    apply andb_true_iff in Hcalp as [Ha Halphas].
    assert (Hwf_a : wf_ctx (a :: G2) = true)
      by (unfold wf_ctx in *; simpl; rewrite Ha, Hwf2; reflexivity).
    apply TB_Cons.
    + apply IHs; [exact Hwf_a |].
      intros [|x] a0 Hnth; simpl in *.
      * inversion Hnth; subst. apply T_Var; [exact Hwf_a | reflexivity].
      * apply has_type_weaken; [exact Ha | apply Hsub; exact Hnth].
    + apply IHbs; auto.
Qed.

Lemma has_type_subst : forall G1 G2 sigma t s,
  has_type G1 t s ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (sigma x) a) ->
  has_type G2 (tm_subst sigma t) s.
Proof.
  intros G1 G2 sigma t s Ht Hwf Hsig.
  eapply (proj1 has_type_subst_mut); eauto.
Qed.

Lemma has_type_subst0 : forall G a arg body s,
  has_type (a :: G) body s ->
  has_type G arg a ->
  has_type G (tm_subst0 arg body) s.
Proof.
  intros G a arg body s Hbody Harg.
  pose proof (has_type_wf_ctx _ _ _ Harg) as Hwf.
  apply (has_type_subst (a :: G) G (scons arg TmVar) body s Hbody Hwf).
  intros [|x] a0 Hnth; simpl in *.
  - inversion Hnth; subst; exact Harg.
  - apply T_Var; [exact Hwf | exact Hnth].
Qed.

(** ** Constructive Synthesis for Sort Inhabitation (Lemma 2.4(b)-(c)) *)

(** Pure constructor-term predicate (built solely from [bullet, inl, inr, <,>, in]) *)
Fixpoint is_constructor_tm (t : tm) : bool :=
  match t with
  | TmUnit => true
  | TmPair s1 t1 => is_constructor_tm s1 && is_constructor_tm t1
  | TmInl _ _ s0 => is_constructor_tm s0
  | TmInr _ _ t0 => is_constructor_tm t0
  | TmIn _ t0 => is_constructor_tm t0
  | _ => false
  end.

Fixpoint def_tm_open (sigma : nat -> ty) (w : nat -> tm) (env : nat -> bool) (s : ty) : tm :=
  match s with
  | TyZero => TmUnit
  | TyOne => TmUnit
  | TyVar i => w i
  | TySum s1 s2 =>
      if inhab_ty env s1
      then TmInl (ty_subst sigma s1) (ty_subst sigma s2) (def_tm_open sigma w env s1)
      else TmInr (ty_subst sigma s1) (ty_subst sigma s2) (def_tm_open sigma w env s2)
  | TyProd s1 s2 =>
      TmPair (def_tm_open sigma w env s1) (def_tm_open sigma w env s2)
  | TyMu body =>
      let F := ty_subst (up_ty sigma) body in
      TmIn F (def_tm_open (scons (TyMu F) sigma) (scons TmUnit w) (scons false env) body)
  end.

Definition def_tm (s : ty) : tm :=
  def_tm_open TyVar (fun _ => TmUnit) (fun _ => false) s.

Lemma subst0_up_ty_subst : forall arg k sigma body,
  wf_ty (S k) body = true ->
  (forall i, i < k -> is_closed (sigma i) = true) ->
  ty_subst0 arg (ty_subst (up_ty sigma) body) =
  ty_subst (scons arg sigma) body.
Proof.
  intros arg k sigma body Hwf Hclosed.
  unfold ty_subst0.
  rewrite ty_subst_comp.
  apply (ty_subst_ext_wf body (S k) _ _ Hwf).
  intros [|i] Hi; simpl; [reflexivity |].
  rewrite ty_subst_ren; simpl.
  apply ty_subst_closed; apply Hclosed; lia.
Qed.

Lemma def_tm_open_spec : forall s k G sigma w env,
  wf_ctx G = true ->
  wf_ty k s = true ->
  (forall i, i < k -> is_closed (sigma i) = true) ->
  inhab_ty env s = true ->
  (forall i, i < k -> env i = true ->
     has_type G (w i) (sigma i) /\ is_constructor_tm (w i) = true) ->
  has_type G (def_tm_open sigma w env s) (ty_subst sigma s) /\
  is_constructor_tm (def_tm_open sigma w env s) = true.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | body IH];
    intros k G sigma w env HwfG Hwfs Hsig Hinh Hw; simpl in *.
  - discriminate.
  - split; [apply T_Unit; exact HwfG | reflexivity].
  - apply Nat.ltb_lt in Hwfs. apply Hw; auto.
  - apply andb_true_iff in Hwfs as [Hwf1 Hwf2].
    assert (Hc1 : is_closed (ty_subst sigma s1) = true) by
      (unfold is_closed; apply (wf_ty_subst s1 k 0 sigma Hwf1 Hsig)).
    assert (Hc2 : is_closed (ty_subst sigma s2) = true) by
      (unfold is_closed; apply (wf_ty_subst s2 k 0 sigma Hwf2 Hsig)).
    destruct (inhab_ty env s1) eqn:E1; simpl.
    + destruct (IHs1 k G sigma w env HwfG Hwf1 Hsig E1 Hw) as [Ht1 Hc_tm1].
      split; [apply T_Inl; [exact Hc2 | exact Ht1] | exact Hc_tm1].
    + simpl in Hinh.
      destruct (IHs2 k G sigma w env HwfG Hwf2 Hsig Hinh Hw) as [Ht2 Hc_tm2].
      split; [apply T_Inr; [exact Hc1 | exact Ht2] | exact Hc_tm2].
  - apply andb_true_iff in Hwfs as [Hwf1 Hwf2].
    apply andb_true_iff in Hinh as [Hinh1 Hinh2].
    destruct (IHs1 k G sigma w env HwfG Hwf1 Hsig Hinh1 Hw) as [Ht1 Hc1].
    destruct (IHs2 k G sigma w env HwfG Hwf2 Hsig Hinh2 Hw) as [Ht2 Hc2].
    split; [apply T_Pair; [exact Ht1 | exact Ht2] | simpl; rewrite Hc1, Hc2; reflexivity].
  - set (F := ty_subst (up_ty sigma) body).
    assert (HcMu : is_closed (TyMu F) = true).
    { unfold is_closed, F; simpl.
      apply (wf_ty_subst body (S k) 1 (up_ty sigma) Hwfs).
      intros [|i] Hi; simpl; [reflexivity |].
      rewrite (ty_ren_closed (sigma i) S (Hsig i ltac:(lia))).
      apply is_closed_wf_ty; apply Hsig; lia. }
    assert (Hunf : unfold_mu F = ty_subst (scons (TyMu F) sigma) body).
    { unfold unfold_mu, F.
      apply (subst0_up_ty_subst (TyMu F) k sigma body Hwfs Hsig). }
    destruct (IH (S k) G (scons (TyMu F) sigma) (scons TmUnit w) (scons false env)
                 HwfG Hwfs) as [Ht Hctm].
    + intros [|i] Hi; simpl; [exact HcMu | apply Hsig; lia].
    + exact Hinh.
    + intros [|i] Hi Henv; simpl in *; [discriminate | apply Hw; [lia | exact Henv]].
    + split; [| simpl; exact Hctm].
      apply T_In; [exact HcMu |].
      rewrite Hunf; exact Ht.
Qed.

(** Lemma 2.4(b): Every syntactically inhabited closed sort admits a closed
    canonical constructor term [|- def_tm s : s]. *)
Theorem def_tm_typed : forall s : ty,
  is_closed s = true ->
  is_inhabited s = true ->
  has_type [] (def_tm s) s /\ is_constructor_tm (def_tm s) = true.
Proof.
  intros s Hc Hinh.
  unfold def_tm.
  pose proof (def_tm_open_spec s 0 [] TyVar (fun _ => TmUnit) (fun _ => false)
                eq_refl Hc (fun i Hi => ltac:(lia)) Hinh
                (fun i Hi => ltac:(lia))) as [Ht Hctm].
  rewrite ty_subst_id in Ht.
  split; assumption.
Qed.

(** Canonical emptiness destructor [x : s |- emp_tm s : 0] (Lemma 2.4(c)) *)

Fixpoint emp_tm_open (sigma : nat -> ty) (d : nat -> tm) (env : nat -> bool) (s : ty) : tm :=
  match s with
  | TyZero => TmVar 0
  | TyOne => TmVar 0
  | TyVar i => d i
  | TySum s1 s2 =>
      TmCase (TmVar 0)
        (emp_tm_open sigma d env s1)
        (emp_tm_open sigma d env s2)
  | TyProd s1 s2 =>
      if negb (inhab_ty env s1)
      then tm_subst0 (TmFst (TmVar 0)) (emp_tm_open sigma d env s1)
      else tm_subst0 (TmSnd (TmVar 0)) (emp_tm_open sigma d env s2)
  | TyMu body =>
      let F := ty_subst (up_ty sigma) body in
      let step := emp_tm_open (scons TyZero sigma) (scons (TmVar 0) d) (scons false env) body in
      TmIter F TyZero (TmVar 0) step TmUnit
  end.

Definition emp_tm (s : ty) : tm :=
  emp_tm_open TyVar (fun _ => TmVar 0) (fun _ => false) s.

Lemma emp_tm_open_spec : forall s k sigma d env,
  wf_ty k s = true ->
  (forall i, i < k -> is_closed (sigma i) = true) ->
  inhab_ty env s = false ->
  (forall i, i < k -> env i = false ->
     forall G, wf_ctx G = true -> has_type (sigma i :: G) (d i) TyZero) ->
  forall G,
    wf_ctx G = true ->
    has_type (ty_subst sigma s :: G) (emp_tm_open sigma d env s) TyZero.
Proof.
  induction s as [| | i | s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2 | body IH];
    intros k sigma d env Hwfs Hsig Hinh Hd G HwfG; simpl in *.
  - apply T_Var; [unfold wf_ctx in *; simpl; rewrite HwfG; reflexivity | reflexivity].
  - discriminate.
  - apply Nat.ltb_lt in Hwfs. apply Hd; auto.
  - apply andb_true_iff in Hwfs as [Hwf1 Hwf2].
    apply orb_false_iff in Hinh as [Hinh1 Hinh2].
    assert (Hc1 : is_closed (ty_subst sigma s1) = true) by
      (unfold is_closed; apply (wf_ty_subst s1 k 0 sigma Hwf1 Hsig)).
    assert (Hc2 : is_closed (ty_subst sigma s2) = true) by
      (unfold is_closed; apply (wf_ty_subst s2 k 0 sigma Hwf2 Hsig)).
    set (Gsum := TySum (ty_subst sigma s1) (ty_subst sigma s2) :: G).
    assert (HwfGsum : wf_ctx Gsum = true) by
      (unfold wf_ctx, Gsum, is_closed in *; simpl;
       rewrite Hc1, Hc2, HwfG; reflexivity).
    eapply T_Case with (sigma := ty_subst sigma s1) (tau := ty_subst sigma s2).
    + apply T_Var; [exact HwfGsum | reflexivity].
    + apply (IHs1 k sigma d env Hwf1 Hsig Hinh1 Hd Gsum HwfGsum).
    + apply (IHs2 k sigma d env Hwf2 Hsig Hinh2 Hd Gsum HwfGsum).
  - apply andb_true_iff in Hwfs as [Hwf1 Hwf2].
    assert (Hc1 : is_closed (ty_subst sigma s1) = true) by
      (unfold is_closed; apply (wf_ty_subst s1 k 0 sigma Hwf1 Hsig)).
    assert (Hc2 : is_closed (ty_subst sigma s2) = true) by
      (unfold is_closed; apply (wf_ty_subst s2 k 0 sigma Hwf2 Hsig)).
    set (Gprod := TyProd (ty_subst sigma s1) (ty_subst sigma s2) :: G).
    assert (HwfGprod : wf_ctx Gprod = true) by
      (unfold wf_ctx, Gprod, is_closed in *; simpl;
       rewrite Hc1, Hc2, HwfG; reflexivity).
    destruct (inhab_ty env s1) eqn:E1; simpl.
    + simpl in Hinh.
      eapply has_type_subst0 with (a := ty_subst sigma s2).
      * apply (IHs2 k sigma d env Hwf2 Hsig Hinh Hd Gprod HwfGprod).
      * eapply T_Snd with (sigma := ty_subst sigma s1).
        apply T_Var; [exact HwfGprod | reflexivity].
    + eapply has_type_subst0 with (a := ty_subst sigma s1).
      * apply (IHs1 k sigma d env Hwf1 Hsig E1 Hd Gprod HwfGprod).
      * eapply T_Fst with (tau := ty_subst sigma s2).
        apply T_Var; [exact HwfGprod | reflexivity].
  - set (F := ty_subst (up_ty sigma) body).
    assert (HcMu : is_closed (TyMu F) = true).
    { unfold is_closed, F; simpl.
      apply (wf_ty_subst body (S k) 1 (up_ty sigma) Hwfs).
      intros [|i] Hi; simpl; [reflexivity |].
      rewrite (ty_ren_closed (sigma i) S (Hsig i ltac:(lia))).
      apply is_closed_wf_ty; apply Hsig; lia. }
    set (Gmu := TyMu F :: G).
    assert (HwfGmu : wf_ctx Gmu = true) by
      (unfold wf_ctx, Gmu in *; simpl; rewrite HcMu, HwfG; reflexivity).
    assert (Hsub0 : ty_subst0 TyZero F = ty_subst (scons TyZero sigma) body) by
      (unfold F; apply (subst0_up_ty_subst TyZero k sigma body Hwfs Hsig)).
    eapply T_Iter with (tau := TyOne).
    + reflexivity.
    + apply T_Var; [exact HwfGmu | reflexivity].
    + rewrite Hsub0.
      apply (IH (S k) (scons TyZero sigma) (scons (TmVar 0) d) (scons false env) Hwfs).
      * intros [|i] Hi; simpl; [reflexivity | apply Hsig; lia].
      * exact Hinh.
      * intros [|i] Hi Henv G0 HwfG0; simpl in *.
        -- apply T_Var; [unfold wf_ctx in *; simpl; rewrite HwfG0; reflexivity | reflexivity].
        -- apply Hd; [lia | exact Henv | exact HwfG0].
      * exact HwfGmu.
    + apply T_Unit; exact HwfGmu.
Qed.

(** Lemma 2.4(c): Every syntactically uninhabited closed sort admits a
    canonical destructor term [x : s, G |- emp_tm s : 0]. *)
Theorem emp_tm_typed : forall (s : ty) (G : ctx),
  is_closed s = true ->
  is_inhabited s = false ->
  wf_ctx G = true ->
  has_type (s :: G) (emp_tm s) TyZero.
Proof.
  intros s G Hc Hinh HwfG.
  unfold emp_tm.
  pose proof (emp_tm_open_spec s 0 TyVar (fun _ => TmVar 0) (fun _ => false)
                Hc (fun i Hi => ltac:(lia)) Hinh
                (fun i Hi => ltac:(lia)) G HwfG) as Ht.
  rewrite ty_subst_id in Ht.
  exact Ht.
Qed.

(** ** Proposition 2.7: Unrestricted First-Order [iter] Exceeds [FP]

    Even without [map_G], [norm], [add], [mul], or arrow types [->], replacing
    [iter^b] by unrestricted first-order [UIter] defines exponential blowup
    [2^{|w|}], iterated exponential towers [2 ^^ |w|], and (with an un-nested
    step term!) complete binary trees of [2^{|w|+1} - 1] nodes. *)

Inductive utm : Type :=
| UVar    : nat -> utm
| UAbsurd : ty -> utm -> utm
| UUnit   : utm
| UPair   : utm -> utm -> utm
| UFst    : utm -> utm
| USnd    : utm -> utm
| UInl    : ty -> ty -> utm -> utm
| UInr    : ty -> ty -> utm -> utm
| UCase   : utm -> utm -> utm -> utm
| UIn     : ty -> utm -> utm
| UOut    : utm -> utm
| UIter   : ty -> ty -> utm -> utm -> utm. (** [UIter F sigma u t : sigma] *)

Inductive u_has_type : ctx -> utm -> ty -> Prop :=
| UT_Var : forall G x s,
    wf_ctx G = true ->
    nth_error G x = Some s ->
    u_has_type G (UVar x) s
| UT_Absurd : forall G s r,
    is_closed s = true ->
    u_has_type G r TyZero ->
    u_has_type G (UAbsurd s r) s
| UT_Unit : forall G,
    wf_ctx G = true ->
    u_has_type G UUnit TyOne
| UT_Pair : forall G s t sigma tau,
    u_has_type G s sigma ->
    u_has_type G t tau ->
    u_has_type G (UPair s t) (TyProd sigma tau)
| UT_Fst : forall G r sigma tau,
    u_has_type G r (TyProd sigma tau) ->
    u_has_type G (UFst r) sigma
| UT_Snd : forall G r sigma tau,
    u_has_type G r (TyProd sigma tau) ->
    u_has_type G (USnd r) tau
| UT_Inl : forall G sigma tau s,
    is_closed tau = true ->
    u_has_type G s sigma ->
    u_has_type G (UInl sigma tau s) (TySum sigma tau)
| UT_Inr : forall G sigma tau t,
    is_closed sigma = true ->
    u_has_type G t tau ->
    u_has_type G (UInr sigma tau t) (TySum sigma tau)
| UT_Case : forall G r u v sigma tau rho,
    u_has_type G r (TySum sigma tau) ->
    u_has_type (sigma :: G) u rho ->
    u_has_type (tau :: G) v rho ->
    u_has_type G (UCase r u v) rho
| UT_In : forall G F t,
    is_closed (TyMu F) = true ->
    u_has_type G t (unfold_mu F) ->
    u_has_type G (UIn F t) (TyMu F)
| UT_Out : forall G F u,
    u_has_type G u (TyMu F) ->
    u_has_type G (UOut u) (unfold_mu F)
| UT_Iter : forall G F sigma u t,
    is_closed sigma = true ->
    u_has_type G u (TyMu F) ->
    u_has_type (ty_subst0 sigma F :: G) t sigma ->
    u_has_type G (UIter F sigma u t) sigma.

Fixpoint has_no_uiter (t : utm) : bool :=
  match t with
  | UVar _ | UUnit => true
  | UAbsurd _ r | UFst r | USnd r | UInl _ _ r | UInr _ _ r | UIn _ r | UOut r =>
      has_no_uiter r
  | UPair s1 t1 => has_no_uiter s1 && has_no_uiter t1
  | UCase r u v => has_no_uiter r && has_no_uiter u && has_no_uiter v
  | UIter _ _ _ _ => false
  end.

(** Semantics of unrestricted terms over finite constructor values *)

Inductive uval : Type :=
| UVUnit : uval
| UVInl  : uval -> uval
| UVInr  : uval -> uval
| UVPair : uval -> uval -> uval
| UVFold : uval -> uval.

Fixpoint uval_depth (v : uval) : nat :=
  match v with
  | UVUnit => 0
  | UVInl u => S (uval_depth u)
  | UVInr u => S (uval_depth u)
  | UVPair u1 u2 => S (Nat.max (uval_depth u1) (uval_depth u2))
  | UVFold u => S (uval_depth u)
  end.

Definition unfold_open_mu (H : ty) : ty :=
  ty_subst (scons (TyMu H) TyVar) H.

Fixpoint eval_umap (fs : nat -> uval -> uval) (v : uval) (G : ty) {struct v} : uval :=
  match G with
  | TyVar i => fs i v
  | TyZero | TyOne => UVUnit
  | TySum G1 G2 =>
      match v with
      | UVInl u => UVInl (eval_umap fs u G1)
      | UVInr u => UVInr (eval_umap fs u G2)
      | _ => UVUnit
      end
  | TyProd G1 G2 =>
      match v with
      | UVPair u1 u2 => UVPair (eval_umap fs u1 G1) (eval_umap fs u2 G2)
      | _ => UVUnit
      end
  | TyMu H =>
      match v with
      | UVFold w => UVFold (eval_umap fs w (unfold_open_mu H))
      | _ => UVUnit
      end
  end.

Fixpoint eval_uiter_fuel (fuel : nat) (F : ty) (step : uval -> uval) (u : uval) : uval :=
  match fuel, u with
  | S fuel', UVFold v =>
      step (eval_umap (scons (eval_uiter_fuel fuel' F step) (fun _ x => x)) v F)
  | _, _ => UVUnit
  end.

Definition eval_uiter (F : ty) (step : uval -> uval) (u : uval) : uval :=
  eval_uiter_fuel (uval_depth u) F step u.

Fixpoint eval_utm (eta : nat -> uval) (t : utm) : uval :=
  match t with
  | UVar x => eta x
  | UAbsurd _ _ => UVUnit
  | UUnit => UVUnit
  | UPair s1 t1 => UVPair (eval_utm eta s1) (eval_utm eta t1)
  | UFst r => match eval_utm eta r with UVPair a _ => a | _ => UVUnit end
  | USnd r => match eval_utm eta r with UVPair _ b => b | _ => UVUnit end
  | UInl _ _ s0 => UVInl (eval_utm eta s0)
  | UInr _ _ t0 => UVInr (eval_utm eta t0)
  | UCase r u v =>
      match eval_utm eta r with
      | UVInl a => eval_utm (scons a eta) u
      | UVInr b => eval_utm (scons b eta) v
      | _ => UVUnit
      end
  | UIn _ t0 => UVFold (eval_utm eta t0)
  | UOut u => match eval_utm eta u with UVFold w => w | _ => UVUnit end
  | UIter F _ u t0 =>
      eval_uiter F (fun z => eval_utm (scons z eta) t0) (eval_utm eta u)
  end.

Lemma eval_umap_ext_depth : forall v G fs1 fs2,
  (forall i w, uval_depth w <= uval_depth v -> fs1 i w = fs2 i w) ->
  eval_umap fs1 v G = eval_umap fs2 v G.
Proof.
  induction v; intros G fs1 fs2 Hext; destruct G; simpl; auto;
    try (apply Hext; lia).
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; [apply IHv1 | apply IHv2]; intros i w Hw; apply Hext; simpl; lia.
  - f_equal; apply IHv; intros i w Hw; apply Hext; simpl; lia.
Qed.

Lemma eval_uiter_fuel_irrel : forall n u fuel1 fuel2 F step,
  uval_depth u <= n ->
  uval_depth u <= fuel1 ->
  uval_depth u <= fuel2 ->
  eval_uiter_fuel fuel1 F step u = eval_uiter_fuel fuel2 F step u.
Proof.
  induction n as [|n IH]; intros u [|f1] [|f2] F step Hn H1 H2;
    destruct u; simpl in *; try lia; auto.
  f_equal. apply eval_umap_ext_depth.
  intros [|i] w Hw; simpl; [| reflexivity].
  apply IH; lia.
Qed.

Lemma eval_uiter_unfold : forall F step v,
  eval_uiter F step (UVFold v) =
  step (eval_umap (scons (eval_uiter F step) (fun _ x => x)) v F).
Proof.
  intros F step v. unfold eval_uiter at 1; simpl.
  f_equal. apply eval_umap_ext_depth.
  intros [|i] w Hw; simpl; [| reflexivity].
  unfold eval_uiter. apply (eval_uiter_fuel_irrel (uval_depth v)); lia.
Qed.

Arguments eval_uiter : simpl never.

(** Binary words in [uval] and pure binary trees in [uval] *)

Definition uv_bool (b : bool) : uval :=
  if b then UVInr UVUnit else UVInl UVUnit.

Fixpoint encode_uword (bs : list bool) : uval :=
  match bs with
  | [] => UVFold (UVInl UVUnit)
  | b :: bs' => UVFold (UVInr (UVPair (uv_bool b) (encode_uword bs')))
  end.

Fixpoint uword_len (v : uval) : nat :=
  match v with
  | UVFold (UVInr (UVPair _ rest)) => S (uword_len rest)
  | _ => 0
  end.

Lemma encode_uword_len : forall bs, uword_len (encode_uword bs) = length bs.
Proof.
  induction bs; simpl; auto.
Qed.

(** Helpers for [utm] on [TyW2] *)
Definition FW2 : ty := FList TyTwo.
Definition UW2Nil : utm := UIn FW2 (UInl TyOne (TyProd TyTwo TyW2) UUnit).
Definition UW2Cons (d w : utm) : utm :=
  UIn FW2 (UInr TyOne (TyProd TyTwo TyW2) (UPair d w)).
Definition UFF : utm := UInl TyOne TyOne UUnit.

(** [u_app_tm u v]: concatenation of [u] and [v] in any context *)
Definition u_app_tm (u v : utm) : utm :=
  let fix shift2 (t : utm) : utm :=
    match t with
    | UVar x => UVar (S (S x))
    | UAbsurd s r => UAbsurd s (shift2 r)
    | UUnit => UUnit
    | UPair a b => UPair (shift2 a) (shift2 b)
    | UFst r => UFst (shift2 r)
    | USnd r => USnd (shift2 r)
    | UInl s1 s2 a => UInl s1 s2 (shift2 a)
    | UInr s1 s2 b => UInr s1 s2 (shift2 b)
    | UCase r a b => UCase (shift2 r) a b
    | UIn F a => UIn F (shift2 a)
    | UOut a => UOut (shift2 a)
    | UIter F s a b => UIter F s (shift2 a) b
    end
  in
  UIter FW2 TyW2 u
    (UCase (UVar 0)
      (shift2 v)
      (UW2Cons (UFst (UVar 0)) (USnd (UVar 0)))).

Definition u_app : utm := u_app_tm (UVar 0) (UVar 1).

Definition u_exp_on (arg : utm) : utm :=
  UIter FW2 TyW2 arg
    (UCase (UVar 0)
      (UW2Cons UFF UW2Nil)
      (u_app_tm (USnd (UVar 0)) (USnd (UVar 0)))).

Definition u_exp : utm := u_exp_on (UVar 0).

Definition u_tower : utm :=
  UIter FW2 TyW2 (UVar 0)
    (UCase (UVar 0)
      (UW2Cons UFF UW2Nil)
      (u_exp_on (USnd (UVar 0)))).

Definition FPureTree : ty := TySum TyOne (TyProd (TyVar 0) (TyVar 0)).
Definition ULeaf : utm := UIn FPureTree (UInl TyOne (TyProd TyPureTree TyPureTree) UUnit).
Definition UNode (l r : utm) : utm :=
  UIn FPureTree (UInr TyOne (TyProd TyPureTree TyPureTree) (UPair l r)).

Definition u_full_step : utm :=
  UCase (UVar 0)
    ULeaf
    (UNode (USnd (UVar 0)) (USnd (UVar 0))).

Definition u_full : utm :=
  UIter FW2 TyPureTree (UVar 0) u_full_step.

Lemma u_app_typed : u_has_type [TyW2; TyW2] u_app TyW2.
Proof.
  unfold u_app, u_app_tm.
  apply UT_Iter; [reflexivity | apply UT_Var; reflexivity |].
  change (ty_subst0 TyW2 FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
  eapply UT_Case.
  - apply UT_Var; reflexivity.
  - apply UT_Var; reflexivity.
  - unfold UW2Cons. apply UT_In; [reflexivity |].
    change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
    apply UT_Inr; [reflexivity |].
    apply UT_Pair.
    + eapply UT_Fst; apply UT_Var; reflexivity.
    + eapply UT_Snd; apply UT_Var; reflexivity.
Qed.

Lemma u_exp_on_typed : forall G arg,
  wf_ctx G = true ->
  u_has_type G arg TyW2 ->
  u_has_type G (u_exp_on arg) TyW2.
Proof.
  intros G arg Hwf Harg.
  unfold u_exp_on.
  apply UT_Iter; [reflexivity | exact Harg |].
  change (ty_subst0 TyW2 FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
  assert (Hwf1 : wf_ctx (TySum TyOne (TyProd TyTwo TyW2) :: G) = true)
    by (unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity).
  eapply UT_Case.
  - apply UT_Var; [exact Hwf1 | reflexivity].
  - unfold UW2Cons, UW2Nil, UFF.
    assert (Hwf2 : wf_ctx (TyOne :: TySum TyOne (TyProd TyTwo TyW2) :: G) = true)
      by (unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity).
    apply UT_In; [reflexivity |].
    change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
    apply UT_Inr; [reflexivity |]. apply UT_Pair.
    + apply UT_Inl; [reflexivity | apply UT_Unit; exact Hwf2].
    + apply UT_In; [reflexivity |].
      change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
      apply UT_Inl; [reflexivity | apply UT_Unit; exact Hwf2].
  - unfold u_app_tm; simpl.
    assert (Hwf2 : wf_ctx (TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: G) = true)
      by (unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity).
    apply UT_Iter; [reflexivity | eapply UT_Snd; apply UT_Var; [exact Hwf2 | reflexivity] |].
    change (ty_subst0 TyW2 FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
    assert (Hwf3 : wf_ctx (TySum TyOne (TyProd TyTwo TyW2) :: TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: G) = true)
      by (unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity).
    eapply UT_Case.
    + apply UT_Var; [exact Hwf3 | reflexivity].
    + eapply UT_Snd; apply UT_Var; [unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity | reflexivity].
    + unfold UW2Cons.
      assert (Hwf4 : wf_ctx (TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: TyProd TyTwo TyW2 :: TySum TyOne (TyProd TyTwo TyW2) :: G) = true)
        by (unfold wf_ctx in *; simpl; rewrite Hwf; reflexivity).
      apply UT_In; [reflexivity |].
      change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
      apply UT_Inr; [reflexivity |]. apply UT_Pair.
      * eapply UT_Fst; apply UT_Var; [exact Hwf4 | reflexivity].
      * eapply UT_Snd; apply UT_Var; [exact Hwf4 | reflexivity].
Qed.

Lemma u_exp_typed : u_has_type [TyW2] u_exp TyW2.
Proof.
  apply u_exp_on_typed; [reflexivity | apply UT_Var; reflexivity].
Qed.

Lemma u_tower_typed : u_has_type [TyW2] u_tower TyW2.
Proof.
  unfold u_tower.
  apply UT_Iter; [reflexivity | apply UT_Var; reflexivity |].
  change (ty_subst0 TyW2 FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
  eapply UT_Case.
  - apply UT_Var; reflexivity.
  - unfold UW2Cons, UW2Nil, UFF.
    apply UT_In; [reflexivity |].
    change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
    apply UT_Inr; [reflexivity |]. apply UT_Pair.
    + apply UT_Inl; [reflexivity | apply UT_Unit; reflexivity].
    + apply UT_In; [reflexivity |].
      change (unfold_mu FW2) with (TySum TyOne (TyProd TyTwo TyW2)).
      apply UT_Inl; [reflexivity | apply UT_Unit; reflexivity].
  - apply u_exp_on_typed; [reflexivity |].
    eapply UT_Snd; apply UT_Var; reflexivity.
Qed.

Lemma u_full_typed :
  u_has_type [TyW2] u_full TyPureTree /\ has_no_uiter u_full_step = true.
Proof.
  split; [| reflexivity].
  unfold u_full, u_full_step.
  apply UT_Iter; [reflexivity | apply UT_Var; reflexivity |].
  change (ty_subst0 TyPureTree FW2) with (TySum TyOne (TyProd TyTwo TyPureTree)).
  eapply UT_Case.
  - apply UT_Var; reflexivity.
  - unfold ULeaf. apply UT_In; [reflexivity |].
    change (unfold_mu FPureTree) with (TySum TyOne (TyProd TyPureTree TyPureTree)).
    apply UT_Inl; [reflexivity | apply UT_Unit; reflexivity].
  - unfold UNode. apply UT_In; [reflexivity |].
    change (unfold_mu FPureTree) with (TySum TyOne (TyProd TyPureTree TyPureTree)).
    apply UT_Inr; [reflexivity |].
    apply UT_Pair; eapply UT_Snd; apply UT_Var; reflexivity.
Qed.

(** Semantic length / size blowup proofs for Proposition 2.7(a) and 2.7(b) *)

Lemma eval_umap_var : forall fs v i,
  eval_umap fs v (TyVar i) = fs i v.
Proof.
  intros fs v i; destruct v; reflexivity.
Qed.

Lemma eval_umap_uv_bool : forall fs b,
  eval_umap fs (uv_bool b) (ty_shift TyTwo) = uv_bool b.
Proof.
  intros fs [|]; reflexivity.
Qed.

Lemma eval_uapp_iter : forall (bs1 bs2 : list bool) (step : uval -> uval),
  step (UVInl UVUnit) = encode_uword bs2 ->
  (forall bit rest, step (UVInr (UVPair bit rest)) = UVFold (UVInr (UVPair bit rest))) ->
  eval_uiter FW2 step (encode_uword bs1) = encode_uword (bs1 ++ bs2).
Proof.
  induction bs1 as [|b bs1' IH]; intros bs2 step Hnil Hcons; simpl.
  - rewrite eval_uiter_unfold; simpl. exact Hnil.
  - rewrite eval_uiter_unfold; simpl.
    rewrite eval_umap_uv_bool, eval_umap_var; simpl.
    rewrite Hcons.
    rewrite (IH bs2 step Hnil Hcons).
    reflexivity.
Qed.

Lemma eval_uexp_on_encode : forall bs : list bool,
  forall eta arg,
    eval_utm eta arg = encode_uword bs ->
    exists out_bs : list bool,
      eval_utm eta (u_exp_on arg) = encode_uword out_bs /\
      length out_bs = 2 ^ (length bs).
Proof.
  intros bs eta arg Harg.
  unfold u_exp_on; simpl; rewrite Harg; clear arg Harg.
  induction bs as [|b bs' [out_bs [IHval IHlen]]]; simpl in *.
  - exists [false]. rewrite eval_uiter_unfold; simpl; auto.
  - exists (out_bs ++ out_bs).
    rewrite eval_uiter_unfold.
    destruct b; simpl; rewrite eval_umap_var; simpl; rewrite IHval;
      (split; [apply eval_uapp_iter; intros; reflexivity | rewrite app_length, IHlen; lia]).
Qed.

(** Proposition 2.7(a): [u_exp] produces words of length [2^{|w|}]. *)
Theorem prop_2_7_a_exp : forall bs : list bool,
  uword_len (eval_utm (scons (encode_uword bs) (fun _ => UVUnit)) u_exp) =
  2 ^ (length bs).
Proof.
  intro bs.
  destruct (eval_uexp_on_encode bs (scons (encode_uword bs) (fun _ => UVUnit)) (UVar 0) eq_refl)
    as [out_bs [Hval Hlen]].
  unfold u_exp; rewrite Hval, encode_uword_len. exact Hlen.
Qed.

Fixpoint tetrate2 (n : nat) : nat :=
  match n with
  | 0 => 1
  | S n' => 2 ^ (tetrate2 n')
  end.

Lemma eval_utower_encode : forall bs : list bool,
  exists out_bs : list bool,
    eval_utm (scons (encode_uword bs) (fun _ => UVUnit)) u_tower = encode_uword out_bs /\
    length out_bs = tetrate2 (length bs).
Proof.
  unfold u_tower; simpl.
  induction bs as [|b bs' [out_bs [IHval IHlen]]]; simpl in *.
  - exists [false]. rewrite eval_uiter_unfold; simpl; auto.
  - rewrite eval_uiter_unfold.
    destruct b; simpl; rewrite eval_umap_var; simpl; rewrite IHval.
    + destruct (eval_uexp_on_encode out_bs
                  (scons (UVPair (UVInr UVUnit) (encode_uword out_bs))
                    (scons (UVInr (UVPair (UVInr UVUnit) (encode_uword out_bs)))
                      (scons (UVFold (UVInr (UVPair (UVInr UVUnit) (encode_uword bs'))))
                        (fun _ => UVUnit))))
                  (USnd (UVar 0)) eq_refl) as [exp_bs [Hexp_val Hexp_len]].
      exists exp_bs; split; [exact Hexp_val | rewrite Hexp_len, IHlen; reflexivity].
    + destruct (eval_uexp_on_encode out_bs
                  (scons (UVPair (UVInl UVUnit) (encode_uword out_bs))
                    (scons (UVInr (UVPair (UVInl UVUnit) (encode_uword out_bs)))
                      (scons (UVFold (UVInr (UVPair (UVInl UVUnit) (encode_uword bs'))))
                        (fun _ => UVUnit))))
                  (USnd (UVar 0)) eq_refl) as [exp_bs [Hexp_val Hexp_len]].
      exists exp_bs; split; [exact Hexp_val | rewrite Hexp_len, IHlen; reflexivity].
Qed.

(** Proposition 2.7(a), part 2: [u_tower] produces words of length [2 ^^ |w|]. *)
Theorem prop_2_7_a_tower : forall bs : list bool,
  uword_len (eval_utm (scons (encode_uword bs) (fun _ => UVUnit)) u_tower) =
  tetrate2 (length bs).
Proof.
  intro bs.
  destruct (eval_utower_encode bs) as [out_bs [Hval Hlen]].
  rewrite Hval, encode_uword_len. exact Hlen.
Qed.

Fixpoint utree_nodes (t : uval) : nat :=
  match t with
  | UVFold (UVInl UVUnit) => 1
  | UVFold (UVInr (UVPair l r)) => 1 + utree_nodes l + utree_nodes r
  | _ => 0
  end.

(** Proposition 2.7(b): Un-nested [u_full] maps a word of length [n] to a
    complete binary tree of [2^{n+1} - 1] nodes. *)
Theorem prop_2_7_b_full_tree : forall bs : list bool,
  utree_nodes (eval_utm (scons (encode_uword bs) (fun _ => UVUnit)) u_full) =
  2 ^ (length bs + 1) - 1.
Proof.
  intro bs. unfold u_full. cbn [eval_utm scons].
  set (eta0 := scons (encode_uword bs) (fun _ : nat => UVUnit)).
  set (step := fun z : uval => eval_utm (scons z eta0) u_full_step).
  assert (Hstep_nil : step (UVInl UVUnit) = UVFold (UVInl UVUnit)) by reflexivity.
  assert (Hstep_cons : forall d r,
    step (UVInr (UVPair d r)) = UVFold (UVInr (UVPair r r))) by reflexivity.
  clearbody step; clear eta0.
  induction bs as [|b bs' IH].
  - simpl encode_uword. rewrite eval_uiter_unfold; simpl.
    rewrite Hstep_nil; reflexivity.
  - simpl encode_uword. rewrite eval_uiter_unfold.
    destruct b; simpl; rewrite eval_umap_var; simpl;
      rewrite Hstep_cons; simpl; rewrite IH;
      pose proof (Nat.pow_nonzero 2 (length bs' + 1) ltac:(discriminate));
      replace (S (length bs' + 1)) with (S (length bs' + 1)) by reflexivity;
      lia.
Qed.
