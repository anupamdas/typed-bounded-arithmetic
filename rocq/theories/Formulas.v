(** * Multi-Sorted First-Order Formulas and Bounded Formula Hierarchies

    Mechanises Definition 3.1 (multi-sorted formulas, strict substructure,
    substructure-bounded quantifiers, and the class [Delta^sqsubset_0]) and
    Definition 7.1 (size-dominance preorder [preceq], size-bounded quantifiers,
    and the multi-sorted Polynomial Hierarchy classes [Sigma^prec_i],
    [Pi^prec_i], [hat(Sigma)^prec_i], [hat(Pi)^prec_i]) from the manuscript. *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms.

(** ** Decidable Syntactic Equality on Terms *)

Fixpoint tm_eqb (s t : tm) : bool :=
  let fix list_eqb (xs ys : list tm) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' => tm_eqb x y && list_eqb xs' ys'
    | _, _ => false
    end
  in
  match s, t with
  | TmVar x, TmVar y => Nat.eqb x y
  | TmAbsurd s1 r1, TmAbsurd s2 r2 => ty_eqb s1 s2 && tm_eqb r1 r2
  | TmUnit, TmUnit => true
  | TmPair a1 b1, TmPair a2 b2 => tm_eqb a1 a2 && tm_eqb b1 b2
  | TmFst r1, TmFst r2 => tm_eqb r1 r2
  | TmSnd r1, TmSnd r2 => tm_eqb r1 r2
  | TmInl a1 b1 r1, TmInl a2 b2 r2 => ty_eqb a1 a2 && ty_eqb b1 b2 && tm_eqb r1 r2
  | TmInr a1 b1 r1, TmInr a2 b2 r2 => ty_eqb a1 a2 && ty_eqb b1 b2 && tm_eqb r1 r2
  | TmCase r1 u1 v1, TmCase r2 u2 v2 => tm_eqb r1 r2 && tm_eqb u1 u2 && tm_eqb v1 v2
  | TmIn F1 r1, TmIn F2 r2 => ty_eqb F1 F2 && tm_eqb r1 r2
  | TmOut r1, TmOut r2 => tm_eqb r1 r2
  | TmMap G1 v1 bs1, TmMap G2 v2 bs2 => ty_eqb G1 G2 && tm_eqb v1 v2 && list_eqb bs1 bs2
  | TmNorm r1, TmNorm r2 => tm_eqb r1 r2
  | TmAdd m1 n1, TmAdd m2 n2 => tm_eqb m1 m2 && tm_eqb n1 n2
  | TmMul m1 n1, TmMul m2 n2 => tm_eqb m1 m2 && tm_eqb n1 n2
  | TmIter F1 sig1 u1 t1 b1, TmIter F2 sig2 u2 t2 b2 =>
      ty_eqb F1 F2 && ty_eqb sig1 sig2 && tm_eqb u1 u2 && tm_eqb t1 t2 && tm_eqb b1 b2
  | _, _ => false
  end.

Lemma tm_eqb_refl : forall t, tm_eqb t t = true.
Proof.
  intro t; pattern t; apply tm_ind_full; intros; simpl;
    repeat rewrite ty_eqb_refl;
    try apply Nat.eqb_refl;
    repeat match goal with
    | H : tm_eqb _ _ = true |- _ => rewrite H
    end;
    auto.
  simpl; induction H0 as [| b bs' Hb Hbs' IH]; simpl; [reflexivity |].
  rewrite Hb, IH; reflexivity.
Qed.

Lemma tm_eqb_sound : forall s t, tm_eqb s t = true -> s = t.
Proof.
  intro s; pattern s; apply tm_ind_full.
  - intros x [y| | | | | | | | | | | | | | |] E; simpl in E; try discriminate.
    apply Nat.eqb_eq in E; subst; reflexivity.
  - intros s1 r1 IHr [|s2 r2| | | | | | | | | | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E1 E2].
    apply ty_eqb_eq in E1; apply IHr in E2; subst; reflexivity.
  - intros [| | | | | | | | | | | | | | |] E; simpl in E; try discriminate; reflexivity.
  - intros a1 b1 IHa IHb [| | |a2 b2| | | | | | | | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E1 E2].
    apply IHa in E1; apply IHb in E2; subst; reflexivity.
  - intros r1 IHr [| | | |r2| | | | | | | | | | |] E; simpl in E; try discriminate.
    apply IHr in E; subst; reflexivity.
  - intros r1 IHr [| | | | |r2| | | | | | | | | |] E; simpl in E; try discriminate.
    apply IHr in E; subst; reflexivity.
  - intros a1 b1 r1 IHr [| | | | | |a2 b2 r2| | | | | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2; apply IHr in E3; subst; reflexivity.
  - intros a1 b1 r1 IHr [| | | | | | |a2 b2 r2| | | | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2; apply IHr in E3; subst; reflexivity.
  - intros r1 u1 v1 IHr IHu IHv [| | | | | | | |r2 u2 v2| | | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply IHr in E1; apply IHu in E2; apply IHv in E3; subst; reflexivity.
  - intros F1 r1 IHr [| | | | | | | | |F2 r2| | | | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E1 E2].
    apply ty_eqb_eq in E1; apply IHr in E2; subst; reflexivity.
  - intros r1 IHr [| | | | | | | | | |r2| | | | |] E; simpl in E; try discriminate.
    apply IHr in E; subst; reflexivity.
  - intros G1 v1 bs1 IHv IHbs [| | | | | | | | | | |G2 v2 bs2| | | |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply IHv in E2; subst.
    f_equal.
    revert bs2 E3.
    induction IHbs as [| b1 bs1' Hb1 Hbs1' IH]; intros [|b2 bs2'] E3; simpl in E3; try discriminate; [reflexivity |].
    apply andb_true_iff in E3 as [Eb Ebs].
    apply Hb1 in Eb; apply IH in Ebs; subst; reflexivity.
  - intros r1 IHr [| | | | | | | | | | | |r2| | |] E; simpl in E; try discriminate.
    apply IHr in E; subst; reflexivity.
  - intros m1 n1 IHm IHn [| | | | | | | | | | | | |m2 n2| |] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E1 E2].
    apply IHm in E1; apply IHn in E2; subst; reflexivity.
  - intros m1 n1 IHm IHn [| | | | | | | | | | | | | |m2 n2|] E; simpl in E; try discriminate.
    apply andb_true_iff in E as [E1 E2].
    apply IHm in E1; apply IHn in E2; subst; reflexivity.
  - intros F1 sig1 u1 t1 b1 IHu IHt IHb [| | | | | | | | | | | | | | |F2 sig2 u2 t2 b2] E;
      simpl in E; try discriminate.
    apply andb_true_iff in E as [E1234 E5].
    apply andb_true_iff in E1234 as [E123 E4].
    apply andb_true_iff in E123 as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2.
    apply IHu in E3; apply IHt in E4; apply IHb in E5; subst; reflexivity.
Qed.

Lemma tm_eqb_eq : forall s t, tm_eqb s t = true <-> s = t.
Proof.
  intros s t; split; [apply tm_eqb_sound | intros ->; apply tm_eqb_refl].
Qed.

Theorem tm_eq_dec : forall (s t : tm), {s = t} + {s <> t}.
Proof.
  intros s t.
  destruct (tm_eqb s t) eqn:E.
  - left; apply tm_eqb_eq; exact E.
  - right; intro H; apply tm_eqb_eq in H; congruence.
Defined.

(** ** Free-Variable Check and Unshifting on Terms *)

Definition shift_at (d : nat) (x : nat) : nat :=
  if Nat.ltb x d then x else S x.

Lemma shift_at_zero : forall x, shift_at 0 x = S x.
Proof.
  intro x; reflexivity.
Qed.

Lemma up_ren_shift_at : forall d x,
  up_ren (shift_at d) x = shift_at (S d) x.
Proof.
  intros d [|x]; unfold shift_at; [reflexivity |].
  simpl up_ren.
  destruct (Nat.ltb x d) eqn:El.
  - apply Nat.ltb_lt in El.
    assert (El' : Nat.ltb (S x) (S d) = true) by (apply Nat.ltb_lt; lia).
    rewrite El'; reflexivity.
  - apply Nat.ltb_ge in El.
    assert (El' : Nat.ltb (S x) (S d) = false) by (apply Nat.ltb_ge; lia).
    rewrite El'; reflexivity.
Qed.

Fixpoint uses_var (d : nat) (t : tm) : bool :=
  let fix list_uses (d0 : nat) (bs : list tm) : bool :=
    match bs with
    | [] => false
    | b :: bs' => uses_var d0 b || list_uses d0 bs'
    end
  in
  match t with
  | TmVar x => Nat.eqb x d
  | TmAbsurd _ r | TmFst r | TmSnd r | TmInl _ _ r | TmInr _ _ r
  | TmIn _ r | TmOut r | TmNorm r => uses_var d r
  | TmUnit => false
  | TmPair s1 t1 | TmAdd s1 t1 | TmMul s1 t1 => uses_var d s1 || uses_var d t1
  | TmCase r u v => uses_var d r || uses_var (S d) u || uses_var (S d) v
  | TmMap _ v bs => uses_var d v || list_uses (S d) bs
  | TmIter _ _ u t0 b => uses_var d u || uses_var (S d) t0 || uses_var d b
  end.

Fixpoint unshift_tm (d : nat) (t : tm) : tm :=
  match t with
  | TmVar x => TmVar (if Nat.ltb x d then x else Nat.pred x)
  | TmAbsurd s r => TmAbsurd s (unshift_tm d r)
  | TmUnit => TmUnit
  | TmPair s1 t1 => TmPair (unshift_tm d s1) (unshift_tm d t1)
  | TmFst r => TmFst (unshift_tm d r)
  | TmSnd r => TmSnd (unshift_tm d r)
  | TmInl a b r => TmInl a b (unshift_tm d r)
  | TmInr a b r => TmInr a b (unshift_tm d r)
  | TmCase r u v => TmCase (unshift_tm d r) (unshift_tm (S d) u) (unshift_tm (S d) v)
  | TmIn F r => TmIn F (unshift_tm d r)
  | TmOut r => TmOut (unshift_tm d r)
  | TmMap G v bs => TmMap G (unshift_tm d v) (map (unshift_tm (S d)) bs)
  | TmNorm r => TmNorm (unshift_tm d r)
  | TmAdd m n => TmAdd (unshift_tm d m) (unshift_tm d n)
  | TmMul m n => TmMul (unshift_tm d m) (unshift_tm d n)
  | TmIter F sig u t0 b =>
      TmIter F sig (unshift_tm d u) (unshift_tm (S d) t0) (unshift_tm d b)
  end.

Lemma uses_var_shift_at : forall t d,
  uses_var d (tm_ren (shift_at d) t) = false.
Proof.
  intro t; pattern t; apply tm_ind_full.
  - intros x d; unfold shift_at; simpl.
    destruct (Nat.ltb x d) eqn:El.
    + apply Nat.ltb_lt in El; apply Nat.eqb_neq; lia.
    + apply Nat.ltb_ge in El; apply Nat.eqb_neq; lia.
  - intros s r IHr d; simpl; apply IHr.
  - intros d; reflexivity.
  - intros s1 t1 IHs IHt d; simpl; rewrite IHs, IHt; reflexivity.
  - intros r IHr d; simpl; apply IHr.
  - intros r IHr d; simpl; apply IHr.
  - intros a b r IHr d; simpl; apply IHr.
  - intros a b r IHr d; simpl; apply IHr.
  - intros r u v IHr IHu IHv d; simpl.
    rewrite IHr, !(tm_ren_ext _ _ _ (up_ren_shift_at d)), IHu, IHv; reflexivity.
  - intros F r IHr d; simpl; apply IHr.
  - intros r IHr d; simpl; apply IHr.
  - intros G v bs IHv IHbs d; simpl.
    rewrite IHv; simpl.
    induction IHbs as [| b bs' Hb Hbs' IH]; simpl; [reflexivity |].
    rewrite (tm_ren_ext _ _ _ (up_ren_shift_at d)), Hb, IH; reflexivity.
  - intros r IHr d; simpl; apply IHr.
  - intros m n IHm IHn d; simpl; rewrite IHm, IHn; reflexivity.
  - intros m n IHm IHn d; simpl; rewrite IHm, IHn; reflexivity.
  - intros F sig u t0 b IHu IHt IHb d; simpl.
    rewrite IHu, IHb, (tm_ren_ext _ _ _ (up_ren_shift_at d)), IHt; reflexivity.
Qed.

Lemma uses_var_tm_shift : forall t,
  uses_var 0 (tm_shift t) = false.
Proof.
  intro t. unfold tm_shift.
  change S with (shift_at 0).
  apply uses_var_shift_at.
Qed.

Lemma shift_at_unshift_tm : forall t d,
  uses_var d t = false ->
  tm_ren (shift_at d) (unshift_tm d t) = t.
Proof.
  intro t; pattern t; apply tm_ind_full.
  - intros x d Huse; simpl in Huse |- *.
    apply Nat.eqb_neq in Huse.
    unfold shift_at.
    destruct (Nat.ltb x d) eqn:El.
    + rewrite El; reflexivity.
    + apply Nat.ltb_ge in El.
      assert (Hx : d < x) by lia.
      destruct x as [|x']; [lia |].
      simpl.
      assert (Enlt : Nat.ltb x' d = false) by (apply Nat.ltb_ge; lia).
      rewrite Enlt; reflexivity.
  - intros s r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros d _; reflexivity.
  - intros s1 t1 IHs IHt d Huse; simpl in *.
    apply orb_false_iff in Huse as [H1 H2].
    rewrite IHs, IHt; auto.
  - intros r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros a b r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros a b r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros r u v IHr IHu IHv d Huse; simpl in *.
    apply orb_false_iff in Huse as [H12 H3].
    apply orb_false_iff in H12 as [H1 H2].
    rewrite IHr; auto.
    rewrite !(tm_ren_ext _ _ _ (up_ren_shift_at d)), IHu, IHv; auto.
  - intros F r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros G v bs IHv IHbs d Huse; simpl in *.
    apply orb_false_iff in Huse as [Hv Hbs].
    rewrite IHv; auto. f_equal.
    induction IHbs as [| b bs' Hb Hbs' IH]; simpl in *; [reflexivity |].
    apply orb_false_iff in Hbs as [Hb0 Hbs0].
    rewrite (tm_ren_ext _ _ _ (up_ren_shift_at d)), Hb, IH; auto.
  - intros r IHr d Huse; simpl in *; rewrite IHr; auto.
  - intros m n IHm IHn d Huse; simpl in *.
    apply orb_false_iff in Huse as [H1 H2]; rewrite IHm, IHn; auto.
  - intros m n IHm IHn d Huse; simpl in *.
    apply orb_false_iff in Huse as [H1 H2]; rewrite IHm, IHn; auto.
  - intros F sig u t0 b IHu IHt IHb d Huse; simpl in *.
    apply orb_false_iff in Huse as [H12 H3].
    apply orb_false_iff in H12 as [H1 H2].
    rewrite IHu, IHb; auto.
    rewrite (tm_ren_ext _ _ _ (up_ren_shift_at d)), IHt; auto.
Qed.

Lemma tm_shift_unshift0 : forall u,
  uses_var 0 u = false ->
  tm_shift (unshift_tm 0 u) = u.
Proof.
  intros u Huse. unfold tm_shift.
  change S with (shift_at 0).
  apply shift_at_unshift_tm; exact Huse.
Qed.

(** ** Multi-Sorted Formulas (Definition 3.1) *)

Inductive fm : Type :=
| FmBot    : fm
| FmTop    : fm
| FmEq     : ty -> tm -> tm -> fm
| FmSub    : ty -> ty -> tm -> tm -> fm
| FmAnd    : fm -> fm -> fm
| FmOr     : fm -> fm -> fm
| FmImp    : fm -> fm -> fm
| FmForall : ty -> fm -> fm
| FmExists : ty -> fm -> fm.

Fixpoint fm_size (phi : fm) : nat :=
  match phi with
  | FmBot | FmTop | FmEq _ _ _ | FmSub _ _ _ _ => 1
  | FmAnd a b | FmOr a b | FmImp a b => 1 + fm_size a + fm_size b
  | FmForall _ a | FmExists _ a => 1 + fm_size a
  end.

Fixpoint fm_eqb (phi psi : fm) : bool :=
  match phi, psi with
  | FmBot, FmBot => true
  | FmTop, FmTop => true
  | FmEq s1 a1 b1, FmEq s2 a2 b2 => ty_eqb s1 s2 && tm_eqb a1 a2 && tm_eqb b1 b2
  | FmSub s1 t1 a1 b1, FmSub s2 t2 a2 b2 =>
      ty_eqb s1 s2 && ty_eqb t1 t2 && tm_eqb a1 a2 && tm_eqb b1 b2
  | FmAnd a1 b1, FmAnd a2 b2 => fm_eqb a1 a2 && fm_eqb b1 b2
  | FmOr a1 b1, FmOr a2 b2 => fm_eqb a1 a2 && fm_eqb b1 b2
  | FmImp a1 b1, FmImp a2 b2 => fm_eqb a1 a2 && fm_eqb b1 b2
  | FmForall s1 a1, FmForall s2 a2 => ty_eqb s1 s2 && fm_eqb a1 a2
  | FmExists s1 a1, FmExists s2 a2 => ty_eqb s1 s2 && fm_eqb a1 a2
  | _, _ => false
  end.

Lemma fm_eqb_refl : forall phi, fm_eqb phi phi = true.
Proof.
  induction phi; simpl;
    repeat rewrite ty_eqb_refl;
    repeat rewrite tm_eqb_refl;
    repeat match goal with H : fm_eqb _ _ = true |- _ => rewrite H end;
    reflexivity.
Qed.

Lemma fm_eqb_eq : forall phi psi, fm_eqb phi psi = true <-> phi = psi.
Proof.
  induction phi; intros psi; split; intro E;
    try (subst; apply fm_eqb_refl);
    destruct psi; simpl in E; try discriminate; auto.
  - apply andb_true_iff in E as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply tm_eqb_eq in E2; apply tm_eqb_eq in E3; subst; reflexivity.
  - apply andb_true_iff in E as [E123 E4].
    apply andb_true_iff in E123 as [E12 E3].
    apply andb_true_iff in E12 as [E1 E2].
    apply ty_eqb_eq in E1; apply ty_eqb_eq in E2.
    apply tm_eqb_eq in E3; apply tm_eqb_eq in E4; subst; reflexivity.
  - apply andb_true_iff in E as [E1 E2].
    apply IHphi1 in E1; apply IHphi2 in E2; subst; reflexivity.
  - apply andb_true_iff in E as [E1 E2].
    apply IHphi1 in E1; apply IHphi2 in E2; subst; reflexivity.
  - apply andb_true_iff in E as [E1 E2].
    apply IHphi1 in E1; apply IHphi2 in E2; subst; reflexivity.
  - apply andb_true_iff in E as [E1 E2].
    apply ty_eqb_eq in E1; apply IHphi in E2; subst; reflexivity.
  - apply andb_true_iff in E as [E1 E2].
    apply ty_eqb_eq in E1; apply IHphi in E2; subst; reflexivity.
Qed.

Theorem fm_eq_dec : forall (phi psi : fm), {phi = psi} + {phi <> psi}.
Proof.
  intros phi psi.
  destruct (fm_eqb phi psi) eqn:E.
  - left; apply fm_eqb_eq; exact E.
  - right; intro H; apply fm_eqb_eq in H; congruence.
Defined.

(** ** Formula Abbreviations (Definitions 3.1 and 7.1) *)

Definition FmNot (phi : fm) : fm :=
  FmImp phi FmBot.

Definition FmIff (phi psi : fm) : fm :=
  FmAnd (FmImp phi psi) (FmImp psi phi).

(** Syntactic sort-equality guard [[\varphi]_{\sigma = \tau}] from Group II *)
Definition FmGuardEq (sigma tau : ty) (phi : fm) : fm :=
  if ty_eqb sigma tau then phi else FmBot.

(** Strict substructure [s \sqsubset_{\sigma,\tau} t] (Definition 3.1, eq. (424)) *)
Definition FmStrictSub (sigma tau : ty) (s t : tm) : fm :=
  if ty_eqb sigma tau
  then FmAnd (FmSub sigma sigma s t) (FmNot (FmEq sigma s t))
  else FmSub sigma tau s t.

(** Substructure-bounded quantifiers (Definition 3.1):
    Note that [t] is a term in the outer context [\Gamma], so inside the
    scope of the newly bound variable [TmVar 0 : \sigma] it is shifted
    to [tm_shift t]. *)
Definition FmBForallSub (sigma tau : ty) (t : tm) (phi : fm) : fm :=
  FmForall sigma (FmImp (FmSub sigma tau (TmVar 0) (tm_shift t)) phi).

Definition FmBExistsSub (sigma tau : ty) (t : tm) (phi : fm) : fm :=
  FmExists sigma (FmAnd (FmSub sigma tau (TmVar 0) (tm_shift t)) phi).

Definition FmBForallStrictSub (sigma tau : ty) (t : tm) (phi : fm) : fm :=
  FmForall sigma (FmImp (FmStrictSub sigma tau (TmVar 0) (tm_shift t)) phi).

Definition FmBExistsStrictSub (sigma tau : ty) (t : tm) (phi : fm) : fm :=
  FmExists sigma (FmAnd (FmStrictSub sigma tau (TmVar 0) (tm_shift t)) phi).

(** Size-dominance preorder [s \preceq t := |s| \sqsubseteq_{N_1,N_1} |t|]
    and size-bounded quantifiers (Section 7.1, eqs. (950)-(956)) *)
Definition FmPrec (s t : tm) : fm :=
  FmSub TyN1 TyN1 (TmNorm s) (TmNorm t).

Definition FmBForallPrec (sigma : ty) (t : tm) (phi : fm) : fm :=
  FmForall sigma (FmImp (FmPrec (TmVar 0) (tm_shift t)) phi).

Definition FmBExistsPrec (sigma : ty) (t : tm) (phi : fm) : fm :=
  FmExists sigma (FmAnd (FmPrec (TmVar 0) (tm_shift t)) phi).

(** Conjunction of a list of formulas (Appendix A, Proposition A.2) *)
Fixpoint conj_list (Delta : list fm) : fm :=
  match Delta with
  | [] => FmTop
  | psi :: Delta' => FmAnd psi (conj_list Delta')
  end.

(** ** Parallel Term Renaming and Substitution on Formulas *)

Fixpoint fm_ren (xi : nat -> nat) (phi : fm) : fm :=
  match phi with
  | FmBot => FmBot
  | FmTop => FmTop
  | FmEq sigma s t => FmEq sigma (tm_ren xi s) (tm_ren xi t)
  | FmSub sigma tau s t => FmSub sigma tau (tm_ren xi s) (tm_ren xi t)
  | FmAnd a b => FmAnd (fm_ren xi a) (fm_ren xi b)
  | FmOr a b => FmOr (fm_ren xi a) (fm_ren xi b)
  | FmImp a b => FmImp (fm_ren xi a) (fm_ren xi b)
  | FmForall sigma a => FmForall sigma (fm_ren (up_ren xi) a)
  | FmExists sigma a => FmExists sigma (fm_ren (up_ren xi) a)
  end.

Fixpoint fm_subst (sub : nat -> tm) (phi : fm) : fm :=
  match phi with
  | FmBot => FmBot
  | FmTop => FmTop
  | FmEq sigma s t => FmEq sigma (tm_subst sub s) (tm_subst sub t)
  | FmSub sigma tau s t => FmSub sigma tau (tm_subst sub s) (tm_subst sub t)
  | FmAnd a b => FmAnd (fm_subst sub a) (fm_subst sub b)
  | FmOr a b => FmOr (fm_subst sub a) (fm_subst sub b)
  | FmImp a b => FmImp (fm_subst sub a) (fm_subst sub b)
  | FmForall sigma a => FmForall sigma (fm_subst (up_tm sub) a)
  | FmExists sigma a => FmExists sigma (fm_subst (up_tm sub) a)
  end.

Definition fm_shift (phi : fm) : fm := fm_ren S phi.

Definition fm_subst0 (arg : tm) (phi : fm) : fm :=
  fm_subst (scons arg TmVar) phi.

(** *** Formula Renaming and Substitution Algebra *)

Lemma fm_ren_ext : forall phi xi1 xi2,
  (forall i, xi1 i = xi2 i) ->
  fm_ren xi1 phi = fm_ren xi2 phi.
Proof.
  induction phi; intros xi1 xi2 Hext; simpl; auto;
    try (f_equal; apply tm_ren_ext; exact Hext);
    try (f_equal; [apply IHphi1 | apply IHphi2]; exact Hext);
    (f_equal; apply IHphi; intros [|i]; simpl; [reflexivity | f_equal; apply Hext]).
Qed.

Lemma fm_ren_id : forall phi,
  fm_ren (fun i => i) phi = phi.
Proof.
  induction phi; simpl; auto;
    try (rewrite !tm_ren_id; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; transitivity (fm_ren (fun i => i) phi);
      [apply fm_ren_ext; intros [|i]; reflexivity | exact IHphi]).
Qed.

Lemma fm_ren_comp : forall phi xi1 xi2,
  fm_ren xi2 (fm_ren xi1 phi) = fm_ren (fun i => xi2 (xi1 i)) phi.
Proof.
  induction phi; intros xi1 xi2; simpl; auto;
    try (rewrite !tm_ren_comp; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; rewrite IHphi; apply fm_ren_ext; intros [|i]; reflexivity).
Qed.

Lemma fm_subst_ext : forall phi sub1 sub2,
  (forall i, sub1 i = sub2 i) ->
  fm_subst sub1 phi = fm_subst sub2 phi.
Proof.
  induction phi; intros sub1 sub2 Hext; simpl; auto;
    try (f_equal; apply tm_subst_ext; exact Hext);
    try (f_equal; [apply IHphi1 | apply IHphi2]; exact Hext);
    (f_equal; apply IHphi; intros [|i]; simpl; [reflexivity | rewrite Hext; reflexivity]).
Qed.

Lemma fm_subst_id : forall phi,
  fm_subst TmVar phi = phi.
Proof.
  induction phi; simpl; auto;
    try (rewrite !tm_subst_id; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; transitivity (fm_subst TmVar phi);
      [apply fm_subst_ext; intros [|i]; reflexivity | exact IHphi]).
Qed.

Lemma fm_ren_subst : forall phi sub xi,
  fm_ren xi (fm_subst sub phi) = fm_subst (fun i => tm_ren xi (sub i)) phi.
Proof.
  induction phi; intros sub xi; simpl; auto;
    try (rewrite !tm_ren_subst; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; rewrite IHphi; apply fm_subst_ext;
     intros [|i]; simpl; [reflexivity | unfold tm_shift; rewrite !tm_ren_comp; reflexivity]).
Qed.

Lemma fm_subst_ren : forall phi xi sub,
  fm_subst sub (fm_ren xi phi) = fm_subst (fun i => sub (xi i)) phi.
Proof.
  induction phi; intros xi sub; simpl; auto;
    try (rewrite !tm_subst_ren; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; rewrite IHphi; apply fm_subst_ext; intros [|i]; reflexivity).
Qed.

Lemma fm_subst_comp : forall phi sub1 sub2,
  fm_subst sub2 (fm_subst sub1 phi) =
  fm_subst (fun i => tm_subst sub2 (sub1 i)) phi.
Proof.
  induction phi; intros sub1 sub2; simpl; auto;
    try (rewrite !tm_subst_comp; reflexivity);
    try (rewrite IHphi1, IHphi2; reflexivity);
    (f_equal; rewrite IHphi; apply fm_subst_ext;
     intros [|i]; simpl; [reflexivity |];
     unfold tm_shift; rewrite tm_subst_ren, tm_ren_subst; reflexivity).
Qed.

Lemma fm_subst0_shift : forall arg phi,
  fm_subst0 arg (fm_shift phi) = phi.
Proof.
  intros arg phi. unfold fm_subst0, fm_shift.
  rewrite fm_subst_ren; simpl. apply fm_subst_id.
Qed.

Lemma fm_shift_subst0 : forall arg phi,
  fm_shift (fm_subst0 arg phi) =
  fm_subst0 (tm_shift arg) (fm_ren (up_ren S) phi).
Proof.
  intros arg phi. unfold fm_shift, fm_subst0.
  rewrite fm_ren_subst, fm_subst_ren.
  apply fm_subst_ext; intros [|i]; reflexivity.
Qed.

Lemma tm_shift_subst0 : forall arg t,
  tm_shift (tm_subst0 arg t) =
  tm_subst0 (tm_shift arg) (tm_ren (up_ren S) t).
Proof.
  intros arg t. unfold tm_shift, tm_subst0.
  rewrite tm_ren_subst, tm_subst_ren.
  apply tm_subst_ext; intros [|i]; reflexivity.
Qed.

Lemma up_ren_tm_shift : forall xi t,
  tm_ren (up_ren xi) (tm_shift t) = tm_shift (tm_ren xi t).
Proof.
  intros xi t. unfold tm_shift.
  rewrite !tm_ren_comp. reflexivity.
Qed.

Lemma up_tm_tm_shift : forall sub t,
  tm_subst (up_tm sub) (tm_shift t) = tm_shift (tm_subst sub t).
Proof.
  intros sub t. unfold tm_shift.
  rewrite tm_subst_ren, tm_ren_subst. reflexivity.
Qed.

Lemma fm_ren_GuardEq : forall xi sigma tau phi,
  fm_ren xi (FmGuardEq sigma tau phi) = FmGuardEq sigma tau (fm_ren xi phi).
Proof.
  intros xi sigma tau phi; unfold FmGuardEq; destruct (ty_eqb sigma tau); reflexivity.
Qed.

Lemma fm_subst_GuardEq : forall sub sigma tau phi,
  fm_subst sub (FmGuardEq sigma tau phi) = FmGuardEq sigma tau (fm_subst sub phi).
Proof.
  intros sub sigma tau phi; unfold FmGuardEq; destruct (ty_eqb sigma tau); reflexivity.
Qed.

Lemma fm_ren_StrictSub : forall xi sigma tau s t,
  fm_ren xi (FmStrictSub sigma tau s t) =
  FmStrictSub sigma tau (tm_ren xi s) (tm_ren xi t).
Proof.
  intros xi sigma tau s t; unfold FmStrictSub.
  destruct (ty_eqb sigma tau); reflexivity.
Qed.

Lemma fm_subst_StrictSub : forall sub sigma tau s t,
  fm_subst sub (FmStrictSub sigma tau s t) =
  FmStrictSub sigma tau (tm_subst sub s) (tm_subst sub t).
Proof.
  intros sub sigma tau s t; unfold FmStrictSub.
  destruct (ty_eqb sigma tau); reflexivity.
Qed.

Lemma fm_ren_BForallSub : forall xi sigma tau t phi,
  fm_ren xi (FmBForallSub sigma tau t phi) =
  FmBForallSub sigma tau (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBForallSub; simpl.
  rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BForallSub : forall sub sigma tau t phi,
  fm_subst sub (FmBForallSub sigma tau t phi) =
  FmBForallSub sigma tau (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBForallSub; simpl.
  rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_BExistsSub : forall xi sigma tau t phi,
  fm_ren xi (FmBExistsSub sigma tau t phi) =
  FmBExistsSub sigma tau (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBExistsSub; simpl.
  rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BExistsSub : forall sub sigma tau t phi,
  fm_subst sub (FmBExistsSub sigma tau t phi) =
  FmBExistsSub sigma tau (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBExistsSub; simpl.
  rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_BForallStrictSub : forall xi sigma tau t phi,
  fm_ren xi (FmBForallStrictSub sigma tau t phi) =
  FmBForallStrictSub sigma tau (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBForallStrictSub; simpl.
  rewrite fm_ren_StrictSub; simpl; rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BForallStrictSub : forall sub sigma tau t phi,
  fm_subst sub (FmBForallStrictSub sigma tau t phi) =
  FmBForallStrictSub sigma tau (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBForallStrictSub; simpl.
  rewrite fm_subst_StrictSub; simpl; rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_BExistsStrictSub : forall xi sigma tau t phi,
  fm_ren xi (FmBExistsStrictSub sigma tau t phi) =
  FmBExistsStrictSub sigma tau (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBExistsStrictSub; simpl.
  rewrite fm_ren_StrictSub; simpl; rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BExistsStrictSub : forall sub sigma tau t phi,
  fm_subst sub (FmBExistsStrictSub sigma tau t phi) =
  FmBExistsStrictSub sigma tau (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBExistsStrictSub; simpl.
  rewrite fm_subst_StrictSub; simpl; rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_BForallPrec : forall xi sigma t phi,
  fm_ren xi (FmBForallPrec sigma t phi) =
  FmBForallPrec sigma (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBForallPrec, FmPrec; simpl.
  rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BForallPrec : forall sub sigma t phi,
  fm_subst sub (FmBForallPrec sigma t phi) =
  FmBForallPrec sigma (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBForallPrec, FmPrec; simpl.
  rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_BExistsPrec : forall xi sigma t phi,
  fm_ren xi (FmBExistsPrec sigma t phi) =
  FmBExistsPrec sigma (tm_ren xi t) (fm_ren (up_ren xi) phi).
Proof.
  intros; unfold FmBExistsPrec, FmPrec; simpl.
  rewrite up_ren_tm_shift; reflexivity.
Qed.

Lemma fm_subst_BExistsPrec : forall sub sigma t phi,
  fm_subst sub (FmBExistsPrec sigma t phi) =
  FmBExistsPrec sigma (tm_subst sub t) (fm_subst (up_tm sub) phi).
Proof.
  intros; unfold FmBExistsPrec, FmPrec; simpl.
  rewrite up_tm_tm_shift; reflexivity.
Qed.

Lemma fm_ren_conj_list : forall xi Delta,
  fm_ren xi (conj_list Delta) = conj_list (map (fm_ren xi) Delta).
Proof.
  intros xi Delta; induction Delta as [|psi Delta' IH]; simpl; [reflexivity |].
  rewrite IH; reflexivity.
Qed.

Lemma fm_shift_conj_list : forall Delta,
  fm_shift (conj_list Delta) = conj_list (map fm_shift Delta).
Proof.
  apply fm_ren_conj_list.
Qed.

Lemma fm_subst_conj_list : forall sub Delta,
  fm_subst sub (conj_list Delta) = conj_list (map (fm_subst sub) Delta).
Proof.
  intros sub Delta; induction Delta as [|psi Delta' IH]; simpl; [reflexivity |].
  rewrite IH; reflexivity.
Qed.

(** ** Context-Indexed Formula Well-Formedness (Definition 3.1) *)

Inductive wf_fm : ctx -> fm -> Prop :=
| WF_Bot : forall G,
    wf_ctx G = true ->
    wf_fm G FmBot
| WF_Top : forall G,
    wf_ctx G = true ->
    wf_fm G FmTop
| WF_Eq : forall G sigma s t,
    has_type G s sigma ->
    has_type G t sigma ->
    wf_fm G (FmEq sigma s t)
| WF_Sub : forall G sigma tau s t,
    has_type G s sigma ->
    has_type G t tau ->
    wf_fm G (FmSub sigma tau s t)
| WF_And : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    wf_fm G (FmAnd phi psi)
| WF_Or : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    wf_fm G (FmOr phi psi)
| WF_Imp : forall G phi psi,
    wf_fm G phi ->
    wf_fm G psi ->
    wf_fm G (FmImp phi psi)
| WF_Forall : forall G sigma phi,
    is_closed sigma = true ->
    wf_fm (sigma :: G) phi ->
    wf_fm G (FmForall sigma phi)
| WF_Exists : forall G sigma phi,
    is_closed sigma = true ->
    wf_fm (sigma :: G) phi ->
    wf_fm G (FmExists sigma phi).

Lemma wf_fm_wf_ctx : forall G phi,
  wf_fm G phi ->
  wf_ctx G = true.
Proof.
  intros G phi H; induction H; auto;
    try (eapply has_type_wf_ctx; eauto; fail).
  - unfold wf_ctx in *; simpl in IHwf_fm.
    apply andb_true_iff in IHwf_fm as [_ Hwf]; exact Hwf.
  - unfold wf_ctx in *; simpl in IHwf_fm.
    apply andb_true_iff in IHwf_fm as [_ Hwf]; exact Hwf.
Qed.

Lemma wf_fm_ren : forall G1 G2 xi phi,
  wf_fm G1 phi ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> nth_error G2 (xi x) = Some a) ->
  wf_fm G2 (fm_ren xi phi).
Proof.
  intros G1 G2 xi phi Hwf.
  revert G2 xi.
  induction Hwf; intros G2 xi Hctx2 Hxi; simpl.
  - apply WF_Bot; exact Hctx2.
  - apply WF_Top; exact Hctx2.
  - apply WF_Eq; eapply has_type_ren; eauto.
  - apply WF_Sub; eapply has_type_ren; eauto.
  - apply WF_And; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Or; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Imp; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Forall; [exact H |].
    apply IHHwf; [unfold wf_ctx in *; simpl; rewrite H, Hctx2; reflexivity |].
    intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
  - apply WF_Exists; [exact H |].
    apply IHHwf; [unfold wf_ctx in *; simpl; rewrite H, Hctx2; reflexivity |].
    intros [|x] a Hnth; simpl in *; [exact Hnth | apply Hxi; exact Hnth].
Qed.

Lemma wf_fm_weaken : forall G rho phi,
  is_closed rho = true ->
  wf_fm G phi ->
  wf_fm (rho :: G) (fm_shift phi).
Proof.
  intros G rho phi Hrho Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx.
  apply (wf_fm_ren G (rho :: G) S phi Hphi).
  - unfold wf_ctx in *; simpl; rewrite Hrho, Hctx; reflexivity.
  - intros x a Hnth; simpl; exact Hnth.
Qed.

Lemma has_type_subst_gen : forall G1 G2 sub t s,
  has_type G1 t s ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  has_type G2 (tm_subst sub t) s.
Proof.
  intros G1 G2 sub t s Ht Hctx Hsub.
  eapply (proj1 has_type_subst_mut); eauto.
Qed.

Lemma wf_fm_subst : forall G1 G2 sub phi,
  wf_fm G1 phi ->
  wf_ctx G2 = true ->
  (forall x a, nth_error G1 x = Some a -> has_type G2 (sub x) a) ->
  wf_fm G2 (fm_subst sub phi).
Proof.
  intros G1 G2 sub phi Hwf.
  revert G2 sub.
  induction Hwf; intros G2 sub Hctx2 Hsub; simpl.
  - apply WF_Bot; exact Hctx2.
  - apply WF_Top; exact Hctx2.
  - apply WF_Eq; eapply has_type_subst_gen; eauto.
  - apply WF_Sub; eapply has_type_subst_gen; eauto.
  - apply WF_And; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Or; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Imp; [apply IHHwf1 | apply IHHwf2]; auto.
  - apply WF_Forall; [exact H |].
    assert (Hctx' : wf_ctx (sigma :: G2) = true)
      by (unfold wf_ctx in *; simpl; rewrite H, Hctx2; reflexivity).
    apply IHHwf; [exact Hctx' |].
    intros [|x] a Hnth; simpl in *.
    + inversion Hnth; subst. apply T_Var; [exact Hctx' | reflexivity].
    + apply has_type_weaken; [exact H | apply Hsub; exact Hnth].
  - apply WF_Exists; [exact H |].
    assert (Hctx' : wf_ctx (sigma :: G2) = true)
      by (unfold wf_ctx in *; simpl; rewrite H, Hctx2; reflexivity).
    apply IHHwf; [exact Hctx' |].
    intros [|x] a Hnth; simpl in *.
    + inversion Hnth; subst. apply T_Var; [exact Hctx' | reflexivity].
    + apply has_type_weaken; [exact H | apply Hsub; exact Hnth].
Qed.

Lemma wf_fm_subst0 : forall G sigma arg phi,
  wf_fm (sigma :: G) phi ->
  has_type G arg sigma ->
  wf_fm G (fm_subst0 arg phi).
Proof.
  intros G sigma arg phi Hphi Harg.
  pose proof (has_type_wf_ctx _ _ _ Harg) as Hctx.
  unfold fm_subst0.
  apply (wf_fm_subst (sigma :: G) G _ phi Hphi Hctx).
  intros [|x] a Hnth; simpl in *.
  - inversion Hnth; subst; exact Harg.
  - apply T_Var; [exact Hctx | exact Hnth].
Qed.

(** Derived well-formedness lemmas for formula abbreviations *)

Lemma wf_fm_Not : forall G phi,
  wf_fm G phi -> wf_fm G (FmNot phi).
Proof.
  intros G phi Hphi.
  apply WF_Imp; [exact Hphi | apply WF_Bot, (wf_fm_wf_ctx _ _ Hphi)].
Qed.

Lemma wf_fm_Iff : forall G phi psi,
  wf_fm G phi -> wf_fm G psi -> wf_fm G (FmIff phi psi).
Proof.
  intros G phi psi H1 H2.
  apply WF_And; apply WF_Imp; auto.
Qed.

Lemma wf_fm_GuardEq : forall G sigma tau phi,
  wf_ctx G = true ->
  (sigma = tau -> wf_fm G phi) ->
  wf_fm G (FmGuardEq sigma tau phi).
Proof.
  intros G sigma tau phi Hctx Hphi.
  unfold FmGuardEq.
  destruct (ty_eqb sigma tau) eqn:E.
  - apply ty_eqb_eq in E; apply Hphi; exact E.
  - apply WF_Bot; exact Hctx.
Qed.

Lemma wf_fm_StrictSub : forall G sigma tau s t,
  has_type G s sigma ->
  has_type G t tau ->
  wf_fm G (FmStrictSub sigma tau s t).
Proof.
  intros G sigma tau s t Hs Ht.
  unfold FmStrictSub.
  destruct (ty_eqb sigma tau) eqn:E.
  - apply ty_eqb_eq in E; subst tau.
    apply WF_And; [apply WF_Sub; auto | apply wf_fm_Not, WF_Eq; auto].
  - apply WF_Sub; auto.
Qed.

Lemma wf_fm_BForallSub : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBForallSub sigma tau t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Forall; [exact Hsig |].
  apply WF_Imp; [| exact Hphi].
  apply WF_Sub.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_BExistsSub : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBExistsSub sigma tau t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Exists; [exact Hsig |].
  apply WF_And; [| exact Hphi].
  apply WF_Sub.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_BForallStrictSub : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBForallStrictSub sigma tau t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Forall; [exact Hsig |].
  apply WF_Imp; [| exact Hphi].
  apply wf_fm_StrictSub.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_BExistsStrictSub : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBExistsStrictSub sigma tau t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Exists; [exact Hsig |].
  apply WF_And; [| exact Hphi].
  apply wf_fm_StrictSub.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_Prec : forall G sigma tau s t,
  has_type G s sigma ->
  has_type G t tau ->
  wf_fm G (FmPrec s t).
Proof.
  intros G sigma tau s t Hs Ht.
  apply WF_Sub; eapply T_Norm; eauto.
Qed.

Lemma wf_fm_BForallPrec : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBForallPrec sigma t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Forall; [exact Hsig |].
  apply WF_Imp; [| exact Hphi].
  eapply wf_fm_Prec.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_BExistsPrec : forall G sigma tau t phi,
  is_closed sigma = true ->
  has_type G t tau ->
  wf_fm (sigma :: G) phi ->
  wf_fm G (FmBExistsPrec sigma t phi).
Proof.
  intros G sigma tau t phi Hsig Ht Hphi.
  pose proof (wf_fm_wf_ctx _ _ Hphi) as Hctx'.
  apply WF_Exists; [exact Hsig |].
  apply WF_And; [| exact Hphi].
  eapply wf_fm_Prec.
  - apply T_Var; [exact Hctx' | reflexivity].
  - apply has_type_weaken; [exact Hsig | exact Ht].
Qed.

Lemma wf_fm_conj_list : forall G Delta,
  wf_ctx G = true ->
  Forall (wf_fm G) Delta ->
  wf_fm G (conj_list Delta).
Proof.
  intros G Delta Hctx H; induction H; simpl.
  - apply WF_Top; exact Hctx.
  - apply WF_And; auto.
Qed.

(** ** The Substructure-Bounded Class [\Delta^{\sqsubset}_0] (Definition 3.1) *)

Inductive is_Delta0 : fm -> Prop :=
| D0_Bot : is_Delta0 FmBot
| D0_Top : is_Delta0 FmTop
| D0_Eq  : forall sigma s t, is_Delta0 (FmEq sigma s t)
| D0_Sub : forall sigma tau s t, is_Delta0 (FmSub sigma tau s t)
| D0_And : forall phi psi, is_Delta0 phi -> is_Delta0 psi -> is_Delta0 (FmAnd phi psi)
| D0_Or  : forall phi psi, is_Delta0 phi -> is_Delta0 psi -> is_Delta0 (FmOr phi psi)
| D0_Imp : forall phi psi, is_Delta0 phi -> is_Delta0 psi -> is_Delta0 (FmImp phi psi)
| D0_BForallSub : forall sigma tau t phi,
    is_Delta0 phi ->
    is_Delta0 (FmBForallSub sigma tau t phi)
| D0_BExistsSub : forall sigma tau t phi,
    is_Delta0 phi ->
    is_Delta0 (FmBExistsSub sigma tau t phi)
| D0_BForallStrictSub : forall sigma tau t phi,
    is_Delta0 phi ->
    is_Delta0 (FmBForallStrictSub sigma tau t phi)
| D0_BExistsStrictSub : forall sigma tau t phi,
    is_Delta0 phi ->
    is_Delta0 (FmBExistsStrictSub sigma tau t phi).

Lemma is_Delta0_Not : forall phi,
  is_Delta0 phi -> is_Delta0 (FmNot phi).
Proof.
  intros phi H; apply D0_Imp; [exact H | apply D0_Bot].
Qed.

Lemma is_Delta0_Iff : forall phi psi,
  is_Delta0 phi -> is_Delta0 psi -> is_Delta0 (FmIff phi psi).
Proof.
  intros phi psi H1 H2; apply D0_And; apply D0_Imp; auto.
Qed.

Lemma is_Delta0_GuardEq : forall sigma tau phi,
  is_Delta0 phi -> is_Delta0 (FmGuardEq sigma tau phi).
Proof.
  intros sigma tau phi H; unfold FmGuardEq; destruct (ty_eqb sigma tau); [exact H | apply D0_Bot].
Qed.

Lemma is_Delta0_StrictSub : forall sigma tau s t,
  is_Delta0 (FmStrictSub sigma tau s t).
Proof.
  intros sigma tau s t; unfold FmStrictSub.
  destruct (ty_eqb sigma tau).
  - apply D0_And; [apply D0_Sub | apply is_Delta0_Not, D0_Eq].
  - apply D0_Sub.
Qed.

Lemma is_Delta0_Prec : forall s t,
  is_Delta0 (FmPrec s t).
Proof.
  intros s t; apply D0_Sub.
Qed.

Lemma is_Delta0_ren : forall phi xi,
  is_Delta0 phi ->
  is_Delta0 (fm_ren xi phi).
Proof.
  intros phi xi H; revert xi; induction H; intro xi;
    try (simpl; constructor; auto; fail).
  - rewrite fm_ren_BForallSub; apply D0_BForallSub, IHis_Delta0.
  - rewrite fm_ren_BExistsSub; apply D0_BExistsSub, IHis_Delta0.
  - rewrite fm_ren_BForallStrictSub; apply D0_BForallStrictSub, IHis_Delta0.
  - rewrite fm_ren_BExistsStrictSub; apply D0_BExistsStrictSub, IHis_Delta0.
Qed.

Lemma is_Delta0_shift : forall phi,
  is_Delta0 phi ->
  is_Delta0 (fm_shift phi).
Proof.
  intros phi H; apply is_Delta0_ren; exact H.
Qed.

Lemma is_Delta0_subst : forall phi sub,
  is_Delta0 phi ->
  is_Delta0 (fm_subst sub phi).
Proof.
  intros phi sub H; revert sub; induction H; intro sub;
    try (simpl; constructor; auto; fail).
  - rewrite fm_subst_BForallSub; apply D0_BForallSub, IHis_Delta0.
  - rewrite fm_subst_BExistsSub; apply D0_BExistsSub, IHis_Delta0.
  - rewrite fm_subst_BForallStrictSub; apply D0_BForallStrictSub, IHis_Delta0.
  - rewrite fm_subst_BExistsStrictSub; apply D0_BExistsStrictSub, IHis_Delta0.
Qed.

Lemma is_Delta0_subst0 : forall arg phi,
  is_Delta0 phi ->
  is_Delta0 (fm_subst0 arg phi).
Proof.
  intros arg phi H; apply is_Delta0_subst; exact H.
Qed.

(** *** Linear-Time Boolean Checker for [\Delta^{\sqsubset}_0] (Section 8.1(4)) *)

Fixpoint is_Delta0_b (phi : fm) : bool :=
  match phi with
  | FmBot | FmTop | FmEq _ _ _ | FmSub _ _ _ _ => true
  | FmAnd a b | FmOr a b | FmImp a b => is_Delta0_b a && is_Delta0_b b
  | FmForall sigma body =>
      match body with
      | FmImp (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sigma sig1 && negb (uses_var 0 u) && is_Delta0_b psi
      | FmImp (FmAnd (FmSub sig1 sig2 (TmVar 0) u1)
                     (FmImp (FmEq sig3 (TmVar 0) u2) FmBot)) psi =>
          ty_eqb sigma sig1 && ty_eqb sigma sig2 && ty_eqb sigma sig3 &&
          tm_eqb u1 u2 && negb (uses_var 0 u1) && is_Delta0_b psi
      | _ => false
      end
  | FmExists sigma body =>
      match body with
      | FmAnd (FmSub sig1 _ (TmVar 0) u) psi =>
          ty_eqb sigma sig1 && negb (uses_var 0 u) && is_Delta0_b psi
      | FmAnd (FmAnd (FmSub sig1 sig2 (TmVar 0) u1)
                     (FmImp (FmEq sig3 (TmVar 0) u2) FmBot)) psi =>
          ty_eqb sigma sig1 && ty_eqb sigma sig2 && ty_eqb sigma sig3 &&
          tm_eqb u1 u2 && negb (uses_var 0 u1) && is_Delta0_b psi
      | _ => false
      end
  end.

Lemma is_Delta0_implies_b : forall phi,
  is_Delta0 phi -> is_Delta0_b phi = true.
Proof.
  induction 1; simpl; auto.
  - rewrite IHis_Delta0_1, IHis_Delta0_2; reflexivity.
  - rewrite IHis_Delta0_1, IHis_Delta0_2; reflexivity.
  - rewrite IHis_Delta0_1, IHis_Delta0_2; reflexivity.
  - rewrite ty_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
  - rewrite ty_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
  - unfold FmBForallStrictSub, FmStrictSub.
    destruct (ty_eqb sigma tau) eqn:Est; simpl.
    + rewrite !ty_eqb_refl, tm_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
    + rewrite ty_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
  - unfold FmBExistsStrictSub, FmStrictSub.
    destruct (ty_eqb sigma tau) eqn:Est; simpl.
    + rewrite !ty_eqb_refl, tm_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
    + rewrite ty_eqb_refl, uses_var_tm_shift, IHis_Delta0; reflexivity.
Qed.

Lemma is_Delta0_b_implies : forall phi,
  is_Delta0_b phi = true -> is_Delta0 phi.
Proof.
  assert (Hgen : forall n phi, fm_size phi <= n -> is_Delta0_b phi = true -> is_Delta0 phi).
  { induction n as [|n IH]; intros phi Hsz Hb; [destruct phi; simpl in Hsz; lia |].
    destruct phi as [| | sig s t | sig tau s t | a b | a b | a b | sig body | sig body];
      simpl in Hb, Hsz.
    - apply D0_Bot.
    - apply D0_Top.
    - apply D0_Eq.
    - apply D0_Sub.
    - apply andb_true_iff in Hb as [H1 H2].
      apply D0_And; [apply IH; [lia | exact H1] | apply IH; [lia | exact H2]].
    - apply andb_true_iff in Hb as [H1 H2].
      apply D0_Or; [apply IH; [lia | exact H1] | apply IH; [lia | exact H2]].
    - apply andb_true_iff in Hb as [H1 H2].
      apply D0_Imp; [apply IH; [lia | exact H1] | apply IH; [lia | exact H2]].
    - destruct body as [| | | | | | guard psi | |]; try discriminate.
      destruct guard as [| | | sig1 tau1 v0 u | g1 g2 | | | |]; try discriminate.
      + destruct v0; try discriminate.
        destruct n0; try discriminate.
        apply andb_true_iff in Hb as [H12 Hpsi].
        apply andb_true_iff in H12 as [Heq Hnu].
        apply ty_eqb_eq in Heq; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply D0_BForallSub, IH; [simpl in Hsz; lia | exact Hpsi].
      + destruct g1 as [| | | sig1 sig2 v0 u1 | | | | |]; try discriminate.
        destruct v0; try discriminate.
        destruct n0; try discriminate.
        destruct g2 as [| | | | | | eqf botf | |]; try discriminate.
        destruct eqf as [| | sig3 v1 u2 | | | | | |]; try discriminate.
        destruct v1; try discriminate.
        destruct n0; try discriminate.
        destruct botf; try discriminate.
        apply andb_true_iff in Hb as [H15 Hpsi].
        apply andb_true_iff in H15 as [H14 Hnu].
        apply andb_true_iff in H14 as [H13 Hu12].
        apply andb_true_iff in H13 as [H12 Es3].
        apply andb_true_iff in H12 as [Es1 Es2].
        apply ty_eqb_eq in Es1; apply ty_eqb_eq in Es2; apply ty_eqb_eq in Es3.
        apply tm_eqb_eq in Hu12; subst sig1 sig2 sig3 u2.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u1 Hnu).
        assert (Hfold :
          FmForall sig
            (FmImp (FmAnd (FmSub sig sig (TmVar 0) (tm_shift (unshift_tm 0 u1)))
                          (FmImp (FmEq sig (TmVar 0) (tm_shift (unshift_tm 0 u1))) FmBot))
                   psi) =
          FmBForallStrictSub sig sig (unshift_tm 0 u1) psi).
        { unfold FmBForallStrictSub, FmStrictSub. rewrite ty_eqb_refl; reflexivity. }
        rewrite Hfold.
        apply D0_BForallStrictSub, IH; [simpl in Hsz; lia | exact Hpsi].
    - destruct body as [| | | | guard psi | | | |]; try discriminate.
      destruct guard as [| | | sig1 tau1 v0 u | g1 g2 | | | |]; try discriminate.
      + destruct v0; try discriminate.
        destruct n0; try discriminate.
        apply andb_true_iff in Hb as [H12 Hpsi].
        apply andb_true_iff in H12 as [Heq Hnu].
        apply ty_eqb_eq in Heq; subst sig1.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u Hnu).
        apply D0_BExistsSub, IH; [simpl in Hsz; lia | exact Hpsi].
      + destruct g1 as [| | | sig1 sig2 v0 u1 | | | | |]; try discriminate.
        destruct v0; try discriminate.
        destruct n0; try discriminate.
        destruct g2 as [| | | | | | eqf botf | |]; try discriminate.
        destruct eqf as [| | sig3 v1 u2 | | | | | |]; try discriminate.
        destruct v1; try discriminate.
        destruct n0; try discriminate.
        destruct botf; try discriminate.
        apply andb_true_iff in Hb as [H15 Hpsi].
        apply andb_true_iff in H15 as [H14 Hnu].
        apply andb_true_iff in H14 as [H13 Hu12].
        apply andb_true_iff in H13 as [H12 Es3].
        apply andb_true_iff in H12 as [Es1 Es2].
        apply ty_eqb_eq in Es1; apply ty_eqb_eq in Es2; apply ty_eqb_eq in Es3.
        apply tm_eqb_eq in Hu12; subst sig1 sig2 sig3 u2.
        apply negb_true_iff in Hnu.
        rewrite <- (tm_shift_unshift0 u1 Hnu).
        assert (Hfold :
          FmExists sig
            (FmAnd (FmAnd (FmSub sig sig (TmVar 0) (tm_shift (unshift_tm 0 u1)))
                          (FmImp (FmEq sig (TmVar 0) (tm_shift (unshift_tm 0 u1))) FmBot))
                   psi) =
          FmBExistsStrictSub sig sig (unshift_tm 0 u1) psi).
        { unfold FmBExistsStrictSub, FmStrictSub. rewrite ty_eqb_refl; reflexivity. }
        rewrite Hfold.
        apply D0_BExistsStrictSub, IH; [simpl in Hsz; lia | exact Hpsi]. }
  intros phi Hb; apply (Hgen (fm_size phi)); [lia | exact Hb].
Qed.

Theorem is_Delta0_b_iff : forall phi,
  is_Delta0_b phi = true <-> is_Delta0 phi.
Proof.
  intro phi; split; [apply is_Delta0_b_implies | apply is_Delta0_implies_b].
Qed.

(** ** The Multi-Sorted Bounded Hierarchy [\Sigma^{\prec}_i, \Pi^{\prec}_i] (Definition 7.1) *)

Inductive is_SigmaPrec : nat -> fm -> Prop :=
| SP_Zero : forall phi,
    is_Delta0 phi ->
    is_SigmaPrec 0 phi
| SP_FromPrevSigma : forall i phi,
    is_SigmaPrec i phi ->
    is_SigmaPrec (S i) phi
| SP_FromPrevPi : forall i phi,
    is_PiPrec i phi ->
    is_SigmaPrec (S i) phi
| SP_And : forall i phi psi,
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) psi ->
    is_SigmaPrec (S i) (FmAnd phi psi)
| SP_Or : forall i phi psi,
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) psi ->
    is_SigmaPrec (S i) (FmOr phi psi)
| SP_Imp : forall i psi phi,
    is_PiPrec (S i) psi ->
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) (FmImp psi phi)
| SP_BForallSub : forall i sigma tau s phi,
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) (FmBForallSub sigma tau s phi)
| SP_BExistsSub : forall i sigma tau s phi,
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) (FmBExistsSub sigma tau s phi)
| SP_BExistsPrec : forall i sigma t phi,
    is_SigmaPrec (S i) phi ->
    is_SigmaPrec (S i) (FmBExistsPrec sigma t phi)

with is_PiPrec : nat -> fm -> Prop :=
| PP_Zero : forall phi,
    is_Delta0 phi ->
    is_PiPrec 0 phi
| PP_FromPrevSigma : forall i phi,
    is_SigmaPrec i phi ->
    is_PiPrec (S i) phi
| PP_FromPrevPi : forall i phi,
    is_PiPrec i phi ->
    is_PiPrec (S i) phi
| PP_And : forall i phi psi,
    is_PiPrec (S i) phi ->
    is_PiPrec (S i) psi ->
    is_PiPrec (S i) (FmAnd phi psi)
| PP_Or : forall i phi psi,
    is_PiPrec (S i) phi ->
    is_PiPrec (S i) psi ->
    is_PiPrec (S i) (FmOr phi psi)
| PP_Imp : forall i phi psi,
    is_SigmaPrec (S i) phi ->
    is_PiPrec (S i) psi ->
    is_PiPrec (S i) (FmImp phi psi)
| PP_BForallSub : forall i sigma tau s phi,
    is_PiPrec (S i) phi ->
    is_PiPrec (S i) (FmBForallSub sigma tau s phi)
| PP_BExistsSub : forall i sigma tau s phi,
    is_PiPrec (S i) phi ->
    is_PiPrec (S i) (FmBExistsSub sigma tau s phi)
| PP_BForallPrec : forall i sigma t phi,
    is_PiPrec (S i) phi ->
    is_PiPrec (S i) (FmBForallPrec sigma t phi).

Scheme is_SigmaPrec_mut := Induction for is_SigmaPrec Sort Prop
  with is_PiPrec_mut := Induction for is_PiPrec Sort Prop.
Combined Scheme is_PH_comb from is_SigmaPrec_mut, is_PiPrec_mut.

(** Strict prenex classes [\hat{\Sigma}^{\prec}_i] and [\hat{\Pi}^{\prec}_i]
    (Definition 7.1(3)) *)
Inductive is_HatSigmaPrec : nat -> fm -> Prop :=
| HSP_Zero : forall phi,
    is_Delta0 phi ->
    is_HatSigmaPrec 0 phi
| HSP_FromPrevSigma : forall i phi,
    is_HatSigmaPrec i phi ->
    is_HatSigmaPrec (S i) phi
| HSP_FromPrevPi : forall i phi,
    is_HatPiPrec i phi ->
    is_HatSigmaPrec (S i) phi
| HSP_Step : forall i sigma t phi,
    is_HatSigmaPrec (S i) phi ->
    is_HatSigmaPrec (S i) (FmBExistsPrec sigma t phi)

with is_HatPiPrec : nat -> fm -> Prop :=
| HPP_Zero : forall phi,
    is_Delta0 phi ->
    is_HatPiPrec 0 phi
| HPP_FromPrevSigma : forall i phi,
    is_HatSigmaPrec i phi ->
    is_HatPiPrec (S i) phi
| HPP_FromPrevPi : forall i phi,
    is_HatPiPrec i phi ->
    is_HatPiPrec (S i) phi
| HPP_Step : forall i sigma t phi,
    is_HatPiPrec (S i) phi ->
    is_HatPiPrec (S i) (FmBForallPrec sigma t phi).

Scheme is_HatSigmaPrec_mut := Induction for is_HatSigmaPrec Sort Prop
  with is_HatPiPrec_mut := Induction for is_HatPiPrec Sort Prop.
Combined Scheme is_HatPH_comb from is_HatSigmaPrec_mut, is_HatPiPrec_mut.

Lemma is_SigmaPrec_zero_iff : forall phi,
  is_SigmaPrec 0 phi <-> is_Delta0 phi.
Proof.
  intro phi; split.
  - intro H; inversion H; assumption.
  - apply SP_Zero.
Qed.

Lemma is_PiPrec_zero_iff : forall phi,
  is_PiPrec 0 phi <-> is_Delta0 phi.
Proof.
  intro phi; split.
  - intro H; inversion H; assumption.
  - apply PP_Zero.
Qed.

Lemma is_Delta0_in_PH : forall i phi,
  is_Delta0 phi ->
  is_SigmaPrec i phi /\ is_PiPrec i phi.
Proof.
  induction i as [|i IH]; intros phi H0.
  - split; [apply SP_Zero | apply PP_Zero]; exact H0.
  - destruct (IH phi H0) as [HS HP].
    split; [apply SP_FromPrevSigma; exact HS | apply PP_FromPrevPi; exact HP].
Qed.

Lemma is_HatPH_in_PH :
  (forall i phi, is_HatSigmaPrec i phi -> is_SigmaPrec i phi) /\
  (forall i phi, is_HatPiPrec i phi -> is_PiPrec i phi).
Proof.
  apply is_HatPH_comb.
  - intros phi H0; apply SP_Zero; exact H0.
  - intros i phi _ IH; apply SP_FromPrevSigma; exact IH.
  - intros i phi _ IH; apply SP_FromPrevPi; exact IH.
  - intros i sigma t phi _ IH; apply SP_BExistsPrec; exact IH.
  - intros phi H0; apply PP_Zero; exact H0.
  - intros i phi _ IH; apply PP_FromPrevSigma; exact IH.
  - intros i phi _ IH; apply PP_FromPrevPi; exact IH.
  - intros i sigma t phi _ IH; apply PP_BForallPrec; exact IH.
Qed.

Lemma is_PH_ren :
  (forall i phi, is_SigmaPrec i phi -> forall xi, is_SigmaPrec i (fm_ren xi phi)) /\
  (forall i phi, is_PiPrec i phi -> forall xi, is_PiPrec i (fm_ren xi phi)).
Proof.
  apply is_PH_comb.
  - intros phi H0 xi; apply SP_Zero, is_Delta0_ren; exact H0.
  - intros i phi _ IH xi; apply SP_FromPrevSigma, IH.
  - intros i phi _ IH xi; apply SP_FromPrevPi, IH.
  - intros i phi psi _ IH1 _ IH2 xi; simpl; apply SP_And; auto.
  - intros i phi psi _ IH1 _ IH2 xi; simpl; apply SP_Or; auto.
  - intros i psi phi _ IH1 _ IH2 xi; simpl; apply SP_Imp; auto.
  - intros i sigma tau s phi _ IH xi; rewrite fm_ren_BForallSub; apply SP_BForallSub, IH.
  - intros i sigma tau s phi _ IH xi; rewrite fm_ren_BExistsSub; apply SP_BExistsSub, IH.
  - intros i sigma t phi _ IH xi; rewrite fm_ren_BExistsPrec; apply SP_BExistsPrec, IH.
  - intros phi H0 xi; apply PP_Zero, is_Delta0_ren; exact H0.
  - intros i phi _ IH xi; apply PP_FromPrevSigma, IH.
  - intros i phi _ IH xi; apply PP_FromPrevPi, IH.
  - intros i phi psi _ IH1 _ IH2 xi; simpl; apply PP_And; auto.
  - intros i phi psi _ IH1 _ IH2 xi; simpl; apply PP_Or; auto.
  - intros i phi psi _ IH1 _ IH2 xi; simpl; apply PP_Imp; auto.
  - intros i sigma tau s phi _ IH xi; rewrite fm_ren_BForallSub; apply PP_BForallSub, IH.
  - intros i sigma tau s phi _ IH xi; rewrite fm_ren_BExistsSub; apply PP_BExistsSub, IH.
  - intros i sigma t phi _ IH xi; rewrite fm_ren_BForallPrec; apply PP_BForallPrec, IH.
Qed.

Lemma is_PH_subst :
  (forall i phi, is_SigmaPrec i phi -> forall sub, is_SigmaPrec i (fm_subst sub phi)) /\
  (forall i phi, is_PiPrec i phi -> forall sub, is_PiPrec i (fm_subst sub phi)).
Proof.
  apply is_PH_comb.
  - intros phi H0 sub; apply SP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply SP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply SP_FromPrevPi, IH.
  - intros i phi psi _ IH1 _ IH2 sub; simpl; apply SP_And; auto.
  - intros i phi psi _ IH1 _ IH2 sub; simpl; apply SP_Or; auto.
  - intros i psi phi _ IH1 _ IH2 sub; simpl; apply SP_Imp; auto.
  - intros i sigma tau s phi _ IH sub; rewrite fm_subst_BForallSub; apply SP_BForallSub, IH.
  - intros i sigma tau s phi _ IH sub; rewrite fm_subst_BExistsSub; apply SP_BExistsSub, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BExistsPrec; apply SP_BExistsPrec, IH.
  - intros phi H0 sub; apply PP_Zero, is_Delta0_subst; exact H0.
  - intros i phi _ IH sub; apply PP_FromPrevSigma, IH.
  - intros i phi _ IH sub; apply PP_FromPrevPi, IH.
  - intros i phi psi _ IH1 _ IH2 sub; simpl; apply PP_And; auto.
  - intros i phi psi _ IH1 _ IH2 sub; simpl; apply PP_Or; auto.
  - intros i phi psi _ IH1 _ IH2 sub; simpl; apply PP_Imp; auto.
  - intros i sigma tau s phi _ IH sub; rewrite fm_subst_BForallSub; apply PP_BForallSub, IH.
  - intros i sigma tau s phi _ IH sub; rewrite fm_subst_BExistsSub; apply PP_BExistsSub, IH.
  - intros i sigma t phi _ IH sub; rewrite fm_subst_BForallPrec; apply PP_BForallPrec, IH.
Qed.

(** Unbounded [\Sigma_1(\Delta^{\sqsubset}_0)] and [\Pi_2(\Delta^{\sqsubset}_0)]
    formula classes (Definition 3.1, end) *)
Inductive is_Sigma1_Delta0 : fm -> Prop :=
| S1D0_Base : forall phi, is_Delta0 phi -> is_Sigma1_Delta0 phi
| S1D0_Exists : forall sigma phi, is_Sigma1_Delta0 phi -> is_Sigma1_Delta0 (FmExists sigma phi).

Inductive is_Pi2_Delta0 : fm -> Prop :=
| P2D0_Base : forall phi, is_Sigma1_Delta0 phi -> is_Pi2_Delta0 phi
| P2D0_Forall : forall sigma phi, is_Pi2_Delta0 phi -> is_Pi2_Delta0 (FmForall sigma phi).
