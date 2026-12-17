From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

About T_Map.
About T_Iter.
About nd_iff_l.
About nd_iff_r.
About nd_iff_intro.
Search (nd_prv _ _ _ _ (fm_subst _ _)).
Search (hilbert_prv _ _ _ (fm_subst _ _)).
Search (muIPV_prv _ (FmSub TyN1 TyN1 _ _)).

Definition _tag_ax (G : ctx) (phi : fm) : Prop := G = G /\ phi = phi.

Goal forall G phi, muPV_axiom Intuitionistic G phi -> _tag_ax G phi.
  apply (@muPV_axiom_ind Intuitionistic _tag_ax).
  all: match goal with
       | |- ?T =>
         match T with
         | context[TmMap] =>
           match T with
           | context[TyMu] => idtac
           | _ => idtac "MAP:" T
           end
         | _ => idtac
         end
       end.
