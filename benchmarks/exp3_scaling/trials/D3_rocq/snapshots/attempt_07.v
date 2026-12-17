From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

About sub_refl_nd.
About sub_refl_gen_nd.
Search (muPV_axiom _ _ _ -> wf_fm _ _).
Search (nd_prv _ _ _ _ _ -> nd_prv _ _ _ _ (fm_subst _ _)).
Search (hilbert_prv _ _ _ _ -> hilbert_prv _ _ _ (fm_subst _ _)).
Print has_type.

Definition _tag_ax (G : ctx) (phi : fm) : Prop := G = G /\ phi = phi.

Goal forall G phi, muPV_axiom Intuitionistic G phi -> _tag_ax G phi.
  apply (@muPV_axiom_ind Intuitionistic _tag_ax).
  all: match goal with
       | |- ?T =>
         match T with
         | context[TmMap] =>
           match T with
           | context[has_type_branches] => idtac
           | _ => idtac "MAP:" T
           end
         | context[FmSub] =>
           match T with
           | context[TmIter] => idtac
           | context[SubInd_fm] => idtac
           | context[TmNorm] => idtac
           | context[FmAnd] => idtac
           | _ => idtac "SUB:" T
           end
         | _ => idtac
         end
       end.
