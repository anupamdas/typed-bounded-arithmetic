From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Import Types Terms Semantics Formulas ProofSystems BasicTheory KernelChecker.

Definition __fp : kfootprint := {| kfp_mode := Intuitionistic; kfp_tier := Tier_Delta0 |}.

About H_EqRefl.
About H_EqRepl.
About prv_to_ipv.
About ipv_to_prv.
About nd_eq_sym.
About ipv_eq_trans.
About nd_cut.
About nd_weaken1.
About sub_refl_nd.
About sub_refl_gen_nd.
Search fm_subst hilbert_prv.
Search fm_subst nd_prv.

Definition _tag_ax (G : ctx) (phi : fm) : Prop := G = G /\ phi = phi.
Definition _tag_nd (G : ctx) (Delta : list fm) (phi : fm) : Prop := G = G /\ Delta = Delta /\ phi = phi.

Goal (forall G phi, muPV_axiom Intuitionistic G phi -> _tag_ax G phi) /\
     (forall G Delta phi, nd_prv Intuitionistic (muPV_axiom Intuitionistic) G Delta phi -> _tag_nd G Delta phi).
  split; [ apply (@muPV_axiom_ind Intuitionistic _tag_ax)
         | apply (@nd_prv_ind Intuitionistic (muPV_axiom Intuitionistic) _tag_nd) ].
  all: match goal with
       | |- ?T =>
         match T with
         | context[_tag_ax] =>
           match T with
           | context[TmMap] => idtac "AX:" T
           | context[TmIter] => idtac "AX:" T
           | _ => idtac
           end
         | context[_tag_nd] =>
           match T with
           | context[FmEq] => idtac "ND:" T
           | context[FmExists] => idtac "ND:" T
           | context[Classical] => idtac "ND:" T
           | _ => idtac
           end
         | _ => idtac
         end
       end.
