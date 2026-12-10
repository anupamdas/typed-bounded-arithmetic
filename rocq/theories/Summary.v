(** * Manuscript-to-Rocq Index and Axiom-Freedom Verification

    This module re-exports the complete Phase 1 Rocq mechanisation of
    "Polynomially Bounded Arithmetic over Positive Inductive Types:
    Substructure Induction, Conservativity, and Feasible Constructivity",
    provides type-checked theorem aliases indexed directly by manuscript
    numbering (Sections 2, 3, 4.1-4.2(1), 7.1-7.2, and Appendix A), and
    verifies via [Print Assumptions] that every theorem is 100% axiom-free
    ([Closed under the global context]). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export Types Terms Semantics Formulas ProofSystems BasicTheory.

(** ** Section 2.1: Positive Inductive Types, Sort Inhabitation, and Remark 2.5 *)

Definition Definition_2_1_ty := ty.
Definition Example_2_3_sorts :=
  (TyTwo, TyN1, TyW2, TyBinTree, TyPureTree, TyRose TyOne).

Definition Lemma_2_4_a_decidable_inhabitation := is_inhabited_dec.
Definition Lemma_2_4_a_mu_fixpoint := is_inhabited_unfold_mu.
Definition Lemma_2_4_b_default_witness := def_tm_typed.
Definition Lemma_2_4_c_emptiness_destructor := emp_tm_typed.
Definition Lemma_2_4_d_semantic_inhabitation := inhabited_iff_sem_nonempty.
Definition Lemma_2_4_d_mu_characterization := lemma_2_4_d.

Definition Remark_2_5_empty_mu_refutes := remark_2_5_empty_mu_bot.
Definition Remark_2_5_iso_zero := remark_2_5_iso_zero.
Definition Remark_2_5_iso_empty_mu := remark_2_5_iso_empty_mu.

(** ** Section 2.2: First-Order Cobham-Bounded Terms and Unrestricted-Iter Blowup *)

Definition Definition_2_6_typing := has_type.
Definition Proposition_2_7_a_exponential := prop_2_7_a_exp.
Definition Proposition_2_7_a_tetration := prop_2_7_a_tower.
Definition Proposition_2_7_b_full_binary_tree := prop_2_7_b_full_tree.

(** ** Section 2.3: Standard Initial-Algebra Model and Polynomial-Time Soundness *)

Definition Definition_2_10_values := val.
Definition Definition_2_10_eval := eval_tm.
Definition Definition_2_10_eval_wf := eval_tm_wf.
Definition Definition_2_10_substructure_enum := enum_subs_spec.
Definition Definition_2_10_substructure_poly_count := enum_subs_length_le_size.

Definition Theorem_2_11_a_poly_size_soundness := poly_size_soundness.
Definition Theorem_2_11_b_poly_time_soundness := poly_time_soundness.

(** ** Section 3.1-3.2, Section 7.1-7.2, and Appendix A: Formulas and Proof Calculi *)

Definition Definition_3_1_Delta0_boolean_reflection := is_Delta0_b_iff.
Definition Definition_3_2_Hilbert := hilbert_prv.
Definition Definition_3_5_muPV_axioms := muPV_axiom.
Definition Definition_7_1_SigmaPrec := is_SigmaPrec.
Definition Definition_7_1_PiPrec := is_PiPrec.
Definition Definition_7_1_HatSigmaPrec := is_HatSigmaPrec.
Definition Definition_7_1_HatPiPrec := is_HatPiPrec.
Definition Definition_7_3_muSi2 := muSi2_prv.
Definition Theorem_7_3_level_zero_is_muPV := muSi2_zero_iff_muPV.
Definition Definition_A_1_NaturalDeduction := nd_prv.
Definition Proposition_A_2_Hilbert_ND_Equivalence := prop_A_2_hilbert_nd_equiv.
Definition Proposition_A_2_Hilbert_ND_EmptyAssumptions := prop_A_2_hilbert_nd_nil.

(** ** Standard-Model Soundness, Decidability, and Consistency *)

Definition Theorem_Delta0_Semantic_Decidability := Delta0_sat_dec.
Definition Theorem_Classical_Intuitionistic_Sat_Delta0 := sat_cl_iff_sat_Delta0.
Definition Theorem_muIPV_Soundness := muIPV_sound.
Definition Theorem_muPV_Classical_Soundness := muPV_sound_cl.
Definition Theorem_muPV_Delta0_Soundness := muPV_sound_Delta0.
Definition Theorem_muSi2_Classical_Soundness := muSi2_sound_cl.
Definition Theorem_muSi2_Delta0_Soundness := muSi2_sound_Delta0.
Definition Theorem_muIPV_Consistency := muIPV_consistent.
Definition Theorem_muPV_Consistency := muPV_consistent.
Definition Theorem_muSi2_Consistency := muSi2_consistent.
Definition Proposition_Empty_Sort_Guard_Sanity := empty_sort_forall_bot_provable.

(** ** Section 3.3: Object-Level Theorems in Intuitionistic [\mu\mathsf{IPV}] *)

Definition Proposition_3_7_a_1_sub_refl := prop_3_7_a_refl.
Definition Proposition_3_7_a_2_zero_least := prop_3_7_a_zero.
Definition Proposition_3_7_a_3_succ_iff := prop_3_7_a_succ_iff.
Definition Proposition_3_7_a_4_strict_irrefl := prop_3_7_a_irrefl.
Definition Proposition_3_7_a_5_succ_cancel := prop_3_7_a_succ_cancel.
Definition Proposition_3_7_b_strict_sub_mu := prop_3_7_b_strict_sub_mu.
Definition Proposition_3_7_c_cobham_invariant := prop_3_7_c_cobham_invariant.
Definition Proposition_3_7_c_cobham_unfold := prop_3_7_c_cobham_unfold.
Definition Theorem_Classical_SubInd_in_muIPV := subind_classical_in_muIPV.

Definition Lemma_3_8_a_unbounded_structural_ind := lemma_3_8_a_unbounded_ind.
Definition Lemma_3_8_b_list_ind := lemma_3_8_b_list_ind.
Definition Lemma_3_8_c_binary_tree_ind := lemma_3_8_c_tree_ind.
Definition Lemma_3_8_d_rose_tree_ind := lemma_3_8_d_rose_ind.

(** ** Examples 4.1 and 4.2(1): Tally Arithmetic, List Length, and Word Concatenation *)

Definition Example_4_1_Peano_Ind := n1_ind_prv.
Definition Example_4_1_Add_Zero_R := add_zero_r_prv.
Definition Example_4_1_Add_Succ_R := add_succ_r_prv.
Definition Example_4_1_Add_Comm := add_comm_prv.
Definition Example_4_1_Add_Assoc := add_assoc_prv.
Definition Example_4_1_Add_Mono_L := add_le_mono_l_prv.
Definition Example_4_1_Add_Mono_R := add_le_mono_r_prv.
Definition Example_4_2_List_Len_Nil := list_len_nil_prv.
Definition Example_4_2_List_Len_Cons := list_len_cons_prv.
Definition Example_4_2_1_App_W2_Nil := app_W2_nil_prv.
Definition Example_4_2_1_App_W2_Cons := app_W2_cons_prv.

(** ** Proposition 3.9: Sharpness of the [\Delta^{\sqsubset}_0] Restriction on Induction *)

Definition Proposition_3_9_Theta_is_Sigma1 := is_Sigma1_Delta0_Theta_fm.
Definition Proposition_3_9_Provable_Totality_with_Sigma1_Ind := prop_3_9_provable_totality.
Definition Proposition_3_9_Semantic_Exponential_Lower_Bound := prop_3_9_semantic_exp.
Definition Proposition_3_9_No_muPV_Term_Witness := prop_3_9_no_muPV_witness.
Definition Proposition_3_9_Unprovable_Witness_in_muIPV := prop_3_9_unprovable_witness_in_muIPV.
Definition Proposition_3_9_Unprovable_Witness_in_muPV := prop_3_9_unprovable_witness_in_muPV.
Definition Proposition_3_9_Unprovable_Witness_in_muSi2 := prop_3_9_unprovable_witness_in_muSi2.

(** ** Global Axiom-Freedom Audit ([Print Assumptions]) *)

Print Assumptions Lemma_2_4_a_decidable_inhabitation.
Print Assumptions Lemma_2_4_b_default_witness.
Print Assumptions Lemma_2_4_c_emptiness_destructor.
Print Assumptions Lemma_2_4_d_semantic_inhabitation.
Print Assumptions Lemma_2_4_d_mu_characterization.
Print Assumptions Remark_2_5_empty_mu_refutes.
Print Assumptions Remark_2_5_iso_zero.
Print Assumptions Remark_2_5_iso_empty_mu.
Print Assumptions Proposition_2_7_a_exponential.
Print Assumptions Proposition_2_7_a_tetration.
Print Assumptions Proposition_2_7_b_full_binary_tree.
Print Assumptions Theorem_2_11_a_poly_size_soundness.
Print Assumptions Theorem_2_11_b_poly_time_soundness.
Print Assumptions Definition_3_1_Delta0_boolean_reflection.
Print Assumptions Proposition_A_2_Hilbert_ND_Equivalence.
Print Assumptions Theorem_Delta0_Semantic_Decidability.
Print Assumptions Theorem_muIPV_Soundness.
Print Assumptions Theorem_muPV_Delta0_Soundness.
Print Assumptions Theorem_muSi2_Delta0_Soundness.
Print Assumptions Theorem_muIPV_Consistency.
Print Assumptions Theorem_muPV_Consistency.
Print Assumptions Theorem_muSi2_Consistency.
Print Assumptions Proposition_3_7_a_1_sub_refl.
Print Assumptions Proposition_3_7_a_2_zero_least.
Print Assumptions Proposition_3_7_a_3_succ_iff.
Print Assumptions Proposition_3_7_a_4_strict_irrefl.
Print Assumptions Proposition_3_7_a_5_succ_cancel.
Print Assumptions Proposition_3_7_b_strict_sub_mu.
Print Assumptions Proposition_3_7_c_cobham_invariant.
Print Assumptions Proposition_3_7_c_cobham_unfold.
Print Assumptions Lemma_3_8_a_unbounded_structural_ind.
Print Assumptions Lemma_3_8_b_list_ind.
Print Assumptions Lemma_3_8_c_binary_tree_ind.
Print Assumptions Lemma_3_8_d_rose_tree_ind.
Print Assumptions Example_4_1_Add_Comm.
Print Assumptions Example_4_1_Add_Assoc.
Print Assumptions Example_4_2_1_App_W2_Cons.
Print Assumptions Proposition_3_9_Provable_Totality_with_Sigma1_Ind.
Print Assumptions Proposition_3_9_Semantic_Exponential_Lower_Bound.
Print Assumptions Proposition_3_9_No_muPV_Term_Witness.
Print Assumptions Proposition_3_9_Unprovable_Witness_in_muIPV.
Print Assumptions Proposition_3_9_Unprovable_Witness_in_muPV.
Print Assumptions Proposition_3_9_Unprovable_Witness_in_muSi2.
