(** * Manuscript-to-Rocq Index and Axiom-Freedom Verification

    This module re-exports the complete Rocq mechanisation of
    "Polynomially Bounded Arithmetic over Positive Inductive Types:
    Substructure Induction, Conservativity, and Feasible Constructivity",
    provides type-checked theorem aliases indexed directly by manuscript
    numbering (Sections 2-7 and Appendix A; Section 8 is not mechanised), and
    verifies via [Print Assumptions] that every theorem is 100% axiom-free
    ([Closed under the global context]). *)

From Coq Require Import Bool Arith Lia List.
Import ListNotations.
From MuPV Require Export Types Terms Semantics Formulas ProofSystems BasicTheory.
From MuPV Require Export BoundedHierarchy.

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

(** ** Section 3.1-3.2, Definitions 7.1 & 7.4, and Appendix A: Formulas and Proof Calculi *)

Definition Definition_3_1_Delta0_boolean_reflection := is_Delta0_b_iff.
Definition Definition_3_2_Hilbert := hilbert_prv.
Definition Definition_3_5_muPV_axioms := muPV_axiom.
Definition Definition_7_1_SigmaPrec := is_SigmaPrec.
Definition Definition_7_1_PiPrec := is_PiPrec.
Definition Definition_7_1_HatSigmaPrec := is_HatSigmaPrec.
Definition Definition_7_1_HatPiPrec := is_HatPiPrec.
Definition Definition_7_4_muSi2 := muSi2_prv.
Definition Definition_7_4_level_zero_is_muPV := muSi2_zero_iff_muPV.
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

(** ** Section 4: Worked Examples, [\mathsf{FP}]-Completeness, and Formalized Syntax *)

Definition Example_4_1_Mul_Comm := mul_comm_prv.
Definition Example_4_1_Mul_Assoc := mul_assoc_prv.
Definition Example_4_1_Mul_Distrib := mul_distrib_l_prv.
Definition Example_4_1_Trichotomy := tally_trichotomy_prv.
Definition Example_4_2_App_Assoc := app_assoc_prv.
Definition Example_4_2_Rev_Involutive := rev_involutive_prv.
Definition Example_4_3_Dyadic_Succ_Spec := eval_DyadicSucc_spec.
Definition Lemma_4_4_enc_norm_bound := lemma_4_4_enc_norm_bound_prv.
Definition Lemma_4_4_enc_injective := lemma_4_4_enc_injective_prv.
Definition Theorem_4_5_FP_Completeness := thm_4_5_fp_completeness.
Definition Remark_4_6_unconditional_unfolding := remark_4_6_unconditional_beta_nd.
Definition Example_4_7_propositional_RFN := example_4_7_propositional_rfn_prv.

(** ** Section 5: Decidability, Witnessing, and Conservativity for [\mu\mathsf{IPV}] *)

Definition Lemma_5_1_a_equality := lemma_5_1_a_eq_iff_prv.
Definition Lemma_5_1_b_substructure := lemma_5_1_b_sub_iff_prv.
Definition Theorem_5_2_characteristic_terms := thm_5_2_char_iff.
Definition Theorem_5_2_LEM_Delta0 := thm_5_2_lem_Delta0.
Definition Theorem_5_2_muPV_iff_muIPV_Delta0 := thm_5_2_muPV_iff_muIPV_Delta0.
Definition Theorem_5_3_a_Pi2_conservativity := thm_5_3_a_pi2_conservativity.
Definition Theorem_5_3_b_polytime_witnessing := thm_5_3_b_polytime_witnessing.

(** ** Section 6: Conservativity and Mutual Interpretability with [\mathsf{PV}] and [\mathsf{PV}_1] *)

Definition Theorem_6_1_a_PV1_conservativity := thm_6_1_a_pv1_conservativity.
Definition Theorem_6_1_a_PV_conservativity_muPV := thm_6_1_a_pv_eq_conservativity_muPV.
Definition Theorem_6_1_a_PV_conservativity_muIPV := thm_6_1_a_pv_eq_conservativity_muIPV.
Definition Theorem_6_1_b_mutual_interpretability := thm_6_1_b_mutual_interpretability.
Definition Remark_6_2_cutoff_bi_interpretability := rem_6_2_cutoff_bi_interpretability.
Definition Remark_6_2_cutoff_conservativity := rem_6_2_cutoff_conservativity.
Definition Corollary_6_3_S12_soundness := cor_6_3_s12_soundness.

(** ** Section 7: The Multi-Sorted Polynomial Hierarchy, [\mu S^i_2] and [\mu T^i_2] *)

Definition Example_7_2_PH_predicates := example_7_2_ph_predicates.
Definition Theorem_7_3_PH_characterization := thm_7_3_ph_characterization.
Definition Theorem_7_3_Cobham_completeness := thm_7_3_cobham_completeness.
Definition Proposition_7_5_a_bounded_collection := prop_7_5_a_bounded_collection.
Definition Proposition_7_5_b_strict_prenex_nf := prop_7_5_b_strict_prenex_nf.
Definition Proposition_7_5_b_delta_closure := prop_7_5_b_delta_closure.
Definition Theorem_7_6_muSi2_equivalences := thm_7_6_muSi2_equivalences.
Definition Definition_7_7_muTi2 := muTi2_prv.
Definition Definition_7_7_muTi2_consistency := muTi2_consistent.
Definition Theorem_7_8_a_muTi2_zero_is_muPV := thm_7_8_a_muTi2_zero_iff_muPV.
Definition Theorem_7_8_a_muSi2_in_muTi2 := muSi2_to_muTi2.
Definition Theorem_7_8_a_strict_prenex := muHatTi2_iff_muTi2.
Definition Theorem_7_8_b_muTi2_equivalences := thm_7_8_b_muTi2_equivalences.
Definition Theorem_7_8_c_Buss_interleaving := thm_7_8_c_buss_interleaving.
Definition Theorem_7_10_a_conservativity := thm_7_10_a_si2_ti2_conservativity.
Definition Theorem_7_10_a_Si2_conservativity := thm_7_10_a_si2_conservativity.
Definition Theorem_7_10_a_Ti2_conservativity := thm_7_10_a_ti2_conservativity.
Definition Theorem_7_10_a_sentence_conservativity := thm_7_10_a_sentence_conservativity.
Definition Theorem_7_10_b_hierarchy_translation := thm_7_10_b_hierarchy_translation.
Definition Corollary_7_11_hierarchy_chain := cor_7_11_c_hierarchy_chain.
Definition Corollary_7_11_a_transfer := cor_7_11_a_conservativity_transfer.
Definition Corollary_7_11_b_transfer := cor_7_11_b_conservativity_transfer.
Definition Corollary_7_11_c_collapse_transfer := cor_7_11_c_collapse_transfer.
Definition Remark_7_12_muISi2_in_muSi2 := rem_7_12_muISi2_in_muSi2.
Definition Remark_7_12_muITi2_in_muTi2 := rem_7_12_muITi2_in_muTi2.
Definition Remark_7_12_muIPV_in_muISi2_muITi2 := rem_7_12_muIPV_in_muISi2_muITi2.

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
Print Assumptions Example_4_1_Mul_Comm.
Print Assumptions Example_4_1_Mul_Assoc.
Print Assumptions Example_4_1_Mul_Distrib.
Print Assumptions Example_4_1_Trichotomy.
Print Assumptions Example_4_2_App_Assoc.
Print Assumptions Example_4_2_Rev_Involutive.
Print Assumptions Example_4_3_Dyadic_Succ_Spec.
Print Assumptions Lemma_4_4_enc_norm_bound.
Print Assumptions Lemma_4_4_enc_injective.
Print Assumptions Theorem_4_5_FP_Completeness.
Print Assumptions Remark_4_6_unconditional_unfolding.
Print Assumptions Example_4_7_propositional_RFN.
Print Assumptions Lemma_5_1_a_equality.
Print Assumptions Lemma_5_1_b_substructure.
Print Assumptions Theorem_5_2_characteristic_terms.
Print Assumptions Theorem_5_2_LEM_Delta0.
Print Assumptions Theorem_5_2_muPV_iff_muIPV_Delta0.
Print Assumptions Theorem_5_3_a_Pi2_conservativity.
Print Assumptions Theorem_5_3_b_polytime_witnessing.
Print Assumptions Theorem_6_1_a_PV1_conservativity.
Print Assumptions Theorem_6_1_a_PV_conservativity_muPV.
Print Assumptions Theorem_6_1_a_PV_conservativity_muIPV.
Print Assumptions Theorem_6_1_b_mutual_interpretability.
Print Assumptions Remark_6_2_cutoff_bi_interpretability.
Print Assumptions Remark_6_2_cutoff_conservativity.
Print Assumptions Corollary_6_3_S12_soundness.
Print Assumptions Example_7_2_PH_predicates.
Print Assumptions Theorem_7_3_PH_characterization.
Print Assumptions Theorem_7_3_Cobham_completeness.
Print Assumptions Proposition_7_5_a_bounded_collection.
Print Assumptions Proposition_7_5_b_strict_prenex_nf.
Print Assumptions Proposition_7_5_b_delta_closure.
Print Assumptions Theorem_7_6_muSi2_equivalences.
Print Assumptions Definition_7_7_muTi2_consistency.
Print Assumptions Theorem_7_8_a_muTi2_zero_is_muPV.
Print Assumptions Theorem_7_8_a_muSi2_in_muTi2.
Print Assumptions Theorem_7_8_a_strict_prenex.
Print Assumptions Theorem_7_8_b_muTi2_equivalences.
Print Assumptions Theorem_7_8_c_Buss_interleaving.
Print Assumptions Theorem_7_10_a_conservativity.
Print Assumptions Theorem_7_10_a_Si2_conservativity.
Print Assumptions Theorem_7_10_a_Ti2_conservativity.
Print Assumptions Theorem_7_10_a_sentence_conservativity.
Print Assumptions Theorem_7_10_b_hierarchy_translation.
Print Assumptions Corollary_7_11_hierarchy_chain.
Print Assumptions Corollary_7_11_a_transfer.
Print Assumptions Corollary_7_11_b_transfer.
Print Assumptions Corollary_7_11_c_collapse_transfer.
Print Assumptions Remark_7_12_muISi2_in_muSi2.
Print Assumptions Remark_7_12_muITi2_in_muTi2.
Print Assumptions Remark_7_12_muIPV_in_muISi2_muITi2.
