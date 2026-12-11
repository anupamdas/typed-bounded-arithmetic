(** * BoundedHierarchy: Section 7 of the Manuscript

    Re-exports the mechanisation of Section 7 ("The Multi-Sorted Polynomial
    Hierarchy and the Theories [\mu S^i_2] and [\mu T^i_2]"), which is split
    into the following modules (in dependency order):

    - [BHPolyHierarchy]: Definition 7.1, Example 7.2, Theorem 7.3.
    - [BHSi2]: Definition 7.4, Proposition 7.5, Theorem 7.6.
    - [BHTi2], [BHTi2Bisection], [BHTi2Bridge], [BHDyadicW2], [BHAlignedW2],
      [BHDyadicAddSub], [BHTi2Equivalences], [BHBussInterleaving]:
      Definition 7.7 and Theorem 7.8(a)-(c).
    - [BHClassicalTheories], [BHHierarchyTranslation]: single-sorted
      [S^i_2(\mathsf{PV})], [T^i_2(\mathsf{PV})] and Theorem 7.10(b).
    - [BHSingleSortedLemmas], [BHStarTranslation], [BHCircTranslation],
      [BHConservativity]: Theorem 7.10(a).
    - [BHCorollaries]: Corollary 7.11 (transfer form) and Remark 7.12. *)

From MuPV Require Export BHCorollaries.
