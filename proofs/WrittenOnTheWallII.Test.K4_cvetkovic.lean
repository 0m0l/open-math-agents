import FormalConjectures.WrittenOnTheWallII.Test

/-! Shorter proof: one unused simp lemma dropped, the unfold folded into the rewrite. -/

open Polynomial

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  rw [SimpleGraph.cvetkovic,
    show ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ).charpoly =
        (({3, -1, -1, -1} : Multiset ℝ).map (X - C ·)).prod by
      simp [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
        map_ofNat]
      ring,
    roots_multiset_prod_X_sub_C]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
