import FormalConjectures.WrittenOnTheWallII.Test

/-! Shorter proof: no heartbeat override, unused simp lemma dropped. -/

open Polynomial SimpleGraph WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  have e : ∀ i : Fin 6, -i = 1 ↔ i = 5 := by decide
  rw [cvetkovic,
    show (C6.adjMatrix ℝ).charpoly =
        (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod by
      simp [Matrix.charpoly, Matrix.det_succ_row_zero, cycleGraph_adj, e, Fin.sum_univ_succ,
        Fin.succAbove, map_ofNat]
      ring,
    roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
