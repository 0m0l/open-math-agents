import FormalConjectures.ErdosProblems.«652»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce90b952d4df11e16704da7d857be57f5b72ef32/proofs/Erdos652.erdos_652.variants.first.lean
/-! The unit circle is preconnected and contains distinct antipodal points.
Choose a finite subset of the circle and adjoin its center. -/

open Finset
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos652.erdos_652.variants.first := by
  intro n hn
  let : DecidableEq ℝ² := Classical.decEq _
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℝ²))).mpr zero_le_one
  obtain ⟨s, hs, hc⟩ := ((isPreconnected_sphere (by simp [← Module.finrank_eq_rank])
    (0 : ℝ²) 1).infinite_of_nontrivial
      ⟨x, hx, -x, by simpa using hx,
        fun h => ne_neg_of_mem_unit_sphere ℝ ⟨x, hx⟩ (Subtype.ext h)⟩).exists_subset_card_eq (n - 1)
  have hz : 0 ∉ s := fun h => by simpa using hs h
  refine ⟨insert 0 s, by simp [hz, hc]; omega, 0, by simp, ?_⟩
  rw [distinctDistancesFrom, erase_insert hz, image_congr (fun _ hx => hs hx),
    image_const (card_pos.1 (by omega))]
  simp
