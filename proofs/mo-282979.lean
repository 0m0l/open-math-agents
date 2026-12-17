import OMAStatements.S_mo_282979
import Mathlib

open OMA.S_mo_282979 in
theorem OMA.solution : type_of% @OMA.S_mo_282979.main := by
  intro m n A S
  have hsc : ∀ (t : ℝ) (c : Fin m → ℝ) (j : Fin n),
      rowCombo A (fun i => t * c i) j = t * rowCombo A c j := by
    intro t c j
    simp only [rowCombo, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  constructor
  · rintro ⟨c, hnn, hsupp⟩
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨c, by simp [hS], fun j hj => ?_⟩
      by_contra h
      exact hj ((hsupp j).mp h)
    · obtain ⟨j0, hj0, hmin⟩ := S.exists_min_image (fun j => rowCombo A c j) hS
      have hpos : 0 < rowCombo A c j0 :=
        lt_of_le_of_ne (hnn j0) (fun h => ((hsupp j0).mpr hj0) h.symm)
      refine ⟨fun i => (rowCombo A c j0)⁻¹ * c i, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hsc, ← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]
        exact hmin j hj
      · rw [hsc]
        have : rowCombo A c j = 0 := by
          by_contra h
          exact hj ((hsupp j).mp h)
        rw [this, mul_zero]
  · rintro ⟨c, h1, h0⟩
    refine ⟨c, fun j => ?_, fun j => ?_⟩
    · by_cases hj : j ∈ S
      · linarith [h1 j hj]
      · rw [h0 j hj]
    · constructor
      · intro h
        by_contra hj
        exact h (h0 j hj)
      · intro hj
        linarith [h1 j hj]
