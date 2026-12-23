import OMAStatements.S_mo_332314

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  calc ((s.filter fun i => g i ≤ y).card : ℝ)
      = ∑ i ∈ s.filter (fun i => g i ≤ y), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => g i ≤ y), y * (g i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_filter.1 hi
        rw [← div_eq_mul_inv, le_div_iff₀ (hg i h.1)]
        linarith [h.2]
    _ ≤ ∑ i ∈ s, y * (g i)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => mul_nonneg hy (inv_nonneg.2 (hg i hi).le))
    _ = y * ∑ i ∈ s, (g i)⁻¹ := by rw [Finset.mul_sum]
