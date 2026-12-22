import OMAStatements.S_mo_467391

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  refine ⟨fun ξ => ?_, fun hc => ?_⟩
  · apply MeasureTheory.integral_eq_zero_of_ae
    have hae : ∀ᵐ x : ℝ, x ≠ 0 := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hae] with x hx
    simp [f, hx]
  · have ho : IsOpen {x : ℝ | (1/2 : ℝ) < f x} := isOpen_lt continuous_const hc
    have he : {x : ℝ | (1/2 : ℝ) < f x} = {0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, f]
      split_ifs with h <;> simp [h] <;> norm_num
    rw [he] at ho
    exact not_isOpen_singleton (0:ℝ) ho
