import OMAStatements.S_mo_473190

open OMA.S_mo_473190

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_473190.main := by
  refine ⟨1, 4, 2, 2, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro x y
    cases x <;> cases y <;> simp [inward]
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro x y
    cases x <;> cases y <;> simp [inward]
  · simp only [rectangle]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rintro ⟨a, b, c, d, z, hinj, himg⟩
    have m0 : ((0:ℝ), (0:ℝ)) ∈ rectangle 1 4 := by simp [rectangle]
    have m4 : ((0:ℝ), (4:ℝ)) ∈ rectangle 1 4 := by
      simp only [rectangle, mem_prod, mem_Icc]; norm_num
    have h0 : intAffine a b c d z (0, 0) ∈ rectangle 2 2 := himg ▸ mem_image_of_mem _ m0
    have h4 : intAffine a b c d z (0, 4) ∈ rectangle 2 2 := himg ▸ mem_image_of_mem _ m4
    simp only [intAffine, rectangle, mem_prod, mem_Icc] at h0 h4
    simp only [mul_zero, zero_add] at h0 h4
    obtain ⟨⟨h01, h02⟩, h03, h04⟩ := h0
    obtain ⟨⟨h41, h42⟩, h43, h44⟩ := h4
    have hb1 : (b:ℝ) < 1 := by linarith
    have hb2 : (b:ℝ) > -1 := by linarith
    have hd1 : (d:ℝ) < 1 := by linarith
    have hd2 : (d:ℝ) > -1 := by linarith
    have hb : b = 0 := by
      have : b < 1 := by exact_mod_cast hb1
      have : b > -1 := by exact_mod_cast hb2
      omega
    have hd : d = 0 := by
      have : d < 1 := by exact_mod_cast hd1
      have : d > -1 := by exact_mod_cast hd2
      omega
    have key : intAffine a b c d z ((0:ℝ), (0:ℝ)) = intAffine a b c d z ((0:ℝ), (1:ℝ)) := by
      simp [intAffine, hb, hd]
    have := hinj key
    simp at this
