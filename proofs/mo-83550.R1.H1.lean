import OMAReductions.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  refine Filter.tendsto_atTop.2 fun C => Filter.eventually_atTop.2 ?_
  obtain ⟨N, hN⟩ := h (C * (Real.pi / 2))
  refine ⟨N, ?_⟩
  intro n hn
  let m : ℤ := round ((n : ℝ) / Real.pi)
  have hdist : |(n : ℝ) - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have hfactor : (n : ℝ) - (m : ℝ) * Real.pi =
        ((n : ℝ) / Real.pi - (m : ℝ)) * Real.pi := by
      rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [hfactor, abs_mul, abs_of_pos Real.pi_pos]
    calc
      _ ≤ 1 / 2 * Real.pi :=
        mul_le_mul_of_nonneg_right (abs_sub_round ((n : ℝ) / Real.pi)) Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin : |Real.sin ((n : ℝ) - (m : ℝ) * Real.pi)| = |Real.sin n| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hbound := Real.mul_abs_le_abs_sin hdist
  rw [hsin] at hbound
  have hscale : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  calc
    C = C * (Real.pi / 2) * (2 / Real.pi) := by
      rw [← inv_div Real.pi 2, mul_assoc, mul_inv_cancel₀ Real.pi_div_two_pos.ne', mul_one]
    _ ≤ ((n : ℝ) ^ 2 * |(n : ℝ) - (m : ℝ) * Real.pi|) * (2 / Real.pi) :=
      mul_le_mul_of_nonneg_right (hN n hn m) hscale
    _ = (n : ℝ) ^ 2 * (2 / Real.pi * |(n : ℝ) - (m : ℝ) * Real.pi|) := by ring
    _ ≤ (n : ℝ) ^ 2 * |Real.sin n| := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
