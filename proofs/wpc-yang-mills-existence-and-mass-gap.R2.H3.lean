import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-- The stated lower endpoints already have positive scalar margin at unit scale. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H3 := by
  intro _ _
  refine ⟨3 / 4, 256 * (256 / 250) * (256 / 250 - 1), 1, le_rfl, le_rfl, zero_lt_one, ?_⟩
  have hlog : Real.log 12 ≤ 4 := by
    rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_one, sub_pos]
  exact hlog.trans_lt (by norm_num)
