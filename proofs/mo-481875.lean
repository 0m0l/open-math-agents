import OMAStatements.S_mo_481875

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set t : ℝ := (5 + Real.sqrt 29) / 2 with ht_def
  have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs29 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg _
  have htpos : 0 < t := by rw [ht_def]; positivity
  have ht : t ^ 2 = 5 * t + 1 := by rw [ht_def]; nlinarith
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  have h12 : Real.sqrt t ^ (12 : ℤ) = t ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show 12 = 2 * 6 by norm_num, pow_mul, hs]
  have hm12 : Real.sqrt t ^ (-12 : ℤ) = (t - 5) ^ 6 := by
    rw [zpow_neg, h12]
    have hinv : t⁻¹ = t - 5 := by
      field_simp
      nlinarith
    rw [← inv_pow, hinv]
  rw [h12, hm12]
  have key : t ^ 6 + (t - 5) ^ 6 = 19602 := by
    linear_combination (2 * t ^ 4 - 20 * t ^ 3 + 277 * t ^ 2 - 1135 * t + 3977) * ht
  rw [key]
  norm_num
