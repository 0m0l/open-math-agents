import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1

open Filter

theorem OMA.solution :
    OMA.R_Green31_green_31_variants_sidon_01n_R1.H1 := by
  rintro ⟨S, hSidon, hevt⟩
  refine ⟨S, hSidon, ?_⟩
  filter_upwards [hevt] with n hn
  have h1 : ((2 : ℝ) ^ n) ^ ((51 : ℕ) : ℝ) ≤ ((S n).card : ℝ) ^ ((100 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, mul_comm n 51]
    exact_mod_cast hn
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  norm_num at hpow
  convert hpow using 2
  norm_num
