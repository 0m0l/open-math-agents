import OMAReductions.R_Green86_green_86_R1_H2_R1

open Green86

theorem OMA.solution :
    OMA.R_Green86_green_86_R1_H2_R1.H1 := by
  intro hcore c hc _
  set k : ℕ := max 2 ⌈1 / c⌉₊
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k_le : (1 : ℝ) / (k : ℝ) ≤ c := by
    have hceil : 1 / c ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 ⌈1 / c⌉₊)
    rw [div_le_iff₀ hk_posR]
    have h1 := (div_le_iff₀ hc).mp hceil
    linarith
  obtain ⟨n₀, hn₀⟩ := hcore k hk2
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  have hAn₀ : n₀ ≤ A.card := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ A.card := le_trans (le_max_right _ _) hA
  have hA1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
  obtain ⟨θ, hθ⟩ := hn₀ A hAn₀
  refine ⟨θ, fun t => ?_⟩
  have hpow : ((numInInterval A θ t : ℝ)) ^ (k : ℝ) ≤ (A.card : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hθ t
  have hnn : 0 ≤ (numInInterval A θ t : ℝ) := Nat.cast_nonneg _
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn (k : ℝ)) hpow (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← Real.rpow_mul hnn (k : ℝ) (1 / (k : ℝ)), mul_one_div_cancel hk_posR.ne', Real.rpow_one] at h1
  exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hA1R h1k_le)
