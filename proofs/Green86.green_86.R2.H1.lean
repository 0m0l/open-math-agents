import OMAReductions.R_Green86_green_86_R2

open Finset

theorem OMA.solution :
    OMA.R_Green86_green_86_R2.H1 := by
  intro hcore c hc
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
    rw [hj0, Nat.cast_zero] at hj
    linarith [div_pos one_pos hc]
  have hj_posR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have h1j_le : (1 : ℝ) / (j : ℝ) ≤ c := by
    rw [div_le_iff₀ hj_posR]
    have h1 := (div_lt_iff₀ hc).mp hj
    linarith
  obtain ⟨n₀, hn₀⟩ := hcore j hj_pos
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  have hAn₀ : n₀ ≤ #A := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ #A := le_trans (le_max_right _ _) hA
  have hA1R : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA1
  obtain ⟨θ, hθ⟩ := hn₀ A hAn₀
  refine ⟨θ, fun t => ?_⟩
  have hpow : ((Green86.numInInterval A θ t : ℝ)) ^ (j : ℝ) ≤ (#A : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hθ t
  have h1 : (Green86.numInInterval A θ t : ℝ) ≤ (#A : ℝ) ^ ((1 : ℝ) / (j : ℝ)) := by
    have hnn : 0 ≤ (Green86.numInInterval A θ t : ℝ) := Nat.cast_nonneg _
    have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hnn (j : ℝ)) hpow (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
    rw [← Real.rpow_mul hnn (j : ℝ) (1 / (j : ℝ)), mul_one_div_cancel hj_posR.ne', Real.rpow_one] at hpow_le
    exact hpow_le
  exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hA1R h1j_le)
