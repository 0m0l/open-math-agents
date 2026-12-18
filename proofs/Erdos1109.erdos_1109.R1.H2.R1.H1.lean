import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

open Filter Asymptotics Erdos1109

theorem OMA.solution :
    OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro hcore ε hε _
  set m : ℕ := max 2 ⌈1 / ε⌉₊
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h1m_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hm_posR]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨C, N₀, hC1, hN₀⟩ := hcore m hm2
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / (m : ℝ)), ?_⟩
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hbound : ((f N : ℝ)) ^ (m : ℝ) ≤ (C : ℝ) * (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hN₀ N hN0
  have hnn : 0 ≤ (f N : ℝ) := Nat.cast_nonneg _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (m : ℝ)) hbound (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_mul hnn (m : ℝ) (1 / (m : ℝ)), mul_one_div_cancel hm_posR.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg C) (Nat.cast_nonneg N)] at hpow
  have hNpow : (N : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN1R h1m_le
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε)]
  exact le_trans hpow (mul_le_mul_of_nonneg_left hNpow (Real.rpow_nonneg (Nat.cast_nonneg C) _))
