import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1

open Filter SimpleGraph

theorem OMA.solution :
    OMA.R_Erdos714_erdos_714_R1_H2_R1.H1 := by
  intro hcore r hr
  obtain ⟨C, N, hC1, hN⟩ := hcore r hr
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hC_posR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ) ^ ((1 : ℝ) / (r : ℝ)), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (n : ℝ) ^ ((2 * r - 1 : ℕ) : ℝ) ≤
      (C : ℝ) * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ^ (r : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hn
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1
    (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg n),
    Real.mul_rpow hC_posR.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_posR.ne', Real.rpow_one] at hpow
  have hexp : ((2 * r - 1 : ℕ) : ℝ) * (1 / (r : ℝ)) = 2 - 1 / (r : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    field_simp [hr_posR.ne']
  rw [hexp] at hpow
  rw [one_div_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hC_posR _)]
  linarith
