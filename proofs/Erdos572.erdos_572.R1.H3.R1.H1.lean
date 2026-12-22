import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos572_erdos_572_R1_H3_R1.H1 := by
  intro hcore k hk
  obtain ⟨C, N, hC1, hN⟩ := hcore k hk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_posR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ) ^ ((1 : ℝ) / (k : ℝ)), by positivity, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have h1 : (n : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤
      (C : ℝ) * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hn
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg n),
    Real.mul_rpow hC_posR.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_posR.ne', Real.rpow_one] at hpow
  have hexp : ((k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 + 1 / (k : ℝ) := by
    push_cast
    field_simp [hk_posR.ne']
  rw [hexp] at hpow
  rw [one_div_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hC_posR _)]
  linarith
