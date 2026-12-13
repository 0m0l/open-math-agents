import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro hcore k m hm hmk
  obtain ⟨C, X, _, hX⟩ := hcore k m hm hmk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / (k : ℝ)), eventually_atTop.mpr ⟨X, fun x hx => ?_⟩⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (x : ℝ) ^ (m : ℝ) ≤ (C : ℝ) * (Erdos323.f k m x : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hX x hx
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg x) _) h1
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg x), Real.mul_rpow (Nat.cast_nonneg C)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hk_posR.ne', Real.rpow_one, mul_one_div] at hpow
  exact hpow
