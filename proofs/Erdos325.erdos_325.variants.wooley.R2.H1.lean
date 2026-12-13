import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R2

open Asymptotics Filter

theorem OMA.solution :
    OMA.R_Erdos325_erdos_325_variants_wooley_R2.H1 := by
  rintro ⟨C, N₀, _, hN₀⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / 100000000), eventually_atTop.mpr ⟨N₀, fun x hx => ?_⟩⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (x : ℝ) ^ ((91709477 : ℕ) : ℝ) ≤
      (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ) ^ ((100000000 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN₀ x hx
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg x) _) h1
    (by norm_num : (0 : ℝ) ≤ 1 / 100000000)
  rw [← Real.rpow_mul (Nat.cast_nonneg x),
    Real.mul_rpow (Nat.cast_nonneg C) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  norm_num at hpow
  convert hpow using 3
  norm_num
