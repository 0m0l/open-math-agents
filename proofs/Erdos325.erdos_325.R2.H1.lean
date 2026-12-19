import OMAReductions.R_Erdos325_erdos_325_R2

-- Step Erdos325.erdos_325.R2.H1: hypothesis H1 of reduction Erdos325.erdos_325.R2
-- Credit: @survexman

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hCN⟩ := h k hk
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  have hb := hCN x hx
  have h0 : (0 : ℝ) ≤ (x : ℝ) ^ (3 / k : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : (0 : ℝ) ≤ (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hpow : ((x : ℝ) ^ (3 / k : ℝ)) ^ k = (x : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [div_mul_cancel₀ _ hkpos.ne']
    norm_num
  rw [← pow_le_pow_iff_left₀ h0 h1 hk0, hpow, mul_pow]
  exact_mod_cast hb
