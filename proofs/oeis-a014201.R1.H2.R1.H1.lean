import OMAReductions.R_oeis_a014201_R1_H2_R1

-- Credit: @attaboy11

theorem OMA.solution : OMA.R_oeis_a014201_R1_H2_R1.H1 := by
  intro bounds ε hε _
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    norm_num [this] at hk'
  obtain ⟨N, hN⟩ := bounds k hkpos
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hn hn1
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow, one_mul]
  apply le_of_pow_le_pow_left₀ (n := 4*k) (by omega) hpow
  refine (hN n hn).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hbase
  push_cast
  nlinarith
