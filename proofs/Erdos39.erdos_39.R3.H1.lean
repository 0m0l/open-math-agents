import OMAReductions.R_Erdos39_erdos_39_R3

/-! Take positive real roots of the natural-power growth inequalities. -/

open Filter

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3.H1 := by
  rintro ⟨A, hA, hS, hcore⟩
  refine ⟨A, hA, hS, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1/ε)
  let k := m+3
  have hk : 2 < k := by dsimp [k]; omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨C,N₀,hC⟩ := hcore k hk
  have hε' : (1:ℝ)/k ≤ ε := by
    apply (div_le_iff₀ hk0).2
    have hm' := (div_lt_iff₀ hε).mp hm
    have hmk : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by dsimp [k]; omega)
    nlinarith [mul_le_mul_of_nonneg_right hmk hε.le]
  refine Asymptotics.IsBigO.of_bound (C:ℝ) (eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ 1 |>.trans hN)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε'] : 1/2-ε ≤ 1/2-1/(k:ℝ))).trans ?_
  have hpow : (0:ℝ) < ((2*k:ℕ):ℝ) := by positivity
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hpow).mp
  have he : (1/2-1/(k:ℝ))*((2*k:ℕ):ℝ) = ((k-2:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show 2 ≤ k by omega)]
    field_simp
  rw [← Real.rpow_mul (by positivity), he, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  exact_mod_cast hC N ((le_max_left N₀ 1).trans hN)
