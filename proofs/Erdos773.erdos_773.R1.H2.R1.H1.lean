import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

open Filter
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨K, hK⟩ := hcore m hm2
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 2)
    have := (div_lt_iff₀ hε).mp hm0'
    linarith
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hAsub, hpow, hsidon⟩ := hK k hk
  refine ⟨A, hAsub, ?_, hsidon⟩
  have h2k1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by omega)
  have hreal : ((2 ^ k : ℕ) : ℝ) ^ ((m - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hreal
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hroot
  have hexp : ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    field_simp [hm_pos.ne']
  rw [hexp] at hroot
  exact le_trans (Real.rpow_le_rpow_of_exponent_le h2k1 (by linarith)) hroot
