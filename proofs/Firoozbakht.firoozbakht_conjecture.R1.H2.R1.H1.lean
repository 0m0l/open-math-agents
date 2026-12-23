import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro hcore n hn
  unfold Firoozbakht.firoozbakhtSeq
  have hpeq : (Prime : ℕ → Prop) = Nat.Prime := funext fun m => propext Nat.prime_iff.symm
  rw [hpeq]
  have h1 : (((n + 1).nth Nat.Prime : ℝ)) ^ ((n + 1 : ℕ) : ℝ) <
      ((n.nth Nat.Prime : ℝ)) ^ ((n + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hcore n hn
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hexp_pos : (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 hexp_pos
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  have hL : ((n + 1 : ℕ) : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    field_simp [hpos1.ne', hpos2.ne']
    ring
  have hR : ((n + 2 : ℕ) : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) = 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp [hpos1.ne', hpos2.ne']
  rw [hL, hR] at hpow
  exact hpow
