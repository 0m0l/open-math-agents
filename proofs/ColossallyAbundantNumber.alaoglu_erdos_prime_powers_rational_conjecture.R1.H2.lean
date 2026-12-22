import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1

-- Applying the p-adic valuation to r ^ t.den = p ^ t.num recovers the exponent.
theorem OMA.solution :
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.H2 := by
  intro p t hp ⟨r, hr⟩
  have : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) (Rat.cast_injective (α := ℝ) (by
    push_cast
    rw [← hr, ← Real.rpow_mul_natCast (Nat.cast_nonneg p), show (t : ℝ) * t.den = t.num by exact_mod_cast Rat.mul_den_eq_num t, Real.rpow_intCast]) : r ^ t.den = (p : ℚ) ^ t.num)
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one] at hv
  refine ⟨padicValRat p r, (mul_left_inj' (show (t.den : ℚ) ≠ 0 by positivity)).1 ?_⟩
  rw [Rat.mul_den_eq_num]
  exact_mod_cast hv.symm.trans (mul_comm _ _)
