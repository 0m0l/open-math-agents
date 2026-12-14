import OMAReductions.R_oeis_a359930_R1

-- Credit: @kellykeegan575-code
-- Compare both roots after raising to the same positive real exponent.
theorem OMA.solution : OMA.R_oeis_a359930_R1.H1 := by
  intro h n hn
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity)
        (show 0 < (n : ℝ) * (n + 1) by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show 1 / ((n : ℝ) + 1) * (n * (n + 1)) = n by field_simp,
      show 1 / (n : ℝ) * (n * (n + 1)) = ↑(n + 1 : ℕ) by push_cast; field_simp,
      Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h n hn
