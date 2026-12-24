import OMAStatements.S_mo_116177

open OMA.S_mo_116177

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro y hy alpha ha
  filter_upwards [] with n
  intro theta
  unfold H
  rw [Complex.re_sum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Complex.log_re]
  let x := xi alpha n
  change Real.log ‖Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ^ k +
    ((k - 1 : ℕ) : ℂ)‖ ≤
    Real.log ‖Complex.exp (x : ℂ) ^ k + ((k - 1 : ℕ) : ℂ)‖
  have hpos : 0 < Real.exp x ^ k := pow_pos (Real.exp_pos _) _
  have hright : ‖Complex.exp (x : ℂ) ^ k + ((k - 1 : ℕ) : ℂ)‖ =
      Real.exp x ^ k + (↑(k - 1 : ℕ) : ℝ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  have hnorm : ‖Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I)‖ =
      Real.exp x := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hright]
  by_cases hz : ‖Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ^ k +
      ((k - 1 : ℕ) : ℂ)‖ = 0
  · rw [hz, Real.log_zero]
    have hk2 : 2 ≤ k := by
      have hk1 := (Finset.mem_Icc.mp hk).1
      by_contra hh
      have he : k = 1 := by omega
      subst k
      simp [hnorm, (Real.exp_pos x).ne'] at hz
    apply Real.log_nonneg
    have hcast : (1 : ℝ) ≤ (↑(k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ k - 1 by omega)
    linarith
  · apply Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      _ ≤ ‖Complex.exp ((x : ℂ) + (theta : ℂ) * Complex.I) ^ k‖ +
          ‖((k - 1 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_pow, hnorm, Complex.norm_natCast]
