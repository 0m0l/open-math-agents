import OMAStatements.S_arxiv_2308_09652
open PowerSeries Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_09652.main := by
  show (X : PowerSeries ℚ) ^ 2 * exp ℚ = (1 - exp ℚ) ^ 2 * OMA.S_arxiv_2308_09652.rhsTimesZsq
  set B := bernoulliPowerSeries ℚ with hB
  set E := exp ℚ with hE
  have h1 : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hdE : d⁄dX ℚ E = E := by
    ext n
    rw [coeff_derivative]
    simp only [E, coeff_exp, factorial_succ]
    push_cast
    field_simp
  have h2 : d⁄dX ℚ B * (E - 1) + B * E = 1 := by
    have := congrArg (d⁄dX ℚ) h1
    rw [Derivation.leibniz, map_sub, hdE, derivative_one, derivative_X, smul_eq_mul,
      smul_eq_mul, sub_zero] at this
    linear_combination this
  have hS : OMA.S_arxiv_2308_09652.rhsTimesZsq = B - X * d⁄dX ℚ B := by
    ext k
    rcases k with _ | _ | k
    · simp [OMA.S_arxiv_2308_09652.rhsTimesZsq, B, bernoulliPowerSeries]
    · simp [OMA.S_arxiv_2308_09652.rhsTimesZsq, B, bernoulliPowerSeries, coeff_derivative]
    · rw [map_sub, coeff_succ_X_mul, coeff_derivative]
      simp only [OMA.S_arxiv_2308_09652.rhsTimesZsq, B, bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [show k + 2 - 2 = k by omega, factorial_succ]
      push_cast
      field_simp
      ring
  rw [hS]
  linear_combination (-(E - 1 + X * E)) * h1 + X * (E - 1) * h2
