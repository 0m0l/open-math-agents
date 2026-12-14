import OMAStatements.S_mo_148947

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, fun w' hw' => ?_⟩
  have h1 := hmin w (x w')
  have h2 := hmin w' (x w)
  rw [dist_comm (x w) (x w')] at h1
  have key : 2 * c * dist (x w') (x w) ^ 2 ≤ (w' - w) * (g (x w) - g (x w')) := by
    linear_combination h1 + h2
  have hgb : (w' - w) * (g (x w) - g (x w')) ≤ |w' - w| * (2 * B) := by
    calc (w' - w) * (g (x w) - g (x w')) ≤ |(w' - w) * (g (x w) - g (x w'))| := le_abs_self _
      _ = |w' - w| * |g (x w) - g (x w')| := abs_mul _ _
      _ ≤ |w' - w| * (2 * B) := by
        gcongr
        exact (abs_sub _ _).trans (by linarith [hg (x w), hg (x w')])
  have hw'' : |w' - w| < c * ε ^ 2 / (B + 1) := by rwa [Real.dist_eq] at hw'
  have h3 : |w' - w| * B ≤ c * ε ^ 2 / (B + 1) * B := mul_le_mul_of_nonneg_right hw''.le hB
  have h4 : c * ε ^ 2 / (B + 1) * B < c * ε ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hc (pow_pos hε 2)]
  have h5 : c * dist (x w') (x w) ^ 2 < c * ε ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h5 hc.le)
