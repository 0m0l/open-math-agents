import OMAReductions.R_oeis_a342676_R1

/-! The integer error condition implies the relative density limit. -/

open Filter OMA.S_oeis_a342676

theorem OMA.solution : OMA.R_oeis_a342676_R1.H1 := by
  intro h
  refine Metric.tendsto_atTop.2 ?_
  intro e he
  obtain ⟨k, hk⟩ := exists_nat_gt e⁻¹
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hs : 1 / ((k : ℝ) + 1) < e := by
    apply (div_lt_iff₀ hkpos).2
    have hh := mul_lt_mul_of_pos_left (show e⁻¹ < (k : ℝ) + 1 by linarith) he
    rwa [mul_inv_cancel₀ he.ne'] at hh
  have hcast : ((k : ℝ) + 1) * |10 * (a n : ℝ) - 9 * (n : ℝ)| < 10 * (n : ℝ) := by
    exact_mod_cast (hN n ((le_max_left _ _).trans hn))
  have hcalc : (a n : ℝ) / n - 9 / 10 =
      (10 * (a n : ℝ) - 9 * (n : ℝ)) / (10 * (n : ℝ)) := by
    field_simp
  rw [Real.dist_eq, hcalc, abs_div, abs_of_pos (show 0 < (10 : ℝ) * (n : ℝ) by positivity)]
  apply lt_trans _ hs
  apply (div_lt_div_iff₀ (by positivity : 0 < (10 : ℝ) * (n : ℝ)) hkpos).2
  simpa only [one_mul, mul_comm] using hcast
