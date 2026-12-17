import OMAReductions.R_oeis_a390395_R1

open Filter OMA.S_oeis_a390395

/-- Divide the integer error by twice the (eventually positive) index. -/
theorem OMA.solution : OMA.R_oeis_a390395_R1.H1 := by
  intro bound
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := bound k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have raw := hN n (by omega)
  simp only [one_mul] at raw
  have err : ((k : ℝ)+1)*|2*(a n : ℝ)-(n : ℝ)| < 2*(n : ℝ) := by exact_mod_cast raw
  rw [Real.dist_eq, show (a n : ℝ)/n - 1/2 = (2*(a n : ℝ)-n)/(2*n) by field_simp,
    abs_div, abs_of_pos (show 0 < 2*(n:ℝ) by positivity)]
  apply lt_trans _ hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [err]
