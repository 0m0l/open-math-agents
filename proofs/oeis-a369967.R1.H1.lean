import OMAReductions.R_oeis_a369967_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_oeis_a369967_R1.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N₀, hN₀⟩ := hcore k
  refine ⟨N₀, fun N hN => ?_⟩
  have h1R : ((k : ℝ) + 1) * |5 * ((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) -
      1 * (N : ℝ)| < 5 * (N : ℝ) := by
    exact_mod_cast hN₀ N hN
  have hpos : (0 : ℝ) < 5 * (N : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (abs_nonneg _)) h1R
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have heq : |((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) / (N : ℝ) - 1 / 5| =
      |5 * ((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) - 1 * (N : ℝ)| / (5 * (N : ℝ)) := by
    rw [← abs_of_pos hpos, ← abs_div]
    congr 1
    field_simp [hN_pos.ne']
  rw [heq]
  have hlt1 : |5 * ((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) - 1 * (N : ℝ)| / (5 * (N : ℝ)) <
      1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hpos hk1_pos]
    linarith
  have hlt2 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have := (div_lt_iff₀ hε).mp hk
    linarith
  exact lt_trans hlt1 hlt2
