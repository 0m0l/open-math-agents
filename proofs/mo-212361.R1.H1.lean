-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_mo_212361_R1
/-! The integer error bound controls the normalized crossing count. -/

open OMA.S_mo_212361

theorem OMA.solution : OMA.R_mo_212361_R1.H1 := by
  intro h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  have hn4 : 0 < (n : ℝ) ^ 4 := by positivity
  have he : ((k : ℝ) + 1) * |24 * (fewestCrossings n : ℝ) - 1 * (n : ℝ) ^ 4| <
      24 * (n : ℝ) ^ 4 := by exact_mod_cast hN n (by omega)
  rw [Real.dist_eq]
  calc
    _ = |(24 * (fewestCrossings n : ℝ) - 1 * (n : ℝ) ^ 4) / (24 * (n : ℝ) ^ 4)| := by
      congr 1
      field_simp
    _ < 1 / ((k : ℝ) + 1) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 24 * (n : ℝ) ^ 4)]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      linarith
    _ < ε := hk
