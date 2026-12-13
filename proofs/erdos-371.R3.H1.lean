-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_erdos_371_R3
/-! Normalize the integer discrepancy to obtain density one half. -/

theorem OMA.solution : OMA.R_erdos_371_R3.H1 := by
  intro h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  let a := ((Finset.Icc 1 N).filter (fun n =>
    OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb : ((k : ℝ) + 1) * |2 * (a : ℝ) - 1 * N| < 2 * N := by
    exact_mod_cast hN₀ N (by omega)
  rw [Real.dist_eq]
  change |(a : ℝ) / N - 1 / 2| < ε
  apply lt_trans _ hk
  rw [show (a : ℝ) / N - 1 / 2 = (2 * a - N) / (2 * N) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  simpa [mul_comm, mul_left_comm] using hb
