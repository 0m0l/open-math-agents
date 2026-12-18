import OMAReductions.R_Erdos805_erdos_805_parts_ii_R1
open Real in
theorem OMA.solution : OMA.R_Erdos805_erdos_805_parts_ii_R1.H1 := by
  rintro ⟨N₀, hN⟩
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
  have h : (0:ℝ) < n := by norm_cast; omega
  have g := log_nonneg (by norm_cast; omega : (1:ℝ) ≤ n)
  obtain ⟨G, hG⟩ := hN n (by omega) _ _ (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
    ((exp_lt_exp.2 (by linarith [Nat.ceil_lt_add_one g])).trans_eq (exp_log h)) ((exp_log h).symm.le.trans (exp_le_exp.2 (Nat.le_ceil _)))
  exact ⟨G, fun S hS => let ⟨⟨C, a, b⟩, I, c, d⟩ := hG S hS; ⟨⟨C, a, b.card_eq.ge, b.isClique⟩, I, c, d.card_eq.ge, by simpa [SimpleGraph.isClique_compl] using d.isClique⟩⟩
