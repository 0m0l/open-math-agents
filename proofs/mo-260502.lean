import OMAStatements.S_mo_260502

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hb : ∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hn : ∀ n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
      intro n
      simp [Complex.norm_exp, Complex.mul_re]
    have hs : Summable (fun n : ℤ => ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hn] using hc
    simpa only [hn] using (norm_tsum_le_tsum_norm hs)
  refine ⟨hb, ?_⟩
  intro f hf
  filter_upwards [hf] with x hx
  rw [hx]
  exact hb x