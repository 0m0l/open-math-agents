import OMAStatements.S_arxiv_2205_07144

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ hα0 hα1 hρ0 hρ1 hαρ hq0 hlow hup
  have hq1 : 0 ≤ q₁ := le_trans (mul_nonneg (le_of_lt (Real.exp_pos (-α))) hq0) hlow
  nlinarith
