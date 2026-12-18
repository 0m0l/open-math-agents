import OMAStatements.S_arxiv_2205_07144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ _ _ hρ0 hρ1 _ hq0 hlow _
  have hq1 : 0 ≤ q₁ := le_trans (mul_nonneg (Real.exp_pos _).le hq0) hlow
  nlinarith [mul_nonneg hq1 hρ0, mul_nonneg hq0 (sub_nonneg.mpr hρ1)]
