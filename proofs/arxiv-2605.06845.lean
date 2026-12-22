import OMAStatements.S_arxiv_2605_06845
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hex
  have hlogx : 1 / M ≤ Real.log x := by
    rw [← Real.log_exp (1 / M)]
    exact Real.log_le_log (Real.exp_pos _) hex
  have hMl : 1 ≤ M * Real.log x := by
    rw [div_le_iff₀ hM] at hlogx; linarith
  have hlx : 0 < Real.log x := by
    have : 0 < 1 / M := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt
  push Not at hlt
  have hyx : y < x := by nlinarith
  have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hyx.le
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ M * y)]
