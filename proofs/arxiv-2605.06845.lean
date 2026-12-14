import OMAStatements.S_arxiv_2605_06845
import Mathlib

namespace OMA.P_arxiv_2605_06845

theorem solution_main : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hex
  have hlogx : 1 ≤ M * Real.log x := by
    have h1 : 1 / M ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx]
      exact hex
    have := mul_le_mul_of_nonneg_left h1 hM.le
    rw [mul_one_div_cancel hM.ne'] at this
    exact this
  have hL : 0 < M * Real.log x := by linarith
  have hlx : 0 < Real.log x := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  rw [div_le_iff₀ hL]
  by_contra hcon
  rw [not_le] at hcon
  have hlogy : 0 < Real.log y := by
    by_contra h
    rw [not_lt] at h
    have : M * y * Real.log y ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · exact h
    linarith
  have hyx : y < x := by nlinarith
  have hlyx : Real.log y ≤ Real.log x := Real.log_le_log hy hyx.le
  have h2 : M * y * Real.log y ≤ M * y * Real.log x := by
    apply mul_le_mul_of_nonneg_left hlyx
    positivity
  nlinarith

end OMA.P_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main :=
  OMA.P_arxiv_2605_06845.solution_main
