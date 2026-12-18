import OMAStatements.S_mo_263443
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_263443.main := by
  intro a A ha hA ⟨c, hc⟩
  have h1 := hc 1
  have h2 := hc √((a ^ 2 + 1) ^ 2 - a ^ 2)
  rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.log_pow] at h2
  have hl := Real.log_pos (by nlinarith : 1 < a ^ 2 + 1)
  field_simp at h1 h2
  push_cast at h2
  rcases mul_eq_zero.1 (by linear_combination h2 - h1 : (1 + c) * ((a ^ 2 + 1) * Real.log (a ^ 2 + 1) * (2 * (a ^ 2 + 1) - 1)) = 0) with h | h
  · exact mul_ne_zero ha.ne' hA (by rw [show c = -1 by linarith] at h1; linarith)
  · nlinarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < a ^ 2 + 1) hl) (by nlinarith : (0 : ℝ) < 2 * (a ^ 2 + 1) - 1)]
