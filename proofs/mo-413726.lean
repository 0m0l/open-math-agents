import OMAStatements.S_mo_413726
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_413726 in
lemma sec20_aux (r : ℝ) (hr : 0 < r) : sectional r 2 0 = r^2/4 := by
  simp [sectional, Gamma, D, metric, weight, bracket, Fin.sum_univ_four]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_413726.main := by
  rintro ⟨C, hC⟩
  have h := hC (2 * |C| + 2) (by positivity) 2 0 (by decide)
  rw [sec20_aux _ (by positivity)] at h
  have : |C| ≥ C := le_abs_self C
  nlinarith [abs_nonneg C]
