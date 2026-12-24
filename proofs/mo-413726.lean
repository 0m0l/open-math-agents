import OMAStatements.S_mo_413726

open OMA.S_mo_413726

namespace OMA.P_mo_413726

lemma sec02 (r : ℝ) (hr : 0 < r) : sectional r 0 2 = r ^ 2 / 4 := by
  have h2 : r ^ 2 ≠ 0 := by positivity
  simp [sectional, Gamma, D, metric, weight, bracket, Fin.sum_univ_four]
  field_simp
  ring

end OMA.P_mo_413726

theorem OMA.solution : type_of% @OMA.S_mo_413726.main := by
  rintro ⟨C, hC⟩
  have hr : (0 : ℝ) < 2 * (|C| + 1) := by positivity
  have h := hC _ hr 0 2 (by decide)
  rw [OMA.P_mo_413726.sec02 _ hr] at h
  nlinarith [abs_nonneg C, le_abs_self C]
