import OMAStatements.S_mo_413726

open OMA.S_mo_413726

private lemma sectional_zero_two (r : ℝ) (hr : 0 < r) :
    sectional r 0 2 = r ^ 2 / 4 := by
  have hd (s : ℝ) : deriv (fun t : ℝ => t ^ 2) s = 2 * s := by
    rw [(hasDerivAt_pow 2 s).deriv]
    norm_num
  simp [sectional, Gamma, D, metric, weight, bracket, Fin.sum_univ_four, hd]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_413726.main := by
  intro h
  obtain ⟨C, hC⟩ := h
  have hr : 0 < 2 * (|C| + 1) := by positivity
  have hbound := hC (2 * (|C| + 1)) hr 0 2 (by decide)
  rw [sectional_zero_two _ hr] at hbound
  nlinarith [abs_nonneg C, sq_nonneg |C|, le_abs_self C]
