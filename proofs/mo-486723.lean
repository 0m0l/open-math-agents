import OMAStatements.S_mo_486723
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hc, h⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  set r : ℝ := 1 / (max C 1 + 1) with hr
  have hCpos : 0 < max C 1 + 1 := by positivity
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := by
    rw [hr, div_lt_one hCpos]; have := le_max_right C 1; linarith
  have key := h r r0 r1 1 (by simp)
  have hmem : ((r:ℂ) * 1) ∈ Metric.closedBall (0:ℂ) 1 := by
    simp [Complex.norm_real, abs_of_pos r0]; exact r1.le
  have := hC _ hmem
  rw [key] at this
  have e : ‖-(1 / (r:ℂ))‖ = 1 / r := by
    rw [norm_neg, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [e, hr, one_div_one_div] at this
  have := le_max_left C 1
  linarith
