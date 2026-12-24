import OMAStatements.S_mo_450149
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  apply mul_left_cancel₀ (inv_ne_zero (abs_ne_zero.mpr ha))
  rw [← integral_const_mul]
  have h := Measure.integral_comp_mul_left (fun y : ℝ => f y * |y|⁻¹) a
  simpa only [smul_eq_mul, abs_inv, abs_mul, mul_inv, mul_left_comm] using h
