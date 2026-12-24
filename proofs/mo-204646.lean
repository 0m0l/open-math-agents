import OMAStatements.S_mo_204646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204646.main := by
  intro s a _ _
  have h1 : (1 + (0 : ℝ)^2)^s = 1 := by
    rw [show (1 + (0 : ℝ)^2) = 1 by norm_num, Real.one_rpow]
  rw [h1]
  constructor
  · rintro ⟨c, hc, h⟩
    have h2 : c * (1 - a - c^2) = 0 := by linear_combination h
    have h3 := (mul_eq_zero.mp h2).resolve_left hc
    have h4 : 0 < c^2 := by positivity
    linarith
  · intro h
    have h5 : 0 < 1 - a := by linarith
    refine ⟨Real.sqrt (1 - a), (Real.sqrt_pos.mpr h5).ne', ?_⟩
    have h6 := Real.sq_sqrt h5.le
    linear_combination (-Real.sqrt (1 - a)) * h6
