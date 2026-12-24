import OMAStatements.S_mo_410494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u a r h
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have ha : 0 < a := by simp only [a]; positivity
  refine ⟨ha, by simp only [r]; positivity, ?_, ?_, ?_⟩
  · simp only [r, h, a]; field_simp; nlinarith [hid]
  · simp only [r, h, a]; field_simp
  · have := ((hasDerivAt_id' (a * u)).div_const a).cosh.const_mul a
    refine this.congr_deriv ?_
    field_simp
