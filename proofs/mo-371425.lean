import OMAStatements.S_mo_371425
import Mathlib

open OMA.S_mo_371425


theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Real.ball_eq_Ioo, Real.diam_Ioo (by linarith), show p + r - (p - r) = 2 * r by ring, mul_div_assoc,
    div_self hr.ne', mul_one]
