import OMAStatements.S_mo_371425
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Real.ball_eq_Ioo, Real.diam_Ioo (by linarith)]
  field_simp
  ring
