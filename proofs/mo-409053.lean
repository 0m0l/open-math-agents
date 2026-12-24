import OMAStatements.S_mo_409053
import Mathlib

/-!
Expand the 3 by 3 determinant with the explicit formula and close by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409053.main := by
  intro K _ _ a0 a1 a2 a3 a4 a5
  simp [Matrix.det_fin_three]
  ring
