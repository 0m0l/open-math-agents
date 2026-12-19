import OMAStatements.S_mo_214996

/-
The 3 × 3 tridiagonal matrix with off-diagonal entries a, b has determinant
x (x² − a² − b²): expand along the last column or evaluate the 3 × 3 determinant.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  rw [Matrix.det_fin_three]
  simp
  ring
