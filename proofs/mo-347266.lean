import OMAStatements.S_mo_347266
import Mathlib

/-- The double contraction evaluates an alternating map on a tuple whose first two entries are both `X`. -/
theorem OMA.solution : type_of% @OMA.S_mo_347266.main := by
  intro R V M _ _ _ _ _ n X α
  ext v
  show α (Fin.cons X (Fin.cons X v)) = 0
  exact α.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
