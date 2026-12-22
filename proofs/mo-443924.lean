import OMAStatements.S_mo_443924
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443924.main) := by
  intro h
  exact absurd (h (Idx := Unit) (Coeff := Unit) (D := { lt := fun _ _ => True, piTilde := fun _ _ => default, piMat := fun _ _ => default, coeffNonnegInv := fun _ => True, coeffNonnegNegInv := fun _ => False })) (by simp)
