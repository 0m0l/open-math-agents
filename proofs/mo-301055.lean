import OMAStatements.S_mo_301055
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hK x ⟨a, ha⟩
  subst ha
  have h := FiniteField.pow_card a
  rw [hK] at h
  calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 3) * a := by ring
    _ = a ^ 2 := by rw [h]; ring
