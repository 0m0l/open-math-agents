import OMAStatements.S_mo_436781
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436781.main := by
  exact fun _ _ h => zorn_le h
