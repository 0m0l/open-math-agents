import OMAStatements.S_mo_203989
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_203989 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203989.main) := by
  intro h
  have := h ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide)
  revert this
  decide
