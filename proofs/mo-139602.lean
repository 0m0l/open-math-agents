import OMAStatements.S_mo_139602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139602.main := by
  intro E _ _ _ _ _ _ _ s hs hne
  exact hs.extremePoints_nonempty hne
