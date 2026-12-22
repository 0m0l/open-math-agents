import OMAStatements.S_mo_86542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86542.main := by
  intro E _ _ s hs hne
  exact hs.extremePoints_nonempty hne
