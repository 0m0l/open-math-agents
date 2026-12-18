import OMAStatements.S_mo_184890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184890.main := by
  intro E _ _ _
  exact exists_hilbertBasis ℝ E
