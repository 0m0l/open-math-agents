import OMAStatements.S_mo_421950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421950.main := by
  intro E _ _ x' r
  exact WeakDual.isCompact_closedBall x' r
