import OMAStatements.S_mo_227870

open OMA.S_mo_227870

theorem OMA.solution : type_of% @OMA.S_mo_227870.main := by
  intro E _ _ x' r
  exact WeakDual.isCompact_closedBall x' r
