import OMAStatements.S_mo_427353
import Mathlib.CategoryTheory.Limits.SmallComplete

open OMA.S_mo_427353

theorem OMA.solution : type_of% @OMA.S_mo_427353.main := by
  intro C _ _ X Y
  exact (inferInstance : Quiver.IsThin C) X Y
