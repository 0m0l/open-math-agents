import OMAStatements.S_mo_182682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182682.main := by
  intro f f' a b hab hfc hfI hff'
  exact exists_hasDerivAt_eq_zero hab hfc hfI hff'
