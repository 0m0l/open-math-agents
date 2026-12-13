import OMAStatements.S_mo_302298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302298.main := by
  intro α f
  exact Function.cantor_surjective f
