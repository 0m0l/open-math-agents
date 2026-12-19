import OMAStatements.S_mo_380144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380144.main := by
  intro α f
  exact Function.cantor_injective f
