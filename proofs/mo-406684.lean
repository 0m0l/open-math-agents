import OMAStatements.S_mo_406684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406684.main := by
  intro C f hf
  exact hf.ae_differentiableAt_real
