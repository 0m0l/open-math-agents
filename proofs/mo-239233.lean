import OMAStatements.S_mo_239233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  constructor
  · intro r hr
    constructor <;> nlinarith
  · decide
