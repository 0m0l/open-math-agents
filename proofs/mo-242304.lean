import OMAStatements.S_mo_242304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M h1 h2
  constructor
  · simpa using Fintype.card_le_of_injective M h1
  · simpa using Fintype.card_le_of_injective _ h2
