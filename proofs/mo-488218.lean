import OMAStatements.S_mo_488218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  obtain ⟨B, h, hl⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk A)
  exact ⟨B, h, hl⟩
