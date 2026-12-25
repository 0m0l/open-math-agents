import OMAStatements.S_mo_146966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146966.main := by
  intro α f hf
  exact ⟨Ultrafilter.of f, Ultrafilter.of_le f⟩
