import OMAStatements.S_mo_217754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  simpa using (Finset.card_le_card_shatterer F).trans (Finset.card_shatterer_le_sum_vcDim (𝒜 := F))
