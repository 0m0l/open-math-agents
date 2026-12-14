import OMAStatements.S_mo_290056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290056.main := by
  intro α _ f
  exact ⟨f.map_lfp, fun a ha => f.lfp_le_fixed ha⟩
