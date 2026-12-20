import OMAStatements.S_mo_444174
import Mathlib

/-! Disproof of mo-444174. -/

open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro h
  have := h 0 1 one_pos id contDiff_id
  simp at this
  norm_num at this
