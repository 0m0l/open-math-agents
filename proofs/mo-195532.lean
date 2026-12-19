import OMAStatements.S_mo_195532
import Mathlib

/-! False as written: the zero linear map sends 1 ⊗ 1 to 0, not 1. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532.main) := by
  intro h
  have := h 0 1
  simp at this
