import OMAStatements.S_mo_143728
import Mathlib

-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143728.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 4)
  have h1 := Fintype.card_congr e
  revert h1
  decide

