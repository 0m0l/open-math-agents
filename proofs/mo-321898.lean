import OMAStatements.S_mo_321898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op _ h _
  funext ⟨x, y, z⟩
  simp only [OMA.S_mo_321898.T, OMA.S_mo_321898.T1, OMA.S_mo_321898.oneT, Function.comp_apply]
  rw [h]
