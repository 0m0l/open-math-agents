import OMAStatements.S_mo_490216
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_490216.main := by
  intro X _ s f hs hne hf
  obtain ⟨x, hx, h⟩ := hs.exists_isMaxOn hne hf
  exact ⟨x, hx, fun y hy => h hy⟩
