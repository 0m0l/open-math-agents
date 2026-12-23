import OMAStatements.S_mo_420201
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_420201.main := by
  intro X Y Z _ _ _ f g kf kg hf hg
  exact ⟨hg.comp hf, fun x y => hf.dist_le_mul x y⟩
