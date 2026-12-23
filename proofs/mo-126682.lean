import OMAStatements.S_mo_126682
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_126682.main := by
  intro X Y _ _ _ _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩
