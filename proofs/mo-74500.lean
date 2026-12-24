import OMAStatements.S_mo_74500
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intro A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨fun h => ?_, fun h => h, fun h => h⟩
  ext x
  have := SetLike.ext_iff.mp h x
  simpa using this
