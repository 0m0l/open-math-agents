import OMAStatements.S_mo_488268
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_488268.main := by
  intro E _ _ h; exact ⟨InnerProductSpace.ofNorm ℝ h⟩
