import OMAStatements.S_mo_135493
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_135493.main := by
  intro R M N _ _ _ _ _ ⟨e₁⟩ ⟨e₂⟩
  exact ⟨(TensorProduct.congr e₁ e₂).trans (TensorProduct.lid R R)⟩
