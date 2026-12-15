import OMAStatements.S_mo_168333
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_168333.main := by
  intro G H _ _ _ _ _ _ _ _ _ _
  exact ⟨(TensorProduct.lift.equiv (RingHom.id ℤ) _ _ _).symm.toAddEquiv, fun f g h => rfl⟩
