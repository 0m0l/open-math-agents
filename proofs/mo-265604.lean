import OMAStatements.S_mo_265604

open OMA.S_mo_265604

theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  refine ⟨(Algebra.TensorProduct.liftEquiv (R := k) (S := k)).symm, ?_⟩
  intro φ
  rfl
