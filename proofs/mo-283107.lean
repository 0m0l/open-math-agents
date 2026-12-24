import OMAStatements.S_mo_283107

open OMA.S_mo_283107

theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  refine ⟨fun b => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    apply TensorProduct.ext'
    intro x y
    simp [counit, comul, mul_assoc]
