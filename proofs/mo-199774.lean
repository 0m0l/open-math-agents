import OMAStatements.S_mo_199774

open OMA.S_mo_199774

theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp [diagAction, permAction, PiTensorProduct.reindex_tprod] <;> rfl
