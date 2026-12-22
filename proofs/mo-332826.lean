import OMAStatements.S_mo_332826

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, fun h => by simpa using congrFun h 0, fun x => ⟨?_, ?_⟩⟩
  · rw [gradient_fun_const]
    simp
  · rw [gradient_fun_const']
    simp [VectorField.lieBracket]
