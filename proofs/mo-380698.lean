import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => Prod.swap_swap p, fun p => ⟨fun h => ?_, fun h => ?_⟩, ⟨?_⟩⟩
  · simpa using congrArg Prod.snd h
  · exact Prod.ext (by simp [h]) (by simp [h])
  · exact {
      toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
