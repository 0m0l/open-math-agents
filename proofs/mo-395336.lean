import OMAStatements.S_mo_395336

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_395336

theorem OMA.solution : type_of% @OMA.S_mo_395336.main := by
  constructor
  · intro C _ _ _
    refine ⟨⟨inferInstance⟩, fun M N => ⟨?_, ?_⟩⟩
    · exact ⟨inferInstance, rfl⟩
    · exact ⟨@Mon.instMonObjTensorObj C _ _ (reverseBraiding C) M.X N.X _ _, rfl⟩
  · intro C _ _ _
    refine ⟨⟨inferInstance, ⟨inferInstance⟩⟩, fun M N => ?_⟩
    rw [SymmetricCategory.reverseBraiding_eq C]
