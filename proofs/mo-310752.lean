import OMAStatements.S_mo_310752

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  intro C _ J _ _ T _
  exact ⟨hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Monad.forget T),
    inferInstance⟩
