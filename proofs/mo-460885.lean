import OMAStatements.S_mo_460885

open CategoryTheory MonoidalCategory OMA.S_mo_460885

theorem OMA.solution : type_of% @OMA.S_mo_460885.main := by
  intro C D _ _ _ _ L R adj _
  letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  refine ⟨⟨inferInstance⟩, fun X _ => ⟨R.monObjObj X⟩, ?_⟩
  letI : MonObj (L.obj (𝟙_ C)) := L.monObjObj (𝟙_ C)
  exact ⟨R.monObjObj (L.obj (𝟙_ C))⟩
