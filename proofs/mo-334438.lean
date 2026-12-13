import OMAStatements.S_mo_334438

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{
    toCategoryStruct := OMA.S_mo_334438.additiveCategoryStruct
    id_comp := fun F => ObjectProperty.FullSubcategory.ext (Functor.id_comp F.obj)
    comp_id := fun F => ObjectProperty.FullSubcategory.ext (Functor.comp_id F.obj)
    assoc := fun F G H => ObjectProperty.FullSubcategory.ext (Functor.assoc F.obj G.obj H.obj)
  }, rfl⟩
