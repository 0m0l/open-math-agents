import OMAStatements.S_mo_460885

open CategoryTheory MonoidalCategory

/-- The right adjoint of a monoidal functor is lax monoidal, and lax monoidal functors send monoid objects to monoid objects. -/
theorem OMA.solution : type_of% @OMA.S_mo_460885.main := by
  intro C D _ _ _ _ L R adj _
  let lax : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  let m : MonObj (L.obj (𝟙_ C)) := L.monObjObj (𝟙_ C)
  exact ⟨⟨lax⟩, fun X _ => ⟨R.monObjObj X⟩, ⟨R.monObjObj (L.obj (𝟙_ C))⟩⟩
