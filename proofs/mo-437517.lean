import OMAStatements.S_mo_437517

open OMA.S_mo_437517

theorem OMA.solution : type_of% @OMA.S_mo_437517.main := by
  intro K L A _ _ _ _ _ f hf
  letI : LieRing A := LieRing.ofAssociativeRing
  let g : L →ₗ⁅K⁆ A := { f with map_lie' := fun {x y} => hf x y }
  refine ⟨UniversalEnvelopingAlgebra.lift K g, ?_, ?_⟩
  · intro x
    exact UniversalEnvelopingAlgebra.lift_ι_apply K g x
  · intro F hF
    apply (UniversalEnvelopingAlgebra.lift_unique K g F).mp
    funext x
    exact hF x
