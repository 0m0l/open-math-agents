import OMAStatements.S_mo_437517

theorem OMA.solution : type_of% @OMA.S_mo_437517.main := by
  intro K L A _ _ _ _ _ f hf
  let : LieRing A := LieRing.ofAssociativeRing
  let : LieAlgebra K A := LieAlgebra.ofAssociativeAlgebra
  let fLie : L →ₗ⁅K⁆ A :=
    { f with
      map_lie' := fun {x y} => hf x y }
  refine ⟨UniversalEnvelopingAlgebra.lift K fLie, ?_, ?_⟩
  · intro x
    exact UniversalEnvelopingAlgebra.lift_ι_apply K fLie x
  · intro F hF
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change F (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.lift K fLie (UniversalEnvelopingAlgebra.ι K x)
    rw [hF x, UniversalEnvelopingAlgebra.lift_ι_apply K fLie x]
    rfl
