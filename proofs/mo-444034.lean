import OMAStatements.S_mo_444034
open AlgebraicGeometry CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_444034.main := by
  intro X S f V
  letI := CategoryTheory.Functor.isContinuous_comp.{0} V.ι.opensFunctor
    (TopologicalSpace.Opens.map f.base)
    (Opens.grothendieckTopology V) (Opens.grothendieckTopology S) (Opens.grothendieckTopology X)
  letI := CategoryTheory.Functor.isContinuous_comp.{0} (TopologicalSpace.Opens.map (f ∣_ V).base)
    (f ⁻¹ᵁ V).ι.opensFunctor
    (Opens.grothendieckTopology V) (Opens.grothendieckTopology (f ⁻¹ᵁ V).toScheme)
    (Opens.grothendieckTopology X)
  refine ⟨SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardNatIso _ (NatIso.ofComponents
      (fun U ↦ eqToIso (image_morphismRestrict_preimage f V U)) fun _ ↦ rfl) ≪≫
    SheafOfModules.pushforwardCongr ?_ ≪≫ (SheafOfModules.pushforwardComp _ _).symm⟩
  ext U x
  have h : (V.ι.appIso U.unop).inv ≫ f.app (V.ι ''ᵁ U.unop) ≫
      X.presheaf.map (eqToHom (image_morphismRestrict_preimage f V U.unop)).op =
      (f ∣_ V).app U.unop ≫ ((f ⁻¹ᵁ V).ι.appIso ((f ∣_ V) ⁻¹ᵁ U.unop)).inv := by
    rw [morphismRestrict_app, Scheme.Opens.ι_appIso, Scheme.Opens.ι_appIso]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact congr($h x)
