import OMAStatements.S_mo_296236

open CategoryTheory DerivedCategory OMA.S_mo_296236

universe u₁ v₁ u₂ v₂ w

namespace OMA.P_mo_296236

private theorem comparison_naturality
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w} D]
    (F : C ⥤ D) [F.Additive] {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (derivedOnObjects F).map f ≫ (comparison F J).hom =
      (comparison F I).hom ≫ (localizeComplex D).map (imageMap F φ) := by
  have h := (localizeNonnegative D).congr_map
    (InjectiveResolution.isoRightDerivedToHomotopyCategoryObj_hom_naturality f I J φ hφ F)
  simp only [Functor.map_comp] at h
  exact h

end OMA.P_mo_296236

open OMA.P_mo_296236 in
theorem OMA.solution : type_of% @OMA.S_mo_296236.main := by
  intro C _ _ _ D _ _ _ _ F _ X Y f I J φ hφ
  obtain ⟨T, j, hj, hinj, hbound⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (imageComplex F J) 0
  letI : T.IsStrictlyGE 0 := hbound
  letI (n : ℤ) : Injective (T.X n) := hinj n
  letI : T.IsKInjective := CochainComplex.isKInjective_of_injective T 0
  have hj' : IsIso ((localizeComplex D).map j) := by
    change IsIso (Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map j))
    rw [isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact hj
  refine ⟨T, hbound, hinj, j, hj, ?_⟩
  let transport := Iso.homCongr (comparison F I)
    (comparison F J ≪≫ asIso ((localizeComplex D).map j))
  have induced : transport ((derivedOnObjects F).map f) =
      (localizeComplex D).map (imageMap F φ ≫ j) := by
    change (comparison F I).inv ≫ (derivedOnObjects F).map f ≫ (comparison F J).hom ≫
      (localizeComplex D).map j = _
    rw [← Category.assoc ((derivedOnObjects F).map f), comparison_naturality F f I J φ hφ]
    simp only [Functor.map_comp, Iso.inv_hom_id_assoc, Category.assoc]
  let P := HomotopyCategory.quotient D (.up ℤ)
  have bijective := CochainComplex.IsKInjective.Qh_map_bijective
    (P.obj (imageComplex F I)) T
  intro g
  change (∃ ψ : imageComplex F I ⟶ T, transport g = (localizeComplex D).map ψ) ∧
    ∀ ψ : imageComplex F I ⟶ T, transport g = (localizeComplex D).map ψ →
      (g = (derivedOnObjects F).map f ↔ Nonempty (Homotopy ψ (imageMap F φ ≫ j)))
  obtain ⟨k, hk⟩ := bijective.surjective (transport g)
  obtain ⟨ψ, rfl⟩ := P.map_surjective k
  refine ⟨⟨ψ, hk.symm⟩, ?_⟩
  intro ψ hψ
  constructor
  · intro heq
    rw [heq, induced] at hψ
    exact ⟨HomotopyCategory.homotopyOfEq _ _ (bijective.injective hψ.symm)⟩
  · rintro ⟨h⟩
    apply transport.injective
    rw [hψ, induced]
    exact Qh.congr_map (HomotopyCategory.eq_of_homotopy _ _ h)
