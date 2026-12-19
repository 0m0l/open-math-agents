import OMAStatements.S_mo_309673

open OMA.S_mo_309673

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_309673.main := by
  intro X _ _ _ _ x y hy hsub
  apply hy
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
    IsFractionRing.injective _ _
  choose g hg using fun a : X.presheaf.stalk y => hsub ⟨a, rfl⟩
  let φ : X.presheaf.stalk y →+* X.presheaf.stalk x :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hg, map_add, map_add, hg, hg]) }
  have hgen : ∀ z : X, genericPoint X ⤳ z :=
    fun z => (genericPoint_spec X).specializes trivial
  have hax : CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      X.presheaf.stalkSpecializes (hgen x) := rfl
  have hay : CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField) =
      X.presheaf.stalkSpecializes (hgen y) := rfl
  have hφ : CommRingCat.ofHom φ ≫ CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField) := by
    ext a
    exact hg a
  let ι := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
  have hdom : IsDominant ι := by
    constructor
    show DenseRange (PrimeSpectrum.comap _)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro a ha
    have : a = 0 := hinj (by simpa using ha)
    rw [this]
    exact Ideal.zero_mem _
  have hsep : IsSeparated (terminal.from X) := Scheme.IsSeparated.isSeparated_terminal_from
  have key : X.fromSpecStalk x = Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk y := by
    refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _) ι ?_
    show Spec.map _ ≫ _ = Spec.map _ ≫ _
    rw [← Category.assoc, ← Spec.map_comp, hφ, hax, hay,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hx : x ∈ Set.range (X.fromSpecStalk y) := by
    have e : (X.fromSpecStalk x) (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
      Scheme.fromSpecStalk_closedPoint
    rw [key] at e
    exact ⟨(Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint (X.presheaf.stalk x)), e⟩
  rw [Scheme.range_fromSpecStalk] at hx
  exact specializes_iff_mem_closure.mp hx
