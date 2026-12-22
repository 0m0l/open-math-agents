import OMAStatements.S_mo_366246
import Mathlib

namespace OMA.W3009

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_366246 ZeroObject

lemma constSheaf_ne_zero (k : Type) [Field k] :
    ¬ IsZero ((constantSheaf (baseScheme k).smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ)) := by
  intro h1
  let s : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ baseScheme k :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let Φ := AlgebraicGeometry.Scheme.pointSmallEtale s
  let P : ((baseScheme k).Etale)ᵒᵖ ⥤ AddCommGrpCat :=
    (Functor.const _).obj (AddCommGrpCat.of ℤ)
  have h2 := (sheafToPresheaf _ AddCommGrpCat).map_isZero h1
  have h3 := (Φ.presheafFiber (A := AddCommGrpCat)).map_isZero h2
  have h4 : IsZero ((Φ.presheafFiber (A := AddCommGrpCat)).obj P) :=
    h3.of_iso (@asIso _ _ _ _ ((Φ.presheafFiber (A := AddCommGrpCat)).map
      (toSheafify (baseScheme k).smallEtaleTopology P))
      (Φ.W_isInvertedBy_presheafFiber (A := AddCommGrpCat) _
        ((baseScheme k).smallEtaleTopology.W_toSheafify P)))
  have := IsFiltered.isConnected (Φ.fiber.Elementsᵒᵖ)
  have e : (Φ.presheafFiber (A := AddCommGrpCat)).obj P ≅ AddCommGrpCat.of ℤ :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitConstCocone (Φ.fiber.Elementsᵒᵖ) (AddCommGrpCat.of ℤ))
  have h5 := h4.of_iso e.symm
  rw [AddCommGrpCat.isZero_iff_subsingleton] at h5
  have : (1 : ℤ) = 0 := Subsingleton.elim (α := AddCommGrpCat.of ℤ) 1 0
  exact one_ne_zero this

lemma coeff_ne_zero (k : Type) [Field k] : ¬ IsZero (coefficients k) := by
  let _ := instHasDerivedCategoryAbelianSheaves k
  intro h
  apply constSheaf_ne_zero k
  have := (DerivedCategory.homologyFunctor (AbelianSheaves k) 0).map_isZero h
  exact this.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm

theorem aux : type_of% @OMA.S_mo_366246.main := by
  intro k _ _
  let _ := instHasDerivedCategoryAbelianSheaves k
  refine ⟨fun T hT => ⟨fun n => (hypercohomology k).homologySequenceComposableArrows₅_exact
    T hT.1 n (n + 1) rfl,
    (hypercohomology k).homologySequence_mono_shift_map_mor₁_iff T hT.1 (-1) 0 _⟩, ?_⟩
  let X := coefficients k
  have hX0 : X.IsGE 0 := by
    show ((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0
    infer_instance
  have hX1 : X.IsLE 0 := by
    show ((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0
    infer_instance
  refine ⟨Triangle.mk (0 : X ⟶ 0) 0 (𝟙 (X⟦(1 : ℤ)⟧)), ⟨contractible_distinguished₂ X, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨DerivedCategory.TStructure.t.isGE_of_ge X (-1) 0, hX1⟩
  · constructor
    · rw [DerivedCategory.isGE_iff]
      intro i _
      exact (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)
    · rw [DerivedCategory.isLE_iff]
      intro i _
      exact (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)
  · show IsPicard (X⟦(1 : ℤ)⟧)
    constructor
    · exact DerivedCategory.TStructure.t.isGE_shift X 0 1 (-1)
    · have := DerivedCategory.TStructure.t.isLE_shift X 0 1 (-1)
      exact DerivedCategory.TStructure.t.isLE_of_le _ (-1) 0
  · intro hm
    have : Mono (((hypercohomology k).shift (0 : ℤ)).map (0 : X ⟶ 0)) := hm
    have hz := IsZero.of_mono (((hypercohomology k).shift (0 : ℤ)).map (0 : X ⟶ 0))
      (((hypercohomology k).shift (0 : ℤ)).map_isZero (isZero_zero (D k)))
    rw [AddCommGrpCat.isZero_iff_subsingleton] at hz
    have hs : Subsingleton (X ⟶ X⟦(0 : ℤ)⟧) := hz
    have e0 : ((shiftFunctorZero (D k) ℤ).inv.app X : X ⟶ X⟦(0 : ℤ)⟧) = 0 :=
      @Subsingleton.elim _ hs _ _
    apply coeff_ne_zero k
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 X = (shiftFunctorZero (D k) ℤ).inv.app X ≫ (shiftFunctorZero (D k) ℤ).hom.app X := by
          simp
      _ = 0 := by rw [e0, zero_comp]

end OMA.W3009

theorem OMA.solution : type_of% @OMA.S_mo_366246.main := OMA.W3009.aux
