import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.HomCongr

/-!
# Testing equality with a derived morphism by chain homotopy

Source https://mathoverflow.net/questions/296236

Take injective resolutions `I` and `J` of the source and target of `f`.
Lift `f` to a cochain map `φ`, for instance with `InjectiveResolution.desc`.
After applying `F` to both resolutions, choose a bounded below injective
resolution `j` of the resulting target complex. Transport the given derived
morphism `g` to the resulting source and the new target, and represent it by
a cochain map `ψ` into the new target. Such a representative always exists.
Then `g = RF(f)` exactly when `ψ` and `j ∘ F(φ)` are chain homotopic. This
reduces the comparison to the degreewise cochain-homotopy equations, for
every choice of the lift and representative.

The argument applies to additive functors between abelian categories with
enough injectives, covering left exact functors between Grothendieck abelian
categories. The total right derived functor on objects is modeled by Mathlib's
functor to the homotopy category of injective-resolution images, followed by
extension to integer degrees and localization.
-/

namespace OMA.S_mo_296236

open CategoryTheory DerivedCategory

universe u₁ v₁ u₂ v₂ w

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w} D]

/-- Localization of integer-indexed cochain complexes through the homotopy category. -/
noncomputable abbrev localizeComplex (D : Type u₂) [Category.{v₂} D] [Abelian D]
    [HasDerivedCategory.{w} D] : CochainComplex D ℤ ⥤ DerivedCategory D :=
  HomotopyCategory.quotient D (.up ℤ) ⋙ Qh

/-- Extend a nonnegative complex by zero and pass to the derived category. -/
noncomputable abbrev localizeNonnegative (D : Type u₂) [Category.{v₂} D] [Abelian D]
    [HasDerivedCategory.{w} D] : HomotopyCategory D (.up ℕ) ⥤ DerivedCategory D :=
  ComplexShape.embeddingUpNat.extendHomotopyFunctor D ⋙ Qh

variable (F : C ⥤ D) [F.Additive]

/-- The total right derived functor evaluated on objects of the abelian category. -/
noncomputable def derivedOnObjects : C ⥤ DerivedCategory D :=
  F.rightDerivedToHomotopyCategory ⋙ localizeNonnegative D

/-- Apply the original functor degreewise to a chosen injective resolution. -/
noncomputable abbrev imageComplex {X : C} (I : InjectiveResolution X) : CochainComplex D ℤ :=
  ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend ComplexShape.embeddingUpNat

/-- Apply the original functor degreewise to a lift between chosen resolutions. -/
noncomputable abbrev imageMap {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (φ : I.cocomplex ⟶ J.cocomplex) : imageComplex F I ⟶ imageComplex F J :=
  (ComplexShape.embeddingUpNat.extendFunctor D).map ((F.mapHomologicalComplex (.up ℕ)).map φ)

/-- Identify the derived object with the image of a chosen injective resolution. -/
noncomputable def comparison {X : C} (I : InjectiveResolution X) :
    (derivedOnObjects F).obj X ≅ (localizeComplex D).obj (imageComplex F I) :=
  (localizeNonnegative D).mapIso (I.isoRightDerivedToHomotopyCategoryObj F)

/-- In one fixed injective target model, equality with the induced map is exactly chain homotopy. -/
theorem main : ∀ {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [EnoughInjectives D] [HasDerivedCategory.{w} D]
    (F : C ⥤ D) [F.Additive] {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex),
    I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 →
    ∃ (T : CochainComplex D ℤ) (_ : T.IsStrictlyGE 0) (_ : ∀ n, Injective (T.X n))
      (j : imageComplex F J ⟶ T), QuasiIso j ∧
      ∀ g : (derivedOnObjects F).obj X ⟶ (derivedOnObjects F).obj Y,
        let transported := (comparison F I).inv ≫ g ≫ (comparison F J).hom ≫
          (localizeComplex D).map j
        (∃ ψ : imageComplex F I ⟶ T, transported = (localizeComplex D).map ψ) ∧
        ∀ ψ : imageComplex F I ⟶ T, transported = (localizeComplex D).map ψ →
          (g = (derivedOnObjects F).map f ↔ Nonempty (Homotopy ψ (imageMap F φ ≫ j))) := by sorry

end OMA.S_mo_296236
