import Mathlib

/-!
# Quasi-abelian categories and vector spaces

Source: https://mathoverflow.net/questions/479793
Credit: @Andyi955

Let C be an Artinian, Quillen exact, C-linear, essentially small category with
finite-dimensional Hom spaces. Does C admit an exact, faithful functor to the
category of finite-dimensional complex vector spaces?
-/

namespace OMA.S_mo_479793

open CategoryTheory Limits

universe v u

/-- A short complex is a kernel-cokernel pair when its first map is a kernel of
its second map and its second map is a cokernel of its first map. -/
def IsKernelCokernelPair {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (S : ShortComplex C) : Prop :=
  Nonempty (IsLimit (KernelFork.ofι S.f S.zero)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))

/-- A morphism is an inflation (admissible monomorphism) with respect to a class
of conflations if it occurs as the first morphism of a conflation. -/
def IsInflation {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (conflations : Set (ShortComplex C)) {X Y : C} (i : X ⟶ Y) : Prop :=
  ∃ (Z : C) (p : Y ⟶ Z) (h : i ≫ p = 0), ShortComplex.mk i p h ∈ conflations

/-- A morphism is a deflation (admissible epimorphism) with respect to a class
of conflations if it occurs as the second morphism of a conflation. -/
def IsDeflation {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (conflations : Set (ShortComplex C)) {Y Z : C} (p : Y ⟶ Z) : Prop :=
  ∃ (X : C) (i : X ⟶ Y) (h : i ≫ p = 0), ShortComplex.mk i p h ∈ conflations

/-- A Quillen exact structure on an additive category (Buhler, Definition 2.1):
a class of kernel-cokernel pairs closed under isomorphism such that identities
are inflations and deflations, inflations and deflations are closed under
composition, pushouts of inflations exist and are inflations, and pullbacks of
deflations exist and are deflations. -/
structure QuillenExactStructure (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] where
  conflations : Set (ShortComplex C)
  isKernelCokernelPair : ∀ S ∈ conflations, IsKernelCokernelPair S
  closed_iso : ∀ {S₁ S₂ : ShortComplex C},
    Nonempty (S₁ ≅ S₂) → S₁ ∈ conflations → S₂ ∈ conflations
  id_inflation : ∀ X : C, IsInflation conflations (𝟙 X)
  id_deflation : ∀ X : C, IsDeflation conflations (𝟙 X)
  comp_inflation : ∀ {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z},
    IsInflation conflations i → IsInflation conflations j →
    IsInflation conflations (i ≫ j)
  comp_deflation : ∀ {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z},
    IsDeflation conflations p → IsDeflation conflations q →
    IsDeflation conflations (p ≫ q)
  pushout_inflation : ∀ {X Y X' : C} {i : X ⟶ Y} (u : X ⟶ X'),
    IsInflation conflations i →
    ∃ (Y' : C) (u' : Y ⟶ Y') (i' : X' ⟶ Y'),
      IsPushout i u u' i' ∧ IsInflation conflations i'
  pullback_deflation : ∀ {Y Z Z' : C} {p : Y ⟶ Z} (v : Z' ⟶ Z),
    IsDeflation conflations p →
    ∃ (Y' : C) (v' : Y' ⟶ Y) (p' : Y' ⟶ Z'),
      IsPullback v' p' p v ∧ IsDeflation conflations p'

/-- Does every Artinian, Quillen exact, C-linear, essentially small category
with finite-dimensional Hom spaces admit an exact, faithful functor to the
category of finite-dimensional complex vector spaces? -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [HasZeroObject C]
      [HasBinaryBiproducts C] [Linear ℂ C] [EssentiallySmall.{0} C]
      (E : QuillenExactStructure C),
      (∀ X : C, IsArtinianObject X) →
      (∀ X Y : C, Module.Finite ℂ (X ⟶ Y)) →
      ∃ (F : C ⥤ FGModuleCat.{0} ℂ) (_ : F.PreservesZeroMorphisms),
        F.Faithful ∧ ∀ S ∈ E.conflations, (S.map F).ShortExact := by
  sorry

end OMA.S_mo_479793
