import Mathlib

/-!
Source: https://mathoverflow.net/questions/426660

The main existence question asks for a functor between homotopical categories
that has a total left derived functor but has no point-set left derived functor.
Following Shulman (https://arxiv.org/abs/math/0610194, Definitions 2.3–2.5),
a total left derived functor is a right Kan extension of the functor followed
by target localization, along source localization. A point-set left derived
functor is a functor to the original target, with a natural transformation to
the original functor whose localization exhibits a left derived functor.
-/

open CategoryTheory Functor

namespace OMA.S_mo_426660

/-- The weak equivalences contain identities and satisfy two out of six. -/
def Homotopical {C : Type} [Category.{0} C] (W : MorphismProperty C) : Prop :=
  W.ContainsIdentities ∧
    ∀ ⦃A B C D⦄ (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
      W (f ≫ g) → W (g ≫ h) → W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h)

structure Counterexample where
  Source : Type
  Target : Type
  HoSource : Type
  HoTarget : Type
  [sourceCategory : Category.{0} Source]
  [targetCategory : Category.{0} Target]
  [hoSourceCategory : Category.{0} HoSource]
  [hoTargetCategory : Category.{0} HoTarget]
  WSource : MorphismProperty Source
  WTarget : MorphismProperty Target
  sourceHomotopical : Homotopical WSource
  targetHomotopical : Homotopical WTarget
  qSource : Source ⥤ HoSource
  qTarget : Target ⥤ HoTarget
  [sourceLocalization : qSource.IsLocalization WSource]
  [targetLocalization : qTarget.IsLocalization WTarget]
  F : Source ⥤ Target
  derived : HoSource ⥤ HoTarget
  comparison : qSource ⋙ derived ⟶ F ⋙ qTarget
  total : derived.IsLeftDerivedFunctor comparison WSource
  noPointSet : ¬ ∃ (P : Source ⥤ Target) (ε : P ⟶ F)
      (R : HoSource ⥤ HoTarget) (i : qSource ⋙ R ≅ P ⋙ qTarget),
      R.IsLeftDerivedFunctor (i.hom ≫ whiskerRight ε qTarget) WSource

theorem main : Nonempty Counterexample := by
  sorry

end OMA.S_mo_426660
