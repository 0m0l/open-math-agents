import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Yoneda

/-!
# Completing model categories to compute an existing left derived functor

Source: https://mathoverflow.net/questions/178315

Both of the original questions are answered by one extension. The old inclusions
are fully faithful on the underlying categories and on their localizations. The
larger categories may change which old objects are cofibrant. The extension has
a right adjoint, and preserves cofibrations and trivial cofibrations.
-/

open CategoryTheory HomotopicalAlgebra Limits

namespace OMA.S_mo_178315

universe v u

abbrev Presheaves (K : Type u) [Category.{v} K] := Kᵒᵖ ⥤ Type (max u v)

structure Completion {C D HC HD : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} HC] [Category.{v} HD] [CategoryWithWeakEquivalences C]
    [CategoryWithWeakEquivalences D] (qC : C ⥤ HC) (qD : D ⥤ HD)
    (F : C ⥤ D) (G : HC ⥤ HD) (e : qC ⋙ G ⟶ F ⋙ qD) where
  Source : Type ((max u v) + 1)
  Target : Type ((max u v) + 1)
  [sourceCategory : Category.{max u v} Source]
  [targetCategory : Category.{max u v} Target]
  [sourceModel : ModelCategory Source]
  [targetModel : ModelCategory Target]
  sourceEmbedding : C ⥤ Source
  targetEmbedding : D ⥤ Target
  sourceFullyFaithful : sourceEmbedding.FullyFaithful
  targetFullyFaithful : targetEmbedding.FullyFaithful
  sourcePreservesWeakEquivalences : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    WeakEquivalence f → WeakEquivalence (sourceEmbedding.map f)
  targetPreservesWeakEquivalences : ∀ ⦃X Y : D⦄ (f : X ⟶ Y),
    WeakEquivalence f → WeakEquivalence (targetEmbedding.map f)
  localizeSource : Source ⥤ Presheaves HC
  localizeTarget : Target ⥤ Presheaves HD
  [sourceLocalization : localizeSource.IsLocalization (weakEquivalences Source)]
  [targetLocalization : localizeTarget.IsLocalization (weakEquivalences Target)]
  sourceSquare : sourceEmbedding ⋙ localizeSource ≅ qC ⋙ uliftYoneda.{max u v}
  targetSquare : targetEmbedding ⋙ localizeTarget ≅ qD ⋙ uliftYoneda.{max u v}
  extension : Source ⥤ Target
  rightAdjoint : Target ⥤ Source
  extensionAdjunction : extension ⊣ rightAdjoint
  extendsOld : sourceEmbedding ⋙ extension ≅ F ⋙ targetEmbedding
  preservesCofibrations : ∀ ⦃X Y : Source⦄ (f : X ⟶ Y),
    Cofibration f → Cofibration (extension.map f)
  preservesTrivialCofibrations : ∀ ⦃X Y : Source⦄ (f : X ⟶ Y),
    trivialCofibrations Source f → trivialCofibrations Target (extension.map f)
  derived : Presheaves HC ⥤ Presheaves HD
  comparison : localizeSource ⋙ derived ⟶ extension ⋙ localizeTarget
  isLeftDerived : derived.IsLeftDerivedFunctor comparison (weakEquivalences Source)
  derivedSquare : uliftYoneda.{max u v} ⋙ derived ≅ G ⋙ uliftYoneda.{max u v}
  computes : ∀ P : Source, ∃ (R : Source) (p : R ⟶ P), IsCofibrant R ∧ Fibration p ∧ WeakEquivalence p ∧
    ∃ i : localizeTarget.obj (extension.obj R) ≅ derived.obj (localizeSource.obj P),
      i.hom ≫ comparison.app P = localizeTarget.map (extension.map p)
  computesOld : ∀ X : C, ∃ (R : Source) (p : R ⟶ sourceEmbedding.obj X),
    IsCofibrant R ∧ Fibration p ∧ WeakEquivalence p ∧
    ∃ i : uliftYoneda.{max u v}.obj (G.obj (qC.obj X)) ≅ localizeTarget.obj (extension.obj R),
      i.hom ≫ localizeTarget.map (extension.map p) ≫ localizeTarget.map (extendsOld.hom.app X) ≫
          targetSquare.hom.app (F.obj X) = uliftYoneda.{max u v}.map (e.app X)

theorem main : ∀ {C D HC HD : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} HC] [Category.{v} HD] [ModelCategory C] [ModelCategory D]
    (qC : C ⥤ HC) (qD : D ⥤ HD) [qC.IsLocalization (weakEquivalences C)]
    [qD.IsLocalization (weakEquivalences D)]
    (F : C ⥤ D) (G : HC ⥤ HD) (e : qC ⋙ G ⟶ F ⋙ qD)
    [G.IsLeftDerivedFunctor e (weakEquivalences C)], Nonempty (Completion qC qD F G e) := by
  sorry

end OMA.S_mo_178315
