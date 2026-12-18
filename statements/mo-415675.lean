import Mathlib

/-!
# The Beck–Chevalley criterion for left Kan extension

Igor Sikora, A functor preserving adjunction between functor categories.
https://mathoverflow.net/questions/415675/a-functor-preserving-adjunction-between-functor-categories

The mate of the associativity square for precomposition is invertible exactly
when postcomposition preserves the left Kan extensions along the given functor.
Preservation of the defining comma-category colimits is a sufficient condition
when the extensions are pointwise.
-/

namespace OMA.S_mo_415675

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe u₀ u vD uD vE uE

variable {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
  {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]

def rightSquare (Q : C₀ ⥤ C) (F : D ⥤ E) :
    TwoSquare ((whiskeringLeft C₀ C D).obj Q) ((whiskeringRight C D E).obj F)
      ((whiskeringRight C₀ D E).obj F) ((whiskeringLeft C₀ C E).obj Q) :=
  TwoSquare.mk _ _ _ _
    { app X := (Functor.associator Q X F).hom
      naturality X Y f := by ext c; simp }

noncomputable def comparison (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X] :
    (whiskeringRight C₀ D E).obj F ⋙ Q.lan ⟶
      Q.lan ⋙ (whiskeringRight C D E).obj F :=
  ((mateEquiv (Q.lanAdjunction D) (Q.lanAdjunction E)).symm
    (rightSquare Q F)).natTrans

theorem main :
    ∀ (C₀ : Type u₀) (C : Type u) [SmallCategory C₀] [SmallCategory C]
      (D : Type uD) [Category.{vD} D] (E : Type uE) [Category.{vE} E]
      (Q : C₀ ⥤ C) (F : D ⥤ E)
      [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
      [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X],
      (IsIso (comparison Q F) ↔ ∀ X : C₀ ⥤ D,
        (Q.leftKanExtension X ⋙ F).IsLeftKanExtension
          (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom)) ∧
      ((∀ X : C₀ ⥤ D, Q.HasPointwiseLeftKanExtension X) →
        (∀ (X : C₀ ⥤ D) (c : C), PreservesColimit (CostructuredArrow.proj Q c ⋙ X) F) →
        IsIso (comparison Q F)) := by
  sorry

end OMA.S_mo_415675
