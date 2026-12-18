import Mathlib
/-! # Factorization systems in a triangulated category
Source: https://mathoverflow.net/questions/164894

A natural weak factorization system in every additive category (in particular,
every triangulated category) consists of the split monomorphisms and split
epimorphisms. We spell out factorization and the two lifting-class equalities.
-/
namespace OMA.S_mo_164894
open CategoryTheory CategoryTheory.Limits
universe v u
def SM {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ r : Y ⟶ X, f ≫ r = 𝟙 X
def SE {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y
def Lifts {C : Type u} [Category.{v} C] {A B X Y : C}
    (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (a : A ⟶ X) (b : B ⟶ Y), a ≫ p = i ≫ b →
    ∃ d : B ⟶ X, i ≫ d = a ∧ d ≫ p = b
theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C],
    (∀ (X Y : C) (f : X ⟶ Y), ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      SM i ∧ SE p ∧ i ≫ p = f) ∧
    (∀ (A B : C) (i : A ⟶ B), SM i ↔
      ∀ (X Y : C) (p : X ⟶ Y), SE p → Lifts i p) ∧
    (∀ (X Y : C) (p : X ⟶ Y), SE p ↔
      ∀ (A B : C) (i : A ⟶ B), SM i → Lifts i p) := by sorry
end OMA.S_mo_164894
