import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Order.WellFounded

/-!
# A Noetherian subobject that still surjects

Source: https://mathoverflow.net/questions/404902/derived-category-supported-in-a-serre-subcategory-of-a-locally-noetherian-catego

This is the explicit epimorphism question in the final paragraph. Every object
in the ambient Grothendieck abelian category is a directed union of Noetherian
subobjects. An epimorphism onto a Noetherian object stays an epimorphism on
some Noetherian subobject of its domain.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace OMA.S_mo_404902

/-- Each object is the union of a directed family of Noetherian subobjects.
The local Noetherian hypothesis is expressed in its directed-union form. -/
def HasNoetherianUnions (C : Type u) [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] : Prop :=
  ∀ X : C, ∃ A : Set (Subobject X), A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧
    (∀ P ∈ A, IsNoetherianObject (P : C)) ∧ sSup A = ⊤

theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C],
      HasNoetherianUnions C → ∀ {X Y : C} [IsNoetherianObject Y] (f : X ⟶ Y) [Epi f],
        ∃ P : Subobject X, IsNoetherianObject (P : C) ∧ Epi (P.arrow ≫ f) := by
  sorry

end OMA.S_mo_404902
