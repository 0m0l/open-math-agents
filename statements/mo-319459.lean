import Mathlib

/-! # The concreteness preorder on categories
https://mathoverflow.net/questions/319459

Concretizability is invariant under taking opposite categories.
-/
namespace OMA.S_mo_319459
open CategoryTheory
universe u v w

theorem main : ∀ (C : Type u) [Category.{v} C],
    (∃ F : C ⥤ Type w, F.Faithful) ↔ (∃ G : Cᵒᵖ ⥤ Type w, G.Faithful) := by sorry
end OMA.S_mo_319459
