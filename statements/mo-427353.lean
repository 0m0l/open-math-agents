import Mathlib

/-!
# Freyd's small-completeness paradox

A category-theoretic size obstruction related to the question in
https://mathoverflow.net/questions/427353.
-/
open CategoryTheory CategoryTheory.Limits
universe u
namespace OMA.S_mo_427353

/-- Freyd's argument: a small category having all products is a preorder. -/
theorem main : ∀ (C : Type u) [SmallCategory C] [HasProducts.{u} C]
    (X Y : C), Subsingleton (X ⟶ Y) := by
  sorry

end OMA.S_mo_427353
