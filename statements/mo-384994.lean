import Mathlib.AlgebraicGeometry.Properties

/-!
# Equidimensional Morphism

Source: https://mathoverflow.net/questions/384994
Credit: @marcusbuffett
-/

namespace OMA.S_mo_384994

open scoped BigOperators

open AlgebraicGeometry CategoryTheory

/-- An irreducible component dominates a component of the base exactly
when its generic point maps to a generic point of a component of the base.
The closure is taken in the whole base scheme. -/
theorem main :
    ∀ (X S : Scheme) (f : X ⟶ S) (Z : Set X), Z ∈ irreducibleComponents X →
      ((∃ W ∈ irreducibleComponents S, closure (f '' Z) = W) ↔
      ∃ (x : X) (W : Set S),
        IsGenericPoint x Z ∧ W ∈ irreducibleComponents S ∧ IsGenericPoint (f x) W) := by
  sorry

end OMA.S_mo_384994
