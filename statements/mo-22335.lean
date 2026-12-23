import Mathlib
/-! # Quotient morphisms in the category of schemes
Source: https://mathoverflow.net/questions/22335
We interpret constancy on fibers pointwise. The proposed assertion is that every
flat surjective morphism has the stated factorization property.
-/
namespace OMA.S_mo_22335
open AlgebraicGeometry CategoryTheory
theorem main : ∀ (X Y : Scheme.{0}) (π : X ⟶ Y), Flat π → Surjective π →
    ∀ (Z : Scheme.{0}) (f : X ⟶ Z),
    (∀ x x' : X, π x = π x' → f x = f x') →
    ∃ g : Y ⟶ Z, π ≫ g = f := by sorry
end OMA.S_mo_22335
