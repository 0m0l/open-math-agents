import Mathlib

/-
Source: https://mathoverflow.net/questions/419757
Credit: @Kay0k1
Finite split rational point models: any unital rational subalgebra of functions separating points is the full function algebra. Thus two such coordinate structures on a finite automorphism group coincide. Does not compare the constructions on infinite groups or non-split schemes.
-/

namespace OMA.S_mo_419757

theorem main :
  ∀ (G : Type) [Finite G] (A B : Subalgebra ℚ (G → ℚ)),
    (∀ x y : G, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
    (∀ x y : G, x ≠ y → ∃ f ∈ B, f x ≠ f y) → A = B := by
  sorry

end OMA.S_mo_419757
