import Mathlib

/-!
Source: https://mathoverflow.net/questions/469822
Credit: @Kay0k1

Away from p, assuming the Tate shear model with surjective tame parameter, inertia acts trivially exactly when p divides the discriminant valuation. No derivation of the model or flatness claim.
-/

namespace OMA.S_mo_469822

theorem main :
  ∀ (p m : ℕ) [Fact p.Prime] (I : Type) (t : I → ZMod p), Function.Surjective t →
    ((∀ i (x y : ZMod p), x + (m : ZMod p) * t i * y = x) ↔ p ∣ m) := by
  sorry

end OMA.S_mo_469822
