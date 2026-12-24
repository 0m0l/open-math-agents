import Mathlib

/-!
Source: https://mathoverflow.net/questions/316133
Credit: @Kay0k1

Rank-one systems on the punctured affine line in the cellular cochain model. Nonidentity monodromy gives zero kernel and cokernel (hence only zero mixed Hodge structures); identity gives a zero differential. No general Hodge construction.
-/

namespace OMA.S_mo_316133

theorem main :
  ∀ z : ℂ, z ≠ 0 →
    let D := fun x : ℂ => z*x-x
    (Function.Bijective D ↔ z ≠ 1) ∧ (z = 1 → ∀ x, D x = 0) := by
  sorry

end OMA.S_mo_316133
