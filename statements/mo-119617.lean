import Mathlib

/-!
Source: https://mathoverflow.net/questions/119617
Credit: @Kay0k1

Split diagonal period criterion over a field: a nonzero period in each character coordinate gives an invariant basis by diagonal rescaling, and conversely a fixed spanning family supplies all periods. No geometric period construction or literature claim.
-/

namespace OMA.S_mo_119617

theorem main :
  ∀ (B G I : Type) [Field B] [DecidableEq I] (σ : G → B →+* B) (χ : G → I → B),
    (∀ i, ∃ b : B, b ≠ 0 ∧ ∀ g, σ g b * χ g i = b) ↔
    ∃ e : (I → B) ≃ₗ[B] (I → B), (∀ i, e (Pi.single i 1) i ≠ 0) ∧ ∀ i g j,
      σ g (e (Pi.single i 1) j) * χ g j = e (Pi.single i 1) j := by
  sorry

end OMA.S_mo_119617
