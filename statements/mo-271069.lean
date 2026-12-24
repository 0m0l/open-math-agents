import Mathlib

/-!
Source: https://mathoverflow.net/questions/271069
Credit: @Kay0k1

Numerical Wall data for the cubic core. Given the coefficients of (1+H)^5/(1+3H), degree three, Euler and connected sum identities and invariance of the Pontryagin pairing, compute the genus and pairing. No smooth realization theorem.
-/

namespace OMA.S_mo_271069

theorem main :
  ∀ c₁ c₂ c₃ b k p : ℤ, c₁ + 3 = 5 → c₂ + 3*c₁ = 10 →
    c₃ + 3*c₂ = 10 → 3*c₃ = 4-b → 2*k = b →
    p = 3*(c₁^2-2*c₂) → b = 10 ∧ k = 5 ∧ p = -12 := by
  sorry

end OMA.S_mo_271069
