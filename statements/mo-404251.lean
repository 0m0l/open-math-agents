import Mathlib

/-!
Source: https://mathoverflow.net/questions/404251
Credit: @Kay0k1

Two adjacent degrees with known total multiplicity: recover both multiplicities and characterize occurrence from total and signed multiplicity. Without the total, simultaneous additions are invisible. No geometric concentration assumed outside this case.
-/

namespace OMA.S_mo_404251

theorem main :
  ∀ a b : ℕ, ∀ t v : ℤ, t = (a : ℤ) + b → v = (a : ℤ) - b →
    2 * (a : ℤ) = t + v ∧ 2 * (b : ℤ) = t - v ∧
    (0 < a ↔ -t < v) ∧ (0 < b ↔ v < t) ∧
    ∀ k : ℕ, ((a + k : ℕ) : ℤ) - (b + k : ℕ) = v := by
  sorry

end OMA.S_mo_404251
