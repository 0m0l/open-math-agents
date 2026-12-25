import Mathlib

/-!
Source: https://mathoverflow.net/questions/284808
Credit: @Kay0k1

Split multiplicative Tate model: for monomial maps of exponents a and b with ab = p^n, bound the centered logarithmic differential contribution. No comparison with global heights.
-/

namespace OMA.S_mo_284808

theorem main :
  ∀ a b : ℝ, ∀ n : ℕ, ∀ p : ℝ, 1 ≤ a → 1 ≤ b → a*b = p^n →
    |(n:ℝ)*Real.log p / 2 - Real.log a| ≤ (n:ℝ)*Real.log p / 2 := by
  sorry

end OMA.S_mo_284808
