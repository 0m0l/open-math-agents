import Mathlib

/-!
Source: https://mathoverflow.net/questions/295924
Credit: @Kay0k1

Finite-field dimension zero, formal local variable T. A power series coefficient sequence represents the reciprocal of 1-T^d precisely when its first block is a single unit followed by zeros and it has period d. Recover the closed point degree as the first positive nonzero index. No analytic continuation or scheme construction.
-/

namespace OMA.S_mo_295924

theorem main :
  ∀ (a : ℕ → ℂ) (d : ℕ), 0 < d →
    ((∀ n, a n = if d ∣ n then 1 else 0) ↔
      a 0 = 1 ∧ (∀ n, 0 < n → n < d → a n = 0) ∧ ∀ n, a (n+d) = a n) ∧
    ((∀ n, a n = if d ∣ n then 1 else 0) → IsLeast {n : ℕ | 0 < n ∧ a n ≠ 0} d) := by
  sorry

end OMA.S_mo_295924
