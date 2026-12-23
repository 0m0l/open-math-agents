import Mathlib

namespace OMA.S_mo_507117

/-- Stanley Yao Xiao, MathOverflow question 507117. The same finite bound
applies to the number of affine integral points for every integral Legendre
parameter outside {0, 1}. -/
theorem main :
    ∃ C : ℕ, ∀ l : ℤ, l ≠ 0 → l ≠ 1 →
      {p : ℤ × ℤ | p.2 ^ 2 = p.1 * (p.1 + 1) * (p.1 + l)}.encard ≤ (C : ℕ∞) := by
  sorry

end OMA.S_mo_507117
