import Mathlib

/-! Source: https://mathoverflow.net/questions/247982 -/

namespace OMA.S_mo_247982

/-- The first positive power of a prime p with a proper factor of p^k + 1 occurs at exponent 3 for p = 2 and exponent 1 otherwise. In every case the first exponent already gives a proper factor at most 3. -/
theorem main : ∀ p : ℕ, p.Prime →
  let k₀ : ℕ := if p = 2 then 3 else 1
  IsLeast {k : ℕ | 0 < k ∧ ∃ d : ℕ, 1 < d ∧ d < p ^ k + 1 ∧ d ∣ p ^ k + 1} k₀ ∧
    ∃ d : ℕ, 1 < d ∧ d ≤ 3 ∧ d < p ^ k₀ + 1 ∧ d ∣ p ^ k₀ + 1 := by sorry

end OMA.S_mo_247982
