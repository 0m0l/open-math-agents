import Mathlib

/-!
Source: https://mathoverflow.net/questions/415081
Credit: @Kay0k1

A finite evaluation method for closed equational reasoning with addition, multiplication and exponentiation. Parity is compositional once a zero flag is tracked, even for arbitrary nesting and zero exponents. This is a fragment, not internal EA consistency.
-/

namespace OMA.S_mo_415081

theorem main :
  ∀ a b c d : ℕ, ((a = 0 ↔ c = 0) ∧ a % 2 = c % 2) →
    ((b = 0 ↔ d = 0) ∧ b % 2 = d % 2) →
    ((a+b = 0 ↔ c+d = 0) ∧ (a+b)%2 = (c+d)%2) ∧
    ((a*b = 0 ↔ c*d = 0) ∧ (a*b)%2 = (c*d)%2) ∧
    ((a^b = 0 ↔ c^d = 0) ∧ (a^b)%2 = (c^d)%2) := by
  sorry

end OMA.S_mo_415081
