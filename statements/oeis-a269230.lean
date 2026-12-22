import Mathlib

/-!
# Position of the middle nonzero digit in A037053

Source: M. F. Hasler, https://oeis.org/A269230
Related sequences: https://oeis.org/A037053 and https://oeis.org/A085824
Credit: @kelanok

A037053(n) is the least prime containing exactly n decimal zeros. For n > 0,
A085824 records the indices where it has two nonzero digits. Hasler conjectures
that every other term has three, and that the middle digit has exponent k < n+1.
Exponents count from the units place, which has exponent zero. The case k = 1
is allowed even though its zeros form a single run.
-/

namespace OMA.S_oeis_a269230

def nonzeroDigit (d : ℕ) : Prop := 1 ≤ d ∧ d ≤ 9

theorem main : ∀ n p : ℕ, 0 < n →
    IsLeast {q : ℕ | q.Prime ∧ (Nat.digits 10 q).count 0 = n} p →
    (∃ a c : ℕ, nonzeroDigit a ∧ nonzeroDigit c ∧ p = a * 10^(n + 1) + c) ∨
    (∃ a b c k : ℕ, nonzeroDigit a ∧ nonzeroDigit b ∧ nonzeroDigit c ∧
      1 ≤ k ∧ k < n + 1 ∧ p = a * 10^(n + 2) + b * 10^k + c) := by
  sorry

end OMA.S_oeis_a269230
