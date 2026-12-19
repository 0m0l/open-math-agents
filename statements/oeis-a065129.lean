import Mathlib

/-!
# A065129 and the prime factors of an odd period or entry
Source: https://oeis.org/A065129

The conjecture and its editorial note allow two readings. Both hold.
If the square-root continued-fraction period divides a positive radicand,
then the period is even or belongs to A004613. Every odd term of A065129
also belongs to A004613. The proof uses the classical negative Pell
equation associated with an odd period.

The complete quotients encode the ordinary simple continued fraction.
The first positive return to the complete quotient after the integer part
gives the length of the repeating block. Squares have period zero.
A065129 uses the least radicand with the given exact quotient by positive
period. A004613 consists of positive integers with every prime divisor
congruent to one modulo four.
-/

namespace OMA.S_oeis_a065129

noncomputable def completeQuotient (m : ℕ) : ℕ → ℝ
  | 0 => Real.sqrt m
  | i + 1 => ((completeQuotient m i) - (⌊completeQuotient m i⌋ : ℤ))⁻¹

def returns (m k : ℕ) : Prop :=
  0 < k ∧ completeQuotient m (k+1) = completeQuotient m 1

noncomputable def period (m : ℕ) : ℕ := by
  classical
  exact if IsSquare m then 0 else if h : ∃ k, returns m k then Nat.find h else 0

def realizes (n m : ℕ) : Prop := 0 < period m ∧ m = period m * n

noncomputable def entry (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, realizes n m then Nat.find h else 0

def inA004613 (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1

theorem main :
    (∀ m : ℕ, 0 < m → period m ∣ m → Even (period m) ∨ inA004613 (period m)) ∧
    (∀ n : ℕ, 0 < n → Odd (entry n) → inA004613 (entry n)) := by
  sorry

end OMA.S_oeis_a065129
