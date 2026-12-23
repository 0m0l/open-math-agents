import OMAStatements.S_oeis_a259492
import Mathlib

open OMA.S_oeis_a259492

namespace OMA.R_oeis_a259492_R1

/-- Bounded case: positive rationals whose denominator (in lowest terms) is at most 25. -/
def H1 : Prop := ∀ r : ℚ, 0 < r → r.den ≤ 25 → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (prime m - m).Prime ∧ (prime m + m).Prime ∧ (prime n - n).Prime ∧ (prime n + n).Prime ∧
    (prime m + n).Prime ∧ (m + prime n).Prime

/-- General case: positive rationals whose denominator exceeds 25. -/
def H2 : Prop := ∀ r : ℚ, 0 < r → 25 < r.den → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (prime m - m).Prime ∧ (prime m + m).Prime ∧ (prime n - n).Prime ∧ (prime n + n).Prime ∧
    (prime m + n).Prime ∧ (m + prime n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259492.main := by
  intro h1 h2 r hr
  by_cases h : r.den ≤ 25
  · exact h1 r hr h
  · exact h2 r hr (by omega)

end OMA.R_oeis_a259492_R1
