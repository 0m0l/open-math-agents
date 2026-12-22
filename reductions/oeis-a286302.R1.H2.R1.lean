import OMAReductions.R_oeis_a286302_R1

/-! A reduction of the unbounded tail in @goldjoshua81-dev's A286302 plan.
The two powerful summands come from a square and eight times a square.
Distinct prime complements make the representations distinct. -/

namespace OMA.R_oeis_a286302_R1_H2_R1

open OMA.S_oeis_a286302

/-- This class already has the two representations required by A133364. -/
def H1 : Prop := ∀ n : ℕ,
  (∃ x y p q : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    x ^ 2 + p = n ∧ 8 * y ^ 2 + q = n) → 2 ≤ a133364 n

/-- Only the integers outside that class still require a second representation. -/
def H2 : Prop := ∀ n : ℕ, 12000 < n →
  (¬ ∃ x y p q : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    x ^ 2 + p = n ∧ 8 * y ^ 2 + q = n) → 2 ≤ a133364 n

theorem main : H1 → H2 → OMA.R_oeis_a286302_R1.H2 := by
  intro known remaining n hn
  by_cases h : ∃ x y p q : ℕ, 0 < x ∧ 0 < y ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
      x ^ 2 + p = n ∧ 8 * y ^ 2 + q = n
  · exact known n h
  · exact remaining n hn h

end OMA.R_oeis_a286302_R1_H2_R1
