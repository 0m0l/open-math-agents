import Mathlib

namespace OMA.S_oeis_a309389

/-- The defining greedy rule, with index zero representing the first term. -/
def IsGreedy (p : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, IsLeast
    {d : ℕ | 0 < d ∧ d ∣ p * (i * (i + 1) / 2) ∧ ∀ j < i, a j ≠ d}
    (a i)

/-- Navarrete and Orellana's fixed-point conjecture for sufficiently large prime p. -/
theorem main : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → Odd p →
    ∃ a : ℕ → ℕ, IsGreedy p a ∧
      ∀ q : ℕ, q.Prime → Odd q → q ≠ p → a (q - 1) = q := by
  sorry

end OMA.S_oeis_a309389
