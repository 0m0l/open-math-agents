import Mathlib

namespace OMA.S_oeis_a347301

/-- Admissible sets have exactly `n` distinct integers in the stated interval. -/
def Admissible (n : ℕ) (s : Finset ℤ) : Prop :=
  s.card = n ∧ ∀ x ∈ s, -(n : ℤ) - 3 ≤ x ∧ x ≤ (n : ℤ) + 3

/-- Count each qualifying unordered pair once, even when sums coincide. -/
noncomputable def score (s : Finset ℤ) : ℕ := by
  classical
  exact ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ ∃ k : ℕ, p.1 + p.2 = 2 ^ k)).card

/-- Chai Wah Wu's odd-maximizer conjecture for the bounded optimization in A347301. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ s : Finset ℤ, Admissible n s ∧ (∀ x ∈ s, Odd x) ∧
      ∀ t : Finset ℤ, Admissible n t → score t ≤ score s := by
  sorry

end OMA.S_oeis_a347301
