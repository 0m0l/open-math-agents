import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1

-- Reduction OeisA1157.conjecture.R1.H1.R1.H1.R1 of step OeisA1157.conjecture.R1.H1.R1.H1
-- Credit: @EN1AK

namespace OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1

/-- The local exponent inequality at the prime two. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * v p))) →
    ∀ p ∈ s, p = 2 → u p ≤ v p

/-- The local exponent inequality at odd primes. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2 * v p))) →
    ∀ p ∈ s, p ≠ 2 → u p ≤ v p

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R1_H1_R1.H1 := by
  intro even odd s hs u v hu hv hdiff heq
  obtain ⟨p, hp, hne⟩ := hdiff
  apply hne
  apply Nat.le_antisymm
  · by_cases hp2 : p = 2
    · exact even s hs u v hu hv heq p hp hp2
    · exact odd s hs u v hu hv heq p hp hp2
  · by_cases hp2 : p = 2
    · exact even s hs v u hv hu heq.symm p hp hp2
    · exact odd s hs v u hv hu heq.symm p hp hp2

end OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1
