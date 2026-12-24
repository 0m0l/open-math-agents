import OMAReductions.R_Erdos931_erdos_931_R1

/-!
# Substantive split of step `Erdos931.erdos_931.R1.H1`
Credit: @

The forward branch is the classification of configurations with at most three common prime divisors (the substantive small-common-prime case); the reverse branch is the easy direction.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open Finset

namespace OMA.R_Erdos931_erdos_931_R1_H1_R1

/-- First branch of the step. -/
def H1 : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → n₁ + k₁ ≤ n₂ →
  ((∏ i ∈ Icc 1 k₁, (n₁+i)).primeFactors = (∏ j ∈ Icc 1 k₂, (n₂+j)).primeFactors ∧
    (∏ j ∈ Icc 1 k₂, (n₂+j)).primeFactors.card ≤ 3) →
  n₂ = 7 ∧ k₂ = 3 ∧ (n₁+k₁ = 5 ∨ n₁+k₁ = 6)

/-- Second branch of the step. -/
def H2 : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → n₁ + k₁ ≤ n₂ →
  (n₂ = 7 ∧ k₂ = 3 ∧ (n₁+k₁ = 5 ∨ n₁+k₁ = 6)) →
  ((∏ i ∈ Icc 1 k₁, (n₁+i)).primeFactors = (∏ j ∈ Icc 1 k₂, (n₂+j)).primeFactors ∧
    (∏ j ∈ Icc 1 k₂, (n₂+j)).primeFactors.card ≤ 3)

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1.H1 := by
  intro h1 h2 k₁ k₂ n₁ n₂ hk hk2 hn
  exact ⟨h1 k₁ k₂ n₁ n₂ hk hk2 hn, h2 k₁ k₂ n₁ n₂ hk hk2 hn⟩

end OMA.R_Erdos931_erdos_931_R1_H1_R1
