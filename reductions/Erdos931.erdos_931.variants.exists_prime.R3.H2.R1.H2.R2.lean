import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1

/-!
# Reduction of the large far-window case of Erdős Problem 931

The parent step concerns large parameters (`100000 ≤ n₁`) in the far window
`2 * n₁ < n₂ + k₂`.  Bertrand's postulate produces a prime `p` with
`n₁ < p ≤ 2 * n₁`.  If there is no prime in the middle interval
`(n₁ + k₁, n₂]`, then `p` must lie in one of the two consecutive-integer blocks,
contradicting the stated smoothness hypotheses.  That prime-free branch is
therefore the elementary part of the parent step.

This file isolates the remaining case separately: either a prime occurs in the
middle interval `(n₁ + k₁, n₂]`, or it does not.  The split is exhaustive.  It
separates the Bertrand-closed branch from the case in which the middle prime
gap itself has to be used in the arithmetic argument.
-/

open Finset

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R2

private def WindowP (middle : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ < n₁ → 100000 ≤ n₁ →
    n₁ + k₁ ≤ n₂ → n₂ < 2 * n₁ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁) →
    (∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁) →
    2 * n₁ < n₂ + k₂ →
    middle n₁ n₂ k₁ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i →
      ∃ j ∈ Icc 1 k₂, p ∣ (n₂ + j) - (n₁ + i) ∧ p + i ≤ n₂ - n₁ + k₂) →
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

/-- The branch in which a prime occurs in the middle interval `(n₁+k₁, n₂]`. -/
def H1 : Prop :=
  WindowP (fun n₁ n₂ k₁ => ∃ p : ℕ, p.Prime ∧ n₁ + k₁ < p ∧ p ≤ n₂)

/-- The prime-free middle-interval branch, which Bertrand's postulate is expected to close. -/
def H2 : Prop :=
  WindowP (fun n₁ n₂ k₁ => ∀ p : ℕ, n₁ + k₁ < p → p ≤ n₂ → ¬ p.Prime)

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1.H2 := by
  intro hmid hnmid k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ far hits same
  by_cases hmiddle : ∃ p : ℕ, p.Prime ∧ n₁ + k₁ < p ∧ p ≤ n₂
  · exact hmid k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ far hmiddle hits same
  · have hnoprime : ∀ p : ℕ, n₁ + k₁ < p → p ≤ n₂ → ¬ p.Prime := by
      intro p hplo hphi hprime
      exact hmiddle ⟨p, hprime, hplo, hphi⟩
    exact hnmid k₁ k₂ n₁ n₂ hk hk' hlt limit gap bound sm₁ sm₂ far hnoprime hits same

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R2
