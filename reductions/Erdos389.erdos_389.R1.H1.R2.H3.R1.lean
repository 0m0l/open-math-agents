import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2

-- Reduction Erdos389.erdos_389.R1.H1.R2.H3.R1 of step Erdos389.erdos_389.R1.H1.R2.H3
-- Credit: @EN1AK

/-!
# A central-binomial form of the adjacent-product problem

For `N = a + b - 1`, the quotient of the two consecutive products is
`centralBinom N / (2 * N).choose (a - 1)`.  Moreover,
`(a - 1)! * (2 * N).choose (a - 1) = descFactorial (2 * N) (a - 1)`.
Thus the original divisibility is equivalent to
`descFactorial (2 * N) (a - 1) ∣ (a - 1)! * centralBinom N`.
The first hypothesis isolates this central-binomial existence problem, while the second isolates
the elementary factorial and product algebra needed to translate it back to adjacent products.
-/

namespace OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1

/-- For every `a ≥ 10`, a weighted central binomial coefficient has a consecutive descending
 divisor of length `a - 1`, starting at an even integer `2 * N` with `N ≥ a`. -/
def H1 : Prop :=
  ∀ a : ℕ, 10 ≤ a → ∃ N : ℕ, a ≤ N ∧
    Nat.descFactorial (2 * N) (a - 1) ∣ Nat.factorial (a - 1) * Nat.centralBinom N

/-- The factorial and consecutive-product identities convert a central-binomial witness into the
 adjacent-product divisibility. -/
def H2 : Prop :=
  ∀ a b : ℕ, 10 ≤ a → 1 ≤ b →
    Nat.descFactorial (2 * (a + b - 1)) (a - 1) ∣
        Nat.factorial (a - 1) * Nat.centralBinom (a + b - 1) →
      ∏ i ∈ Finset.range b, (a + i) ∣ ∏ i ∈ Finset.range b, (a + b + i)

theorem main : H1 → H2 → OMA.R_Erdos389_erdos_389_R1_H1_R2.H3 := by
  intro h1 h2 a ha
  obtain ⟨N, hN, hdiv⟩ := h1 a ha
  refine ⟨N - a + 1, by omega, ?_⟩
  apply h2 a (N - a + 1) ha (by omega)
  have hEq : a + (N - a + 1) - 1 = N := by omega
  rw [hEq]
  exact hdiv

end OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1
