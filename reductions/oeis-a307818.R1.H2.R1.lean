import OMAReductions.R_oeis_a307818_R1

-- Reduction oeis-a307818.R1.H2.R1 of step oeis-a307818.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a307818_R1_H2_R1

/-- The band `60000 < k ≤ 62500`: a finite check. -/
def H1 : Prop :=
  ∀ k : ℕ, 60000 < k → k ≤ 62500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

/-- The band `62500 < k ≤ 65000`: a finite check. -/
def H2 : Prop :=
  ∀ k : ℕ, 62500 < k → k ≤ 65000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

/-- The band `65000 < k ≤ 67500`: a finite check. -/
def H3 : Prop :=
  ∀ k : ℕ, 65000 < k → k ≤ 67500 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

/-- The open rest: every `k > 67500`. -/
def H4 : Prop :=
  ∀ k : ℕ, 67500 < k → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a307818_R1.H2 := by
  intro h1 h2 h3 h4 k h0
  by_cases c1 : k ≤ 62500
  · exact h1 k h0 c1
  by_cases c2 : k ≤ 65000
  · exact h2 k (by omega) c2
  by_cases c3 : k ≤ 67500
  · exact h3 k (by omega) c3
  exact h4 k (by omega)

end OMA.R_oeis_a307818_R1_H2_R1
