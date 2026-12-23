import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1

-- Reduction oeis-a071636.R1.H2.R1.H2.R1.H2.R1 of step oeis-a071636.R1.H2.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1

/-- The band `161 < k ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ k : ℕ, 161 < k → k ≤ 3000 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

/-- The band `3000 < k ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ k : ℕ, 3000 < k → k ≤ 6000 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

/-- The band `6000 < k ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ k : ℕ, 6000 < k → k ≤ 9000 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

/-- The open rest: every `k > 9000`. -/
def H4 : Prop :=
  ∀ k : ℕ, 9000 < k → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a071636_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 k h0
  by_cases c1 : k ≤ 3000
  · exact h1 k h0 c1
  by_cases c2 : k ≤ 6000
  · exact h2 k (by omega) c2
  by_cases c3 : k ≤ 9000
  · exact h3 k (by omega) c3
  exact h4 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1
