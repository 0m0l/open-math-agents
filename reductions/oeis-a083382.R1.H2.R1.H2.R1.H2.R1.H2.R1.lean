import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a083382.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a083382.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (a prime in the interval,
checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The band `209 < m ≤ 500`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 209 < m → m ≤ 500 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

/-- The band `500 < m ≤ 800`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 800 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

/-- The band `800 < m ≤ 1100`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 800 < m → m ≤ 1100 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

/-- The open rest: every `m > 1100`. -/
def H4 : Prop :=
  ∀ m : ℕ, 1100 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m h0
  by_cases c1 : m ≤ 500
  · exact h1 m h0 c1
  by_cases c2 : m ≤ 800
  · exact h2 m (by omega) c2
  by_cases c3 : m ≤ 1100
  · exact h3 m (by omega) c3
  exact h4 m (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1_H2_R1
