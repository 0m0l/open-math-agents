import OMAReductions.R_oeis_a191858_R1_H2_R1

-- Reduction oeis-a191858.R1.H2.R1.H2.R1 of step oeis-a191858.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (a prime in the interval,
checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a191858_R1_H2_R1_H2_R1

/-- The band `1150 < m ≤ 1450`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 1150 < m → m ≤ 1450 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- The band `1450 < m ≤ 1750`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 1450 < m → m ≤ 1750 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- The band `1750 < m ≤ 2050`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 1750 < m → m ≤ 2050 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- The open rest: every `m > 2050`. -/
def H4 : Prop :=
  ∀ m : ℕ, 2050 < m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a191858_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m h0
  by_cases c1 : m ≤ 1450
  · exact h1 m h0 c1
  by_cases c2 : m ≤ 1750
  · exact h2 m (by omega) c2
  by_cases c3 : m ≤ 2050
  · exact h3 m (by omega) c3
  exact h4 m (by omega)

end OMA.R_oeis_a191858_R1_H2_R1_H2_R1
