import OMAReductions.R_oeis_a014085_R1_H2_R1

-- Reduction oeis-a014085.R1.H2.R1.H2.R1 of step oeis-a014085.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (a prime in the interval,
checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a014085_R1_H2_R1_H2_R1

/-- The band `1150 < n ≤ 1450`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1450 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `1450 < n ≤ 1750`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 1450 < n → n ≤ 1750 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `1750 < n ≤ 2050`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1750 < n → n ≤ 2050 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The open rest: every `n > 2050`. -/
def H4 : Prop :=
  ∀ n : ℕ, 2050 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a014085_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 1450
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1750
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 2050
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a014085_R1_H2_R1_H2_R1
