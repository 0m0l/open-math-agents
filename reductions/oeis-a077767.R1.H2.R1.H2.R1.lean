import OMAReductions.R_oeis_a077767_R1_H2_R1

-- Reduction oeis-a077767.R1.H2.R1.H2.R1 of step oeis-a077767.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (a prime in the interval,
checked by trial division), and the open rest.
-/

namespace OMA.R_oeis_a077767_R1_H2_R1_H2_R1

/-- The band `650 < n ≤ 950`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 650 < n → n ≤ 950 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `950 < n ≤ 1250`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 950 < n → n ≤ 1250 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `1250 < n ≤ 1550`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1250 < n → n ≤ 1550 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The open rest: every `n > 1550`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1550 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a077767_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 950
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1250
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 1550
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a077767_R1_H2_R1_H2_R1
