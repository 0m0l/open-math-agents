import OMAReductions.R_oeis_a279931_R1

-- Reduction oeis-a279931.R1.H2.R1 of step oeis-a279931.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_oeis_a279931_R1_H2_R1

/-- The band `500 < n ≤ 800`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 800 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `800 < n ≤ 1100`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1100 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The band `1100 < n ≤ 1400`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1100 < n → n ≤ 1400 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The open rest: every `n > 1400`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1400 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a279931_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 800
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1100
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 1400
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a279931_R1_H2_R1
