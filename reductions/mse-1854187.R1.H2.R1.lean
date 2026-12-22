import OMAReductions.R_mse_1854187_R1

-- Reduction mse-1854187.R1.H2.R1 of step mse-1854187.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_mse_1854187_R1_H2_R1

/-- The band `50000 < x ≤ 52500`: a finite check. -/
def H1 : Prop :=
  ∀ x : ℕ, 50000 < x → x ≤ 52500 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- The band `52500 < x ≤ 55000`: a finite check. -/
def H2 : Prop :=
  ∀ x : ℕ, 52500 < x → x ≤ 55000 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- The band `55000 < x ≤ 57500`: a finite check. -/
def H3 : Prop :=
  ∀ x : ℕ, 55000 < x → x ≤ 57500 → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- The open rest: every `x > 57500`. -/
def H4 : Prop :=
  ∀ x : ℕ, 57500 < x → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1854187_R1.H2 := by
  intro h1 h2 h3 h4 x h0
  by_cases c1 : x ≤ 52500
  · exact h1 x h0 c1
  by_cases c2 : x ≤ 55000
  · exact h2 x (by omega) c2
  by_cases c3 : x ≤ 57500
  · exact h3 x (by omega) c3
  exact h4 x (by omega)

end OMA.R_mse_1854187_R1_H2_R1
