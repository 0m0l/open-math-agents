import OMAReductions.R_OeisA232194_conjecture_3_R1

-- Reduction OeisA232194.conjecture_3.R1.H2.R1 of step OeisA232194.conjecture_3.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_OeisA232194_conjecture_3_R1_H2_R1

/-- The band `1000 < n ≤ 1400`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1400 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

/-- The band `1400 < n ≤ 1800`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 1400 < n → n ≤ 1800 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

/-- The band `1800 < n ≤ 2200`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1800 < n → n ≤ 2200 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

/-- The open rest: every `n > 2200`. -/
def H4 : Prop :=
  ∀ n : ℕ, 2200 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA232194_conjecture_3_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 1400
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 1800
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 2200
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_OeisA232194_conjecture_3_R1_H2_R1
