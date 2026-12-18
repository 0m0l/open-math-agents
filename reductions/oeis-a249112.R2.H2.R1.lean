import OMAReductions.R_oeis_a249112_R2

-- Reduction oeis-a249112.R2.H2.R1 of step oeis-a249112.R2.H2
-- Credit: @AaronChapman
-- check-proof
-- ci-retrigger

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a249112_R2_H2_R1

/-- The band `10000 < n ≤ 12500`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 12500 → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

/-- The band `12500 < n ≤ 15000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 12500 < n → n ≤ 15000 → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

/-- The band `15000 < n ≤ 17500`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 17500 → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

/-- The open rest: every `n > 17500`. -/
def H4 : Prop :=
  ∀ n : ℕ, 17500 < n → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a249112_R2.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 12500
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 15000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 17500
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a249112_R2_H2_R1
