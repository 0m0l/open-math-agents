import OMAReductions.R_oeis_a088018_R1_H2_R1

-- Reduction oeis-a088018.R1.H2.R1.H2.R1 of step oeis-a088018.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a088018_R1_H2_R1_H2_R1

/-- The band `1150 < n ≤ 4000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 4000 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

/-- The band `4000 < n ≤ 7000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 7000 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

/-- The band `7000 < n ≤ 10000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 10000 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

/-- The open rest: every `n > 10000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088018_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 4000
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 7000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 10000
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a088018_R1_H2_R1_H2_R1
