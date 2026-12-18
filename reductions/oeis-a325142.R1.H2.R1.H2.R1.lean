import OMAReductions.R_oeis_a325142_R1_H2_R1

-- Reduction oeis-a325142.R1.H2.R1.H2.R1 of step oeis-a325142.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a325142_R1_H2_R1_H2_R1

/-- The band `500 < n ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 3000 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

/-- The band `3000 < n ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

/-- The band `6000 < n ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 9000 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

/-- The open rest: every `n > 9000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 9000 < n → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325142_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 3000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 9000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a325142_R1_H2_R1_H2_R1
