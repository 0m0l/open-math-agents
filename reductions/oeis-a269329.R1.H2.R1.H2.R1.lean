import OMAReductions.R_oeis_a269329_R1_H2_R1

-- Reduction oeis-a269329.R1.H2.R1.H2.R1 of step oeis-a269329.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a269329_R1_H2_R1_H2_R1

/-- The band `812 < n ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 812 < n → n ≤ 3000 → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

/-- The band `3000 < n ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

/-- The band `6000 < n ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 9000 → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

/-- The open rest: every `n > 9000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 9000 < n → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a269329_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 3000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 6000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 9000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a269329_R1_H2_R1_H2_R1
