import OMAReductions.R_oeis_a078496_R1

-- Reduction oeis-a078496.R1.H2.R1 of step oeis-a078496.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a078496_R1_H2_R1

/-- The band `9795 < n ≤ 12000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 9795 < n → n ≤ 12000 → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime

/-- The band `12000 < n ≤ 15000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → n ≤ 15000 → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime

/-- The band `15000 < n ≤ 18000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 18000 → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime

/-- The open rest: every `n > 18000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 18000 < n → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n-p).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a078496_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 12000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 15000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 18000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a078496_R1_H2_R1
