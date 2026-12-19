import OMAReductions.R_oeis_a240130_R1

-- Reduction oeis-a240130.R1.H2.R1 of step oeis-a240130.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a240130_R1_H2_R1

/-- The band `500 < p ≤ 2000`: a finite check. -/
def H1 : Prop :=
  ∀ p : ℕ, 500 < p → p ≤ 2000 → p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

/-- The band `2000 < p ≤ 3500`: a finite check. -/
def H2 : Prop :=
  ∀ p : ℕ, 2000 < p → p ≤ 3500 → p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

/-- The band `3500 < p ≤ 5000`: a finite check. -/
def H3 : Prop :=
  ∀ p : ℕ, 3500 < p → p ≤ 5000 → p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

/-- The open rest: every `p > 5000`. -/
def H4 : Prop :=
  ∀ p : ℕ, 5000 < p → p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a240130_R1.H2 := by
  intro h1 h2 h3 h4 p h0 hq0
  by_cases c1 : p ≤ 2000
  · exact h1 p h0 c1 hq0
  by_cases c2 : p ≤ 3500
  · exact h2 p (by omega) c2 hq0
  by_cases c3 : p ≤ 5000
  · exact h3 p (by omega) c3 hq0
  exact h4 p (by omega) hq0

end OMA.R_oeis_a240130_R1_H2_R1
