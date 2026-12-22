import OMAReductions.R_oeis_a103274_R1_H2_R1

-- Reduction oeis-a103274.R1.H2.R1.H2.R1 of step oeis-a103274.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (checked by trial division in
the kernel), and the open rest.
-/

namespace OMA.R_oeis_a103274_R1_H2_R1_H2_R1

/-- The band `550 < p ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ p : ℕ, 550 < p → p ≤ 3000 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- The band `3000 < p ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ p : ℕ, 3000 < p → p ≤ 6000 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- The band `6000 < p ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ p : ℕ, 6000 < p → p ≤ 9000 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- The open rest: every `p > 9000`. -/
def H4 : Prop :=
  ∀ p : ℕ, 9000 < p → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a103274_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p h0 hq0
  by_cases c1 : p ≤ 3000
  · exact h1 p h0 c1 hq0
  by_cases c2 : p ≤ 6000
  · exact h2 p (by omega) c2 hq0
  by_cases c3 : p ≤ 9000
  · exact h3 p (by omega) c3 hq0
  exact h4 p (by omega) hq0

end OMA.R_oeis_a103274_R1_H2_R1_H2_R1
