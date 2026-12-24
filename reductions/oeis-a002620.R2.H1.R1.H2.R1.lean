import OMAReductions.R_oeis_a002620_R2_H1_R1

-- Reduction oeis-a002620.R2.H1.R1.H2.R1 of step oeis-a002620.R2.H1.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_oeis_a002620_R2_H1_R1_H2_R1

/-- The band `449 < m ≤ 750`: a finite check. -/
def H1 : Prop :=
  ∀ m : ℕ, 449 < m → m ≤ 750 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

/-- The band `750 < m ≤ 1050`: a finite check. -/
def H2 : Prop :=
  ∀ m : ℕ, 750 < m → m ≤ 1050 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

/-- The band `1050 < m ≤ 1350`: a finite check. -/
def H3 : Prop :=
  ∀ m : ℕ, 1050 < m → m ≤ 1350 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

/-- The open rest: every `m > 1350`. -/
def H4 : Prop :=
  ∀ m : ℕ, 1350 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002620_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 m h0
  by_cases c1 : m ≤ 750
  · exact h1 m h0 c1
  by_cases c2 : m ≤ 1050
  · exact h2 m (by omega) c2
  by_cases c3 : m ≤ 1350
  · exact h3 m (by omega) c3
  exact h4 m (by omega)

end OMA.R_oeis_a002620_R2_H1_R1_H2_R1
