import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1

-- Reduction Erdos17.erdos_17.R1.H1.R1.H2.R1 of step Erdos17.erdos_17.R1.H1.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division), and the open rest.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1

/-- The band `3000 < i ≤ 6000`: a finite check. -/
def H1 : Prop :=
  ∀ i : ℕ, 3000 < i → i ≤ 6000 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

/-- The band `6000 < i ≤ 9000`: a finite check. -/
def H2 : Prop :=
  ∀ i : ℕ, 6000 < i → i ≤ 9000 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

/-- The band `9000 < i ≤ 12000`: a finite check. -/
def H3 : Prop :=
  ∀ i : ℕ, 9000 < i → i ≤ 12000 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

/-- The open rest: every `i > 12000`. -/
def H4 : Prop :=
  ∀ i : ℕ, 12000 < i → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos17_erdos_17_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 i h0
  by_cases c1 : i ≤ 6000
  · exact h1 i h0 c1
  by_cases c2 : i ≤ 9000
  · exact h2 i (by omega) c2
  by_cases c3 : i ≤ 12000
  · exact h3 i (by omega) c3
  exact h4 i (by omega)

end OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1
