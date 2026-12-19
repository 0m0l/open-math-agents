import OMAReductions.R_oeis_a240232_R1_H2_R1

-- Reduction oeis-a240232.R1.H2.R1.H1.R1 of step oeis-a240232.R1.H2.R1.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division; a composite p is refuted by a divisor), and the open rest.
-/

namespace OMA.R_oeis_a240232_R1_H2_R1_H1_R1

/-- The band `300 < p ≤ 3000`: a finite check. -/
def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 3000 → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The band `3000 < p ≤ 6000`: a finite check. -/
def H2 : Prop :=
  ∀ p : ℕ, 3000 < p → p ≤ 6000 → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The band `6000 < p ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ p : ℕ, 6000 < p → p ≤ 9000 → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The open rest: every `p > 9000`. -/
def H4 : Prop :=
  ∀ p : ℕ, 9000 < p → Nat.Prime p → p % 4 = 1 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a240232_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 p h0 hq0 hq1
  by_cases c1 : p ≤ 3000
  · exact h1 p h0 c1 hq0 hq1
  by_cases c2 : p ≤ 6000
  · exact h2 p (by omega) c2 hq0 hq1
  by_cases c3 : p ≤ 9000
  · exact h3 p (by omega) c3 hq0 hq1
  exact h4 p (by omega) hq0 hq1

end OMA.R_oeis_a240232_R1_H2_R1_H1_R1
