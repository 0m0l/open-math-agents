import OMAReductions.R_mo_315679_R1_H1_R1

-- Reduction mo-315679.R1.H1.R1.H1.R1 of step mo-315679.R1.H1.R1.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each settled by an explicit witness table
(checked in the kernel by trial division; a composite p is refuted by a divisor), and the open rest.
-/

namespace OMA.R_mo_315679_R1_H1_R1_H1_R1

/-- The band `4096 < p ≤ 8000`: a finite check. -/
def H1 : Prop :=
  ∀ p : ℕ, 4096 < p → p ≤ 8000 → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

/-- The band `8000 < p ≤ 12000`: a finite check. -/
def H2 : Prop :=
  ∀ p : ℕ, 8000 < p → p ≤ 12000 → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

/-- The band `12000 < p ≤ 16000`: a finite check. -/
def H3 : Prop :=
  ∀ p : ℕ, 12000 < p → p ≤ 16000 → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

/-- The open rest: every `p > 16000`. -/
def H4 : Prop :=
  ∀ p : ℕ, 16000 < p → p.Prime → p % 3 = 1 → ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_315679_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 p h0 hq0 hq1
  by_cases c1 : p ≤ 8000
  · exact h1 p h0 c1 hq0 hq1
  by_cases c2 : p ≤ 12000
  · exact h2 p (by omega) c2 hq0 hq1
  by_cases c3 : p ≤ 16000
  · exact h3 p (by omega) c3 hq0 hq1
  exact h4 p (by omega) hq0 hq1

end OMA.R_mo_315679_R1_H1_R1_H1_R1
