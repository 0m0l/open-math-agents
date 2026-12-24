import OMAReductions.R_mo_363011_R1_H2_R1_H2_R1

namespace OMA.R_mo_363011_R1_H2_R1_H2_R1_H2_R1

/-- Intermediate reduced denominators (`50 < q.den ≤ 100`). -/
def H1 : Prop :=
  ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
    ∀ q : ℚ, 50 < q.den → q.den ≤ 100 →
      Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ) ∧ Real.rpow 2 ω ≠ (q : ℝ)

/-- Larger reduced denominators (`100 < q.den`). -/
def H2 : Prop :=
  ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
    ∀ q : ℚ, 100 < q.den →
      Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ) ∧ Real.rpow 2 ω ≠ (q : ℝ)

theorem main : H1 → H2 → OMA.R_mo_363011_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ω hω he q hq
  by_cases h100 : q.den ≤ 100
  · exact h1 ω hω he q hq h100
  · exact h2 ω hω he q (by omega)

end OMA.R_mo_363011_R1_H2_R1_H2_R1_H2_R1
