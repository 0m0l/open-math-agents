import OMAReductions.R_mo_364780_R1

namespace OMA.R_mo_364780_R1_H1_R1

/-- Even case of `mo-364780.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∃ C T0 : ℝ, 0 < C ∧ 1 ≤ T0 ∧
    ∀ a ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T0 ≤ t →
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / ((k : ℝ) + 1))

/-- Odd case of `mo-364780.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∃ C T0 : ℝ, 0 < C ∧ 1 ≤ T0 ∧
    ∀ a ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T0 ≤ t →
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * t ^ (1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_mo_364780_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_364780_R1_H1_R1
