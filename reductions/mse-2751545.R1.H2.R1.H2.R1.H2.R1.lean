import OMAReductions.R_mse_2751545_R1_H2_R1_H2_R1

namespace OMA.R_mse_2751545_R1_H2_R1_H2_R1_H2_R1

/-- Even case of `mse-2751545.R1.H2.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 1149 < k → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2)

/-- Odd case of `mse-2751545.R1.H2.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1149 < k → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ ((p : ℤ) = 12 * (k : ℤ) + 7 - 18 * t ^ 2 ∨ (p : ℤ) = 12 * (k : ℤ) + 7 - 2 * (3 * t + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_mse_2751545_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mse_2751545_R1_H2_R1_H2_R1_H2_R1
