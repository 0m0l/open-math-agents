import OMAReductions.R_mse_1854187_R1_H2_R1_H4_R1

namespace OMA.R_mse_1854187_R1_H2_R1_H4_R1_H2_R1

/-- Even case of `mse-1854187.R1.H2.R1.H4.R1.H2`. -/
def H1 : Prop :=
  ∀ x : ℕ, Even x → 57650 < x → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- Odd case of `mse-1854187.R1.H2.R1.H4.R1.H2`. -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 57650 < x → ∃ m : ℕ, (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

theorem main : H1 → H2 → OMA.R_mse_1854187_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 x
  rcases Nat.even_or_odd x with he | ho
  · exact h1 x he
  · exact h2 x ho

end OMA.R_mse_1854187_R1_H2_R1_H4_R1_H2_R1
