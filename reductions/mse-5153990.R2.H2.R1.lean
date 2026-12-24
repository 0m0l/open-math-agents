import OMAReductions.R_mse_5153990_R2

namespace OMA.R_mse_5153990_R2_H2_R1

/-- Even case of `mse-5153990.R2.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ¬ OMA.S_mse_5153990.IsPythagorean (Nat.fib (4 * k))

/-- Odd case of `mse-5153990.R2.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ OMA.S_mse_5153990.IsPythagorean (Nat.fib (4 * k))

theorem main : H1 → H2 → OMA.R_mse_5153990_R2.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mse_5153990_R2_H2_R1
