import OMAReductions.R_oeis_a005432_R1_H2_R1

open Filter OMA.S_oeis_a005432
namespace OMA.R_oeis_a005432_R1_H2_R1_H2_R1

/-- Even case of `oeis-a005432.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)

/-- Odd case of `oeis-a005432.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ^ (16 * k) ≤ 2 ^ ((k + 1) * n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a005432_R1_H2_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_oeis_a005432_R1_H2_R1_H2_R1
