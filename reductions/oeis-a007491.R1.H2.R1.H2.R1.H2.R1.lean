import OMAReductions.R_oeis_a007491_R1_H2_R1_H2_R1

namespace OMA.R_oeis_a007491_R1_H2_R1_H2_R1_H2_R1

/-- Even case of `oeis-a007491.R1.H2.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 256 < n → 1 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

/-- Odd case of `oeis-a007491.R1.H2.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 256 < n → 1 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a007491_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a007491_R1_H2_R1_H2_R1_H2_R1
