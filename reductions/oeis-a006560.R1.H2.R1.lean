import OMAReductions.R_oeis_a006560_R1

open OMA.S_oeis_a006560
namespace OMA.R_oeis_a006560_R1_H2_R1

/-- Even case of `oeis-a006560.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 < n → ∃ i d : ℕ, 0 < d ∧ ∀ k < n, Nat.nth Nat.Prime (i + k) = Nat.nth Nat.Prime i + k * d

/-- Odd case of `oeis-a006560.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 4 < n → ∃ i d : ℕ, 0 < d ∧ ∀ k < n, Nat.nth Nat.Prime (i + k) = Nat.nth Nat.Prime i + k * d

theorem main : H1 → H2 → OMA.R_oeis_a006560_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a006560_R1_H2_R1
