import OMAReductions.R_mse_5038841_R1_H2_R1_H2_R1

open OMA.S_mse_5038841 Relation
namespace OMA.R_mse_5038841_R1_H2_R1_H2_R1_H2_R1

/-- Even case of `mse-5038841.R1.H2.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 1000 ≤ n →
  n % 640 ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 231, 239, 287, 319, 347, 359, 367, 379, 447, 479, 511, 539, 591, 607, 639] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

/-- Odd case of `mse-5038841.R1.H2.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1000 ≤ n →
  n % 640 ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 231, 239, 287, 319, 347, 359, 367, 379, 447, 479, 511, 539, 591, 607, 639] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

theorem main : H1 → H2 → OMA.R_mse_5038841_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mse_5038841_R1_H2_R1_H2_R1_H2_R1
