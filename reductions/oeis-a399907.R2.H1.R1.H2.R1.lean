import OMAReductions.R_oeis_a399907_R2_H1_R1

/-!
Split tail 13 ≤ n at n = 300.
-/

namespace OMA.R_oeis_a399907_R2_H1_R1_H2_R1

open OMA.S_oeis_a399907

def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 300 → ∀ m : ℕ, 0 < m → (∀ k : ℕ, row n k ≠ m) → m + 1 = row n 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ m : ℕ, 0 < m → (∀ k : ℕ, row n k ≠ m) → m + 1 = row n 0

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a399907_R2_H1_R1_H2_R1
