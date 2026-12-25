import OMAReductions.R_oeis_a261525_R1

/-!
Split tail 22 < n at n = 322.
-/

namespace OMA.R_oeis_a261525_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 22 < n → n ≤ 322 → ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 322 < n → ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a261525_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 322
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a261525_R1_H2_R1
