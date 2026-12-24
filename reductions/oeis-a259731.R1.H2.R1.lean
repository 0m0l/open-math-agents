import OMAReductions.R_oeis_a259731_R1

/-!
Split tail 45 < n at n = 100.
-/

namespace OMA.R_oeis_a259731_R1_H2_R1

open OMA.S_oeis_a259731

def H1 : Prop :=
  ∀ n : ℕ, 45 < n → n ≤ 100 → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a259731_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a259731_R1_H2_R1
