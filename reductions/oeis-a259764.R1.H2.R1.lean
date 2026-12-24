import OMAReductions.R_oeis_a259764_R1

/-!
Split tail 16 < n at n = 50.
-/

namespace OMA.R_oeis_a259764_R1_H2_R1

open OMA.S_oeis_a259764

def H1 : Prop :=
  ∀ n : ℕ, 16 < n → n ≤ 50 → ∃ p : ℕ, p.Prime ∧ IsSquare (Nat.nth Nat.Prime (p * n - 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ p : ℕ, p.Prime ∧ IsSquare (Nat.nth Nat.Prime (p * n - 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a259764_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a259764_R1_H2_R1
