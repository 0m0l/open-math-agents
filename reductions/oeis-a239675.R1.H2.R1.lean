import OMAReductions.R_oeis_a239675_R1

/-!
Split tail 1000 < n at n = 1300.
-/

namespace OMA.R_oeis_a239675_R1_H2_R1

open OMA.S_oeis_a239675

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1300 → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (partitionNumber n + k)

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (partitionNumber n + k)

theorem main : H1 → H2 → OMA.R_oeis_a239675_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a239675_R1_H2_R1
