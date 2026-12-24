import OMAReductions.R_oeis_a257926_R1

/-!
Split tail 86 < n at n = 200.
-/

namespace OMA.R_oeis_a257926_R1_H2_R1

open OMA.S_oeis_a257926

def H1 : Prop :=
  ∀ n : ℕ, 86 < n → n ≤ 200 → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧ prime (k * n) + 2 = prime (i * n) * prime (j * n)

theorem main : H1 → H2 → OMA.R_oeis_a257926_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 200
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a257926_R1_H2_R1
