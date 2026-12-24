import OMAReductions.R_oeis_a341362_R1

/-!
Split tail 1000 ≤ n at n = 1300.
-/

namespace OMA.R_oeis_a341362_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 1300 → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

theorem main : H1 → H2 → OMA.R_oeis_a341362_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a341362_R1_H2_R1
