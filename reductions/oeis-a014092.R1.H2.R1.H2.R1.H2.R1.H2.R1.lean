import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1

/-!
Split tail 1540 < n at n = 1840.
-/

namespace OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a014092

def H1 : Prop :=
  ∀ n : ℕ, 1540 < n → n ≤ 1840 → IsNotSumOfTwoPrimes n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 1840 < n → IsNotSumOfTwoPrimes n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnot
  by_cases hle : n ≤ 1840
  · exact h1 n hn hle hnot
  · exact h2 n (by omega) hnot

end OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1
