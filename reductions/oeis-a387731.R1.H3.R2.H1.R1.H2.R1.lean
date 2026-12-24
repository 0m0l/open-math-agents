import OMAReductions.R_oeis_a387731_R1_H3_R2_H1_R1
import Mathlib

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H2_R1

open OMA.S_oeis_a387731

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n → a n % 2 = n % 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → a n % 2 = n % 2

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H2_R1
