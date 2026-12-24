import OMAReductions.R_oeis_a343528_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 5300 < n at n = 5600.
-/

namespace OMA.R_oeis_a343528_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a343528

def H1 : Prop :=
  ∀ n : ℕ, 5300 < n → n ≤ 5600 → ∃ x y z w : ℕ, 0 < w ∧ x ^ 4 + T y ^ 2 + T z + 2 ^ w = n

def H2 : Prop :=
  ∀ n : ℕ, 5600 < n → ∃ x y z w : ℕ, 0 < w ∧ x ^ 4 + T y ^ 2 + T z + 2 ^ w = n

theorem main : H1 → H2 → OMA.R_oeis_a343528_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5600
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343528_R1_H2_R1_H2_R1_H2_R1
