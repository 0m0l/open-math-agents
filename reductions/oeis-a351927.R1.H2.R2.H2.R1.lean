import OMAReductions.R_oeis_a351927_R1_H2_R2
import Mathlib

/-!
Split tail 2000 < n at n = 2300.
-/

namespace OMA.R_oeis_a351927_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2300 → 0 ∈ Nat.digits 3 (2 ^ n)

def H2 : Prop :=
  ∀ n : ℕ, 2300 < n → 0 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a351927_R1_H2_R2.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351927_R1_H2_R2_H2_R1
