import OMAReductions.R_oeis_a069003_R2_H1_R1_H4_R1
import Mathlib

/-!
Split tail 1750 < n at n = 2050.
-/

namespace OMA.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1750 < n → n ≤ 2050 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2050 < n → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a069003_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2050
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a069003_R2_H1_R1_H4_R1_H2_R1
