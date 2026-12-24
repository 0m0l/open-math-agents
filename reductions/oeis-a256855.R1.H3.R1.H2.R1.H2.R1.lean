import OMAReductions.R_oeis_a256855_R1_H3_R1_H2_R1
import Mathlib

/-!
Split tail 2150 < n at n = 2450.
-/

namespace OMA.R_oeis_a256855_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2150 < n → n ≤ 2450 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 2450 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a256855_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256855_R1_H3_R1_H2_R1_H2_R1
