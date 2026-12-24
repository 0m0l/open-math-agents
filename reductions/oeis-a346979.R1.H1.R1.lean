import OMAReductions.R_oeis_a346979_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a346979.R1 at m = 10^83 - 1.
  For every m < 10^83, taking i = 83 < 84 gives m / 10^83 = 0, which is not prime.
  The leftover is every m ≥ 10^83.
-/

namespace OMA.R_oeis_a346979_R1_H1_R1

def H1 : Prop := ∀ m : ℕ, m < 10 ^ 83 → ∃ i < 84, ¬ (m / 10 ^ i).Prime

def H2 : Prop := ∀ m : ℕ, 10 ^ 83 ≤ m → ∃ i < 84, ¬ (m / 10 ^ i).Prime

theorem H1_holds : H1 := by
  intro m hm
  refine ⟨83, by norm_num, ?_⟩
  rw [Nat.div_eq_of_lt hm]
  exact Nat.not_prime_zero

theorem main : H1 → H2 → OMA.R_oeis_a346979_R1.H1 := by
  intro h1 h2 m
  rcases Nat.lt_or_ge m (10 ^ 83) with h | h
  · exact h1 m h
  · exact h2 m h

end OMA.R_oeis_a346979_R1_H1_R1
