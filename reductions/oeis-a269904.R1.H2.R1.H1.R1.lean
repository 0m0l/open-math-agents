import OMAReductions.R_oeis_a269904_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a269904.R1.H2.R1 at L = 6.
  For L ≤ 6, p = 7 and d = 30 give the 6-term arithmetic progression of primes
  7, 37, 67, 97, 127, 157.
  The leftover is every L > 6.
-/

namespace OMA.R_oeis_a269904_R1_H2_R1_H1_R1

def H1 : Prop := ∀ L : ℕ, L ≤ 6 → ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p + k * d).Prime

def H2 : Prop := ∀ L : ℕ, 6 < L → ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p + k * d).Prime

theorem H1_holds : H1 := by
  intro L hL
  refine ⟨7, 30, by norm_num, ?_⟩
  intro k hk
  have hk6 : k < 6 := lt_of_lt_of_le hk hL
  interval_cases k <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a269904_R1_H2_R1.H1 := by
  intro h1 h2 L
  rcases Nat.lt_or_ge 6 L with h | h
  · exact h2 L h
  · exact h1 L h

end OMA.R_oeis_a269904_R1_H2_R1_H1_R1
