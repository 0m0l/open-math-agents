import OMAReductions.R_oeis_a224487_R1
import Mathlib

/-!
Split tail 6 < n at n = 306.
-/

namespace OMA.R_oeis_a224487_R1_H2_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 306 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

theorem main : H1 → H2 → OMA.R_oeis_a224487_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 306
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224487_R1_H2_R1
