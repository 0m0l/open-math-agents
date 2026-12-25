import OMAReductions.R_oeis_a238386_R1
import Mathlib

/-!
Split tail 4 < n at n = 304.
-/

namespace OMA.R_oeis_a238386_R1_H2_R1

open OMA.S_oeis_a238386

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 304 → ∃ k, 0 < k ∧ k < n ∧ (prime k ^ 2 + Nat.primeCounting (n - k) ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ k, 0 < k ∧ k < n ∧ (prime k ^ 2 + Nat.primeCounting (n - k) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238386_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 304
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a238386_R1_H2_R1
