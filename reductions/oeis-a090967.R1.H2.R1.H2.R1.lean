import OMAReductions.R_oeis_a090967_R1_H2_R1
import Mathlib

/-!
Split tail 10150 < n at n = 10450.
-/

namespace OMA.R_oeis_a090967_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10150 < n → n ≤ 10450 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 10450 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a090967_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 10450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090967_R1_H2_R1_H2_R1
