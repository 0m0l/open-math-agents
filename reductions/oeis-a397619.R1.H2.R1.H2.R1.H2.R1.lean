import OMAReductions.R_oeis_a397619_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2627 < n at n = 2927.
-/

namespace OMA.R_oeis_a397619_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2627 < n → n ≤ 2927 → (2 * n + 1) % 3 ≠ 0 → ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧ Nat.Prime ((2 * n + 1) * (2 * a + 2) + 1) ∧ Nat.Prime ((2 * n + 1) * (2 * b + 2) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 2927 < n → (2 * n + 1) % 3 ≠ 0 → ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧ Nat.Prime ((2 * n + 1) * (2 * a + 2) + 1) ∧ Nat.Prime ((2 * n + 1) * (2 * b + 2) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 2927
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a397619_R1_H2_R1_H2_R1_H2_R1
