import OMAReductions.R_oeis_a230252_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1190 < n at n = 1490.
-/

namespace OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1190 < n → n ≤ 1490 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1490 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x + 1).Prime ∧ (x ^ 2 + x + 1).Prime ∧ (y ^ 2 + y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230252_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 1490
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1
