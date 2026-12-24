import OMAReductions.R_oeis_a230141_R1_H2_R1
import Mathlib

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_oeis_a230141_R1_H2_R1_H2_R1

open OMA.S_oeis_a230141

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → n ≠ 201 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n ≠ 201 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ y ≤ z ∧ x + y + z = n ∧ InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1) ∧ (6 * (y + z) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230141_R1_H2_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 500
  · exact h1 n hn hle hne
  · exact h2 n (by omega) hne

end OMA.R_oeis_a230141_R1_H2_R1_H2_R1
