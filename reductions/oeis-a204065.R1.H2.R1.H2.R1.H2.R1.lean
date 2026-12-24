import OMAReductions.R_oeis_a204065_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 3450 < n at n = 3750.
-/

namespace OMA.R_oeis_a204065_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3450 < n → n ≤ 3750 → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3750 < n → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a204065_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n h21 h326 h341 h626
  by_cases hle : n ≤ 3750
  · exact h1 n hn hle h1n h21 h326 h341 h626
  · exact h2 n (by omega) h1n h21 h326 h341 h626

end OMA.R_oeis_a204065_R1_H2_R1_H2_R1_H2_R1
