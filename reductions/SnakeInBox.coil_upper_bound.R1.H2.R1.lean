import OMAReductions.R_SnakeInBox_coil_upper_bound_R1
import Mathlib

open SimpleGraph SnakeInBox symmDiff Finset
open scoped Classical

/-! Split at the least admissible value. -/

namespace OMA.R_SnakeInBox_coil_upper_bound_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 10584 < n → n = 10585 → (LongestCoilInTheBox n : ℝ) ≤ 1 + (2:ℝ) ^ (n-1) * (6 * n) / (6 * n + 1 / (6 * Real.sqrt 6) * Real.sqrt n - 7)
def H2 : Prop := ∀ n : ℕ, 10584 < n → n ≠ 10585 → (LongestCoilInTheBox n : ℝ) ≤ 1 + (2:ℝ) ^ (n-1) * (6 * n) / (6 * n + 1 / (6 * Real.sqrt 6) * Real.sqrt n - 7)
theorem main : H1 → H2 → OMA.R_SnakeInBox_coil_upper_bound_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 10585
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_SnakeInBox_coil_upper_bound_R1_H2_R1
