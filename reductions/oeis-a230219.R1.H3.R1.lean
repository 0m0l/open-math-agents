import OMAReductions.R_oeis_a230219_R1
import Mathlib

open Finset OMA.S_oeis_a230219
open scoped Classical Pointwise

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a230219_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 2 ^ 20 ≤ n → n = 1048576 → (2 * n + 1).sqrt / 8 < ((range (n / 2 + 1)).filter (fun u => InA230217 (2 * u + 1) ∧ (2 * (n - u) + 9).Prime)).card
def H2 : Prop := ∀ n : ℕ, 2 ^ 20 ≤ n → n ≠ 1048576 → (2 * n + 1).sqrt / 8 < ((range (n / 2 + 1)).filter (fun u => InA230217 (2 * u + 1) ∧ (2 * (n - u) + 9).Prime)).card
theorem main : H1 → H2 → OMA.R_oeis_a230219_R1.H3 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1048576
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a230219_R1_H3_R1
