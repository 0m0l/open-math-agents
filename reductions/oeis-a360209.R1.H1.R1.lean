import OMAReductions.R_oeis_a360209_R1
import Mathlib

open OMA.S_oeis_a360209

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a360209_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k
theorem main : H1 → H2 → OMA.R_oeis_a360209_R1.H1 := by
  intro hA hB k
  intro h1
  by_cases h : k = 1
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_oeis_a360209_R1_H1_R1
