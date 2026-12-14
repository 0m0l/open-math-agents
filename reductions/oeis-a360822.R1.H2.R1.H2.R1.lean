import OMAReductions.R_oeis_a360822_R1_H2_R1
import Mathlib

open OMA.S_oeis_a360822

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a360822_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1000000000 < n → n = 1000000001 → ¬ IsTerm n
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → n ≠ 1000000001 → ¬ IsTerm n
theorem main : H1 → H2 → OMA.R_oeis_a360822_R1_H2_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1000000001
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a360822_R1_H2_R1_H2_R1
