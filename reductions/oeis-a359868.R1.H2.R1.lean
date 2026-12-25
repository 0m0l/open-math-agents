import OMAReductions.R_oeis_a359868_R1
import Mathlib

open OMA.S_oeis_a359868

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a359868_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, 186481 < p → p = 186482 → ¬ IsA305411 p
def H2 : Prop := ∀ p : ℕ, 186481 < p → p ≠ 186482 → ¬ IsA305411 p
theorem main : H1 → H2 → OMA.R_oeis_a359868_R1.H2 := by
  intro hA hB p
  intro h1
  by_cases h : p = 186482
  · exact hA p h1 h
  · exact hB p h1 h
end OMA.R_oeis_a359868_R1_H2_R1
