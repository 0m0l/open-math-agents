import OMAReductions.R_mo_514613_R3
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_mo_514613_R3_H2_R1

def H1 : Prop := ∀ n : ℕ, 101 ≤ n → n = 101 → (OMA.S_mo_514613.A n).det ≠ 0
def H2 : Prop := ∀ n : ℕ, 101 ≤ n → n ≠ 101 → (OMA.S_mo_514613.A n).det ≠ 0
theorem main : H1 → H2 → OMA.R_mo_514613_R3.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 101
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_mo_514613_R3_H2_R1
