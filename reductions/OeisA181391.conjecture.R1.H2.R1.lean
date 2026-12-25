import OMAReductions.R_OeisA181391_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA181391_conjecture_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 1000 < m → m = 1001 → ∃ n : ℕ, OeisA181391.a n = m
def H2 : Prop := ∀ m : ℕ, 1000 < m → m ≠ 1001 → ∃ n : ℕ, OeisA181391.a n = m
theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R1.H2 := by
  intro hA hB m
  intro h1
  by_cases h : m = 1001
  · exact hA m h1 h
  · exact hB m h1 h
end OMA.R_OeisA181391_conjecture_R1_H2_R1
