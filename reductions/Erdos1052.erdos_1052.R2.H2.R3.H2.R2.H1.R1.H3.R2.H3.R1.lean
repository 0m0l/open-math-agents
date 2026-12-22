import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1

def H1 : Prop := ∀ a : ℕ, 1 ≤ a → a = 1 → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)
def H2 : Prop := ∀ a : ℕ, 1 ≤ a → a ≠ 1 → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H3 := by
  intro hA hB a
  intro h1
  by_cases h : a = 1
  · exact hA a h1 h
  · exact hB a h1 h
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1
