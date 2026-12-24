import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1
import Mathlib

open CarmichaelTotient Nat

/-! Split at the least admissible value. -/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient
theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 1
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1
