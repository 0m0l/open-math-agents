import OMAReductions.R_oeis_a338089_R1
import Mathlib

open Filter Asymptotics

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a338089_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n = 8 → (OMA.S_oeis_a338089.a n : ℤ) = OMA.S_oeis_a338089.a (n - 1) + 2 * OMA.S_oeis_a338089.a (n - 3) + 16 + (-1) ^ n
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n ≠ 8 → (OMA.S_oeis_a338089.a n : ℤ) = OMA.S_oeis_a338089.a (n - 1) + 2 * OMA.S_oeis_a338089.a (n - 3) + 16 + (-1) ^ n
theorem main : H1 → H2 → OMA.R_oeis_a338089_R1.H1 := by
  intro hA hB n
  intro h1
  by_cases h : n = 8
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a338089_R1_H1_R1
