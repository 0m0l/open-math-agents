import OMAReductions.R_oeis_a087676_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a087676

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a087676_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 193 → n = 6 → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 193 → n ≠ 6 → ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
theorem main : H1 → H2 → OMA.R_oeis_a087676_R1_H1_R1_H1_R1.H4 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 6
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a087676_R1_H1_R1_H1_R1_H4_R1
