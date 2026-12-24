import OMAReductions.R_oeis_a380386_R1
import Mathlib

open OMA.S_oeis_a380386

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a380386_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → n = 101 → ∃ k : ℕ, Good n k
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → n ≠ 101 → ∃ k : ℕ, Good n k
theorem main : H1 → H2 → OMA.R_oeis_a380386_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 101
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a380386_R1_H2_R1
