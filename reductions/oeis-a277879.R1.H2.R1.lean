import OMAReductions.R_oeis_a277879_R1
import Mathlib

open OMA.S_oeis_a277879

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a277879_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 200 < n → n = 201 → ∃ r q : ℕ, Rep (prime n) r q
def H2 : Prop := ∀ n : ℕ, 200 < n → n ≠ 201 → ∃ r q : ℕ, Rep (prime n) r q
theorem main : H1 → H2 → OMA.R_oeis_a277879_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 201
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a277879_R1_H2_R1
