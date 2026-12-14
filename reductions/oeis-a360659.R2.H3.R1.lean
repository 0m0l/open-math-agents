import OMAReductions.R_oeis_a360659_R2
import Mathlib

open OMA.S_oeis_a360659

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a360659_R2_H3_R1

def H1 : Prop := ∀ n : ℕ, 20 < n → n = 21 → a n < S (fun _ => -1) n
def H2 : Prop := ∀ n : ℕ, 20 < n → n ≠ 21 → a n < S (fun _ => -1) n
theorem main : H1 → H2 → OMA.R_oeis_a360659_R2.H3 := by
  intro hA hB n
  intro h1
  by_cases h : n = 21
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a360659_R2_H3_R1
