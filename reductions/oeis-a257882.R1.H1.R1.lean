import OMAReductions.R_oeis_a257882_R1
import Mathlib

namespace OMA.R_oeis_a257882_R1_H1_R1

open OMA.S_oeis_a257882

def H1 : Prop := ∀ a d : ℤ, 0 ≤ a → a = 0 → ∀ v : ℤ, 0 < v → ∃ n : ℕ, x a d n = v
def H2 : Prop := ∀ a d : ℤ, 0 ≤ a → a ≠ 0 → ∀ v : ℤ, 0 < v → ∃ n : ℕ, x a d n = v

theorem main : H1 → H2 → OMA.R_oeis_a257882_R1.H1 := by
  intro h1 h2 a d ha
  by_cases h : a = 0
  · exact h1 a d ha h
  · exact h2 a d ha h

end OMA.R_oeis_a257882_R1_H1_R1
