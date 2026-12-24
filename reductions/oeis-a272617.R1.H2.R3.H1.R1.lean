import OMAReductions.R_oeis_a272617_R1_H2_R3
import Mathlib

open OMA.S_oeis_a272617

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a272617_R1_H2_R3_H1_R1

def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 → (Nat.digits 10 n).length%3=0 → (n : ZMod 37)*(n+1) ≠ 21 * (↑((Nat.digits 10 n).length/3) : ZMod 37) → n = 1000 → ¬ (a n).Prime
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 → (Nat.digits 10 n).length%3=0 → (n : ZMod 37)*(n+1) ≠ 21 * (↑((Nat.digits 10 n).length/3) : ZMod 37) → n ≠ 1000 → ¬ (a n).Prime
theorem main : H1 → H2 → OMA.R_oeis_a272617_R1_H2_R3.H1 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  intro h4
  intro h5
  by_cases h : n = 1000
  · exact hA n h1 h2 h3 h4 h5 h
  · exact hB n h1 h2 h3 h4 h5 h
end OMA.R_oeis_a272617_R1_H2_R3_H1_R1
