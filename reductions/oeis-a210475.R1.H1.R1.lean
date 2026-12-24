import OMAReductions.R_oeis_a210475_R1

/-! Separate indices with explicit witnesses from the remaining existence question. -/

namespace OMA.R_oeis_a210475_R1_H1_R1

open OMA.S_oeis_a210475

def H1 : Prop := ∀ n : ℕ, 12 ≤ n → n ≤ 46 → (a n).Prime

def H2 : Prop := ∀ n : ℕ, 47 ≤ n → (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a210475_R1.H1 := by
  intro finite tail n hn
  rcases le_or_gt n 46 with h | h
  · exact finite n hn h
  · exact tail n h

end OMA.R_oeis_a210475_R1_H1_R1
