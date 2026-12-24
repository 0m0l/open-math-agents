import OMAReductions.R_oeis_a116943_R1_H2_R1

/-! Separate the checked interval 101 through 100100 from the remaining tail. -/

namespace OMA.R_oeis_a116943_R1_H2_R1_H2_R1

open OMA.S_oeis_a116943

def H1 : Prop := ∀ n : ℕ, 101 ≤ n → n ≤ 100100 → 0 < a n

def H2 : Prop := ∀ n : ℕ, 100100 < n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a116943_R1_H2_R1.H2 := by
  intro finite tail n hn _
  rcases le_or_gt n 100100 with h | h
  · exact finite n (by omega) h
  · exact tail n h

end OMA.R_oeis_a116943_R1_H2_R1_H2_R1
