import OMAReductions.R_oeis_a394508_R1

/-! Separate even antidiagonals from odd antidiagonals. -/

namespace OMA.R_oeis_a394508_R1_H2_R1

open OMA.S_oeis_a394508

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → ¬ (a n).Prime

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a394508_R1.H2 := by
  intro even odd n hn
  rcases Nat.even_or_odd n with he | ho
  · exact even n hn he
  · exact odd n hn ho

end OMA.R_oeis_a394508_R1_H2_R1
