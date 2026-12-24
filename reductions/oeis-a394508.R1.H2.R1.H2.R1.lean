import OMAReductions.R_oeis_a394508_R1_H2_R1

/-!
Split tail 1 < n at n = 100.
-/

namespace OMA.R_oeis_a394508_R1_H2_R1_H2_R1

open OMA.S_oeis_a394508

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 100 → Odd n → ¬ (a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a394508_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho
  by_cases hle : n ≤ 100
  · exact h1 n hn hle ho
  · exact h2 n (by omega) ho

end OMA.R_oeis_a394508_R1_H2_R1_H2_R1
