import OMAReductions.R_oeis_a387231_R1_H1_R1

/-!
Split tail 15 < m at m = 50.
-/

namespace OMA.R_oeis_a387231_R1_H1_R1_H2_R1

open OMA.S_oeis_a387231

def H1 : Prop :=
  ∀ m : ℕ, 15 < m → m ≤ 50 → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 50 < m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a387231_R1_H1_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 50
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a387231_R1_H1_R1_H2_R1
