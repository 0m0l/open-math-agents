import OMAReductions.R_oeis_a231557_R1_H2_R1

/-!
Split tail 165 ≤ m at m = 500.
-/

namespace OMA.R_oeis_a231557_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 165 ≤ m → m ≤ 500 → m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧ (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 500 < m → m % 2 = 1 → ¬ m.Prime → ¬ (m + 10).Prime → ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 4 < m ∧ (m + 2 * (2 * 4 ^ j - (j + 2))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a231557_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho hnp hnp10
  by_cases hle : m ≤ 500
  · exact h1 m hm hle ho hnp hnp10
  · exact h2 m (by omega) ho hnp hnp10

end OMA.R_oeis_a231557_R1_H2_R1_H2_R1
