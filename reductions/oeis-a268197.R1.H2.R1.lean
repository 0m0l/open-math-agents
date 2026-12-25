import OMAReductions.R_oeis_a268197_R1

namespace OMA.R_oeis_a268197_R1_H2_R1

open OMA.S_oeis_a268197

/-- Initial window `10000 < n ≤ 10010`: every `n` admits at least two distinct valid quadruples (`a n ≥ 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10010 →
    (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

/-- Remaining integers `10010 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10010 < n →
    (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → OMA.R_oeis_a268197_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 10010
  · exact h1 n hgt hle
  · exact h2 n (by omega)

end OMA.R_oeis_a268197_R1_H2_R1
