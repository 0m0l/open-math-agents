import OMAReductions.R_oeis_a187808_R2_H2_R1

namespace OMA.R_oeis_a187808_R2_H2_R1_H2_R1

open OMA.S_oeis_a187808

/-- Positivity and the four-prime witnesses through 5000. -/
def H1 : Prop :=
  (∀ n : ℕ, 641 ≤ n → n ≤ 5000 → 0 < a n) ∧
  (∀ n : ℕ, 641 ≤ n → n ≤ 5000 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
      Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

/-- The two assertions for n above 5000. -/
def H2 : Prop :=
  (∀ n : ℕ, 5000 < n → 0 < a n) ∧
  (∀ n : ℕ, 5000 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
      Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

theorem main : H1 → H2 → OMA.R_oeis_a187808_R2_H2_R1.H2 := by
  intro finite tail
  constructor
  · intro n hn
    rcases le_or_gt n 5000 with h | h
    · exact finite.1 n hn h
    · exact tail.1 n h
  · intro n hn hex
    rcases le_or_gt n 5000 with h | h
    · exact finite.2 n hn h hex
    · exact tail.2 n h hex

end OMA.R_oeis_a187808_R2_H2_R1_H2_R1
