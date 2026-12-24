import OMAReductions.R_oeis_a254690_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 600 < n at n = 900.
-/

namespace OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 900 → 7 ≤ n → ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → 7 ≤ n → ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem main : H1 → H2 → OMA.R_oeis_a254690_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h7
  by_cases hle : n ≤ 900
  · exact h1 n hn hle h7
  · exact h2 n (by omega) h7

end OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1
