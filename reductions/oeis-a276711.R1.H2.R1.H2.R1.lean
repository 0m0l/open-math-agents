import OMAReductions.R_oeis_a276711_R1_H2_R1
import Mathlib

/-!
Split tail 5200 < n at n = 5500.
-/

namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5200 < n → n ≤ 5500 → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

def H2 : Prop :=
  ∀ n : ℕ, 5500 < n → n ≠ 11 ^ 6 → ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p + x ^ k = n

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 5500
  · exact h1 n hn hle hne
  · exact h2 n (by omega) hne

end OMA.R_oeis_a276711_R1_H2_R1_H2_R1
