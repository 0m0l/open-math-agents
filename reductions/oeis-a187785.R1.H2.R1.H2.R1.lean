import OMAReductions.R_oeis_a187785_R1_H2_R1
import Mathlib

/-!
Split tail 100150 < n at n = 100450.
-/

namespace OMA.R_oeis_a187785_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100150 < n → n ≤ 100450 → n ≠ 76106 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 100450 < n → n ≠ 76106 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

theorem main : H1 → H2 → OMA.R_oeis_a187785_R1_H2_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 100450
  · exact h1 n hn hle hne
  · exact h2 n (by omega) hne

end OMA.R_oeis_a187785_R1_H2_R1_H2_R1
