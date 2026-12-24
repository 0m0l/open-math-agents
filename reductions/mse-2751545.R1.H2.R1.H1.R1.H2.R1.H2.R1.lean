import OMAReductions.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 1500 < k at k = 1800.
-/

namespace OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1500 < k → k ≤ 1800 → (¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 1800 < k → (¬ ∃ b : ℤ, 6 * (k : ℤ) = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

theorem main : H1 → H2 → OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hnot
  by_cases hle : k ≤ 1800
  · exact h1 k hk hle hnot
  · exact h2 k (by omega) hnot

end OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1_H2_R1
