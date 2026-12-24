import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 462 < k at k = 762.
-/

namespace OMA.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 462 < k → k ≤ 762 → ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime

def H2 : Prop :=
  ∀ k : ℕ, 762 < k → ∃ p : ℕ, p.Prime ∧ p < 6 * k ∧ (6 * k - p).Prime ∧ (6 * k + p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a284919_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 762
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a284919_R1_H2_R1_H2_R1_H2_R1
