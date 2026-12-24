import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 250 < k at k = 550.
-/

namespace OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 250 < k → k ≤ 550 → ∃ p : ℕ, p.Prime ∧ (p + 10 * k).Prime ∧ ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime

def H2 : Prop :=
  ∀ k : ℕ, 550 < k → ∃ p : ℕ, p.Prime ∧ (p + 10 * k).Prime ∧ ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a392116_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 550
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1
