import OMAReductions.R_oeis_a099019_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 303 < k at k = 603.
-/

namespace OMA.R_oeis_a099019_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 603 → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

def H2 : Prop :=
  ∀ k : ℕ, 603 < k → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hm
  by_cases hle : k ≤ 603
  · exact h1 k hk hle hm
  · exact h2 k (by omega) hm

end OMA.R_oeis_a099019_R1_H1_R1_H2_R1_H2_R1
