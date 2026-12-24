import OMAReductions.R_oeis_a005278_R1_H2_R1
import Mathlib

/-!
Split tail 10150 < k at k = 10450.
-/

namespace OMA.R_oeis_a005278_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 10150 < k → k ≤ 10450 → Odd k → ¬ k.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

def H2 : Prop :=
  ∀ k : ℕ, 10450 < k → Odd k → ¬ k.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

theorem main : H1 → H2 → OMA.R_oeis_a005278_R1_H2_R1.H2 := by
  intro h1 h2 k hk ho hnp
  by_cases hle : k ≤ 10450
  · exact h1 k hk hle ho hnp
  · exact h2 k (by omega) ho hnp

end OMA.R_oeis_a005278_R1_H2_R1_H2_R1
