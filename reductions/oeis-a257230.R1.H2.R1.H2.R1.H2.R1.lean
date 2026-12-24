import OMAReductions.R_oeis_a257230_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 460 < k at k = 760.
-/

namespace OMA.R_oeis_a257230_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 460 < k → k ≤ 760 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop :=
  ∀ k : ℕ, 760 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem main : H1 → H2 → OMA.R_oeis_a257230_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 760
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R1_H2_R1_H2_R1_H2_R1
