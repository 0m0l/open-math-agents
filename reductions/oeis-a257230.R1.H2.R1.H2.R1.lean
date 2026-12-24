import OMAReductions.R_oeis_a257230_R1_H2_R1
import Mathlib

/-!
Split tail 160 < k at k = 460.
-/

namespace OMA.R_oeis_a257230_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 160 < k → k ≤ 460 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop :=
  ∀ k : ℕ, 460 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem main : H1 → H2 → OMA.R_oeis_a257230_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 460
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R1_H2_R1_H2_R1
