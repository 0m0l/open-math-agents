import OMAReductions.R_oeis_a035095_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 154 < q at q = 454.
-/

namespace OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 154 < q → q ≤ 454 → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

def H2 : Prop :=
  ∀ q : ℕ, 454 < q → q.Prime → q % 3 = 2 → ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp hm hnp
  by_cases hle : q ≤ 454
  · exact h1 q hq hle hp hm hnp
  · exact h2 q (by omega) hp hm hnp

end OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1
