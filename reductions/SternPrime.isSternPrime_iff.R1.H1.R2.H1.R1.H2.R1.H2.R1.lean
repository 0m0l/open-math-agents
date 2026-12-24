import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 1943 < q at q = 2243.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 1943 < q → q ≤ 2243 → q.Prime → q % 3 = 1 → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (2 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 2 * b ^ 2).Prime

def H2 : Prop :=
  ∀ q : ℕ, 2243 < q → q.Prime → q % 3 = 1 → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (2 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 2 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp hm hnot
  by_cases hle : q ≤ 2243
  · exact h1 q hq hle hp hm hnot
  · exact h2 q (by omega) hp hm hnot

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1_H2_R1
