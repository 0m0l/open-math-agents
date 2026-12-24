import OMAReductions.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 6170 < n at n = 6470.
-/

namespace OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6170 < n → n ≤ 6470 → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 6470 < n → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases hle : n ≤ 6470
  · exact h1 n hn hle h4
  · exact h2 n (by omega) h4

end OMA.R_oeis_a061357_R1_H2_R1_H2_R1_H2_R1_H2_R1
