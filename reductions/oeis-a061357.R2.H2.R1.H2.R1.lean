import OMAReductions.R_oeis_a061357_R2_H2_R1
import Mathlib

/-!
Split tail 16150 < n at n = 16450.
-/

namespace OMA.R_oeis_a061357_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 16150 < n → n ≤ 16450 → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 16450 < n → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a061357_R2_H2_R1.H2 := by
  intro h1 h2 n hn h4
  by_cases hle : n ≤ 16450
  · exact h1 n hn hle h4
  · exact h2 n (by omega) h4

end OMA.R_oeis_a061357_R2_H2_R1_H2_R1
