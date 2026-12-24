import OMAReductions.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 9150 < n at n = 9450.
-/

namespace OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 9150 < n → n ≤ 9450 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 9450 < n → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn h2n
  by_cases hle : n ≤ 9450
  · exact h1 n hn hle h2n
  · exact h2 n (by omega) h2n

end OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1_H2_R1
