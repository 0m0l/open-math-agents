import OMAReductions.R_oeis_a390117_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 450 < n at n = 750.
-/

namespace OMA.R_oeis_a390117_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 750 → n ≠ 1 → n ≠ 13 → n ≠ 118 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 750 < n → n ≠ 1 → n ≠ 13 → n ≠ 118 → ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a390117_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn ha hb hc
  by_cases hle : n ≤ 750
  · exact h1 n hn hle ha hb hc
  · exact h2 n (by omega) ha hb hc

end OMA.R_oeis_a390117_R1_H2_R1_H2_R1_H2_R1
