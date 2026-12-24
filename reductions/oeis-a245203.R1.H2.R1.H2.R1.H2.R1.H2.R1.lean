import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1320 < n at n = 1620.
-/

namespace OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1320 < n → n ≤ 1620 → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1620 < n → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1620
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1
