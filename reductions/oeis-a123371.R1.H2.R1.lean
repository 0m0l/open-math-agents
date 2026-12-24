import OMAReductions.R_oeis_a123371_R1
import Mathlib

/-!
Split tail 4 < n at n = 304.
-/

namespace OMA.R_oeis_a123371_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 304 → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * n - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a123371_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 304
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a123371_R1_H2_R1
