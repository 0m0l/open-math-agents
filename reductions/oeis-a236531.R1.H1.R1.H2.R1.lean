import OMAReductions.R_oeis_a236531_R1_H1_R1
import Mathlib

/-!
Split tail 503 < n at n = 803.
-/

namespace OMA.R_oeis_a236531_R1_H1_R1_H2_R1

open OMA.R_oeis_a236531_R1 OMA.S_oeis_a236531

def H1 : Prop :=
  ∀ n : ℕ, 503 < n → n ≤ 803 → n ≠ 11 → n ≠ 125 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime

def H2 : Prop :=
  ∀ n : ℕ, 803 < n → n ≠ 11 → n ≠ 125 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236531_R1_H1_R1.H2 := by
  intro h1 h2 n hn h11 h125
  by_cases hle : n ≤ 803
  · exact h1 n hn hle h11 h125
  · exact h2 n (by omega) h11 h125

end OMA.R_oeis_a236531_R1_H1_R1_H2_R1
