import OMAReductions.R_oeis_a236531_R1_H2_R1
import Mathlib

/-!
Split tail 958 < n at n = 1258.
-/

namespace OMA.R_oeis_a236531_R1_H2_R1_H2_R1

open OMA.R_oeis_a236531_R1 OMA.S_oeis_a236531

def H1 : Prop :=
  ∀ n : ℕ, 958 < n → n ≤ 1258 → ∃ p q : ℕ, 0 < q ∧ n = p+q ∧ p.Prime ∧ (p+2).Prime ∧ (prime q+2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1258 < n → ∃ p q : ℕ, 0 < q ∧ n = p+q ∧ p.Prime ∧ (p+2).Prime ∧ (prime q+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236531_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1258
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236531_R1_H2_R1_H2_R1
