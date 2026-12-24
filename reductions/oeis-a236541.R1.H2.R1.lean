import OMAReductions.R_oeis_a236541_R1

/-!
Split tail 3000 < n at n = 3300.
-/

namespace OMA.R_oeis_a236541_R1_H2_R1

open OMA.S_oeis_a236541

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3300 → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧ (prime k + m).Prime ∧ (k + prime m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = 2 * n ∧ (prime k + m).Prime ∧ (k + prime m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236541_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236541_R1_H2_R1
