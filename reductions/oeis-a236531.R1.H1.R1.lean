import OMAReductions.R_oeis_a236531_R1

-- Reduction oeis-a236531.R1.H1.R1 of step oeis-a236531.R1.H1.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 4 ≤ n ≤ 503 (every n there has an explicit witness, proof file ready); H2 is the tail n > 503.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a236531_R1_H1_R1

open OMA.R_oeis_a236531_R1
open OMA.S_oeis_a236531

/-- Finite range of oeis-a236531.R1.H1: `n ≤ 503`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≠ 11 → n ≠ 125 → n ≤ 503 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime

/-- Open tail of oeis-a236531.R1.H1: `n > 503`. -/
def H2 : Prop := ∀ n : ℕ, 503 < n → n ≠ 11 → n ≠ 125 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236531_R1.H1 := by
  intro h1 h2 n a0 a1 a2
  by_cases h : n ≤ 503
  · exact h1 n a0 a1 a2 h
  · exact h2 n (by omega) a1 a2

end OMA.R_oeis_a236531_R1_H1_R1
