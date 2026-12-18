import OMAReductions.R_oeis_a236531_R1

-- Reduction oeis-a236531.R1.H2.R1 of step oeis-a236531.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 459 ≤ n ≤ 958 (every n there has an explicit witness, proof file ready); H2 is the tail n > 958.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a236531_R1_H2_R1

open OMA.R_oeis_a236531_R1
open OMA.S_oeis_a236531

/-- Finite range of oeis-a236531.R1.H2: `n ≤ 958`. -/
def H1 : Prop := ∀ n : ℕ, 458 < n → n ≤ 958 → ∃ p q : ℕ, 0 < q ∧ n = p+q ∧ p.Prime ∧ (p+2).Prime ∧ (prime q+2).Prime

/-- Open tail of oeis-a236531.R1.H2: `n > 958`. -/
def H2 : Prop := ∀ n : ℕ, 958 < n → ∃ p q : ℕ, 0 < q ∧ n = p+q ∧ p.Prime ∧ (p+2).Prime ∧ (prime q+2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236531_R1.H2 := by
  intro h1 h2 n a0
  by_cases h : n ≤ 958
  · exact h1 n a0 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a236531_R1_H2_R1
