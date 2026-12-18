import OMAReductions.R_oeis_a236968_R1

-- Reduction oeis-a236968.R1.H2.R1 of step oeis-a236968.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 1002 ≤ n ≤ 1501 (every n there has an explicit witness, proof file ready); H2 is the tail n > 1501.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a236968_R1_H2_R1

open OMA.R_oeis_a236968_R1

/-- Finite range of oeis-a236968.R1.H2: `n ≤ 1501`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 1001 < n → n ≤ 1501 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

/-- Open tail of oeis-a236968.R1.H2: `n > 1501`. -/
def H2 : Prop := ∀ n : ℕ, 1501 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 1501
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a236968_R1_H2_R1
