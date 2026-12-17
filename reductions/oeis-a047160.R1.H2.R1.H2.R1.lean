import OMAReductions.R_oeis_a047160_R1_H2_R1

-- Reduction oeis-a047160.R1.H2.R1.H2.R1 of step oeis-a047160.R1.H2.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 3001 ≤ n ≤ 3500 (every n there has an explicit witness, proof file ready); H2 is the tail n > 3500.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1

open OMA.R_oeis_a047160_R1_H2_R1

/-- Finite range of oeis-a047160.R1.H2.R1.H2: `n ≤ 3500`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 1001 < n → 3000 < n → n ≤ 3500 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

/-- Open tail of oeis-a047160.R1.H2.R1.H2: `n > 3500`. -/
def H2 : Prop := ∀ n : ℕ, 3500 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1.H2 := by
  intro h1 h2 n a0 a1 a2
  by_cases h : n ≤ 3500
  · exact h1 n a0 a1 a2 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1
