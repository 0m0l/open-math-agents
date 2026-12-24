import OMAReductions.R_oeis_a220455_R1

-- Reduction oeis-a220455.R1.H2.R1 of step oeis-a220455.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 1008 ≤ n ≤ 1507 (every n there has an explicit witness, proof file ready); H2 is the tail n > 1507.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a220455_R1_H2_R1

open OMA.R_oeis_a220455_R1

/-- Finite range of oeis-a220455.R1.H2: `n ≤ 1507`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → 1007 < n → n ≤ 1507 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

/-- Open tail of oeis-a220455.R1.H2: `n > 1507`. -/
def H2 : Prop := ∀ n : ℕ, 1507 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (3 * x - 2).Prime ∧ (3 * x + 2).Prime ∧ (2 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220455_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 1507
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a220455_R1_H2_R1
