import OMAReductions.R_oeis_a199920_R1

-- Reduction oeis-a199920.R1.H2.R1 of step oeis-a199920.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 7 ≤ n ≤ 506 (every n there has an explicit witness, proof file ready); H2 is the tail n > 506.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a199920_R1_H2_R1

open OMA.R_oeis_a199920_R1

/-- Finite range of oeis-a199920.R1.H2: `n ≤ 506`. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≠ 319 → n ≤ 506 → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧ p.Prime ∧ (p + 6).Prime ∧ (3 * k - 2 + n % 2).Prime ∧ (3 * k + 2 - n % 2).Prime

/-- Open tail of oeis-a199920.R1.H2: `n > 506`. -/
def H2 : Prop := ∀ n : ℕ, 506 < n → n ≠ 319 → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧ p.Prime ∧ (p + 6).Prime ∧ (3 * k - 2 + n % 2).Prime ∧ (3 * k + 2 - n % 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a199920_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 506
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) a1

end OMA.R_oeis_a199920_R1_H2_R1
