import OMAReductions.R_oeis_a077028_R1

-- Reduction oeis-a077028.R1.H2.R1 of step oeis-a077028.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 1000 ≤ n ≤ 1499 (every n there has an explicit witness, proof file ready); H2 is the tail n > 1499.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a077028_R1_H2_R1

open OMA.R_oeis_a077028_R1

/-- Finite range of oeis-a077028.R1.H2: `n ≤ 1499`. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → 999 < n → n ≤ 1499 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

/-- Open tail of oeis-a077028.R1.H2: `n > 1499`. -/
def H2 : Prop := ∀ n : ℕ, 1499 < n → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a077028_R1.H2 := by
  intro h1 h2 n a0 a1 a2 a3 a4 a5
  by_cases h : n ≤ 1499
  · exact h1 n a0 a1 a2 a3 a4 a5 h
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a077028_R1_H2_R1
