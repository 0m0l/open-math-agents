import OMAReductions.R_oeis_a085053_R1

-- Reduction oeis-a085053.R1.H2.R1 of step oeis-a085053.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 1001 ≤ n ≤ 1500 (every n there has an explicit witness, proof file ready); H2 is the tail n > 1500.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a085053_R1_H2_R1

open OMA.R_oeis_a085053_R1

/-- Finite range of oeis-a085053.R1.H2: `n ≤ 1500`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1000 < n → n ≤ 1500 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

/-- Open tail of oeis-a085053.R1.H2: `n > 1500`. -/
def H2 : Prop := ∀ n : ℕ, 1500 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 1500
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a085053_R1_H2_R1
