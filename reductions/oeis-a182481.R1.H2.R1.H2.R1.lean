import OMAReductions.R_oeis_a182481_R1_H2_R1

-- Reduction oeis-a182481.R1.H2.R1.H2.R1 of step oeis-a182481.R1.H2.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 2501 ≤ n ≤ 3000 (every n there has an explicit witness, proof file ready); H2 is the tail n > 3000.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1

open OMA.R_oeis_a182481_R1_H2_R1

/-- Finite range of oeis-a182481.R1.H2.R1.H2: `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 2500 < n → n ≤ 3000 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

/-- Open tail of oeis-a182481.R1.H2.R1.H2: `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 3000
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1
