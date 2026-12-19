import OMAReductions.R_oeis_a383131_R1

-- Reduction oeis-a383131.R1.H2.R1 of step oeis-a383131.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range -20000 ≤ x ≤ 20000 (every n there reaches the target within 341 steps, proof file ready); H2 is the tail |x| > 20000.
-- forge family factory ORB (forge/factories/gen_orbit.py split).

namespace OMA.R_oeis_a383131_R1_H2_R1

open OMA.R_oeis_a383131_R1
open OMA.S_oeis_a383131

/-- Finite range of oeis-a383131.R1.H2: -20000 ≤ x ≤ 20000. -/
def H1 : Prop := ∀ n : ℤ, n % 16 = 11 → -20000 ≤ n → n ≤ 20000 → ∃ k : ℕ, f^[k] n = 1

/-- Open tail of oeis-a383131.R1.H2: |x| > 20000. -/
def H2 : Prop := ∀ n : ℤ, n % 16 = 11 → n < -20000 ∨ 20000 < n → ∃ k : ℕ, f^[k] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1.H2 := by
  intro h1 h2 n a0
  by_cases h : -20000 ≤ n ∧ n ≤ 20000
  · exact h1 n a0 h.1 h.2
  · exact h2 n a0 (by omega)

end OMA.R_oeis_a383131_R1_H2_R1
