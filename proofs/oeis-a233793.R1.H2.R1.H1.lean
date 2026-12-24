import OMAReductions.R_oeis_a233793_R1_H2_R1

-- Step oeis-a233793.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a233793.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

theorem OMA.solution : OMA.R_oeis_a233793_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a233793_R1_H2_R1.H1_holds
