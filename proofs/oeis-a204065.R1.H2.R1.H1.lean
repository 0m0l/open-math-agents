import OMAReductions.R_oeis_a204065_R1_H2_R1

-- Step oeis-a204065.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a204065.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

theorem OMA.solution : OMA.R_oeis_a204065_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a204065_R1_H2_R1.H1_holds

