import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1

-- Step oeis-a232109.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a232109.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 1000 < 3 * m → m ≤ 483 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem OMA.solution : OMA.R_oeis_a232109_R1_H2_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a232109_R1_H2_R1_H1_R1.H1_holds

