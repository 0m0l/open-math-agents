import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1

-- Step oeis-a232109.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a232109.R1.H2.R1.H3.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 1000 < 3 * m + 2 → m ≤ 482 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem OMA.solution : OMA.R_oeis_a232109_R1_H2_R1_H3_R1.H1 :=
  OMA.R_oeis_a232109_R1_H2_R1_H3_R1.H1_holds

