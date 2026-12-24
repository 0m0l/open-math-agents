import OMAReductions.R_oeis_a076825_R1_H1_R1

-- Step oeis-a076825.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a076825.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ b : ℕ, b ≤ 5 → ∃ j > b, j ≤ 2 ^ (u (2 ^ j - 2) % j)

theorem OMA.solution : OMA.R_oeis_a076825_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a076825_R1_H1_R1.H1_holds

