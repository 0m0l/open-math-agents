import OMAReductions.R_oeis_a033919_R1_H1_R2_H1_R1

-- Step oeis-a033919.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a033919.R1.H1.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, k % 4 = 1 → k ≤ 400 → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem OMA.solution : OMA.R_oeis_a033919_R1_H1_R2_H1_R1.H1 :=
  OMA.R_oeis_a033919_R1_H1_R2_H1_R1.H1_holds

