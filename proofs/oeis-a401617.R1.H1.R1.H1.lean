import OMAReductions.R_oeis_a401617_R1_H1_R1

-- Step oeis-a401617.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a401617.R1.H1.R1
-- H1 := ∀ N : ℕ, N ≤ 1000 → ∃ n > N, ¬ HasRun n 3

theorem OMA.solution : OMA.R_oeis_a401617_R1_H1_R1.H1 :=
  OMA.R_oeis_a401617_R1_H1_R1.H1_holds
