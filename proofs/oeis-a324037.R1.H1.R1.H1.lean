import OMAReductions.R_oeis_a324037_R1_H1_R1

-- Step oeis-a324037.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a324037.R1.H1.R1
-- H1 := ∀ n : ℕ, n ≤ 29 → ∃ k, fs^[k] (1 + 2 * n) = 1

theorem OMA.solution : OMA.R_oeis_a324037_R1_H1_R1.H1 :=
  OMA.R_oeis_a324037_R1_H1_R1.H1_holds
