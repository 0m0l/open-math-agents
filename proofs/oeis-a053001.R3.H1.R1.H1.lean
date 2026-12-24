import OMAReductions.R_oeis_a053001_R3_H1_R1

-- Step oeis-a053001.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a053001.R3.H1.R1
-- H1 := ∀ N : ℕ, 1 ≤ N → N ≤ 160 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem OMA.solution : OMA.R_oeis_a053001_R3_H1_R1.H1 :=
  OMA.R_oeis_a053001_R3_H1_R1.H1_holds
