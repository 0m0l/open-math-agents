import OMAReductions.R_oeis_a098700_R1_H2_R1

-- Step oeis-a098700.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a098700.R1.H2.R1
-- H1 := ∀ k : ℕ, 12 < k → k ≤ 162 → Even k →     ∃ x : ℕ, arithDeriv x = k

theorem OMA.solution : OMA.R_oeis_a098700_R1_H2_R1.H1 :=
  OMA.R_oeis_a098700_R1_H2_R1.H1_holds
