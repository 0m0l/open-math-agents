import OMAReductions.R_oeis_a230223_R1_H2_R1

-- Step oeis-a230223.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230223.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 35 < n → Even n →     ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem OMA.solution : OMA.R_oeis_a230223_R1_H2_R1.H1 :=
  OMA.R_oeis_a230223_R1_H2_R1.H1_holds
