import OMAReductions.R_oeis_a246452_R1_H2_R1

-- Step oeis-a246452.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246452.R1.H2.R1
-- H1 := ∀ m : ℕ, 400 < m → m ≤ 550 → InA m → 1 < m →     ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

theorem OMA.solution : OMA.R_oeis_a246452_R1_H2_R1.H1 :=
  OMA.R_oeis_a246452_R1_H2_R1.H1_holds
