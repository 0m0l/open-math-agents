import OMAReductions.R_oeis_a060324_R2_H2_R1_H4_R1

-- Step oeis-a060324.R2.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a060324.R2.H2.R1.H4.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 11000 < n → n ≤ 11300 → Odd n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1_H4_R1.H1 :=
  OMA.R_oeis_a060324_R2_H2_R1_H4_R1.H1_holds
