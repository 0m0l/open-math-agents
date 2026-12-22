import OMAReductions.R_oeis_a103274_R1_H2_R1

-- Step oeis-a103274.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a103274.R1.H2.R1
-- Credit: @amsator
-- H1 := ∀ p : ℕ, 400 < p → p ≤ 550 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1.H1 :=
  OMA.R_oeis_a103274_R1_H2_R1.H1_holds
