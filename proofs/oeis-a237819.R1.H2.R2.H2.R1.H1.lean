import OMAReductions.R_oeis_a237819_R1_H2_R2_H2_R1

-- Step oeis-a237819.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a237819.R1.H2.R2.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ U : ℕ, 65536 ≤ U → U ≤ 65685 → ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R2_H2_R1.H1 :=
  OMA.R_oeis_a237819_R1_H2_R2_H2_R1.H1_holds
