import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1

-- Step Erdos456.erdos_456.parts.iii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.iii.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬ p ∣ (a * (2 * a + 1) * (8 * a + 1))

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1.admissible
