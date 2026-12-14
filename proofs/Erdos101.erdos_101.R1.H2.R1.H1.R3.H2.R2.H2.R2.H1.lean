import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R2
-- Step Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R2.H2.R2
-- Credit: @uchiha-asha
-- The double counting reuses the merged lemma pair_bound of reduction Erdos101.erdos_101.R1 (credit: ubuwaits).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2_H2_R2.H1 := fun S A hA => R_Erdos101_erdos_101_R1.pair_bound hA
