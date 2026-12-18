import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1
-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H1.R1
-- Credit: @dogaozden
namespace ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1_H1
open EuclideanGeometry 
open scoped BigOperators Classical
theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1.H1
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
end ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1_H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R1_H1.leaf