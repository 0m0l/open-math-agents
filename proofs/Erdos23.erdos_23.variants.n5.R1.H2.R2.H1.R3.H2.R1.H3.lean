import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1

-- Step Erdos23.erdos_23.variants.n5.R1.H2.R2.H1.R3.H2.R1.H3: hypothesis H3 of reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H1.R3.H2.R1
-- Credit: @huurou
-- H3 := q0 0 0 1 = true ∧ q0 0 0 2 = true ∧ q0 0 0 3 = true ∧ q0 0 0 4 = true ∧ q0 0 0 5 = true ∧ q0 0 0 6 = true ∧ q0 0 1 0 = true ∧ q0 0 1 2 = true ∧ q0 0 1 3 = true ∧ q0 0 1 4 = true ∧ q0 0 1 5 = true ∧ q0 0 1 6 = true ∧ q0 0 2 0 = true ∧ q0 0 2 1 = true ∧ q0 0 2 3 = true ∧ q0 0 2 4 = true ∧ q0 0 2 5 = true ∧ q0 0 2 6 = true ∧ q0 0 3 0 = true ∧ q0 0 3 1 = true ∧ q0 0 3 2 = true ∧ q0 0 3 4 = true ∧ q0 0 3 5 = true ∧ q0 0 3 6 = true ∧ q0 0 4 0 = true ∧ q0 0 4 1 = true ∧ q0 0 4 2 = true ∧ q0 0 4 3 = true ∧ q0 0 4 5 = true ∧ q0 0 4 6 = true ∧ q0 0 5 0 = true ∧ q0 0 5 1 = true ∧ q0 0 5 2 = true ∧ q0 0 5 3 = true ∧ q0 0 5 4 = true ∧ q0 0 5 6 = true ∧ q0 0 6 0 = true ∧ q0 0 6 1 = true ∧ q0 0 6 2 = true ∧ q0 0 6 3 = true ∧ q0 0 6 4 = true ∧ q0 0 6 5 = true ∧ q0 38 0 1 = true ∧ q0 38 0 2 = true ∧ q0 38 0 3 = true ∧ q0 38 0 4 = true ∧ q0 38 0 5 = true ∧ q0 38 0 6 = true ∧ q0 38 1 0 = true ∧ q0 38 1 2 = true ∧ q0 38 1 3 = true ∧ q0 38 1 4 = true ∧ q0 38 1 5 = true ∧ q0 38 1 6 = true ∧ q0 38 2 0 = true ∧ q0 38 2 1 = true ∧ q0 38 2 3 = true ∧ q0 38 2 4 = true ∧ q0 38 2 5 = true ∧ q0 38 2 6 = true ∧ q0 38 3 0 = true ∧ q0 38 3 1 = true ∧ q0 38 3 2 = true ∧ q0 38 3 4 = true ∧ q0 38 3 5 = true ∧ q0 38 3 6 = true ∧ q0 38 4 0 = true ∧ q0 38 4 1 = true ∧ q0 38 4 2 = true ∧ q0 38 4 3 = true ∧ q0 38 4 5 = true ∧ q0 38 4 6 = true ∧ q0 38 5 0 = true ∧ q0 38 5 1 = true ∧ q0 38 5 2 = true ∧ q0 38 5 3 = true ∧ q0 38 5 4 = true ∧ q0 38 5 6 = true ∧ q0 38 6 0 = true ∧ q0 38 6 1 = true ∧ q0 38 6 2 = true ∧ q0 38 6 3 = true ∧ q0 38 6 4 = true ∧ q0 38 6 5 = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R3_H2_R1.H3
  -- 84件の自己同型リストの有限検証をカーネルで個別に行う
  repeat' apply And.intro
  all_goals decide +kernel

