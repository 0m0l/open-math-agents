import OMAReductions.R_mo_501693_R1

-- Step mo-501693.R1.H4: U = (1,-1,1,-1,1,-1,1,-1) has no zero atoms, V = (2,-2,0,0,0,0,0,0) has six;
-- both have sum 0 and sum of squares 8.

theorem OMA.solution : OMA.R_mo_501693_R1.H4 := by
  unfold OMA.R_mo_501693_R1.H4 OMA.S_mo_501693.WithoutGaussianAssumption
  refine ⟨![1, -1, 1, -1, 1, -1, 1, -1], ![2, -2, 0, 0, 0, 0, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
