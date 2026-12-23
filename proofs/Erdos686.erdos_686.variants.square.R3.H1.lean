import OMAReductions.R_Erdos686_erdos_686_variants_square_R3

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R3.H1 := by
  intro t
  refine ⟨4 * t^2 + 12 * t + 7, ?_, ?_⟩
  · nlinarith [Nat.zero_le t, Nat.zero_le (t^2)]
  · ring
