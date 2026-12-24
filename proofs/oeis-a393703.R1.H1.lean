import OMAReductions.R_oeis_a393703_R1
import Mathlib

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_oeis_a393703_R1.H1 := by
  exact ⟨1004, by norm_num, by norm_num⟩
