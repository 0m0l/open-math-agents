import OMAReductions.R_mo_354786_R1
import Mathlib

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_mo_354786_R1.H1 := by
  exact ⟨1009, by norm_num, by norm_num⟩
