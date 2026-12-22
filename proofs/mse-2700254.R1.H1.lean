import OMAReductions.R_mse_2700254_R1
import Mathlib

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_mse_2700254_R1.H1 := by
  exact ⟨1001, by norm_num, ⟨by norm_num, by norm_num⟩⟩
