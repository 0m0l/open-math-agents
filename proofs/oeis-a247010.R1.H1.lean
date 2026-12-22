import OMAReductions.R_oeis_a247010_R1
import Mathlib

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_oeis_a247010_R1.H1 := by
  exact ⟨1117, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩⟩
