import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R2.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R2
-- Credit: @58trgrgy2s-oss

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H3 := by
  intro _ _
  refine ⟨100, 100, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  have h : Real.log 12 ≤ 12 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  nlinarith
