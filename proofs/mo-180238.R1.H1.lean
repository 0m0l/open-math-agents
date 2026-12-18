import OMAReductions.R_mo_180238_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_180238_R1.H1 := by
  intro R _ _ _ M _ _ _ _
  exact Module.supportDim_le_ringKrullDim R M
