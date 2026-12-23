import OMAReductions.R_mse_3230707_R1
import Mathlib

open OMA.S_mse_3230707

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mse_3230707_R1.H1 := by
  intro p _ _
  constructor <;> omega
