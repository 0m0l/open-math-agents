import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R2

-- The bound only asks for some nonnegative real above the integral: take the larger of the
-- integral and zero.
theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro u₀ _
  exact ⟨_, le_max_right _ 0, le_max_left _ _⟩
