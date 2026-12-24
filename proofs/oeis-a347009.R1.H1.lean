import OMAReductions.R_oeis_a347009_R1

-- Credit: @vavo
theorem OMA.solution : OMA.R_oeis_a347009_R1.H1 := by
  unfold OMA.R_oeis_a347009_R1.H1
  rw [deriv_riemannZeta_zero, Complex.div_ofNat_re, Complex.neg_re, Complex.log_re]
  simp [abs_of_pos Real.pi_pos]
  ring
