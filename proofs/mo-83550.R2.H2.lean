import OMAReductions.R_mo_83550_R2

theorem OMA.solution : OMA.R_mo_83550_R2.H2 := fun x => by
  have p := Real.pi_pos
  have e : Real.pi * x - (round x : ℤ) * Real.pi = Real.pi * (x - round x) := by ring
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * x - (round x : ℤ) * Real.pi) (by
    rw [e, abs_mul, abs_of_pos p]; nlinarith [abs_sub_round x])
  rw [Real.sin_sub_int_mul_pi, e, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos p] at h
  convert h using 1; field_simp
