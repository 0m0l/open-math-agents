import OMAReductions.R_mo_315708_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_315708_R1.H1 := by
  intro A B C hC hA hB hg
  letI : FiniteDimensional ℚ C := hC
  have hN : 0 < Module.finrank ℚ C := Module.finrank_pos
  have hl : Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) ∣
      Module.finrank ℚ C :=
    Nat.lcm_dvd (IntermediateField.finrank_dvd_of_le_right hA)
      (IntermediateField.finrank_dvd_of_le_right hB)
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul hg (Nat.le_of_dvd hN hl)
