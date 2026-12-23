import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R3

-- Credit: @vavo

open Filter

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R3.H2 := by
  have h : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendsto_atTop_mono _ h
  intro n
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using log_add_one_le_harmonic n
