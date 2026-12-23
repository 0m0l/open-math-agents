import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1

/-! Forward direction of Cauchy condensation for nonnegative antitone sequences. -/

-- Credit: @longvvy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1.H3 := by
  intro f hnn hant hsum
  have h := (summable_condensed_iff_of_nonneg hnn (fun _ _ _ hle => hant hle)).mpr hsum
  exact h.congr (fun j => by norm_cast)
