import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1

-- @vantawhiteout observed in the parent reduction that the m = 2 premise is contradictory.
theorem OMA.solution :
    OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1.H1 := by
  intro m n hm _ h
  subst m
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  norm_num at h
  linarith
