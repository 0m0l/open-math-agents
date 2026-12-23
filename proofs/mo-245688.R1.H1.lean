import OMAReductions.R_mo_245688_R1

/-- Doubling on the cubic gives both the first ordinate and its prescribed multiple. -/
theorem OMA.solution : OMA.R_mo_245688_R1.H1 := by
  intro r x y hcurve hd
  constructor
  · refine ⟨(x ^ 2 - 2*x + r ^ 2) / (x ^ 2 - r ^ 2), ?_⟩
    field_simp
    nlinarith only [hcurve]
  · refine ⟨(x ^ 2 - 2*r ^ 2*x + r ^ 2) / (x ^ 2 - r ^ 2), ?_⟩
    field_simp
    nlinarith only [congrArg (fun s : ℚ => r^2*s) hcurve]
