import OMAReductions.R_mo_481514_R1

-- Credit: @longvvy
-- The interval argument is due to @bigdegenenergy in the imported reduction.

/-- The diameter of the Wasserstein space of a compact interval is its length.
Every coupling has cost at most that length, and the two endpoint Dirac masses
attain it. A cost-preserving equivalence therefore preserves the length. -/
theorem OMA.solution : OMA.R_mo_481514_R1.H1 :=
  OMA.R_mo_481514_R1.interval_special_case
