import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

/-!
# Antipodal / two-point coloring equivalence for Erdős problem 835 (Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1.H2)

Proves `OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H2` by applying
the already proved parent reduction bridge `two_point_iff` (`bridge_from_parent`).

Source: https://www.erdosproblems.com/835
-/

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.bridge_from_parent
