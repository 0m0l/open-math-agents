import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

-- Step Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- H1 := 

theorem OMA.solution : OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1.H1 := by
  intro q h1 h2 hrec k hk0 hk16
  have h3 : q 3 = 2 := by simpa [h1, h2] using hrec 3 (by decide)
  have h4 : q 4 = 3 := by simpa [h1, h2, h3] using hrec 4 (by decide)
  have h5 : q 5 = 3 := by simpa [h1, h2, h3, h4] using hrec 5 (by decide)
  have h6 : q 6 = 4 := by simpa [h1, h2, h3, h4, h5] using hrec 6 (by decide)
  have h7 : q 7 = 5 := by simpa [h1, h2, h3, h4, h5, h6] using hrec 7 (by decide)
  have h8 : q 8 = 5 := by simpa [h1, h2, h3, h4, h5, h6, h7] using hrec 8 (by decide)
  have h9 : q 9 = 6 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8] using hrec 9 (by decide)
  have h10 : q 10 = 6 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9] using hrec 10 (by decide)
  have h11 : q 11 = 6 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] using hrec 11 (by decide)
  have h12 : q 12 = 8 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] using hrec 12 (by decide)
  have h13 : q 13 = 8 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] using hrec 13 (by decide)
  have h14 : q 14 = 8 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] using hrec 14 (by decide)
  have h15 : q 15 = 10 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] using hrec 15 (by decide)
  have h16 : q 16 = 9 := by simpa [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] using hrec 16 (by decide)
  interval_cases k <;> omega
