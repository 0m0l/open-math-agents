import OMAReductions.R_oeis_a354532_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H1 := by
  intro k h1 h2 h3 _
  rw [Nat.odd_iff] at h1
  omega
