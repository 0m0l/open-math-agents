import OMAReductions.R_oeis_a006521_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H1_R1.H3 := by
  intro p he hp hpprime
  exfalso
  have h := (Nat.Prime.even_iff hpprime).mp he
  omega
