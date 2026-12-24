import OMAReductions.R_oeis_a002145_R1_H2_R1_H4_R1_H1_R1

/-!
Proof of `oeis-a002145.R1.H2.R1.H4.R1.H1.R1.H2`:
Vacuously true since `n % 24 = 18` implies `n % 3 = 0`, contradicting `n % 3 = 1`.
-/

theorem OMA.solution : OMA.R_oeis_a002145_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro n hmod3 _ _ hmod24
  omega
