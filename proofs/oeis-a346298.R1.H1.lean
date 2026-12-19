import OMAReductions.R_oeis_a346298_R1

theorem OMA.solution : OMA.R_oeis_a346298_R1.H1 := by
  intro a ha i j heq
  have fresh (m n : ℕ) (hmn : m < n) : a m ≠ a n :=
    (ha n).1.1 m hmn
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (fresh i j hij heq).elim
  · exact hij
  · exact (fresh j i hji heq.symm).elim
