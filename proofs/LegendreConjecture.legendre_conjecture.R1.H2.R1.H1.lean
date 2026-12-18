import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H1 := by
  intro hcore n hn
  obtain ⟨d, hd1, hd2, _, hp⟩ := hcore n hn
  refine ⟨n ^ 2 + d, ⟨?_, ?_⟩, hp⟩
  · omega
  · nlinarith
