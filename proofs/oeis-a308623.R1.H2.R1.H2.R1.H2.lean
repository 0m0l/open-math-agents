import OMAReductions.R_oeis_a308623_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a308623_R1_H2_R1_H2_R1.H2 := by
  intro n c d hle hprime
  obtain ⟨a, b, hab⟩ := OMA.A308623.prime_triangular hprime
  exact ⟨a, b, by omega⟩
