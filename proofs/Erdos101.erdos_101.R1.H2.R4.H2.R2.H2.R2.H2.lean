import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2.H2 := by
  intro A B C hA hB hC hAC hBC hAB
  obtain ⟨E, rfl⟩ := hBC
  have hAp : Prime A := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA
  rcases hAp.dvd_or_dvd hAC with h | h
  · exact absurd (hA.associated_of_dvd hB h) hAB
  · obtain ⟨D, rfl⟩ := h
    have hd : A * B ∣ B * (A * D) := ⟨D, by ring⟩
    have key := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hC
    rwa [MvPolynomial.totalDegree_mul_of_isDomain hA.ne_zero hB.ne_zero] at key
