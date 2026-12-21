import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1.H2 := by
  intro F P Q hF hFdeg hP hQ hPdeg hQdeg hPF hQF
  refine ⟨le_trans (totalDegree_le_of_dvd_of_isDomain hPF hF) hFdeg, ?_⟩
  obtain ⟨A, rfl⟩ := hPF
  have hPA0 : P ≠ 0 := fun h => hF (by simp [h])
  have hA0 : A ≠ 0 := fun h => hF (by simp [h])
  have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ
  rcases hQprime.dvd_or_dvd hQF with hQP | hQA
  · exact hQ.associated_of_dvd hP hQP
  · obtain ⟨B, rfl⟩ := hQA
    have hQ0 : Q ≠ 0 := fun h => hA0 (by simp [h])
    have hB0 : B ≠ 0 := fun h => hA0 (by simp [h])
    have hdeg : (P * (Q * B)).totalDegree = P.totalDegree + Q.totalDegree + B.totalDegree := by
      rw [totalDegree_mul_of_isDomain hPA0 hA0, totalDegree_mul_of_isDomain hQ0 hB0, add_assoc]
    omega
