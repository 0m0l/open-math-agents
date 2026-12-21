import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1.H3 := by
  rintro F G _ hF hG hF2 hG2 hC0 hC3 ⟨Q, rfl⟩ hGC
  have hF0 : F ≠ 0 := left_ne_zero_of_mul hC0
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hC0
  have hdeg : (F * Q).totalDegree = F.totalDegree + Q.totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hF0 hQ0
  have hQ1 : Q.totalDegree ≤ 1 := by omega
  have hGprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG
  rcases hGprime.dvd_or_dvd hGC with hGF | hGQ
  · rcases hGF with ⟨u, rfl⟩
    rcases hF.isUnit_or_isUnit rfl with hGu | hu
    · exact (hG.not_isUnit hGu).elim
    · exact ⟨hu.unit, rfl⟩
  · have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hGQ hQ0
    omega
