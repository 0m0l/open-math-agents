import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
    (A.j = 0 ∨ A.j = 1728) →
    ∃ N : ℕ, 0 < N ∧ ∀ B : ℕ, ∃ m : ℕ, B < m ∧
      ∃ (g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
        (c : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) ∧
      ∀ n ≤ B, (m : ℤ) ∣ A.LFunction (n + 1) - c n

def H2 : Prop := ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
    A.j ≠ 0 → A.j ≠ 1728 →
    ∃ N : ℕ, 0 < N ∧ ∀ B : ℕ, ∃ m : ℕ, B < m ∧
      ∃ (g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
        (c : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) ∧
      ∀ n ≤ B, (m : ℤ) ∣ A.LFunction (n + 1) - c n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 A _
  by_cases hj0 : A.j = 0
  · exact h1 A (Or.inl hj0)
  · by_cases hj1728 : A.j = 1728
    · exact h1 A (Or.inr hj1728)
    · exact h2 A hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H2_R1
