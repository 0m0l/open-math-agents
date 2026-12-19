import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → (A = 0 ∨ B = 0) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2.H2 := by
  intro h1 h2 A B hΔ
  by_cases hA : A = 0
  · exact h1 A B hΔ (Or.inl hA)
  · by_cases hB : B = 0
    · exact h1 A B hΔ (Or.inr hB)
    · exact h2 A B hΔ hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1
