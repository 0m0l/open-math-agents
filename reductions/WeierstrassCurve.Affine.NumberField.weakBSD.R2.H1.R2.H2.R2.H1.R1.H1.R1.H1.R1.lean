import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ (N : ℕ),
    Even N →
    let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    0 < N → ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),
      (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧
      ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),
        (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →
        ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n

def H2 : Prop := ∀ (N : ℕ),
    ¬ Even N →
    let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    0 < N → ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),
      (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧
      ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),
        (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →
        ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 N
  by_cases hN : Even N
  · exact h1 N hN
  · exact h2 N hN

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1
