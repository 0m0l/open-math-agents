import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    (E.j = 0 ∨ E.j = 1728) →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    E.j ≠ 0 → E.j ≠ 1728 →
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1.H3 := by
  intro h1 h2 E _ F hF hF1 hdF1
  by_cases hj0 : E.j = 0
  · exact h1 E F (Or.inl hj0) hF hF1 hdF1
  · by_cases hj1728 : E.j = 1728
    · exact h1 E F (Or.inr hj1728) hF hF1 hdF1
    · exact h2 E F hj0 hj1728 hF hF1 hdF1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H3_R1
