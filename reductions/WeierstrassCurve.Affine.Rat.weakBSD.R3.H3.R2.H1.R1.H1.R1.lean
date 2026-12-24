import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H1
-- Credit: @CrimsonSithria

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H1_R1

-- Analytic rank one bounds the Mordell-Weil rank above.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
  Module.finrank ℤ E.Point ≤ 1

-- Analytic rank one forces positive Mordell-Weil rank.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
  1 ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H1 := by
  intro hupper hlower E _ L hL horder
  exact le_antisymm (hupper E L hL horder) (hlower E L hL horder)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H1_R1
