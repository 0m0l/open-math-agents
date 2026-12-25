import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R1

open Filter Topology

-- Local regularity from modularity. The continuation may have an arbitrary
-- assigned value at the centre, so only compare on a punctured neighbourhood.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ L =ᶠ[𝓝[≠] (1 : ℂ)] F

-- A nonzero central derivative of degree k bounds the number of
-- independent rational points by k.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    ∀ (L F : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
      AnalyticAt ℂ F 1 → L =ᶠ[𝓝[≠] (1 : ℂ)] F →
      ∀ k : ℕ, iteratedDeriv k F 1 ≠ 0 → Module.finrank ℤ E.Point ≤ k

-- Nonvanishing somewhere among the derivatives through the algebraic rank.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    ∀ (L F : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
      AnalyticAt ℂ F 1 → L =ᶠ[𝓝[≠] (1 : ℂ)] F →
      ∃ k : ℕ, k ≤ Module.finrank ℤ E.Point ∧ iteratedDeriv k F 1 ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H3 := by
  intro h1 h2 h3 E hE hfin L hL
  obtain ⟨F, hF, heq⟩ := h1 E L hL
  have bound := h2 E hfin L F hL hF heq
  obtain ⟨k, hk, hn⟩ := h3 E hfin L F hL hF heq
  have hkr := le_antisymm hk (bound k hn)
  subst k
  have hord : analyticOrderAt F 1 = Module.finrank ℤ E.Point := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).2
    exact ⟨fun i hi ↦ Classical.byContradiction fun h ↦ (not_le_of_gt hi) (bound i h), hn⟩
  rw [meromorphicOrderAt_congr heq, hF.meromorphicOrderAt_eq, hord, ENat.map_natCast]
  norm_cast

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R1
