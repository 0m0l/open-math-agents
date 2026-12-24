import OMAStatements.S_mo_508409

namespace OMA.R_mo_508409_R1

open scoped unitInterval ENNReal NNReal
open OMA.S_mo_508409 (SurfaceMetric markedDist continuousPath lengthAtMost
  modelAngle lowerComparison isotopicToId)

-- Credit: @bigdegenenergy

private theorem lengthAtMost_mono {S : Type} [TopologicalSpace S] {k : ℝ}
    {p : I → SurfaceMetric S k} {A B : ℝ≥0} (hAB : A ≤ B)
    (hp : lengthAtMost p A) : lengthAtMost p B := by
  intro n u hu
  exact (hp n u hu).trans (ENNReal.coe_le_coe.mpr hAB)

/-- Positive homotheties at curvature bound zero need no length overhead. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] (g h : SurfaceMetric S 0)
    (c : ℝ), 0 < c → (∀ x y, h.metric.dist x y = c * g.metric.dist x y) →
      ∃ p : I → SurfaceMetric S 0, p 0 = g ∧ p 1 = h ∧
        continuousPath p ∧ lengthAtMost p (markedDist g h).toNNReal

/-- The uniform bound for the nonhomothetic pairs at curvature bound zero. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S],
    ∃ B : ℝ≥0 → ℝ≥0, ∀ g h : SurfaceMetric S 0, markedDist g h < ⊤ →
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ x y, h.metric.dist x y = c * g.metric.dist x y) →
      ∃ p : I → SurfaceMetric S 0, p 0 = g ∧ p 1 = h ∧
        continuousPath p ∧ lengthAtMost p (B (markedDist g h).toNNReal)

/-- The uniform path problem at a nonzero curvature bound. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (ℝ × ℝ) S] (k : ℝ), k ≠ 0 →
    ∃ B : ℝ≥0 → ℝ≥0, ∀ g h : SurfaceMetric S k, markedDist g h < ⊤ →
      ∃ p : I → SurfaceMetric S k, p 0 = g ∧ p 1 = h ∧
        continuousPath p ∧ lengthAtMost p (B (markedDist g h).toNNReal)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_508409.main := by
  intro hflat hother hcurved S _ _ _ _ _ _ k
  by_cases hk : k = 0
  · subst k
    obtain ⟨B, hB⟩ := hother S
    refine ⟨fun r => max r (B r), ?_⟩
    intro g h hfin
    by_cases hom : ∃ c : ℝ, 0 < c ∧ ∀ x y, h.metric.dist x y = c * g.metric.dist x y
    · obtain ⟨c, hc, hce⟩ := hom
      obtain ⟨p, hp0, hp1, hpc, hpL⟩ := hflat S g h c hc hce
      exact ⟨p, hp0, hp1, hpc, lengthAtMost_mono (le_max_left _ _) hpL⟩
    · obtain ⟨p, hp0, hp1, hpc, hpL⟩ := hB g h hfin hom
      exact ⟨p, hp0, hp1, hpc, lengthAtMost_mono (le_max_right _ _) hpL⟩
  · exact hcurved S k hk

end OMA.R_mo_508409_R1
