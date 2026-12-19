import OMAStatements.S_mo_295287

-- Credit: @bigdegenenergy

namespace OMA.R_mo_295287_R1

open Filter MeasureTheory
open OMA.S_mo_295287 (E logNormalMultiplier)
open scoped InnerProductSpace Topology

/-- Uniform finite-time normal contraction gives an interior orbit approaching the sphere.
This case needs neither an inverse map nor a boundary measure. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : E n → E n),
    let D : Set (E n) := Metric.closedBall 0 1
    let S : Set (E n) := Metric.sphere 0 1
    Set.MapsTo f D D → ContDiffOn ℝ 1 f D → Set.MapsTo f S S →
    (∃ m : ℕ, 0 < m ∧ ∀ p ∈ S,
      |⟪f^[m] p, fderivWithin ℝ (f^[m]) D p p⟫_ℝ| < 1) →
    ∃ x ∈ Metric.ball (0 : E n) 1,
      Tendsto (fun k : ℕ => ‖f^[k] x‖) atTop (𝓝 1)

/-- Nonuniform remainder: a boundary measure has negative normal exponent, but every
positive iterate has some boundary point where its normal multiplier is at least one. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f g : E n → E n),
    let D : Set (E n) := Metric.closedBall 0 1
    let S : Set (E n) := Metric.sphere 0 1
    Set.BijOn f D D → Set.LeftInvOn g f D →
    ContDiffOn ℝ 1 f D → ContDiffOn ℝ 1 g D → Set.MapsTo f S S →
    (∀ m : ℕ, 0 < m → ∃ p ∈ S,
      1 ≤ |⟪f^[m] p, fderivWithin ℝ (f^[m]) D p p⟫_ℝ|) →
    ∀ (μ : Measure (E n)) [IsProbabilityMeasure μ],
      (∀ᵐ p ∂μ, p ∈ S) → Ergodic f μ →
      (∫ p, logNormalMultiplier f p ∂μ) < 0 →
      ∃ x ∈ Metric.ball (0 : E n) 1,
        Tendsto (fun k : ℕ => ‖f^[k] x‖) atTop (𝓝 1)

private theorem no_interior_cluster {n : ℕ} {u : ℕ → E n}
    (h : Tendsto (fun k => ‖u k‖) atTop (𝓝 1))
    {y : E n} (hy : y ∈ Metric.ball 0 1) (hc : MapClusterPt y atTop u) : False := by
  obtain ⟨ψ, hψ, hu⟩ := hc.tendsto_subseq
  have he := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hu)
    (h.comp hψ.tendsto_atTop)
  have hlt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  exact hlt.ne he

theorem main : H1 → H2 → type_of% @OMA.S_mo_295287.main := by
  classical
  intro h1 h2 n hn f g D B S hf hg hfd hgd hs hi μ hμ hS he
  by_contra! hneg
  have ht : ∃ x ∈ B, Tendsto (fun k : ℕ => ‖f^[k] x‖) atTop (𝓝 1) := by
    by_cases hc : ∃ m : ℕ, 0 < m ∧ ∀ p ∈ S,
        |⟪f^[m] p, fderivWithin ℝ (f^[m]) D p p⟫_ℝ| < 1
    · exact h1 n hn f hf.mapsTo hfd hs hc
    · push Not at hc
      exact h2 n hn f g hf hg hfd hgd hs hc μ hS he hneg
  obtain ⟨x, hx, ht⟩ := ht
  obtain ⟨y, hy, hcl⟩ := hi x hx
  exact no_interior_cluster ht hy hcl

end OMA.R_mo_295287_R1
