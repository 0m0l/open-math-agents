import Mathlib

namespace OMA.S_mo_462221
open MeasureTheory Real

noncomputable def meanEnergy {M E : Type} [MeasurableSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure M)
    (U : E →ₗ[ℝ] (M → ℝ)) (k l : ℝ) (x : E) :=
  ‖x‖ ^ 2 / 2 - l / k * log (∫ p, exp (k * U x p) ∂μ)

noncomputable def passLevel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (S : Submodule ℝ E) (v : E) :=
  sInf {b : ℝ | ∃ γ : Path (0 : E) v, (∀ t, γ t ∈ S) ∧ b = sSup (Set.range (fun t => F (γ t)))}

open Filter Topology

/-- Normalized volume, k = 2m. U realizes the mean-zero energy space as functions.
The spectral inequality is the Poincare input. S can be the smooth subspace or the full space.
The last assertion uses only convergence at the minimax level. -/
theorem main : ∀ {M E : Type} [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (U : E →ₗ[ℝ] (M → ℝ)) (k l L : ℝ) (hk : 0 < k)
    (hl : 0 < l) (gap : k * l < L)
    (hi : ∀ x, Integrable (U x) μ)
    (hz : ∀ x, (∫ p, U x p ∂μ) = 0)
    (hs : ∀ x, Integrable (fun p => U x p ^ 2) μ)
    (hp : ∀ x, L * (∫ p, U x p ^ 2 ∂μ) ≤ ‖x‖ ^ 2)
    (he : ∀ x, Integrable (fun p => exp (k * U x p)) μ)
    (S : Submodule ℝ E) (v : E) (hv : v ∈ S) (hn : 1 ≤ ‖v‖),
    let F := meanEnergy μ U k l
    ContDiff ℝ 1 F → F v < 0 →
    F 0 = 0 ∧ ∃ r a : ℝ, 0 < r ∧ 0 < a ∧
      (∀ x, ‖x‖ = r → a ≤ F x) ∧ r < ‖v‖ ∧ F v ≤ 0 ∧
      a ≤ passLevel F S v ∧
      (∀ (w : ℕ → E) (u : E), Tendsto w atTop (𝓝 u) →
        Tendsto (F ∘ w) atTop (𝓝 (passLevel F S v)) →
        Tendsto (fderiv ℝ F ∘ w) atTop (𝓝 0) →
        u ≠ 0 ∧ F u = passLevel F S v ∧ fderiv ℝ F u = 0) := by sorry

end OMA.S_mo_462221
