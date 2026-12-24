import Mathlib

/-!
# Weighted convolution estimate at an L¹ blow-up point

Marco Inversi, *Fine dissipative properties of Euler solutions with measure
first derivatives*, equation (3.14) in the proof of Proposition 3.3.
https://arxiv.org/abs/2510.10704

The error between the mollified value and the kernel average of the blow-up
profile is bounded by a weighted L¹ error on the unit ball. The left side
uses the volume-normalized rescaling of the convolution kernel.
-/

open Filter MeasureTheory Metric Topology

namespace OMA.S_arxiv_2510_10704

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def mollified {d : ℕ} (u ρ : Space d → ℝ) (ℓ : ℝ)
    (x₀ : Space d) : ℝ :=
  ∫ z, (ℓ ^ d)⁻¹ * (u (x₀ - z) * ρ (ℓ⁻¹ • z))

theorem main : ∀ (d : ℕ) (u v ρ : Space d → ℝ) (x₀ : Space d),
    Integrable u → IntegrableOn v (ball 0 1) →
    Tendsto (fun ℓ : ℝ => ∫ z in ball 0 1, |u (x₀ + ℓ • z) - v z|) (𝓝[>] 0) (𝓝 0) →
    ContDiff ℝ ⊤ ρ → tsupport ρ ⊆ ball 0 1 → Function.Even ρ →
    (∫ z in ball 0 1, ρ z) = 1 →
    ∀ (ℓ : ℝ), 0 < ℓ →
    |mollified u ρ ℓ x₀ - ∫ z in ball 0 1, ρ z * v z| ≤
      ∫ z in ball 0 1, |u (x₀ - ℓ • z) - v z| * |ρ z| := by
  sorry

end OMA.S_arxiv_2510_10704
