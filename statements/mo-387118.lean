import Mathlib

/-!
Source: https://mathoverflow.net/questions/387118

Answer to the main question. Use a local graph of the embedded manifold
over the tangent plane at the base point, in orthonormal coordinates.
The graph is parametrized by `chart`, and `projection` is the tangent
projection in those coordinates. The normalization at zero makes the
Hessian of the height function in direction ν the scalar second
fundamental form. Its quadratic form has bounds a‖u‖² and b‖u‖²,
the Rayleigh quotient formulation of the principal curvature bounds.

Normality is orthogonality to velocities of curves in the manifold.
The bound is pointwise for every unit perturbation and therefore
applies to any probability law supported on the unit sphere.
-/

namespace OMA.S_mo_387118

open Filter MeasureTheory
open scoped Topology ENNReal

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure LocalGraph (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  manifold : Set H
  chart : E → H
  projection : H →L[ℝ] E
  smooth : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ 2 chart x
  chart_mem : ∀ᶠ x in 𝓝 (0 : E), chart x ∈ manifold
  project_chart : ∀ᶠ x in 𝓝 (0 : E), projection (chart x - chart 0) = x
  graph_at : ∀ᶠ q in 𝓝 (chart 0),
    q ∈ manifold → chart (projection (q - chart 0)) = q
  tangent_norm : ∀ u, ‖fderiv ℝ chart 0 u‖ = ‖u‖

def IsNormalAt (M : Set H) (q w : H) : Prop :=
  ∀ (curve : ℝ → H) (velocity : ℝ →L[ℝ] H),
    curve 0 = q → (∀ᶠ t in 𝓝 (0 : ℝ), curve t ∈ M) →
    HasFDerivAt curve velocity 0 → (innerSL ℝ w) (velocity 1) = 0

noncomputable def normalCovector (chart : E → H) (w : H) (x : E) : E →L[ℝ] ℝ :=
  (innerSL ℝ w).comp (fderiv ℝ chart x)

noncomputable def normalMap (chart : E → H) (z : E × H) :
    (E →L[ℝ] ℝ) × H :=
  (normalCovector chart z.2 z.1, z.2)

noncomputable def secondFundamentalForm (chart : E → H) (w : H) :
    E →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (normalCovector chart w) 0

def IsClosest (M : Set H) (p w q : H) : Prop :=
  q ∈ M ∧ IsNormalAt M q w ∧
    ∀ r ∈ M, IsNormalAt M r w → dist q p ≤ dist r p

theorem main : ∀ (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (C : LocalGraph E H) (ν : H) (a b : ℝ),
    IsCompact C.manifold → IsNormalAt C.manifold (C.chart 0) ν → 0 < a → a < b →
    (∀ u : E, a * ‖u‖ ^ 2 ≤ secondFundamentalForm C.chart ν u u ∧
      secondFundamentalForm C.chart ν u u ≤ b * ‖u‖ ^ 2) →
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ (μ : Measure H) [IsProbabilityMeasure μ] (closest : H → H),
      (∀ᵐ e ∂μ, ‖e‖ = 1 ∧
        IsClosest C.manifold (C.chart 0) (ν + δ • e) (closest e)) →
      (∫⁻ e, ENNReal.ofReal (dist (closest e) (C.chart 0)) ∂μ) ≤
        ENNReal.ofReal (2 * δ / a) := by
  sorry

end OMA.S_mo_387118
