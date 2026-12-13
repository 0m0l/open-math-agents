import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Tactic

/-!
# Conservation of mass for fast diffusion on a closed manifold

Source: https://mathoverflow.net/questions/221293

The weak equation is tested with a product of a smooth function of time
and a smooth function on the compact boundaryless manifold. For the fast
diffusion equation the flux is the weak gradient of |u|^(m-1)u. The result
holds for each 0 < m < 1 by applying the theorem to that flux.
-/

open MeasureTheory Set intervalIntegral Filter
open scoped ENNReal Topology Manifold
noncomputable section
namespace OMA.S_mo_221293

section OnManifold

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  [MeasurableSpace X] [CompactSpace X]
variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) X]
variable (μ : Measure X) [IsFiniteMeasure μ]

def SpatialMass (f : Lp ℝ 2 μ) : ℝ := ∫ x, f x ∂μ

/-- Mass is preserved for each time in the original weak-solution interval.
The flux is the weak gradient of the fast diffusion nonlinearity in the
application. The formulation uses separable smooth test functions. -/
theorem main : ∀ (T : ℝ), 0 < T →
    ∀ (u : ℝ → Lp ℝ 2 μ) (u₀ : Lp ℝ 2 μ)
    (flux : ℝ → ∀ x : X, TangentSpace I x),
    ContinuousOn u (Ico 0 T) →
    (∀ (ψ : ℝ → ℝ) (χ : X → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ T = 0 →
      ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) χ →
      -(ψ 0 * (∫ x, u₀ x * χ x ∂μ)) +
        (∫ t in 0..T, ∫ x, -(deriv ψ t) * (u t x * χ x) +
          ψ t * (mvfderiv I χ x (flux t x)) ∂μ) = 0) →
    ∀ t ∈ Ico 0 T, SpatialMass μ (u t) = SpatialMass μ u₀ := by
  sorry

end OnManifold
end OMA.S_mo_221293
