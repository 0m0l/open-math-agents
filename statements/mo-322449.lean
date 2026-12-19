import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal

/-!
# Averaged transport derivatives for Gaussian mixtures

Source: https://mathoverflow.net/questions/322449

The target Gaussian label can be sampled conditional on the transported
point. Conditioning on one source component multiplies the unconditional
Gaussian-square exponential moment by at most the reciprocal of its
mixture weight. Gaussian integration by parts and the checked covariance
inequality give a dimension-free bound for each averaged Hessian.
-/

namespace OMA.S_mo_322449

theorem main :
    (∀ q : ℝ, q < 1/2 →
      (∫ z, exp (q*z^2)*gaussianPDFReal 0 1 z) = (√(1-2*q))⁻¹) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (G : Ω → ℝ) (q M : ℝ), 0 < q → 0 < M →
      Integrable (fun ω => (G ω)^2) μ →
      Integrable (fun ω => exp (q*(G ω)^2)) μ →
      (∫ ω, exp (q*(G ω)^2) ∂μ) ≤ M →
      (∫ ω, (G ω)^2 ∂μ) ≤ log M/q) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A C G : Ω → ℝ) (s D L : ℝ), 0 < s → 0 ≤ D →
      Integrable (fun ω => (A ω)^2) μ →
      Integrable (fun ω => (C ω)^2) μ →
      Integrable (fun ω => (G ω)^2) μ →
      Integrable (fun ω => A ω*C ω) μ →
      Integrable (fun ω => A ω*G ω) μ →
      (∫ ω, (A ω)^2 ∂μ) = s^2 →
      (∀ᵐ ω ∂μ, |C ω| ≤ D/2) →
      (∫ ω, (G ω)^2 ∂μ) ≤ L →
      |∫ ω, A ω*(C ω+s*G ω) ∂μ|/s^2 ≤ D/(2*s)+√L) := by
  sorry

end OMA.S_mo_322449
