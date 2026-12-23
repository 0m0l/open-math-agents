import Mathlib

/-!
# The Gaussian analytic series of the nonnegative Fourier modes

Source: https://mathoverflow.net/questions/138619
At radius r<1 put z=r exp(2πit), so the m-th mode has radial factor r^m.
The two covariance kernels distinguish independent real Gaussian
coefficients from rotation-invariant complex Gaussian coefficients.
-/
namespace OMA.S_mo_138619

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

noncomputable def series {Ω : Type*} (a : ℕ → Ω → ℝ) (z : ℂ) (ω : Ω) : ℂ :=
  ∑' m : ℕ, (a m ω : ℂ) * z ^ m

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a : ℕ → Ω → ℝ),
      (∀ m, Measurable (a m)) →
      (∀ m, Measure.map (a m) μ = gaussianReal 0 1) →
      iIndepFun a μ →
      (∀ᵐ ω ∂μ, ∀ z : ℂ, ‖z‖ < 1 → Summable (fun m : ℕ => (a m ω : ℂ) * z ^ m)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → MemLp (series a z) 2 μ ∧ (∫ ω, series a z ω ∂μ) = 0) ∧
      ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        (∫ ω, series a z ω * conj (series a w ω) ∂μ) = (1 - z * conj w)⁻¹ ∧
        (∫ ω, series a z ω * series a w ω ∂μ) = (1 - z * w)⁻¹ := by
  sorry

end OMA.S_mo_138619
