import Mathlib

/-! Source: https://mathoverflow.net/questions/451877 -/

namespace OMA.S_mo_451877

open MeasureTheory Filter Set Topology

noncomputable def marginal {A E : Type*} [MeasurableSpace A]
    (μ : Measure A) (p : E → A → ℝ) (x : E) : ℝ := ∫ a, p x a ∂μ

noncomputable def posterior {A E : Type*} [MeasurableSpace A]
    (μ : Measure A) (p : E → A → ℝ) (x : E) : Measure A :=
  (ENNReal.ofReal (marginal μ p x))⁻¹ • μ.withDensity (fun a => ENNReal.ofReal (p x a))

/-- Under dominated differentiation, the marginal log-density derivative equals the posterior expectation of the conditional log-density derivative. -/
theorem main : ∀ {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure A) (p : E → A → ℝ) (p' : E → A → E →L[ℝ] ℝ)
  (x : E) (s : Set E) (bound : A → ℝ), s ∈ 𝓝 x →
  (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (p y) μ) → Integrable (p x) μ →
  AEStronglyMeasurable (p' x) μ → Integrable bound μ →
  (∀ᵐ a ∂μ, ∀ y ∈ s, ‖p' y a‖ ≤ bound a) →
  (∀ᵐ a ∂μ, ∀ y ∈ s, HasFDerivAt (fun z => p z a) (p' y a) y) →
  (∀ᵐ a ∂μ, 0 < p x a) → 0 < marginal μ p x →
  fderiv ℝ (fun y => Real.log (marginal μ p y)) x =
    ∫ a, fderiv ℝ (fun y => Real.log (p y a)) x ∂posterior μ p x := by sorry

end OMA.S_mo_451877
