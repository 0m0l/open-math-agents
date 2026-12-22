import Mathlib

namespace OMA.S_mo_393220

open MeasureTheory Filter Set
open scoped ENNReal

/-- The weighted Dirichlet energy of a square root is extended by relaxation.
Normalized squares converging a.e. to a probability density converge in L¹.
Testing every approximating sequence bounds entropy by the relaxed energy. -/
def weightedLSI {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (B : E → E ≃L[ℝ] E)
    (β : ℝ) : Prop :=
  ∀ h : E → ℝ, Measurable h → (∀ x, 0 ≤ h x) → Integrable h μ →
    (∫ x, h x ∂μ) = 1 →
    ∀ f : ℕ → E → ℝ, (∀ n, ContDiff ℝ 1 (f n)) → (∀ n, HasCompactSupport (f n)) →
    (∀ n, (∫ x, f n x ^ 2 ∂μ) = 1) →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x ^ 2) atTop (nhds (h x))) →
    (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (h x)) ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (2/β) *
        ∫⁻ x, ENNReal.ofReal (‖B x (gradient (f n) x)‖ ^ 2) ∂μ) atTop

/-- Use the metric at the first coordinate of a coupling. -/
noncomputable def cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (B : E → E ≃L[ℝ] E) (ρ μ : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : γ.map Prod.fst = ρ) (_ : γ.map Prod.snd = μ),
    ∫⁻ z, ENNReal.ofReal (‖(B z.1).symm (z.1-z.2)‖ ^ 2) ∂γ

/-- All finite-dimensional Euclidean spaces and all reference probability
    densities. Densities h relative to the reference measure describe every
    comparison of finite entropy. Infinite entropy gives the trivial bound. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)],
    ∀ (μ : Measure E), IsProbabilityMeasure μ → Measure.AbsolutelyContinuous μ volume →
    ∀ (B : E → E ≃L[ℝ] E), (∀ v : E, Measurable fun x => B x v) →
    (∀ x v w, inner ℝ (B x v) w = inner ℝ v (B x w)) →
    ∀ β : ℝ, 0 < β → weightedLSI μ B β →
    ∀ ρ : Measure E, IsProbabilityMeasure ρ → Measure.AbsolutelyContinuous ρ volume →
      ENNReal.ofReal (β/2) * cost B ρ μ ≤ InformationTheory.klDiv ρ μ := by sorry

end OMA.S_mo_393220
