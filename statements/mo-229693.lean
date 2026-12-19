import Mathlib

/-!
Source: https://mathoverflow.net/questions/229693
Article: https://link.springer.com/chapter/10.1007/978-1-4614-5906-4_24, §2, (24.1)–(24.2).

The question asks how to define the improper Brownian integral in (24.1), and
why the article asserts that the short rate is not a semimartingale if
g′ ∉ L²((0, ∞)).

For a deterministic integrand f square integrable on (−∞, t), the Wiener
integral of f restricted to (−∞, t) is the mean-square limit of the integrals
over (a, t) as a → −∞. We take the Wiener integral on deterministic
integrands as a real linear isometry into L²(P). Endpoints have zero
Lebesgue measure.

Under the hypotheses printed in §2 the semimartingale implication is false.
For every such Wiener integral on a filtered probability space there exist a
deterministic square-integrable kernel g, differentiable on (0, ∞), a
nonnegative deterministic volatility σ, and a deterministic drift μ,
satisfying (24.2), such that g′ ∉ L²((0, ∞)) and the short rate in (24.1)
has a continuous martingale version. The volatility condition allows σ = 0.
-/

namespace OMA.S_mo_229693

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

/-- The deterministic integrand defining the short rate at time `t`. -/
noncomputable def rateIntegrand (g σ : ℝ → ℝ) (t : ℝ≥0) : ℝ → ℝ :=
  (Iio (t : ℝ)).indicator (fun s => g ((t : ℝ) - s) * σ s)

/-- The integrand on `(a,t)` when the original integrand is supported below `t`. -/
noncomputable def truncate (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  (Ioi a).indicator f

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P),
    (∀ (t : ℝ) (f : ℝ → ℝ) (hf : MemLp ((Iio t).indicator f) 2 volume),
      Tendsto (fun a : ℝ =>
        W ((hf.indicator measurableSet_Ioi).toLp (truncate ((Iio t).indicator f) a)))
        atBot (𝓝 (W (hf.toLp ((Iio t).indicator f))))) ∧
    (∃ (g σ : ℝ → ℝ) (μ : ℝ≥0 → ℝ) (r : ℝ≥0 → Ω → ℝ)
      (hr : ∀ t, MemLp (rateIntegrand g σ t) 2 volume),
      MemLp g 2 (volume.restrict (Ioi 0)) ∧
      DifferentiableOn ℝ g (Ioi 0) ∧
      (∀ s, 0 ≤ σ s) ∧
      ¬ MemLp (deriv g) 2 (volume.restrict (Ioi 0)) ∧
      (∀ t, r t =ᵐ[P] fun ω => (W ((hr t).toLp (rateIntegrand g σ t))) ω + μ t) ∧
      (∀ ω, Continuous (fun t => r t ω)) ∧ Martingale r ℱ P) := by
  sorry

end OMA.S_mo_229693
