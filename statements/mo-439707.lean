import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Joint continuity of parametrized transition densities
Source: https://mathoverflow.net/questions/439707

Answer to the request for additional sufficient assumptions, at fixed t > 0.
A packages (θ,x) and Y is the target space. Assume continuity of transition
probabilities of fixed open balls, and local equicontinuity in the target
variable, uniform for parameters near each given parameter. The former
follows, for example, from weak continuity of the laws with Lebesgue
densities in Euclidean space (ball boundaries are null). A local bound
on the target gradients suffices for the latter. Neither input asks for
continuity in the parameters of point evaluations of the density.

The argument works by comparison with fixed ball averages. It does not
assert that the pointwise Hörmander hypothesis alone yields uniform bounds.
-/

open MeasureTheory Metric

namespace OMA.S_mo_439707

theorem main : ∀ {A Y : Type} [MetricSpace A] [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] (p : A → Y → ℝ),
    (∀ a, Integrable (p a) μ) →
    (∀ (y : Y) (r : ℝ), 0 < r → Continuous (fun a => ∫ z in ball y r, p a z ∂μ)) →
    (∀ a y, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ b, dist b a < r → ∀ z, dist z y < r → |p b z - p b y| < ε) →
    Continuous (fun q : A × Y => p q.1 q.2) := by
  sorry

end OMA.S_mo_439707
