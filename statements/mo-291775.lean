import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Recovering the initial state from positive-time shifts
Source: https://mathoverflow.net/questions/291775

On continuous path space with the compact-open metric use the shifts by
1/(n+1) for θ n, and evaluation at zero for e. The prescribed transition
kernel mixture gives the entire shifted law. Its e-marginal is the
positive-time heat kernel, whose bounded continuous tests tend to their
value at x by the initial condition for the reflecting heat semigroup.

We prove uniqueness of a probability law realizing these prescriptions,
and calculate the probability of starting at x. This is the uniqueness
question, separate from existence of a continuous realization. The
abstract metric formulation uses exactly the small-shift convergence of
paths and even allows exceptional paths of measure zero.
-/

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace OMA.S_mo_291775

theorem main : ∀ {Ω E : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] (Q R : Measure Ω)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (θ : ℕ → Ω → Ω)
    (e : Ω → E) (x : E), Continuous e → (∀ n, Measurable (θ n)) →
    (∀ᵐ ω ∂Q, Tendsto (fun n => θ n ω) atTop (𝓝 ω)) →
    (∀ᵐ ω ∂R, Tendsto (fun n => θ n ω) atTop (𝓝 ω)) →
    (∀ n, Q.map (θ n) = R.map (θ n)) →
    (∀ g : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, g (e (θ n ω)) ∂Q) atTop (𝓝 (g x))) →
    Q = R ∧ Q {ω | e ω = x} = 1 := by
  sorry

end OMA.S_mo_291775
