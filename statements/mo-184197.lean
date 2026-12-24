import Mathlib

/-!
# The ordinary fractional Brownian increment law at Hurst index zero

MathOverflow 184197, Numerical solution of SDEs with colored noise.
https://mathoverflow.net/questions/184197

The centered Gaussian increment law has variance |t - s| to the power 2H.
For distinct times at H = 0 this prescribes the same standard normal law
at every scale. Such a noise cannot be right-continuous even in probability
at any nonnegative time, which obstructs treating it as an ordinary
continuous driving process in the proposed SDE.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OMA.S_mo_184197

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (C : ℝ → Ω → ℝ),
      (∀ t, Measurable (C t)) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s ≠ t →
        P.map (fun ω => C t ω - C s ω) = gaussianReal 0 1) →
      ∀ t : ℝ, 0 ≤ t → ¬ TendstoInMeasure P C (𝓝[Ioi t] t) (C t) := by
  sorry

end OMA.S_mo_184197
