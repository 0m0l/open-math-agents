import Mathlib.Probability.BrownianMotion.Basic

/-!
Source https://mathoverflow.net/questions/491049

This is the two-point case of item 2 in the list of simpler continuous
problems. The thresholds at times 1/3 and 2/3 have a fixed sum A. We prove
that the unique maximizing pair is (A/2, A/2). The inequality holds for all
real thresholds and hence also for the nonnegative thresholds in the question.

For a standard Brownian bridge X, the covariance is min(s,t) - s*t.
The pair at times 1/3 and 2/3 is centered jointly Gaussian, with variances
2/9 and covariance 1/9. Thus its half-sum U and half-difference V are
independent centered Gaussians of variances 1/6 and 1/18 respectively.
The bridge samples are recovered as U + V and U - V.
-/

namespace OMA.S_mo_491049

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The bridge obtained from Brownian motion by subtracting the terminal linear term. -/
def bridge {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - (t : ℝ) * B 1 ω

/-- The probability of satisfying both thresholds at times 1/3 and 2/3. -/
noncomputable def bridgeProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  P {ω | bridge B (1 / 3) ω ≤ a ∧ bridge B (2 / 3) ω ≤ b}

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal B P → ∀ a b : ℝ,
      bridgeProbability P B a b ≤ bridgeProbability P B ((a + b) / 2) ((a + b) / 2) ∧
      (bridgeProbability P B a b = bridgeProbability P B ((a + b) / 2) ((a + b) / 2) ↔
        a = b) := by
  sorry

end OMA.S_mo_491049
