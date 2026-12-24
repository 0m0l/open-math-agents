import Mathlib

/-!
# Logarithmic Sobolev inequality on Wiener space

Source: https://mathoverflow.net/questions/392118

The question asks for the Malliavin energy of the square root of a stochastic
exponential under the Novikov condition. That condition alone need not put the
square root in the domain of the Malliavin gradient. We exhibit a drift that is
zero before time 1 and equals a bounded Borel function of the first Brownian
increment from time 1 to time 2. For this predictable step process the Itô
integral and quadratic clock are the elementary expressions below.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

namespace OMA.S_mo_392118

/-- Necessary Gaussian integration by parts for the Malliavin derivative in direction
h(t) = min(t,1). The direction shifts the first increment by 1 and the second by 0. -/
def HasFirstWeakDerivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (F : Ω → ℝ) : Prop :=
  ∃ G : Ω → ℝ, Integrable G P ∧
    ∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ContDiff ℝ ∞ v → HasCompactSupport v →
      (∫ w, G w * u (B 1 w) * v (B 2 w - B 1 w) ∂P) =
      ∫ w, F w * (B 1 w * u (B 1 w) - deriv u (B 1 w)) *
        v (B 2 w - B 1 w) ∂P


/-- The square root of the stochastic exponential at time 2 of the step drift
taking value zero on the first unit interval and `a (B 1 w)` on the second. -/
noncomputable def stochasticRoot {Ω : Type*} (a : ℝ → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (w : Ω) : ℝ :=
  Real.exp ((a (B 1 w) * (B 2 w - B 1 w) - (a (B 1 w)) ^ 2 / 2) / 2)

/-- Novikov's condition permits a bounded predictable drift for which the
square root of the stochastic exponential has no integrable first weak
Malliavin derivative, even against these smooth compact cylinder tests. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P →
      ∃ a : ℝ → ℝ, Measurable a ∧ (∀ x, |a x| ≤ 1) ∧
        Integrable (fun w => Real.exp ((a (B 1 w)) ^ 2 / 2)) P ∧
        ¬ HasFirstWeakDerivative P B (stochasticRoot a B) := by
  sorry

end OMA.S_mo_392118
