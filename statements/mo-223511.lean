import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-!
# Gaussian tilt and the vanilla call with a random physical drift

Source: https://mathoverflow.net/questions/223511

The source's change of measure conditions on the independent factor
driving the physical drift. A Gaussian exponential tilt normalizes
for each value of its parameter. The same square completion gives the
exact discounted call integral under the risk-neutral law.
-/

namespace OMA.S_mo_223511

noncomputable def normalTail (a : ℝ) : ℝ := ∫ z in Ioi a, gaussianPDFReal 0 1 z

noncomputable def tilt (u z : ℝ) : ℝ := exp (u*z-u^2/2)

noncomputable def strikeCutoff (base strike w : ℝ) : ℝ := log (strike/base)/w

theorem main :
    (∀ u z : ℝ, gaussianPDFReal 0 1 z * tilt u z = gaussianPDFReal u 1 z) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (u : Ω → ℝ), Measurable u →
      (∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z.2 * tilt (u z.1) z.2) ∂μ.prod volume) = 1) ∧
    (∀ u a : ℝ,
      (∫ z in Ioi a, exp (u*z)*gaussianPDFReal 0 1 z) =
        exp (u^2/2)*normalTail (a-u)) ∧
    (∀ s strike rateTime w : ℝ, 0 < s → 0 < strike → 0 < w →
      let base := s*exp (rateTime-w^2/2)
      let cut := strikeCutoff base strike w
      exp (-rateTime)*(∫ z, max 0 (s*exp (rateTime-w^2/2+w*z)-strike)*
        gaussianPDFReal 0 1 z) =
        s*normalTail (cut-w) - strike*exp (-rateTime)*normalTail cut) := by
  sorry

end OMA.S_mo_223511
