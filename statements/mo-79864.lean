import Mathlib

/-!
# Does the Hilbert–Schmidt kernel condition force continuous differentiability?

Source: https://mathoverflow.net/questions/79864
Credit: @mjkang-estrella

The post asks for a description of a class of compactly supported real-line
homeomorphisms and specifically asks whether membership implies continuous
differentiability. This formalization answers only the differentiability
question. The broader characterization of the class is outside its scope.

Membership requires that the pullback of Lebesgue measure, represented by
pushforward under the inverse homeomorphism, be mutually absolutely
continuous with Lebesgue measure. The withDensity identity specifies d as a
nonnegative measurable representative of the Radon–Nikodym derivative.
The L² kernel condition is independent of the choice of representative and
of the value on the diagonal. Compact support means agreement with the
identity off a bounded interval.

The answer to the differentiability question is negative. The witness is
an odd homeomorphism, equal to the identity outside [−1, 1], with derivative
(1 − log|x| + 2|x|)/3 for 0 < |x| < 1. Although its derivative grows
unboundedly near zero, the kernel is square integrable. The MathOverflow
question had no posted answer when checked.
-/

namespace OMA.S_mo_79864

open MeasureTheory

noncomputable def kernel (h d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / (p.1-p.2) - Real.sqrt (d p.1 * d p.2) / (h p.1-h p.2)

theorem main : ∀ h : ℝ ≃ₜ ℝ,
    (∃ R : ℝ, 0 < R ∧ ∀ x, R < |x| → h x = x) →
    (volume.map h.symm ≪ (volume : Measure ℝ)) →
    ((volume : Measure ℝ) ≪ volume.map h.symm) →
    (∃ d : ℝ → ℝ, Measurable d ∧ (∀ x, 0 ≤ d x) ∧
      volume.map h.symm = volume.withDensity (fun x => ENNReal.ofReal (d x)) ∧
      MemLp (kernel h d) 2 (volume.prod volume)) →
    ContDiff ℝ 1 h := by
  sorry

end OMA.S_mo_79864
