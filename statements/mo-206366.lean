import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Christ and Weinstein's fractional chain rule, Proposition 3.1

Source: https://mathoverflow.net/questions/206366

Original paper: https://doi.org/10.1016/0022-1236(91)90103-C

The estimate fails at (s, p, q, r) = (1/4, 4, 2, 4/3).
The bounded input is the indicator of [0, 1], and the nonlinearity
F(z) = 3z² - 2z³ fixes 0 and 1 and has zero derivative at both points.
Thus the right-hand side vanishes, while the composition has a
nonzero fractional derivative. The multiplier uses angular frequency.
-/

open MeasureTheory
open scoped FourierTransform ENNReal

namespace ChristWeinstein

/-- In the convention using frequencies in cycles per unit, this is the
Fourier multiplier from Christ and Weinstein, Proposition 3.1. -/
def IsFractionalDerivative (s : ℝ) (f d : Lp (α := ℝ) ℂ 2 volume) : Prop :=
  (𝓕 d : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
    fun ξ => (↑((2 * Real.pi * |ξ|) ^ s) : ℂ) * (𝓕 f : Lp (α := ℝ) ℂ 2 volume) ξ

/-- The bounded counterexample and both fractional derivatives lie in L²,
so their Fourier transforms can be taken in the Plancherel sense. -/
def HasFractionalDerivative (s : ℝ) (f d : ℝ → ℂ) : Prop :=
  ∃ (hf : MemLp f 2 volume) (hd : MemLp d 2 volume),
    IsFractionalDerivative s (hf.toLp f) (hd.toLp d)

end ChristWeinstein

open ChristWeinstein

namespace OMA.S_mo_206366

theorem main :
    ∃ (s p q r : ℝ), 0 < s ∧ s < 1 ∧ 1 < p ∧ 1 < q ∧ 1 < r ∧
      r⁻¹ = p⁻¹ + q⁻¹ ∧
      ∃ (F : ℂ → ℂ) (u du dFu : ℝ → ℂ),
        ContDiff ℂ 1 F ∧ F 0 = 0 ∧ MemLp u ∞ volume ∧
        MemLp (deriv F ∘ u) (ENNReal.ofReal p) volume ∧
        MemLp du (ENNReal.ofReal q) volume ∧
        HasFractionalDerivative s u du ∧ HasFractionalDerivative s (F ∘ u) dFu ∧
        ∀ C : ℝ≥0∞, ¬ eLpNorm dFu (ENNReal.ofReal r) volume ≤
          C * eLpNorm (deriv F ∘ u) (ENNReal.ofReal p) volume *
            eLpNorm du (ENNReal.ofReal q) volume := by
  sorry

end OMA.S_mo_206366
