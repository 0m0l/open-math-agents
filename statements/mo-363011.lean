import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Irrationality of two constants formed using the Omega constant
Source: https://mathoverflow.net/questions/363011
This states the affirmative answer at the irrationality level, not the
stronger transcendence assertion. The positive solution of ω exp(ω) = 1
is the principal Lambert W value at 1. With the principal logarithm,
i^(iω) equals exp(-πω/2).
-/

namespace OMA.S_mo_363011

theorem main :
    ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
      (∀ q : ℚ, Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ)) ∧
      (∀ q : ℚ, Real.rpow 2 ω ≠ (q : ℝ)) := by
  sorry

end OMA.S_mo_363011
