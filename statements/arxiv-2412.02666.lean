import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace OMA.S_arxiv_2412_02666

-- Equation (4.13): the integrated difference of two shifted fractional parts.
theorem main : ∀ (x y : ℝ) (hxy : x < y) (hgap : y - x < 1),
    let I := ∫ u in (0 : ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)|
    let J := ∫ u in (0 : ℝ)..1, |u - Int.fract (y - x + u)|
    I = J ∧ J = 2 * (y - x) * (1 - (y - x)) ∧ I ≤ 2 * (y - x) := by
  sorry

end OMA.S_arxiv_2412_02666
