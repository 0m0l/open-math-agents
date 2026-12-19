import Mathlib

/-!
# OEIS A282793, Conjecture 1

Source: https://oeis.org/A282793
Companion sequences: https://oeis.org/A282794 and https://oeis.org/A153815
Credit: @shingokmg

The union of the two sets of indices with discrepancies +1 and -1 is
conjectured to be the set of indices where the real part of the zeta
derivative is negative. We use the critical-line convention of the entries'
Mathematica code, indexing distinct positive ordinates in increasing order
from one. See https://reference.wolfram.com/language/ref/ZetaZero.html.
-/

namespace OMA.S_oeis_a282793

noncomputable def criticalPoint (t : ℝ) : ℂ :=
  ⟨1 / 2, t⟩

def positiveZeroHeights : Set ℝ :=
  {t | 0 < t ∧ riemannZeta (criticalPoint t) = 0}

/-- The one-based index of a positive zero on the critical line. -/
noncomputable def zeroIndex (t : ℝ) : ℕ :=
  (positiveZeroHeights ∩ Set.Iio t).ncard + 1

noncomputable def discrepancy (t : ℝ) : ℤ :=
  ⌊t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8⌋
    - (zeroIndex t : ℤ) + 1

theorem main : ∀ t ∈ positiveZeroHeights,
    (discrepancy t = 1 ∨ discrepancy t = -1) ↔
      (deriv riemannZeta (criticalPoint t)).re < 0 := by
  sorry

end OMA.S_oeis_a282793
