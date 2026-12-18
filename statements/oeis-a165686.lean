import Mathlib

/-!
# The generating function of A165686
Source: https://oeis.org/A165686

The entry conjectures an ordinary generating function for the dimensions of
the nonlift part of the genus-two cusp forms of weight 2k. This formula
holds. The sequence is encoded by the dimensional difference in A165686:
A165684(k) minus A008615(2k-5) for k>1, with zero in degrees zero and one.
The explicit exact series for A165684 is the one in the cross-referenced
entry https://oeis.org/A165684 and the subtracted sequence uses the floor
formula in https://oeis.org/A008615. The lift dimension in degree two is
zero. The constant term of the common denominator is one, so the
denominator-cleared equality states the entire ordinary generating function.
-/

namespace OMA.S_oeis_a165686

open PowerSeries
open scoped PowerSeries

noncomputable def denominator : ℚ⟦X⟧ :=
  (1 - X^2) * (1 - X^3) * (1 - X^5) * (1 - X^6)

noncomputable def fullDimensionSeries : ℚ⟦X⟧ :=
  (X^5 + X^6 - X^11) * denominator⁻¹

def liftDimension (k : ℕ) : ℤ :=
  if 2 < k then (2 * (k : ℤ) - 5) / 2 - (2 * (k : ℤ) - 5) / 3 else 0

noncomputable def nonliftDimensionSeries : ℚ⟦X⟧ :=
  mk fun k => coeff k fullDimensionSeries - (liftDimension k : ℚ)

theorem main :
    denominator * nonliftDimensionSeries =
      -(X : ℚ⟦X⟧)^10 * (X^7 + X^6 - X^2 - X - 1) := by
  sorry

end OMA.S_oeis_a165686
