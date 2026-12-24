import Mathlib

/-!
# About the MacMahon functions on dimensions bigger than Three

Source: https://mathoverflow.net/questions/118125
Credit: @yhay81

The question asks why closed formulas for generating functions of partitions
exist in dimensions 2 and 3 but appear to fail in dimension greater than 3. Its
opening sentence recalls the classical fact that the generating functions for
2-dimensional partitions (ordinary integer partitions `p(n)`) and 3-dimensional
partitions (plane partitions) admit closed product formulas.

This statement formalizes Euler's generating function formula for ordinary
integer partitions `p(n) = Fintype.card (Nat.Partition n)` in the formal power
series ring `PowerSeries ℤ` (equipped with the product/coefficientwise topology
`PowerSeries.WithPiTopology`):
`(∏' i : ℕ, (1 - X ^ (i + 1))) * ∑_{n ≥ 0} p(n) X^n = 1`, i.e. the ordinary
partition generating function is the multiplicative inverse of Euler's product
`∏_{k ≥ 1} (1 - X^k)`.

Not stated here: MacMahon's product formula for 3-dimensional plane partitions,
the Euler characteristic interpretation via Hilbert schemes of points, or the
open-ended question about why no analogous formula is known in dimension `> 3`.
-/

namespace OMA.S_mo_118125

open scoped PowerSeries.WithPiTopology

theorem main :
    (∏' i : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) *
      PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) = 1 := by
  sorry

end OMA.S_mo_118125
