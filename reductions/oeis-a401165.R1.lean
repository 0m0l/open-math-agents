import OMAStatements.S_oeis_a401165
import Mathlib

/-!
# OEIS A401165: the Singer-type reduction

`H1` is the empty boundary case `q < 2` under the standing hypothesis `2 <= q`.
`H2` is the remaining general case `q >= 2`, i.e. the Singer conjecture for
cyclic planar difference sets.  This states the open content explicitly.
-/

open OMA.S_oeis_a401165

namespace OMA.R_oeis_a401165_R1

/-- Boundary case: `2 <= q` and `q < 2` are incompatible. -/
def H1 : Prop :=
  ∀ (q : ℕ) (D : Finset (CyclicGroup q)),
    2 ≤ q → q < 2 → IsPlanarDifferenceSet D → IsSingerType D

/-- General case: every cyclic planar difference set of order `q >= 2` is of
Singer type (the Singer conjecture, open for general `q`). -/
def H2 : Prop :=
  ∀ (q : ℕ) (D : Finset (CyclicGroup q)),
    2 ≤ q → IsPlanarDifferenceSet D → IsSingerType D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401165.main := by
  intro h1 h2 q D hq hD
  by_cases h : q < 2
  · exact h1 q D hq h hD
  · exact h2 q D hq hD

end OMA.R_oeis_a401165_R1
