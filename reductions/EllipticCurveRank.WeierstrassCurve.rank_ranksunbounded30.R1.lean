import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30.R1
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Same split as the merged reduction EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1
-- by @PetrouilFan, for the curve ranksunbounded30 of the ranksunbounded search.

/-!
# The rank of `ranksunbounded30` is 30: the lower bound is known

* `H1` is the lower bound `30 ≤ rank`, the sibling row
  `EllipticCurveRank.WeierstrassCurve.thirty_le_rank_ranksunbounded30` word for word. It has a merged proof
  (`proofs/EllipticCurveRank.WeierstrassCurve.thirty_le_rank_ranksunbounded30.lean`, PR 4671 by @luciusacarr), a checked
  certificate of 30 independent points.
* `H2` is the upper bound `rank ≤ 30`. It is open: it is known only under the generalized
  Riemann hypothesis and the Birch and Swinnerton-Dyer conjecture.
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1

/-- Lower bound: the curve has at least 30 independent points. -/
def H1 : Prop := 30 ≤ Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.ranksunbounded30.Point

/-- Upper bound: the rank is at most 30. -/
def H2 : Prop := Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.ranksunbounded30.Point ≤ 30

theorem main : H1 → H2 → type_of% @EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30 := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R1
