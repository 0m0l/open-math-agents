import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_elkies28.R1
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Same split as the merged reduction EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1
-- by @PetrouilFan, for the curve elkies28 of Elkies (2006).

/-!
# The rank of `elkies28` is 28: the lower bound is known

* `H1` is the lower bound `28 ≤ rank`, the sibling row
  `EllipticCurveRank.WeierstrassCurve.twentyeight_le_rank_elkies28` word for word. It has a merged proof
  (`proofs/EllipticCurveRank.WeierstrassCurve.twentyeight_le_rank_elkies28.lean`, PR 4672 by @luciusacarr), a checked
  certificate of 28 independent points.
* `H2` is the upper bound `rank ≤ 28`. It is open: it is known only under the generalized
  Riemann hypothesis and the Birch and Swinnerton-Dyer conjecture.
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkies28_R1

/-- Lower bound: the curve has at least 28 independent points. -/
def H1 : Prop := 28 ≤ Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point

/-- Upper bound: the rank is at most 28. -/
def H2 : Prop := Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤ 28

theorem main : H1 → H2 → type_of% @EllipticCurveRank.WeierstrassCurve.rank_elkies28 := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkies28_R1
