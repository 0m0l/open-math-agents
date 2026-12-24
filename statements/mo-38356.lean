import Mathlib

/-!
# Boundedness of Mordell–Weil ranks of elliptic curves over `ℚ`

Source: https://mathoverflow.net/questions/38356/what-heuristic-evidence-is-there-concerning-the-unboundedness-or-boundedness-of
Credit: @theopavlove

James Weigandt asks what heuristic evidence there is for the unboundedness, or for the
boundedness, of the Mordell–Weil ranks of elliptic curves over `ℚ`. The question is about
heuristics, so the mathematical proposition behind it is the alternative: either the ranks are
bounded, or they are unbounded. The unbounded alternative is the open one and is the statement
below - for every bound `B` there is an elliptic curve over `ℚ` whose Mordell–Weil group has
rank at least `B`; the bounded alternative is its negation. No heuristic is formalized here,
only the proposition the heuristics are evidence for.

The reading of the terms: `WeierstrassCurve ℚ` with `E.IsElliptic` is an elliptic curve over
`ℚ`, `E.toAffine.Point` is its Mordell–Weil group including the point at infinity, an abelian
group by the chord and tangent construction, and `Module.rank ℤ` of that group is its rank as
a `ℤ`-module. By Mordell–Weil the group is finitely generated, so this rank is the free rank,
the number usually meant by the rank of the curve.
-/

namespace OMA.S_mo_38356

/-- The rank of the Mordell–Weil group of the elliptic curve `E` over `ℚ`: the rank of the
group of points of `E` as a `ℤ`-module. For a finitely generated Mordell–Weil group this is
the free rank. -/
noncomputable def mordellWeilRank (E : WeierstrassCurve ℚ) (h : E.IsElliptic) : Cardinal :=
  letI := h
  Module.rank ℤ E.toAffine.Point

/-- The Mordell–Weil ranks of elliptic curves over `ℚ` are unbounded: for every bound `B`
some elliptic curve over `ℚ` has Mordell–Weil rank at least `B`. -/
theorem main :
    ∀ B : ℕ, ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ mordellWeilRank E h := by
  sorry

end OMA.S_mo_38356
