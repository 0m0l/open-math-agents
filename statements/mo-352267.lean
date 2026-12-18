import Mathlib

/-!
# A full-dimensional polytope in `ℝ^d` has at least `d + 1` vertices

Source: https://mathoverflow.net/questions/352267, the first comment on the question: if a
`d`-polytope means a full-dimensional convex polytope in `d` dimensions, then
`c_s(n,d) = c(n,d) = 0` when `d > n - 1` (so there is no `d`-polytope on `n` vertices then).
Credit: @yhay81

The question counts combinatorial types of (simplicial) `d`-polytopes on `n` labelled vertices
and asks for limits of their ratio. The comment's remark is that the counts vanish for `d > n - 1`:
a full-dimensional convex polytope in `ℝ^d` needs at least `d + 1` vertices.

Formalization: `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. A finite set `S` of `n` points spans a
full-dimensional polytope when its convex hull has nonempty interior; the vertices of that
polytope are among the points of `S`, so it is enough (and this is what is stated) that every such
`S` has at least `d + 1` points. Equivalently, if `d > n - 1` no set of `n` points spans a
full-dimensional polytope, which is the comment's `c(n,d) = c_s(n,d) = 0`.

Not stated: the question's limits of `c_s(n,d)/c(n,d)`.
-/

namespace OMA.S_mo_352267

/-- A finite set of points in `ℝ^d` whose convex hull has nonempty interior has at least
`d + 1` points. -/
theorem main : ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty → d + 1 ≤ S.card := by
  sorry

end OMA.S_mo_352267
