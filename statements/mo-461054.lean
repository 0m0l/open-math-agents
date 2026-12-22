import Mathlib

/-!
# Can a square be partitioned into mutually non-congruent triangles all of same area and perimeter?
Source: https://mathoverflow.net/questions/461054

QUESTION. The asker asks: "Can a square be partitioned into some finite number of pair-wise
non-congruent triangles all with same area and perimeter? If "no", does any regular polygon allow
such a triangulation?"

ANSWER. No, for the square and for every regular polygon. The only exception is trivial: an
equilateral triangle "partitioned" into the single triangle itself (with one piece there is no
pair to be non-congruent). Two or more pieces are impossible for every regular polygon.

HOW THE LEAN STATEMENT ENCODES IT. The plane is `ℂ`. A regular `k`-gon (`k ≥ 3`) is the convex
hull of the points `c + u * exp (2 π i j / k)`, `j = 0, …, k-1`, with centre `c` and `u ≠ 0`
(which fixes its size and rotation); every regular polygon in the plane, in particular every
square (`k = 4`), is of this form. The pieces are `t` closed triangles: triangle `i` is the
convex hull of the three points `T i 0, T i 1, T i 2`, which are affinely independent (so the
triangle is non-degenerate). "Partition" is the usual notion of a dissection: the triangles cover
the polygon exactly (their union is the polygon) and their interiors are pairwise disjoint; the
pieces need not meet edge to edge. All pieces have the same area (Lebesgue measure `volume` of
the closed triangle) and the same perimeter (sum of the three side lengths). Two pieces are
congruent when some relabelling `σ` of the vertices of one of them preserves all pairwise
distances (`Congruent` from Mathlib); this is congruence of triangles, reflections included.
The pieces are pairwise non-congruent. The theorem says that then `k = 3` and `t = 1`: for the
square (`k = 4`), and for every regular polygon with more than three sides, no such partition
exists, and the equilateral triangle only has the trivial one-piece partition.

LITERATURE. The answer was already known. Kupavskii, Pach and Tardos, "Tilings with noncongruent
triangles" (arXiv:1711.04504, 2017), Theorem 6: for `k ≥ 4`, in any tiling of a convex `k`-gon
with finitely many triangles, two triangles share a full side. A commenter on the question
pointed to this theorem, and the asker agreed in a comment that the answer is no. Triangles with
equal area, equal perimeter and one equal side are congruent (Heron's formula), so two pieces
sharing a side would be congruent. The equilateral-triangle case follows from the equality case
of the same counting argument.
-/

namespace OMA.S_mo_461054

open MeasureTheory

theorem main : ∀ (k t : ℕ), 3 ≤ k → ∀ (c u : ℂ), u ≠ 0 → ∀ (T : Fin t → Fin 3 → ℂ),
    (∀ i, AffineIndependent ℝ (T i)) →
    (⋃ i, convexHull ℝ (Set.range (T i))) =
      convexHull ℝ (Set.range fun j : Fin k =>
        c + u * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))) →
    (Pairwise fun i j =>
      Disjoint (interior (convexHull ℝ (Set.range (T i))))
        (interior (convexHull ℝ (Set.range (T j))))) →
    (∀ i j, volume (convexHull ℝ (Set.range (T i))) =
      volume (convexHull ℝ (Set.range (T j)))) →
    (∀ i j, dist (T i 0) (T i 1) + dist (T i 1) (T i 2) + dist (T i 2) (T i 0) =
      dist (T j 0) (T j 1) + dist (T j 1) (T j 2) + dist (T j 2) (T j 0)) →
    (Pairwise fun i j => ¬ ∃ σ : Equiv.Perm (Fin 3), Congruent (T i) (T j ∘ σ)) →
    k = 3 ∧ t = 1 := by
  sorry

end OMA.S_mo_461054
