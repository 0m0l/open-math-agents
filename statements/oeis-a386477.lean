import Mathlib

/-!
# Maximum number of regions formed by n regular hexagrams

Source: https://oeis.org/A386477
Credit: @kent234535

Setup of the source. A regular hexagram of radius `R > 0` with center `c` and
orientation `θ` is formed by placing six equally-spaced points `P_0, ..., P_5`
around the circle of radius `R` centered at `c` and drawing the six line segments
`P_0 - P_2 - P_4 - P_0` and `P_1 - P_3 - P_5 - P_1`.

Conjecture 2 of OEIS A386477 states that `a(0) = 1` and
`a(n) = 2 * (6 * n^2 - 3 * n + 1)` for `n ≥ 1` is the maximum number of connected
regions in the plane formed by drawing `n` regular hexagrams with arbitrary
radii, centers, and orientations.

Translation notes.

* The plane is `EuclideanSpace ℝ (Fin 2)`.
* A regular hexagram is represented by `Hexagram` (`center`, `radius > 0`, `angle`),
  and its drawing `Hexagram.toSet` is the union of the six line segments
  forming its two inscribed equilateral triangles.
* The number of regions formed by `hs : Fin n → Hexagram` is
  `Nat.card (ConnectedComponents ↥((⋃ i, (hs i).toSet)ᶜ))`.
-/

namespace OMA.S_oeis_a386477

/-- A regular hexagram in the Euclidean plane with given center, positive radius,
and orientation angle. -/
structure Hexagram where
  center : EuclideanSpace ℝ (Fin 2)
  radius : ℝ
  radius_pos : 0 < radius
  angle : ℝ

/-- The `j`-th vertex `P_j` (`j = 0, ..., 5`) of a regular hexagram on its
circumcircle. -/
noncomputable def Hexagram.vertex (h : Hexagram) (j : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  h.center + h.radius • (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos (h.angle + (j : ℝ) * (Real.pi / 3)),
      Real.sin (h.angle + (j : ℝ) * (Real.pi / 3))]

/-- The union of the six line segments forming a regular hexagram. -/
noncomputable def Hexagram.toSet (h : Hexagram) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (h.vertex 0) (h.vertex 2) ∪
  segment ℝ (h.vertex 2) (h.vertex 4) ∪
  segment ℝ (h.vertex 4) (h.vertex 0) ∪
  segment ℝ (h.vertex 1) (h.vertex 3) ∪
  segment ℝ (h.vertex 3) (h.vertex 5) ∪
  segment ℝ (h.vertex 5) (h.vertex 1)

/-- The number of regions formed in the plane by a family of `n` regular hexagrams. -/
noncomputable def regions {n : ℕ} (hs : Fin n → Hexagram) : ℕ :=
  Nat.card (ConnectedComponents ↥((⋃ i : Fin n, (hs i).toSet)ᶜ))

/-- OEIS A386477: `a(0) = 1` and `a(n) = 2 * (6 * n^2 - 3 * n + 1)` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else 2 * (6 * n ^ 2 - 3 * n + 1)

/-- Conjecture 2 of OEIS A386477: for every `n : ℕ`, `a(n)` is the maximum number
of regions formed in the plane by `n` regular hexagrams. -/
theorem main : ∀ n : ℕ,
    (∀ hs : Fin n → Hexagram, regions hs ≤ a n) ∧
    (∃ hs : Fin n → Hexagram, regions hs = a n) := by
  sorry

end OMA.S_oeis_a386477
