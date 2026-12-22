import Mathlib.Analysis.Real.Sqrt

/-!
# The Cairo pentagonal tiling cannot use seven colors at unit diameter

Source: https://mathoverflow.net/questions/303026

Use the standard Catalan Cairo tiling. In a square grid of mesh one, place
a central segment of length `1 - 2a` in every square, where
`a = 1 / (2 * √3)`. Alternate the direction of the segments on the
checkerboard. Join each corner to the nearer endpoint. Erasing the grid
lines leaves one pentagon across each original grid edge.

The base pentagon straddles the horizontal grid edge from `(0, 0)` to
`(1, 0)`. Its other vertices are `(a, -1/2)`, `(1-a, -1/2)`,
and `(1/2, a)`. The grid edge is a diagonal of length one. The three
angles at central-segment endpoints are 120 degrees and the two angles
at grid vertices are 90 degrees. The four long sides have length
`1 / √3` and the short side has length `1 - 2a`.

We measure the forbidden distance in these coordinates. The case `r = 1`
is the unit-diameter scale. Taking `r = 1 - 2a` corresponds to rescaling
the short side to unit length, as in the question. At that scale even one
tile contains an interior pair at the forbidden distance. The finite
obstruction at `r = 1` also applies when `1 ≤ r ≤ 3/2`.
Only tile interiors are required to be monochromatic, so boundary color
assignments cannot invalidate the obstruction.
-/

namespace OMA.S_mo_303026

abbrev Point := ℝ × ℝ
abbrev Tile := ℤ × ℤ × Bool

noncomputable def a : ℝ := 1 / (2 * Real.sqrt 3)

/-- The five strict supporting inequalities of the base Cairo pentagon. -/
def Interior (p : Point) : Prop :=
  0 < p.2 + 1 / 2 ∧ 0 < p.1 + 2 * a * p.2 ∧
    0 < 1 - p.1 + 2 * a * p.2 ∧
    0 < 2 * a * p.1 - p.2 ∧ 0 < 2 * a * (1 - p.1) - p.2

def tileSign (v : Tile) : ℤ :=
  if (v.1 + v.2.1 + if v.2.2 then 1 else 0) % 2 = 0 then 1 else -1

/-- Position a tile across the horizontal or vertical edge at its grid point. -/
def place {R : Type} [Ring R] (v : Tile) (mesh : R) (p : R × R) : R × R :=
  if v.2.2 then
    ((v.1 : R) * mesh + (tileSign v : R) * p.2, (v.2.1 : R) * mesh + p.1)
  else
    ((v.1 : R) * mesh + p.1, (v.2.1 : R) * mesh + (tileSign v : R) * p.2)

/-- Squared Euclidean distance in coordinates. -/
def distanceSq {R : Type} [Ring R] (p q : R × R) : R :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- All interior points of each tile have the same color. -/
def Monochromatic (f : Point → Fin 7) : Prop :=
  ∀ (v : Tile) (p q : Point), Interior p → Interior q →
    f (place v 1 p) = f (place v 1 q)

/-- No coloring with monochromatic Cairo tile interiors avoids the forbidden
distance at the short-side normalization or the unit-diameter normalization. -/
theorem main : ∀ r : ℝ, 0 < r → r ≤ 3/2 →
    ¬ ∃ f : Point → Fin 7, Monochromatic f ∧
      ∀ p q, distanceSq p q = r^2 → f p ≠ f q := by sorry

end OMA.S_mo_303026
