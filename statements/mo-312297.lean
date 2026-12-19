import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A Euclidean square is not a median space

Source: https://mathoverflow.net/questions/312297, comment on the question: "a CAT(0) cube
complex of dimension `≥ 2`, with Euclidean cubes, is not a median space; when endowed with the
`ℓ¹`-metric on cubes, it is median but not CAT(0)". The question defines: a median space is a
metric space in which any three points `x, y, z` have a unique `m` with
`d(x,m) + d(m,y) = d(x,y)`, `d(x,m) + d(m,z) = d(x,z)`, `d(y,m) + d(m,z) = d(y,z)`.

Conventions: the simplest CAT(0) cube complex of dimension 2 with a Euclidean cube, the unit
square `[0,1]²` in `EuclideanSpace ℝ (Fin 2)` with the Euclidean distance.

Stated here (a strong form of the failure for the unit square): there are three points `x, y, z`
of the square that have no median point `m` at all, not even in the whole plane.

Credit: @yhay81

Not stated here: general CAT(0) cube complexes of dimension `≥ 2`, the positive claim for the
`ℓ¹`-metric, the remark that such complexes with the `ℓ¹`-metric are not CAT(0), and the
question's main ask (median metrics on CAT(0) polygonal complexes).
-/

namespace OMA.S_mo_312297

/-- The unit square `[0,1]²` in the Euclidean plane. -/
def square : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}

theorem main : ∃ x ∈ square, ∃ y ∈ square, ∃ z ∈ square, ∀ m : EuclideanSpace ℝ (Fin 2),
    ¬ (dist x m + dist m y = dist x y ∧ dist x m + dist m z = dist x z ∧
      dist y m + dist m z = dist y z) := by
  sorry

end OMA.S_mo_312297
