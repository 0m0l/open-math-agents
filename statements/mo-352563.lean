import Mathlib

/-!
# Best packing of two congruent convex pieces in a triangle

Source: https://mathoverflow.net/questions/352563
Question by R. Nandakumar (2020), MathOverflow, CC BY-SA.
Credit: @EHRobinson

The main area problem asks for an optimal packing in each triangle and a
triangle shape with the largest resulting waste fraction. The paper cited in
the question reports numerical candidates. It gives no exact optimizer.
-/

namespace OMA.S_mo_352563

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Triangle := Affine.Triangle ℝ Plane

/-- A cut piece includes its boundary and has nonempty planar interior.
The second piece is the image under a Euclidean isometry, allowing reflection.
Only the interiors must be disjoint. -/
structure Packing (T : Triangle) where
  piece : Set Plane
  motion : Plane ≃ᵢ Plane
  compact_piece : IsCompact piece
  convex_piece : Convex ℝ piece
  hasInterior : (interior piece).Nonempty
  first_inside : piece ⊆ T.closedInterior
  second_inside : motion '' piece ⊆ T.closedInterior
  separate : Disjoint (interior piece) (interior (motion '' piece))

/-- The part of the triangle occupied by either piece, as a fraction of
the area of the whole triangle. -/
noncomputable def coverage {T : Triangle} (p : Packing T) : ℝ :=
  (volume (p.piece ∪ (p.motion '' p.piece))).toReal / (volume T.closedInterior).toReal

/-- Supply a best packing in every triangle and a representative of a
worst triangle shape. Minimizing optimal coverage maximizes the fraction
left over. No uniqueness is assumed for either optimizer. -/
theorem main :
    ∃ (best : (T : Triangle) → Packing T) (worst : Triangle),
      (∀ (T : Triangle) (p : Packing T), coverage p ≤ coverage (best T)) ∧
      (∀ T : Triangle, coverage (best worst) ≤ coverage (best T)) := by
  sorry

end OMA.S_mo_352563
