import Mathlib

/-!
# Convex solids with exactly `n` special chords

Source: MathOverflow question 496649, https://mathoverflow.net/questions/496649

Let `C` be a convex solid in `ℝ ^ 3`. Two distinct points of its surface determine a chord, and
every plane containing the chord cuts `C` in a planar section. A chord is special if it divides the
boundary of every such section into two pieces of equal length. On a sphere every chord joining two
antipodal points is special. The question asks: given any integer `n ≥ 0`, is there a convex solid
with exactly `n` special chords (in particular, can `n` be `0`)? Or is it rather the case that a
convex solid with more than some finite number of special chords must be centrally symmetric?
`main` states the first alternative: every `n` occurs. A rotation by a half turn that maps `C` to
itself makes its axis a special chord, and a comment suggests that a generic solid with dihedral
symmetry has no special chords besides such axes, which would give odd numbers of special chords;
no value of `n` is known to occur exactly.

Formalization. A convex solid is a compact convex subset of `EuclideanSpace ℝ (Fin 3)` with
nonempty interior. For the chord from `p` to `q` and a nonzero vector `u` orthogonal to `q - p`,
`plane p q u` is the plane spanned by the chord and `u`, and `halfPlane p q u` is the open half of
it on the side of `u`; as `u` varies these are all planes through the chord, and `halfPlane p q u`
and `halfPlane p q (-u)` are the two sides of the chord in that plane. The boundary of the section
is its boundary relative to the plane, the points of `C ∩ plane p q u` that are limits of points of
the plane outside `C`. With the endpoints `p` and `q` removed, this boundary splits into its parts
in the two open half-planes, and the chord is special when these two parts have the same length,
measured by the one-dimensional Hausdorff measure, for every plane through the chord. Chords are
unordered pairs of distinct boundary points, counted with `Set.encard` so that infinitely many
chords are not counted as a natural number.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_496649

abbrev E := EuclideanSpace ℝ (Fin 3)

def IsConvexSolid (C : Set E) : Prop :=
  Convex ℝ C ∧ IsCompact C ∧ (interior C).Nonempty

def plane (p q u : E) : Set E :=
  {x | ∃ s t : ℝ, x = p + s • (q - p) + t • u}

def halfPlane (p q u : E) : Set E :=
  {x | ∃ s t : ℝ, 0 < t ∧ x = p + s • (q - p) + t • u}

def sectionBoundary (C : Set E) (p q u : E) : Set E :=
  C ∩ plane p q u ∩ closure (plane p q u \ C)

def IsSpecialChord (C : Set E) (p q : E) : Prop :=
  p ∈ frontier C ∧ q ∈ frontier C ∧ p ≠ q ∧
    ∀ u : E, u ≠ 0 → inner ℝ u (q - p) = 0 →
      MeasureTheory.Measure.hausdorffMeasure 1 (sectionBoundary C p q u ∩ halfPlane p q u) =
        MeasureTheory.Measure.hausdorffMeasure 1 (sectionBoundary C p q u ∩ halfPlane p q (-u))

def specialChords (C : Set E) : Set (Sym2 E) :=
  {z | ∃ p q : E, z = s(p, q) ∧ IsSpecialChord C p q}

theorem main : ∀ n : ℕ, ∃ C : Set E, IsConvexSolid C ∧ (specialChords C).encard = n := by
  sorry

end OMA.S_mo_496649
