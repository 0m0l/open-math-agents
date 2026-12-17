import Mathlib

/-!
# The stained glass window problem

Draw `n` random chords in a circle, where each chord connects two independent
uniformly random points on the circle.  As `n → ∞`, which kind of polygon
(triangle, quadrilateral, pentagon, ...) occupies the most total area?

Source: https://mathoverflow.net/questions/481060
Credit: @KJWho

## Formalization choices

* The circle is the unit circle in `ℂ`, parametrized by `UnitAddCircle`; the
  Haar probability measure on `UnitAddCircle` is the uniform distribution.
  A chord is the closed line segment between its two endpoints, and the `n`
  chords are independent, so the configuration law is the product measure.
* The chords cut the closed unit disk into connected regions (`Face`).  A face
  is counted only when its closure is disjoint from the circle, so that its
  boundary consists entirely of chord pieces.  These are exactly the coloured
  polygons in the source's pictures; the uncoloured regions next to the circle
  have an arc on their boundary and are not polygons in the source's sense.
* A face is a `k`-gon when exactly `k` chords contain a nondegenerate edge of
  its boundary.  For an inner face this is the number of sides, because a face
  lies on one side of each chord and hence meets each chord in at most one
  edge.
* `totalArea c k` is the total Euclidean area of the `k`-gonal faces of the
  configuration `c`.

The question body does not name the dominant kind.  It only conjectures that
one kind emerges as the most dominant.  The statement below formalizes that
conjecture: for some `k ≥ 3`, with probability tending to one, the `k`-gonal
faces have strictly more total area than the `j`-gonal faces for every
`j ≠ k`.  The comments on the source page suggest pentagons empirically, but
that is not part of the stated problem and is not asserted here.
-/

noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Topology Filter

namespace OMA.S_mo_481060

/-- The parameter space for a point of the unit circle. -/
abbrev Angle := UnitAddCircle

/-- The point of the unit circle with parameter `θ`. -/
def pt (θ : Angle) : ℂ := (AddCircle.toCircle θ : ℂ)

/-- The chord with endpoints parametrized by `a` and `b`. -/
def chord (a b : Angle) : Set ℂ := segment ℝ (pt a) (pt b)

/-- The union of the chords of a configuration. -/
def chordUnion {n : ℕ} (c : Fin n → Angle × Angle) : Set ℂ :=
  ⋃ i, chord (c i).1 (c i).2

/-- The closed unit disk. -/
def disk : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The open regions left after removing the chords from the disk. -/
def region {n : ℕ} (c : Fin n → Angle × Angle) : Set ℂ :=
  disk \ chordUnion c

/-- A face of the chord arrangement: a connected component of the complement
of the chords in the disk. -/
def Face {n : ℕ} (c : Fin n → Angle × Angle) : Type :=
  {F : Set ℂ // ∃ x ∈ region c, F = connectedComponentIn (region c) x}

/-- The chord indexed by `i`. -/
def chordOf {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) : Set ℂ :=
  chord (c i).1 (c i).2

/-- A chord supports an edge of a face when it contains a nondegenerate
segment lying in the closure of the face. -/
def supportsEdge {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) (F : Set ℂ) : Prop :=
  ∃ x y : ℂ, x ≠ y ∧ segment ℝ x y ⊆ chordOf c i ∩ closure F

/-- The number of sides of a face, counted as the number of chords that
support an edge of its boundary. -/
def sideCount {n : ℕ} (c : Fin n → Angle × Angle) (F : Face c) : ℕ :=
  Nat.card {i : Fin n // supportsEdge c i F.1}

/-- A face is inner when its closure does not meet the circle, so its boundary
consists only of chord pieces. -/
def IsInner {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) : Prop :=
  Disjoint (closure F.1) (Metric.sphere (0 : ℂ) 1)

/-- A `k`-gon is an inner face with exactly `k` sides. -/
def IsKGon {n : ℕ} (c : Fin n → Angle × Angle) (k : ℕ) (F : Face c) : Prop :=
  IsInner F ∧ sideCount c F = k

/-- The total area of all `k`-gonal faces of a configuration. -/
def totalArea {n : ℕ} (c : Fin n → Angle × Angle) (k : ℕ) : ENNReal :=
  ∑' (F : Face c), (if IsKGon c k F then volume F.1 else 0)

/-- The law of one chord: two independent uniform points of the circle. -/
def chordLaw : Measure (Angle × Angle) :=
  (AddCircle.haarAddCircle (T := 1)).prod (AddCircle.haarAddCircle (T := 1))

/-- The law of `n` independent random chords. -/
def configLaw (n : ℕ) : Measure (Fin n → Angle × Angle) :=
  Measure.pi (fun _ => chordLaw)

/-- As `n → ∞`, one kind of polygon emerges as the most dominant in total
area: with probability tending to one, some `k ≥ 3` has strictly larger total
area than every other kind. -/
theorem main :
    ∃ k : ℕ, 3 ≤ k ∧
      Tendsto (fun n : ℕ =>
        (configLaw n {c | ∀ j : ℕ, j ≠ k → totalArea c j < totalArea c k}).toReal)
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_481060
