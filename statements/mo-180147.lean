import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Real.Sqrt

/-!
# A pruning property for shortest lattice spirals

Source: https://mathoverflow.net/questions/180147/covering-points-with-a-shortest-lattice-spiral

Scope: the explicit question asking for properties of a shortest spiral that help avoid
brute force. Positive lengths of maximal consecutive segments increase under comparison
with the length two positions earlier until a first nonincrease. All subsequent such
comparisons are strict decreases. A search can consequently prune any extension that
fails this test. The property holds for every simple left-turning path, irrespective
of the points covered and the additional bounding-box condition on admissible spirals.
The result concerns this structural question, separately from constructing a shortest path.
-/

namespace OMA.S_mo_180147

/-- The usual embedding of the integer lattice in the real coordinate plane. -/
def latticePoint (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- Counterclockwise quarter-turn in the oriented plane. -/
def left (v : ℝ × ℝ) : ℝ × ℝ :=
  (-v.2, v.1)

/-- The geometric edge of the polygonal path, including both endpoints. -/
def edge (p : ℕ → ℤ × ℤ) (i : ℕ) : Set (ℝ × ℝ) :=
  segment ℝ (latticePoint (p i)) (latticePoint (p (i + 1)))

/-- Euclidean length of the edge in the real coordinate plane. -/
noncomputable def edgeLength (p : ℕ → ℤ × ℤ) (i : ℕ) : ℝ :=
  let v := latticePoint (p (i + 1)) - latticePoint (p i)
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- The endpoints determine a nonconstant horizontal or vertical segment. -/
def AxisEdge (a b : ℤ × ℤ) : Prop :=
  (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)

/-- The unit direction of an axis-parallel displacement from `a` to `b`. -/
def heading (a b : ℤ × ℤ) : ℝ × ℝ :=
  if a.1 < b.1 then (1, 0)
  else if b.1 < a.1 then (-1, 0)
  else if a.2 < b.2 then (0, 1)
  else (0, -1)

/-- Once a same-axis comparison is nonincreasing, all later comparisons strictly decrease.
This bounds the length of each possible next edge after the first nonincrease. -/
theorem main :
    ∀ (n : ℕ) (p : ℕ → ℤ × ℤ),
      (∀ i, i < n → AxisEdge (p i) (p (i + 1))) →
      (∀ i, i + 1 < n →
        heading (p (i + 1)) (p (i + 2)) = left (heading (p i) (p (i + 1)))) →
      (∀ i j, i + 1 < j → j < n → Disjoint (edge p i) (edge p j)) →
      ∀ i j, i < j → j + 2 < n → edgeLength p (i + 2) ≤ edgeLength p i →
        edgeLength p (j + 2) < edgeLength p j := by
  sorry

end OMA.S_mo_180147
