import Mathlib

/-!
# Sequence of numbers related to line-segment intersections

Source: https://mathoverflow.net/questions/448407
Credit: @cordellxyz

The question (Manfred Weis): what is known about the set `𝕏 ⊆ ℕ₀` of all `k` such that for some
`n` there is a set of `n` points in the plane, no three collinear, such that the line segments
joining pairs of the points intersect in exactly `k` inner points? The asker explicitly allows three
or more segments to pass through one point, and asks answers to say whether they concern *stable*
configurations (the number of intersection points does not change when the points are moved by a
sufficiently small distance, in any direction) or *critical* ones (some point has a direction in
which every small move changes the number). In the comments the asker guesses that no
configuration has exactly two intersection points. `main` states that guess, for all
configurations (concurrent segments allowed), which covers the stable and the critical case.

Formalization notes:
* A point set is a `Finset (ℝ × ℝ)`; `n` is its cardinality and is not restricted (sets with
  `n ≤ 3` give `k = 0`).
* "No three collinear" is `NoThreeCollinear`, via Mathlib's `Collinear`.
* An inner intersection point is a point lying in the open segment (endpoints removed) of two
  different segments `ab ≠ cd` with endpoints in the set. Points are counted once however many
  segments pass through them (`Set.ncard` of the set of such points; the set is finite). This is
  the reading under which the asker's remark about three segments through one point matters:
  counted with multiplicity, concurrency would not change the number.
  With no three points collinear, segments sharing an endpoint never meet at an inner point, and
  no point of the set lies inside a segment, so this is exactly "the segments intersect in `k`
  inner points".
* Context, not part of `main`: a configuration is stable exactly when no three segments are
  concurrent, and then the count is the number of 4-point subsets in convex position. Computation
  supports (but the source does not conjecture) that the stable values are exactly
  `ℕ \ {2, 14, 16, 18}`; the unrestricted set is larger (8 points with 20 crossings, three of the
  segments concurrent, give 18 inner points).
-/

namespace OMA.S_mo_448407

/-- No three distinct points of `P` are collinear. -/
def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))

/-- The inner intersection points of the segments joining pairs of points of `P`: points interior
to two different segments `ab` and `cd` with `a, b, c, d ∈ P`. -/
def innerPoints (P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, a ≠ b ∧ c ≠ d ∧
    ({a, b} : Set (ℝ × ℝ)) ≠ {c, d} ∧ x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d}

/-- The number of inner intersection points. -/
noncomputable def numInner (P : Finset (ℝ × ℝ)) : ℕ :=
  (innerPoints P).ncard

/-- `𝕏`: the numbers of inner intersection points of point sets with no three points collinear. -/
def X : Set ℕ :=
  {k | ∃ P : Finset (ℝ × ℝ), NoThreeCollinear P ∧ numInner P = k}

/-- No configuration, stable or not, has exactly two inner intersection points. -/
theorem main : 2 ∉ X := by
  sorry

end OMA.S_mo_448407
