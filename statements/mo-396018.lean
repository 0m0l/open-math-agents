import Mathlib

/-!
# The Erdős–Szekeres “Happy Ending” conjecture

Source: https://mathoverflow.net/questions/396018
Credit: @markbentzjr

The question concerns the Erdős–Szekeres conjecture: for every `n ≥ 3`, the least number of
planar points in general position needed to force `n` of the points to be in convex position is
`2^(n-2) + 1`. The MathOverflow post asks about a possible inductive proof, but this is the
precise open proposition underlying that discussion.

## Conventions

* The plane is represented by `ℝ × ℝ`. This is a fixed affine model of the Euclidean plane;
  no metric properties are used in the statement.
* A finite set of points is in general position when no three pairwise distinct points are
  collinear.
* A finite set is in convex position when no point belongs to the convex hull of the remaining
  points. For finite planar sets this is the standard meaning of being the vertices of a convex
  polygon.
* The first part of the conjunction is the upper bound at the conjectured forcing number
  `2^(n-2) + 1`. The second part is the matching lower-bound construction of size `2^(n-2)`,
  so together they say that `2^(n-2) + 1` is the exact threshold.
-/

namespace OMA.S_mo_396018

/-- The affine Cartesian plane. -/
abbrev Plane := ℝ × ℝ

/-- A finite planar configuration has no three pairwise distinct collinear points. -/
def InGeneralPosition (S : Finset Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    x ≠ y → y ≠ z → z ≠ x → ¬ Collinear ℝ ({x, y, z} : Set Plane)

/-- Every point of `T` is an extreme point of `T`: it is not in the convex hull of the other
points. -/
noncomputable def InConvexPosition (T : Finset Plane) : Prop :=
  ∀ p ∈ T, p ∉ Convexity.convexHull ℝ ((T : Set Plane) \ {p})

/-- The finite configuration `S` contains an `n`-point subset in convex position. -/
noncomputable def HasConvexSubset (S : Finset Plane) (n : ℕ) : Prop :=
  ∃ T : Finset Plane, T ⊆ S ∧ T.card = n ∧ InConvexPosition T

/-- The upper-bound half of the Erdős–Szekeres conjecture. -/
noncomputable def ErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ S : Finset Plane, InGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
      HasConvexSubset S n

/-- The lower-bound half of the Erdős–Szekeres conjecture: `2^(n-2)` points do not suffice. -/
noncomputable def ErdosSzekeresLowerBound : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ S : Finset Plane, InGeneralPosition S ∧ S.card = 2 ^ (n - 2) ∧
      ¬ HasConvexSubset S n

/-- The exact Erdős–Szekeres threshold is `2^(n-2) + 1`. -/
noncomputable def ErdosSzekeresConjecture : Prop :=
  ErdosSzekeresUpperBound ∧ ErdosSzekeresLowerBound

/-- Is `2^(n-2) + 1` the least number of points in general position forcing a convex
`n`-gon? -/
theorem main : ErdosSzekeresConjecture := by
  sorry

end OMA.S_mo_396018

