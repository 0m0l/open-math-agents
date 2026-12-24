import Mathlib

/-!
# A355760: lattice points on the boundary of an Archimedean spiral

Source: https://oeis.org/A355760
Credit: @rantech-za

A355760(n) counts the lattice points covered by the area enclosed by n loops of an Archimedean
spiral with starting point (0, 0) and endpoint (n, 0); the spiral figure is closed with a line
from (n, 0) to (n-1, 0). The entry conjectures: Only lattice points on the positive x-axis are on
the outer boundary of the spiral. It seems that the spiral passes all other grid points without
hitting any.

Conventions.
* The Archimedean spiral through (0, 0) that makes one loop per unit of radius and passes through
  (n, 0) after n loops is r = theta / (2 pi). It is parametrized by its radius t, at the point
  (t cos (2 pi t), t sin (2 pi t)), for 0 <= t <= n. The mirror (clockwise) spiral gives the same
  statement, since the conclusion is symmetric under y -> -y.
* The outer boundary of the n-loop figure (n >= 1) is the last loop, the arc with
  n - 1 <= t <= n, together with the closing segment from (n, 0) to (n-1, 0).
* The positive x-axis is read as the closed ray y = 0, x >= 0: for n = 1 the closing segment
  ends at the origin, which the entry counts as covered.
Since every t >= 0 lies on the last loop of some n-loop figure, the statement over all n >= 1
also gives the second sentence: every lattice point on the spiral lies on that ray.
-/

namespace OMA.S_oeis_a355760

/-- The point of the Archimedean spiral r = theta / (2 pi) at radius t. -/
noncomputable def spiral (t : ℝ) : ℝ × ℝ :=
  (t * Real.cos (2 * Real.pi * t), t * Real.sin (2 * Real.pi * t))

/-- The outer boundary of the n-loop figure: the last loop of the spiral and the closing segment
from (n, 0) to (n-1, 0). -/
def outerBoundary (n : ℕ) : Set (ℝ × ℝ) :=
  spiral '' Set.Icc ((n : ℝ) - 1) n ∪ {p | p.2 = 0 ∧ (n : ℝ) - 1 ≤ p.1 ∧ p.1 ≤ n}

/-- Conjecture: for every n >= 1, every lattice point on the outer boundary of the n-loop
figure lies on the nonnegative x-axis. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, ((a : ℝ), (b : ℝ)) ∈ outerBoundary n →
    b = 0 ∧ 0 ≤ a := by
  sorry

end OMA.S_oeis_a355760
