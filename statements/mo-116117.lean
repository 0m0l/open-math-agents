import Mathlib

/-!
# Critical value of semi-oriented percolation

Source: https://mathoverflow.net/questions/116117
Credit: @lwcfr

The question. On the square lattice `ℤ²`, edges may be crossed to the right, to the left or
upwards, each open with probability `p` and closed with probability `1 - p`; an edge is never
crossed downwards. `Θ(p)` is the probability that the origin lies in an infinite cluster of vertices
connected by open edges, and `p_c` is the supremum of the `p` with `Θ(p) = 0`. The question notes
(1) that `p_c ≥ 1/2` "comes automatically from the comparison with the standard percolation
process", and (2) that for oriented percolation (only right and up) it is proved that `p_c > 1/2`.
It asks whether it has been proved that the critical value is strict, written as
"`p_c < 1/2` (STRICTLY less than 1/2!!)".

Reading choices.
- The model. Every edge of `ℤ²` is open independently with probability `p`. An open horizontal
  edge can be crossed both ways (right and left); an open vertical edge can only be crossed
  upwards. This is the reading under which remark (1) holds: every path allowed here is a path
  of ordinary bond percolation on the same open edges, so `Θ(p)` is at most the ordinary bond
  percolation probability, which vanishes for `p ≤ 1/2`. (If the two directions of a horizontal
  edge were open independently, the comparison in (1) would not be automatic.)
- The cluster of the origin is the set of vertices reachable from the origin along open edges,
  crossed in the allowed directions; "infinite cluster" means this set is infinite.
- The inequality. By the question's own remark (1), `p_c ≥ 1/2`, so `p_c < 1/2` is impossible;
  the question's emphasis is on strictness, and its comparison (2) with oriented percolation is
  a strict inequality `p_c > 1/2`. We therefore state the strict inequality `1/2 < p_c`, which
  is the open part (given (1), it is equivalent to `p_c ≠ 1/2`).
- The product measure is Mathlib's `ProbabilityTheory.setBernoulli` on the set of all edges: a
  random set of open edges, each edge in it independently with probability `p`.
-/

namespace OMA.S_mo_116117

open MeasureTheory ProbabilityTheory unitInterval

/-- Edges of `ℤ²`: `(v, false)` is the horizontal edge from `v` to `v + (1, 0)`,
`(v, true)` is the vertical edge from `v` to `v + (0, 1)`. -/
abbrev Edge := (ℤ × ℤ) × Bool

/-- One allowed move from `u` to `w` when `ω` is the set of open edges: right or left along an
open horizontal edge, or up along an open vertical edge. -/
def Step (ω : Set Edge) (u w : ℤ × ℤ) : Prop :=
  (w = u + (1, 0) ∧ (u, false) ∈ ω) ∨
  (u = w + (1, 0) ∧ (w, false) ∈ ω) ∨
  (w = u + (0, 1) ∧ (u, true) ∈ ω)

/-- The cluster of the origin: the vertices reachable from `(0, 0)` by allowed moves. -/
def cluster (ω : Set Edge) : Set (ℤ × ℤ) :=
  {w | Relation.ReflTransGen (Step ω) (0, 0) w}

/-- `Θ(p)`: the probability that the cluster of the origin is infinite, when each edge is open
independently with probability `p`. -/
noncomputable def theta (p : I) : ℝ :=
  (setBernoulli (Set.univ : Set Edge) p {ω | (cluster ω).Infinite}).toReal

/-- `p_c`: the supremum of the `p ∈ [0, 1]` with `Θ(p) = 0`. -/
noncomputable def pc : ℝ :=
  sSup ((fun p : I => (p : ℝ)) '' {p | theta p = 0})

/-- The critical value of two-dimensional semi-oriented percolation is strictly above `1/2`. -/
theorem main : (1 / 2 : ℝ) < pc := by
  sorry

/-- Sanity check: with every edge open, the origin can move up. -/
example : Step Set.univ (0, 0) (0, 1) := by
  right; right
  exact ⟨by simp, trivial⟩

end OMA.S_mo_116117
