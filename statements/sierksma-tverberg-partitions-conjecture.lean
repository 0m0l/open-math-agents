import Mathlib

/-!
# Sierksma's conjecture on the number of Tverberg partitions (Dutch cheese problem)

Source: https://arxiv.org/abs/2604.18485
Credit: @theopavlove

Sierksma (1979). For `1 <= r` and any `d`, every set of `(r - 1) * (d + 1) + 1` points of `R^d`
has at least `((r - 1)!)^d` Tverberg partitions, that is, unordered partitions of the point set
into `r` nonempty parts whose convex hulls have a common point. Tverberg's theorem guarantees at
least one such partition; the bound `((r - 1)!)^d` is attained. The only settled non-trivial case
is `d = 2`, `r = 3` (seven points in the plane, four partitions: `((3 - 1)!)^2 = 4`), for which the
source gives an elementary proof.

Conventions of this statement.

* The point configuration is `x : Fin n -> EuclideanSpace R (Fin d)` with `n = (r - 1) * (d + 1) + 1`,
  the points being the values of `x`; this is the number of points in the source. Same quantifiers
  and range: the statement holds for every such `x`, with no general position hypothesis (the
  source and the problem page state the bound for every set of that many points; the general
  position form that appears in the literature is the weaker statement).
* A partition of the `n` points into `r` nonempty parts is coded as a function
  `P : Fin r -> Finset (Fin n)`: the parts are nonempty, pairwise disjoint, and cover all points
  (see `IsTverbergPartition`).
* Such a `P` is a Tverberg partition when the convex hulls `convexHull R (x '' (P i))`, `i : Fin r`,
  have a common point `z`.
* The source counts *unordered* partitions. This file codes them as functions `Fin r -> Finset`,
  so each unordered partition into `r` nonempty parts is coded exactly `r!` times: its `r` parts are
  nonempty and hence distinct, so they can be indexed by `Fin r` in exactly `r!` ways. Therefore
  the claim that there are at least `((r - 1)!)^d` unordered Tverberg partitions is stated as
  `r! * ((r - 1)!)^d <= #{coded Tverberg partitions}`.
* The hypothesis `1 <= r` only rules out the empty partition count: for `r = 0` the number
  `(r - 1) * (d + 1) + 1` collapses to `1` while no partition into `0` parts exists. The source's
  conjecture is about partitions into `r >= 1` parts.

Not proved here: the body of `main` stays `sorry`.
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

/-- `P : Fin r -> Finset (Fin n)` is a partition of the point set coded by `x : Fin n -> R^d` into
`r` nonempty parts whose convex hulls have a common point: the Tverberg partitions of `x`. -/
def IsTverbergPartition {d r n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (P : Fin r → Finset (Fin n)) : Prop :=
  (∀ i, (P i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ k, ∃ i, k ∈ P i) ∧
    ∃ z : EuclideanSpace ℝ (Fin d), ∀ i, z ∈ convexHull ℝ (x '' (P i : Set (Fin n)))

/-- The set of coded Tverberg partitions of `x`; every unordered Tverberg partition into `r` parts
appears here exactly `r!` times (see the module docstring). -/
def tverbergPartitionSet {d r n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Fin r → Finset (Fin n)) :=
  {P | IsTverbergPartition x P}

theorem main :
    ∀ (d r : ℕ), 1 ≤ r →
      ∀ x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
        r.factorial * (r - 1).factorial ^ d ≤
          Set.ncard (tverbergPartitionSet (d := d) (r := r) x) := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture
