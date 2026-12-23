import Mathlib

/-!
# A compact set covered locally, but not globally, by smooth three-dimensional submanifolds

Source: https://mathoverflow.net/questions/48769
Credit: @pankajarm

What is asked: K is a compact subset of R^N, N very large, such that every point of K has a
neighbourhood in K lying in some smooth l-dimensional submanifold of R^N, l fixed and not very
large. Must all of K lie in one smooth l-dimensional submanifold? (The asker notes that the answer
is yes when K is in addition a topological l-manifold with boundary, and asks about the general
case.)

What is stated: the answer is no in general. For l = 3 and every ambient dimension N >= 4 there
is a compact K in R^N that is locally contained in smooth 3-dimensional submanifolds but is not
contained in any single smooth 3-dimensional submanifold of R^N.

Reading choices:
* R^N is `EuclideanSpace ℝ (Fin N)`.
* A smooth l-dimensional submanifold is a smooth embedded submanifold without boundary: around
  each of its points there is a smooth chart of R^N (an open partial homeomorphism of R^N that is
  C^infinity, with C^infinity inverse) carrying the submanifold, inside the chart domain, onto
  the points sent into an l-dimensional linear subspace. No closedness, connectedness,
  compactness or orientability is required, so the global conclusion excludes every such
  submanifold, which makes the negative answer as strong as possible; the local hypothesis is
  read with the same notion.
* A neighbourhood of x in K is K intersected with an open set of R^N containing x.
* Smoothness is `ContDiffOn ℝ ∞` (C^infinity, not analytic).
* One dimension l = 3, small compared with N, with every N >= 4 covered, already settles the
  question negatively; the asker's extra hypothesis (K a manifold with boundary) is not assumed
  and indeed fails for the example.
-/

open scoped ContDiff

namespace OMA.S_mo_48769

/-- Euclidean space `ℝ^N`. -/
abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `S` is a smooth embedded `l`-dimensional submanifold of `ℝ^N` (without boundary, not
necessarily closed): it is straightened by smooth charts of `ℝ^N` onto `l`-dimensional linear
subspaces. -/
def IsSmoothSubmfd {N : ℕ} (l : ℕ) (S : Set (Rn N)) : Prop :=
  ∀ x ∈ S, ∃ φ : OpenPartialHomeomorph (Rn N) (Rn N), x ∈ φ.source ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    ∃ W : Submodule ℝ (Rn N), Module.finrank ℝ W = l ∧
      φ.source ∩ S = {y ∈ φ.source | φ y ∈ W}

/-- Every point of `K` has a neighbourhood in `K` lying in a smooth `l`-dimensional
submanifold. -/
def LocallyInSubmfd {N : ℕ} (l : ℕ) (K : Set (Rn N)) : Prop :=
  ∀ x ∈ K, ∃ U : Set (Rn N), IsOpen U ∧ x ∈ U ∧
    ∃ S : Set (Rn N), IsSmoothSubmfd l S ∧ K ∩ U ⊆ S

theorem main : ∀ N : ℕ, 4 ≤ N → ∃ K : Set (Rn N), IsCompact K ∧ LocallyInSubmfd 3 K ∧
    ∀ S : Set (Rn N), IsSmoothSubmfd 3 S → ¬ K ⊆ S := by sorry

end OMA.S_mo_48769
