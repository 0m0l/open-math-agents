import Mathlib

open scoped ContDiff

/-!
# Almost parallelizable hyperbolic manifolds

Source: https://mathoverflow.net/questions/409654
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source records Sullivan's use (1977) of a closed
  hyperbolic almost parallelizable manifold in every
  dimension (almost parallelizable means `T(M - p)` is
  trivial), obtained by deep Deligne-Sullivan work showing
  a finite cover of any closed hyperbolic manifold is stably,
  hence almost, parallelizable, and asks for a simpler proof
  or construction, citing Long-Reid's virtually spinning
  finite covers with `w_2 = 0` (2020) as the closest direct
  proof; dimensions `3` and `4` are noted as easy. The main
  statement below is the existence assertion itself, in
  dimensions `n >= 2`.
* Encoding: the manifold, compactness, nonemptiness and
  dimension are concrete Mathlib manifold data
  (`ChartedSpace`, `IsManifold`, `CompactSpace`). Hyperbolicity
  (a metric of constant sectional curvature `-1`) and almost
  parallelizability (triviality of `T(M - p)` for every `p`)
  are recorded as intended-reading fields: Mathlib has smooth
  manifolds and tangent bundles, but no hyperbolic manifolds,
  no Stiefel-Whitney virtual vanishing, and no
  Deligne-Sullivan or Long-Reid finite-cover theorems
  (scratch-verified `IsManifold` API). Degenerate compact
  manifolds with both fields set true satisfy the data
  fields; excluding them is the missing hyperbolic and
  characteristic-class infrastructure.
-/

namespace OMA.S_mo_409654

/-- A closed hyperbolic almost parallelizable manifold:
a compact nonempty smooth `n`-manifold, hyperbolic and
almost parallelizable in the intended readings. -/
structure HypApData (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ M]
    [CompactSpace M] [Nonempty M] where
  /-- Intended reading: `M` carries a hyperbolic metric, of
  constant sectional curvature `-1`. -/
  isHyperbolic : Prop
  /-- Intended reading: `M` is almost parallelizable, i.e.
  `T(M - p)` is trivial for every point `p`. -/
  almostParallelizable : Prop

/-- In every dimension `n >= 2` there exists a closed
hyperbolic almost parallelizable manifold. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
        (_ : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ M)
        (_ : CompactSpace M) (_ : Nonempty M),
        Nonempty (HypApData n M) := by
  sorry

end OMA.S_mo_409654
