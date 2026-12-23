import Mathlib

/-!
# MathOverflow 257327 — Extension of abelian topological groups by R and R^omega

Source: https://mathoverflow.net/questions/257327
Credit: @Andyi955

Let `G` be an abelian Hausdorff topological group and let `N` be a closed subgroup of `G`.
Assume that `N` is isomorphic as a topological group to `(ℝ, +)` and that the quotient `G ⧸ N`
is isomorphic as a topological group to `(ℝ^ω, +)` (the countable product of copies of `ℝ`
equipped with the product topology). Does this imply that `G` is isomorphic as a topological
group to `(ℝ^ω, +)`?

## Encoding

* `G : Type` is equipped with `[AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]`
  and `[T2Space G]`.
* `N : AddSubgroup G` carries the subspace topology and additive subgroup structure, with
  `IsClosed (N : Set G)`.
* Topological group isomorphism is Mathlib's `ContinuousAddEquiv` (`≃ₜ+`), and the countable
  product `(ℝ^ω, +)` is `ℕ → ℝ` with its standard product topology and pointwise addition.
-/

namespace OMA.S_mo_257327

/-- If `G` is an abelian Hausdorff topological group with a closed subgroup `N ≃ₜ+ ℝ` such that
`G ⧸ N ≃ₜ+ (ℕ → ℝ)`, then `G ≃ₜ+ (ℕ → ℝ)`. -/
theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
      (N : AddSubgroup G),
      IsClosed (N : Set G) →
      Nonempty (N ≃ₜ+ ℝ) →
      Nonempty ((G ⧸ N) ≃ₜ+ (ℕ → ℝ)) →
      Nonempty (G ≃ₜ+ (ℕ → ℝ)) := by
  sorry

end OMA.S_mo_257327
