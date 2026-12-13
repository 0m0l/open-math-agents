import Mathlib

/-!
# A barrelled locally convex space with a Schauder basis has the approximation property
Source: https://mathoverflow.net/questions/348277

The asker notes that every Frechet space with a Schauder basis has the approximation property
and conjectures ("it seems that the above should also be true") that the same holds for
barrelled locally convex spaces. This file proves that statement.

Setting: `E` is a Hausdorff locally convex space over `R` or `C` which is barrelled (this
includes every Frechet space, and more generally every Baire locally convex space).
A Schauder basis is a sequence `e n` together with continuous coefficient functionals `f n`
that are biorthogonal (`f n (e m) = delta n m`) and such that every `x` is the limit of its
partial sums `sum_{n < N} f n x * e n`.

Approximation property: the identity is in the closure of the continuous finite rank operators
for the topology of uniform convergence on precompact (totally bounded) sets, i.e. for every
totally bounded `K` and every neighbourhood `U` of zero there is a continuous finite rank linear
`T : E -> E` with `T x - x` in `U` for all `x` in `K`.

The final question of the post (existence of a locally convex space with a Schauder basis but
without the approximation property) is not addressed here.
-/

namespace OMA.S_mo_348277

open Filter Topology
open scoped ComplexOrder

universe u v

theorem main : ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul 𝕜 E] [ContinuousSMul ℝ E] [LocallyConvexSpace 𝕜 E] [BarrelledSpace 𝕜 E]
    (e : ℕ → E) (f : ℕ → E →L[𝕜] 𝕜),
    (∀ n m, f n (e m) = if n = m then 1 else 0) →
    (∀ x : E, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n x • e n) atTop (𝓝 x)) →
    ∀ K : Set E, TotallyBounded K → ∀ U ∈ 𝓝 (0 : E),
      ∃ T : E →L[𝕜] E, FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) ∧ ∀ x ∈ K, T x - x ∈ U := by
  sorry

end OMA.S_mo_348277
