import Mathlib

/-!
# Second countability and partitions of unity on Banach manifolds

Source: https://mathoverflow.net/questions/242657

The question asks whether second countability is necessary to define an
infinite-dimensional Banach manifold, and how to obtain differentiable
partitions of unity in the infinite-dimensional setting. We formalize the two
answers from the comments:

* An infinite-dimensional Banach space can itself be a smooth manifold without
  being second countable. The example is the real Hilbert space `ℓ²(ℝ)` with
  an uncountable index set.
* A Hausdorff paracompact smooth manifold modeled on a separable real Hilbert
  space admits a smooth partition of unity subordinate to each open cover.

Subordination means that the closed support of each function lies in its
assigned open set. The supports are locally finite, and the nonnegative
functions sum to one everywhere. Bounded or compact support is not required.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff lp

namespace OMA.S_mo_242657

universe u v w

/-- The Hilbert sum of a real line for each real index. -/
abbrev UncountableHilbert := lp (fun _ : ℝ => ℝ) 2

/-- Every indexed open cover has a smooth partition of unity with the same indices. -/
def HasSmoothPartitions (E : Type u) (M : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ (ι : Type w) (U : ι → Set M), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ f : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ, f.IsSubordinate U

theorem main :
    CompleteSpace UncountableHilbert ∧
    IsManifold 𝓘(ℝ, UncountableHilbert) ∞ UncountableHilbert ∧
    ¬ FiniteDimensional ℝ UncountableHilbert ∧
    ¬ SecondCountableTopology UncountableHilbert ∧
    (∀ (E : Type u) (M : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [SeparableSpace E] [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ParacompactSpace M],
        HasSmoothPartitions.{u, v, w} E M) := by
  sorry

end OMA.S_mo_242657
