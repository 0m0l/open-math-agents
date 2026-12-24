import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Mostow-Palais equivariant embedding for manifolds with corners

Source: https://mathoverflow.net/questions/434857

Let `M` be a compact smooth (`C^∞`) manifold with corners and let `G` be a connected compact
smooth Lie group acting smoothly on `M`. Does there exist a smooth `G`-equivariant embedding
of `M` into some finite-dimensional real orthogonal representation of `G`?
-/

namespace OMA.S_mo_434857

open scoped Manifold ContDiff

universe u v

theorem main :
    ∀ (d n : ℕ) (G : Type u) (M : Type v)
      [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
      [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanQuadrant n) M]
      [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
      [MulAction G M],
      ContMDiff
        (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod (modelWithCornersEuclideanQuadrant n))
        (modelWithCornersEuclideanQuadrant n) ∞
        (fun p : G × M => p.1 • p.2) →
      ∃ (N : ℕ)
        (ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)))
        (f : M → EuclideanSpace ℝ (Fin N)),
        ContMDiff
          (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          (fun p : G × EuclideanSpace ℝ (Fin N) => ρ p.1 p.2) ∧
        ContMDiff
          (modelWithCornersEuclideanQuadrant n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
        Topology.IsEmbedding f ∧
        (∀ x : M, Function.Injective
          (mfderiv (modelWithCornersEuclideanQuadrant n)
            𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)) ∧
        (∀ (g : G) (x : M), f (g • x) = ρ g (f x)) := by
  sorry

end OMA.S_mo_434857
