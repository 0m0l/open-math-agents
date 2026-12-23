import Mathlib

/-!
# Compact transitive actions on homogeneous manifolds

Source: https://mathoverflow.net/questions/410058 (Ian Gershon Teixeira, 2021-12-05; CC BY-SA).
Credit: @Toolbloxindex

Let a Lie group $ G $ act transitively on a connected compact manifold $ M $,
and suppose the commutator subgroup of $ \pi_1(M) $ is finite.
Then can we conclude that there exists some compact group $ K $ (probably related to the maximal compact subgroup of $ G $) which acts transitively on $ M $?

Conventions: The manifold is a Hausdorff, second-countable topological manifold
without boundary, given by a `ChartedSpace` over `EuclideanSpace ℝ (Fin m)`.
The Lie group is a Hausdorff, second-countable real smooth manifold with smooth
group operations, using `LieGroup` at regularity `∞`.
Both dimensions range over `ℕ`, including zero. The fundamental group is
`FundamentalGroup M x` at an arbitrary basepoint `x` of the connected manifold.
The commutator subgroup is Mathlib's `commutator`, with finiteness of its carrier
expressed by `Finite`. Actions are left `MulAction`s, jointly continuous by
`ContinuousSMul` and transitive by `MulAction.IsPretransitive`. The witness is a
compact Hausdorff topological group, using `CompactSpace`, `T2Space`, and
`IsTopologicalGroup`. Its carrier can live in the universe of `M` by taking the
image of the action in the homeomorphism group of `M`.

Not stated here: the opening implication from a compact transitive action to a
finite commutator subgroup, the cited result under the stronger assumption that
the whole fundamental group is finite, or any particular relationship between
`K` and a maximal compact subgroup of `G`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_410058

universe u v

theorem main :
    ∀ (m : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [ConnectedSpace M] [CompactSpace M] (x : M)
      (g : ℕ) (G : Type v) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin g)) G]
      [LieGroup (𝓡 g) ∞ G]
      [MulAction G M] [ContinuousSMul G M] [MulAction.IsPretransitive G M],
      (Finite ↥(commutator (FundamentalGroup M x)) →
        ∃ (K : Type u) (groupK : Group K) (topologyK : TopologicalSpace K),
          letI : Group K := groupK
          letI : TopologicalSpace K := topologyK
          T2Space K ∧ CompactSpace K ∧ IsTopologicalGroup K ∧
            (∃ actionK : MulAction K M,
              letI : MulAction K M := actionK
              ContinuousSMul K M ∧ MulAction.IsPretransitive K M)) := by
  sorry

end OMA.S_mo_410058
