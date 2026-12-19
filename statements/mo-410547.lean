import Mathlib

/-!
# Riemannian homogeneity of compact smooth homogeneous manifolds

Source: https://mathoverflow.net/questions/410547 (Ian Gershon Teixeira, 2021-12-11; CC BY-SA).
Credit: @Toolbloxindex

The hypotheses are that $M$ is compact, a finite-dimensional Lie group acts smoothly
and transitively on $M$, and the commutator subgroup of $\pi_1(M)$ is finite.
The question asks, “Then can we conclude that there exists some homogeneous metric $ g $ on $ M $ (i.e. the isometry group $ Iso(M,g) $ acts transitively on $ M $)?”

Conventions: Both manifolds are real, Hausdorff, second countable, and modeled without
boundary on Mathlib’s Euclidean spaces indexed by `Fin n` for dimensions `n : ℕ`,
including zero. Their carriers are in `Type`. Smooth means `C^∞`. Neither manifold
nor Lie group is required to be connected. The base point of `FundamentalGroup`
is arbitrary, and transitivity identifies the groups at different base points.
`Finite` applies to the carrier of `commutator`. The Lie group and its smooth
`MulAction` are existential, with no compactness assumption on the group.
A metric is a `Bundle.ContMDiffRiemannianMetric` on the tangent bundle.
Its isometries are smooth self-diffeomorphisms that preserve the fiberwise inner
products by their derivatives.

Not stated here: The forward implication, the edits’ exclusions and dimension claims
about counterexamples, and the proposed mapping-torus example and maximal-compact
subgroup formulation discussed below the question.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_410547

/-- Smooth homogeneity under a finite-dimensional real Lie group. -/
def SmoothHomogeneous (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  ∃ (d : ℕ) (G : Type) (group : Group G) (topology : TopologicalSpace G),
    letI := group
    letI := topology
    ∃ (_ : T2Space G) (_ : SecondCountableTopology G)
        (charts : ChartedSpace (EuclideanSpace ℝ (Fin d)) G),
      letI := charts
      ∃ (_ : LieGroup (𝓡 d) ∞ G) (action : MulAction G M),
        letI := action
        ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M ∧ MulAction.IsPretransitive G M

/-- A smooth Riemannian metric whose metric-preserving diffeomorphisms act transitively. -/
def RiemannianHomogeneous (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) (M := M)),
    ∀ x y : M, ∃ f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞,
      f x = y ∧
        ∀ (z : M) (u v : TangentSpace (𝓡 n) z),
          g.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z u) (mfderiv (𝓡 n) (𝓡 n) f z v) =
            g.inner z u v

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] (p : M),
    (SmoothHomogeneous n M →
      (Finite ↥(commutator (FundamentalGroup M p)) → RiemannianHomogeneous n M)) := by
  sorry

end OMA.S_mo_410547
