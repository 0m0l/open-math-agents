import Mathlib

/-!
# Time-smoothing of an isotopy

Source: https://mathoverflow.net/questions/495395 (Mirko, 2025-05-29; CC BY-SA).
Credit: @Toolbloxindex

Given a continuous embedding of smooth manifolds that admits an isotopy to a smooth
embedding, the question is: can we assume that $h(x,\cdot) \colon I \to M$ is smooth for every fixed $x \in N$?

Conventions: The source and target are finite-dimensional Hausdorff second-countable real
smooth manifolds without boundary, represented by ChartedSpace and IsManifold with
Euclidean models indexed by natural dimensions. The time interval is unitInterval,
the real closed interval [0,1]. An isotopy is jointly continuous and each time slice
satisfies Topology.IsEmbedding. It starts at the given embedding at time 0 and ends at
a Manifold.IsSmoothEmbedding at time 1, meaning a smooth immersion that is a topological
embedding. The conclusion allows a new isotopy and any smooth endpoint. Each fixed-point
trajectory is C^∞ on the closed interval, expressed using ContMDiffOn on [0,1] and
Set.projIcc to present the trajectory as a function on ℝ.

Not stated here: The dimension example as a sufficient condition for the existence of an
ordinary smoothing isotopy, and the request for help with the classical literature.
-/

namespace OMA.S_mo_495395

open scoped Manifold ContDiff

/-- A continuous family of embeddings on the unit interval that starts at a given map
and ends at a smooth embedding. -/
def IsSmoothingIsotopy
    (n m : ℕ) {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    (h : N → M) (F : N × unitInterval → M) : Prop :=
  Continuous F ∧
    (∀ t : unitInterval, Topology.IsEmbedding (fun x => F (x, t))) ∧
    (∀ x, F (x, 0) = h x) ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (fun x => F (x, 1))

theorem main :
    ∀ (n m : ℕ) (N M : Type*)
      [TopologicalSpace N] [TopologicalSpace M] [T2Space N] [T2Space M]
      [SecondCountableTopology N] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
      (h : N → M),
      (Topology.IsEmbedding h →
        ((∃ F : N × unitInterval → M, IsSmoothingIsotopy n m h F) →
          (∃ G : N × unitInterval → M, IsSmoothingIsotopy n m h G ∧
            ∀ x : N, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
              (fun t => G (x, Set.projIcc 0 1 zero_le_one t)) unitInterval))) := by
  sorry

end OMA.S_mo_495395
