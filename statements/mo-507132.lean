import Mathlib

/-!
# Approximating a generator of the second homotopy group by smooth embeddings

MathOverflow question by Dmitry K., https://mathoverflow.net/questions/507132

The domain is the standard unit sphere in Euclidean three-space. The target is
a closed, path-connected smooth four-manifold, with a metric inducing its
topology. Its fundamental group is nontrivial at the image of the chosen base
point. The statement addresses the general question before the optional Kähler
and self-intersection assumptions in the post.

Since the second homotopy group of the sphere is infinite cyclic, the class of
the map is a generator exactly when its induced map on second homotopy groups
is surjective. This is expressed using postcomposition on based cubical loops
and homotopy relative to the cube boundary. Approximation means uniform
approximation in the target metric, equivalently approximation in the
compact-open topology on maps from the sphere. A smooth embedding is a
topological embedding that is also a smooth immersion.
-/

namespace OMA.S_mo_507132

open scoped ContDiff Manifold Topology

universe u

private abbrev Sphere2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

private def postcompose {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (f : C(X, Y)) (loop : GenLoop (Fin 2) X x) : GenLoop (Fin 2) Y (f x) :=
  ⟨f.comp loop.val, fun t ht => congrArg f (loop.property t ht)⟩

theorem main :
    ∀ (M : Type u) [MetricSpace M] [CompactSpace M] [PathConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
      (p : Sphere2) (f : C(Sphere2, M)),
      Nontrivial (FundamentalGroup M (f p)) →
      (∀ q : GenLoop (Fin 2) M (f p), ∃ r : GenLoop (Fin 2) Sphere2 p,
        GenLoop.Homotopic (postcompose f r) q) →
      ∀ ε : ℝ, 0 < ε → ∃ e : Sphere2 → M,
        Topology.IsEmbedding e ∧ Manifold.IsImmersion (𝓡 2) (𝓡 4) ∞ e ∧
          ∀ x, dist (e x) (f x) < ε := by
  sorry

end OMA.S_mo_507132
