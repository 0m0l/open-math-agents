import Mathlib

namespace OMA.S_mo_330051

open Bundle
open scoped BigOperators ContDiff ENNReal Manifold NNReal

/-- The intrinsic extended distance of a Euclidean simplicial complex. Each step
is the straight segment between two points of a common closed simplex. -/
noncomputable def simplexPathEDist {m : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (x y : K.space) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : Fin (n + 1) → K.space)
    (_ : p 0 = x) (_ : p (Fin.last n) = y)
    (_ : ∀ i : Fin n, ∃ s ∈ K.faces,
      (p i.castSucc).val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin m))) ∧
      (p i.succ).val ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin m)))),
    ∑ i : Fin n, edist (p i.castSucc).val (p i.succ).val

/--
MathOverflow question by Omalley, https://mathoverflow.net/questions/330051.
Every compact smooth Riemannian manifold admits a finite simplicial
triangulation whose intrinsic Euclidean path metric is bilipschitz equivalent
to the Riemannian distance.

The first sentence uses the unqualified term smooth Riemannian manifold.
We use finite-dimensional real charts without boundary and a smooth tangent
inner product. Bowditch's Theorem 1.1 uses this convention and treats manifolds
with boundary separately in Theorem 1.3.

The sentence about the usual metric on each simplex uses regular Euclidean
simplices with unit edges, the standard structure in Bowditch's Theorem 1.1.
The realization is the union of the closed simplices of a geometric complex
with finitely many faces. The path distance is the infimum over finite
chains of segments in these simplices, with the Euclidean length of each
segment. It agrees with the Euclidean distance on each simplex.

The last sentence uses the distances coming from the two length structures.
We use extended distances on both sides, so points in distinct components
are at infinite distance and the same finite bilipschitz constant works on
every component. The equivalence is expressed by a homeomorphism with bounds
in both directions.

Numerical controls compared simplex-chain distances to 0.5 on a single
unit edge, to 0.75 across a two-edge seam with distances 0.25 and 0.5 from
the joint, and to shorter-arc distances on a circumference-3 circle using
the boundary of a unit equilateral triangle. Two isolated vertices gave
zero self-distance and infinite distance between vertices.

The affirmative answer cites Bowditch, https://mathoverflow.net/a/473192.
-/
theorem main :
    ∀ {n : ℕ} (M : Type*) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M] [CompactSpace M],
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
      K.faces.Finite ∧
      (∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → dist a b = 1) ∧
      ∃ (f : M ≃ₜ K.space) (C : ℝ≥0), 1 ≤ C ∧
        ∀ x y : M,
          simplexPathEDist K (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ∧
          edist x y ≤ (C : ℝ≥0∞) * simplexPathEDist K (f x) (f y) := by
  sorry

end OMA.S_mo_330051
