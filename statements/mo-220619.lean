import Mathlib

/-!
# Tangential fixed-point embeddings of odd-dimensional spheres

Source: https://mathoverflow.net/questions/220619
Question by Ali Taghavi (2015-10-11), MathOverflow, CC BY-SA.
Credit: @EHRobinson

This states the positive answer to the source's final explicit question:
whether S^(2n+1) admits an embedding into some Euclidean space with the
tangential fixed-point property. The dimension parameter n ranges over
natural numbers, and the ambient dimension may depend on n.

We use the standard smooth reading of "embedding" in this differential-
geometric question: a smooth topological embedding with injective differential.
The tangent planes are parallel precisely when their direction subspaces in
Euclidean space agree. These subspaces are the ranges of the differentials of
the embedding. No orientation of the tangent planes is required.

Self-maps are only assumed continuous, exactly as in the source. Writing them
on the sphere rather than its embedded image is equivalent by the embedding's
homeomorphism onto its image. The sphere is already compact and orientable.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_220619

/-- The standard d-dimensional unit sphere, with Mathlib's smooth structure. -/
abbrev Sphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The usual finite-dimensional criterion for a smooth embedding. -/
def SmoothEmbedding {d N : ℕ} (e : Sphere d → EuclideanSpace ℝ (Fin N)) : Prop :=
  ContMDiff (𝓡 d) (𝓡 N) ∞ e ∧
    Topology.IsEmbedding e ∧
      ∀ x, Function.Injective (mfderiv (𝓡 d) (𝓡 N) e x)

/-- The direction subspace of the embedded tangent plane at e(x). -/
noncomputable def tangentDirection {d N : ℕ}
    (e : Sphere d → EuclideanSpace ℝ (Fin N)) (x : Sphere d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.range (mfderiv (𝓡 d) (𝓡 N) e x).toLinearMap

/-- Every continuous self-map has a point with parallel tangent planes at
that point and its image. -/
def TangentialFixedPointProperty {d N : ℕ}
    (e : Sphere d → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ f : Sphere d → Sphere d, Continuous f →
    ∃ x : Sphere d, tangentDirection e x = tangentDirection e (f x)

/-- Positive formulation of the odd-sphere existence question in MO 220619. -/
theorem main :
    ∀ n : ℕ, ∃ N : ℕ, ∃ e : Sphere (2 * n + 1) → EuclideanSpace ℝ (Fin N),
      SmoothEmbedding e ∧ TangentialFixedPointProperty e := by
  sorry

end OMA.S_mo_220619
