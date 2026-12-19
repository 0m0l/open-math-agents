import Mathlib

/-!
# Compressing a hypersurface on the sphere

Eduardo Longa asked this question at https://mathoverflow.net/questions/236353.
Credit: @evnsnclr

The final question asks whether every compact, connected, orientable hypersurface in the
northern hemisphere of the unit sphere with nowhere zero principal curvatures has a
diffeomorphic copy in that hemisphere with every absolute principal curvature greater than 1.

The first sentence describes a hypersurface of the sphere, so we use a smooth embedded
manifold without boundary, of dimension `n` in the unit sphere in real Euclidean space of
dimension `n + 2`. A smooth unit normal tangent to the sphere records orientability.
The source places no explicit lower bound on `n`. The sentence placing the hypersurface in
`S_+` uses the open northern hemisphere convention, with positive last coordinate.
Longa and Ripoll use the same notation and establish the claimed copy in the proof of
Theorem 1.4 at https://arxiv.org/pdf/1609.02099#page=10.

The sentence requiring nonzero principal curvatures is encoded using the eigenvector
equation for the shape operator, i.e., the negative differential of the spherical unit
normal along the hypersurface. Reversing the normal reverses the curvature signs.
The final sentence's diffeomorphic copy is the image of a second embedding of the same
smooth manifold, with the induced smooth structure on each image.

Not stated here: the more informal question about compression towards the pole and the
request for a proof without an explicit ambient map. The final question specifies the
existence claim and its curvature threshold directly.

Numerical control: for geodesic circles and 2-spheres of radii π/6, π/4, and π/3 about
the north pole, central differences of the embedding and outward normal in two sample
directions gave curvatures agreeing with −cot(radius) within 10⁻⁹. The three radii
give absolute curvatures above, at, and below 1, respectively.
-/

namespace OMA.S_mo_236353

open scoped Manifold ContDiff

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]

/-- An orientable smooth embedded hypersurface in the open northern unit hemisphere,
with a choice of spherical unit normal. -/
structure NorthernHypersurface (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  toFun : M → Euc (n + 2)
  smooth : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) ∞ toFun
  embedding : Topology.IsEmbedding toFun
  immersion : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) toFun x)
  onSphere : ∀ x, ‖toFun x‖ = 1
  northern : ∀ x, 0 < toFun x (Fin.last (n + 1))
  normal : M → Euc (n + 2)
  normalSmooth : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) ∞ normal
  normalUnit : ∀ x, ‖normal x‖ = 1
  normalInSphere : ∀ x, inner ℝ (normal x) (toFun x) = 0
  normalOrthogonal : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, Euc n) x),
    inner ℝ (normal x) (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) toFun x v) = 0

/-- A principal curvature is an eigenvalue of the spherical shape operator. -/
def IsPrincipalCurvature (f : NorthernHypersurface n M) (x : M) (k : ℝ) : Prop :=
  ∃ v : TangentSpace 𝓘(ℝ, Euc n) x, v ≠ 0 ∧
    -(mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) f.normal x v) =
      k • mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) f.toFun x v

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold 𝓘(ℝ, Euc n) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (f : NorthernHypersurface n M),
    (∀ x k, IsPrincipalCurvature f x k → k ≠ 0) →
    ∃ g : NorthernHypersurface n M, ∀ x k, IsPrincipalCurvature g x k → 1 < |k| := by
  sorry

end OMA.S_mo_236353
