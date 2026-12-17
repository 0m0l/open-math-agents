import Mathlib

namespace OMA.S_mo_362450

open scoped Manifold ContDiff Pointwise

def centerIdentityComponent (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  Subtype.val '' connectedComponent (1 : Subgroup.center G)

/-- The first derived ideal of the Lie algebra, viewed as a tangent subspace. -/
noncomputable def derivedLieSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : LieGroup 𝓘(ℝ, E) 3 G)
  exact (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) 1).toSubmodule

/--
Source: https://mathoverflow.net/questions/362450
Asker: A beginner mathmatician
Credit: @evnsnclr

A compact connected Lie group is the product of the identity component of its
center and the analytic subgroup whose Lie algebra is the derived ideal.

In the sentence beginning *Let G be a compact connected Lie group*, Lie group
has its usual finite-dimensional real, smooth, Hausdorff, second-countable
meaning. The sentence defining the analytic subgroup is expressed by a
connected Lie group S with an injective smooth immersion homomorphism i into G.
Its image is the subgroup. Since i sends identity to identity, the range of
its differential there is a subspace of the Lie algebra of G and equals its
first derived ideal. The sentence stating the product equality takes the
identity component in the center, with its subspace topology, and uses the
pointwise product in the displayed order.

Not stated here: the covering group argument and the preliminary Lie-algebra
decomposition, which the question gives as background to the product equality.

Numerical controls used five points of U(1) and 125 parameter choices each for
SU(2) and U(2). For U(1) the derived factor was 1. For SU(2) the central factor
was the identity matrix. For U(2) the central factor was a scalar matrix formed
with a square root of the determinant, and the derived factor was the matrix
divided by that scalar. The products agreed with the inputs to within 10⁻¹².
The tested derived-factor determinants and the U(2) derived-factor unitarity
agreed to the same tolerance.
-/
theorem main :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Type*) [Group S] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace F S]
    [LieGroup 𝓘(ℝ, F) ∞ S]
    (i : S →* G), Function.Injective i →
    Manifold.IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i →
    LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i (1 : S)).toLinearMap =
      derivedLieSubspace G →
    (Set.univ : Set G) = centerIdentityComponent G * (i.range : Set G) := by
  sorry

end OMA.S_mo_362450
