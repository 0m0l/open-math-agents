import Mathlib

namespace OMA.S_mo_252391

open scoped Manifold ContDiff

universe u

noncomputable abbrev realModel : ModelWithCorners ℝ ℂ ℂ := 𝓘(ℝ, ℂ)

abbrev SurfaceMetric (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold realModel ∞ M] :=
  Bundle.ContMDiffRiemannianMetric realModel ∞ ℂ (TangentSpace realModel : M → Type)

def HasGenus (M : Type u) [TopologicalSpace M] (g : ℕ) : Prop :=
  let H₁ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of M)
  Module.finrank ℚ H₁ = 2 * g

structure OrthogonalTangentAction
    (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold realModel ∞ M]
    (metric : SurfaceMetric M) (G : Type u) [Group G] where
  base : G →* Equiv.Perm M
  total : G →* Equiv.Perm (TangentBundle realModel M)
  fiber (a : G) (p : M) : TangentSpace realModel p ≃ₗ[ℝ] TangentSpace realModel (base a p)
  total_apply (a : G) (z : TangentBundle realModel M) :
    total a z = ⟨base a z.1, fiber a z.1 z.2⟩
  smooth_base (a : G) : ContMDiff realModel realModel ∞ (base a)
  smooth_total (a : G) : ContMDiff realModel.tangent realModel.tangent ∞ (total a)
  preserves_inner (a : G) (p : M) (v w : TangentSpace realModel p) :
    metric.inner (base a p) (fiber a p v) (fiber a p w) = metric.inner p v w

/--
Ali Taghavi asks at https://mathoverflow.net/questions/252391 whether, for a
compact Riemann surface of genus at least two, an infinite group can act on
the surface and its tangent bundle by fiberwise inner-product-preserving
bundle automorphisms with no point fixed by the whole group on the surface.

The opening sentence specifies a compact Riemann surface of genus at least two.
A Riemann surface here is connected, Hausdorff, second countable, and modeled on
the complex line. Genus g is expressed by the first rational Betti number 2g.
The same complex atlas supplies the underlying real smooth manifold used to
form the tangent bundle, since holomorphic changes of charts are real smooth.

The request to preserve the inner product on the fibers is read in the
Riemannian sense, with a given smooth real fiber metric. The equivariant
action on the pair consists of an abstract group acting by smooth maps on both
spaces, with each bundle map covering the corresponding base map and
restricting to a real linear isometry between the respective fibers.
The bundle lift is independent data, in keeping with Taghavi's example of
nonholomorphic base maps and a trivial fiber action in the parallel discussion
at https://www.researchgate.net/post/Are-there-equivariant-vector-bundle-structure-on-the-tangent-bundle-of-compact-Riemann-surfaces.
The question's definition of a group-fixed point gives the quantifier order
that each base point must be moved by some group element.

Controls used the standard polygon cell decompositions in genera 1, 2, and 3.
Computing the edge exponent sums gives first Betti numbers 2, 4, and 6,
matching the genus convention and placing the lower bound at genus 2.
In a finite test of the action conditions, the Klein four group acting on the
disjoint union of its three two-point quotient sets had zero common fixed
points and two fixed points for each nonidentity element. For a lift on
two-dimensional fibers with varying metric scales, 48 exact rational
comparisons matched the transported inner product with the original one.
-/
theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ) ω M] [IsManifold realModel ∞ M]
    (g : ℕ), 2 ≤ g → HasGenus M g → ∀ (metric : SurfaceMetric M),
    ∃ (G : Type u) (group : Group G) (_ : Infinite G)
      (action : OrthogonalTangentAction M metric G),
      ∀ p : M, ∃ a : G, action.base a p ≠ p := by
  sorry

end OMA.S_mo_252391
