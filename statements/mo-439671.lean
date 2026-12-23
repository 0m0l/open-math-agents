import Mathlib

/-!
# Do we have an equivariant version of integrability theorem of flat connections?

Source: https://mathoverflow.net/questions/439671 (Zhaoting Wei, 30 January 2023)
Credit: @sobrien032

"Then do we have a $G$-equivariant isomorphism taking $E$ to a $G$-equivariant
trivial bundle and $A$ to the product connection?"

`main` states the affirmative answer. Sebastian Goette gives the radial parallel transport
argument at https://mathoverflow.net/a/440347.

We use smooth finite-rank real and complex vector bundles, the usual settings for the
stated connection theorem. The model fiber of rank `r` is `Fin r → 𝕜`.
`Ball d` is the open Euclidean unit ball, and `SpecialOrthogonal d` consists of the
real orthogonal matrices with determinant one from Mathlib. The subgroup is finite
and acts by matrix multiplication on Euclidean space.

`ParallelAtlas` presents the pair (E, A) by a cover of the ball by open sets with smooth
parallel frames and locally constant linear transition matrices. This is the atlas
description of a flat vector bundle. In the curvature description, every smooth
curvature-zero connection has such local frames by applying Donaldson and Kronheimer,
The Geometry of Four-Manifolds, Theorem 2.2.1, on small translated and rescaled cubes.
Conversely the atlas gives the smooth bundle by gluing the local products and gives A
by gluing the ordinary derivatives, which agree on overlaps because the transitions
are locally constant. Each point uses one chart for its bare fiber coordinates.
Only coordinates on chart overlaps enter the cocycle and local constancy conditions.

The action is given by fiberwise linear isomorphisms covering the rotations and satisfying
the group action laws. Invariance of A says that the action has locally constant fiber
matrices in the parallel charts of its source and target. These formulas also give
smooth bundle maps, since the base maps are linear and the fiber matrices locally constant.
The fiber action on the target product is a linear representation `ρ`. The witness
`frame` is the inverse bundle isomorphism, from the product to E, over the identity.
Locally constant matrices in parallel charts are exactly what makes this a smooth
isomorphism carrying the product connection to A. The equation in
`EquivariantTrivialization` expresses equivariance for the diagonal action.

The quoted nonequivariant theorem and the discussion of coordinate ODEs are background
for the question. The claim only asks for the equivariant isomorphism.
-/

namespace OMA.S_mo_439671

open Set
open scoped Matrix

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Ball (d : ℕ) := Metric.ball (0 : Ambient d) 1

abbrev SpecialOrthogonal (d : ℕ) := Matrix.specialOrthogonalGroup (Fin d) ℝ

noncomputable def rotationIsometry {d : ℕ} (g : SpecialOrthogonal d) :
    Ambient d →ₗᵢ[ℝ] Ambient d where
  toLinearMap := Matrix.toLpLin 2 2 g.val
  norm_map' x := by
    let A := g.val
    have hAstar : star A * A = 1 := g.property.1.1
    have hA : Aᵀ * A = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hAstar
    change ‖Matrix.toLpLin 2 2 A x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [← Matrix.dotProduct_transpose_mulVec A (WithLp.ofLp x),
      Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

noncomputable def rotate {d : ℕ} (g : SpecialOrthogonal d) (x : Ball d) : Ball d :=
  ⟨rotationIsometry g x.val, by
    rw [Metric.mem_ball, dist_zero_right, (rotationIsometry g).norm_map]
    simpa only [Metric.mem_ball, dist_zero_right] using x.property⟩

def LocallyConstantOn {B H : Type*} [TopologicalSpace B] (f : B → H) (U : Set B) : Prop :=
  IsLocallyConstant (fun x : U => f x.val)

/-- The transition functions of local parallel frames, in the direction from i to j. -/
structure ParallelAtlas (B : Type*) [TopologicalSpace B] (H : Type*) [Group H]
    (ι : Type*) where
  baseSet : ι → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : B → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  transition : ι → ι → B → H
  transition_self : ∀ i x, x ∈ baseSet i → transition i i x = 1
  transition_comp : ∀ i j k x, x ∈ baseSet i → x ∈ baseSet j → x ∈ baseSet k →
    transition j k x * transition i j x = transition i k x
  locallyConstant_transition : ∀ i j,
    LocallyConstantOn (transition i j) (baseSet i ∩ baseSet j)

/-- The local expression of a map covering a rotation, from chart i to chart j. -/
def actionInCharts {B H ι : Type*} [TopologicalSpace B] [Group H]
    (E : ParallelAtlas B H ι) (b : B → B) (a : B → H) (i j : ι) (x : B) : H :=
  E.transition (E.indexAt (b x)) j (b x) * a x * (E.transition (E.indexAt x) i x)⁻¹

structure InvariantAction {d : ℕ} (G : Subgroup (SpecialOrthogonal d)) {H ι : Type*}
    [Group H] (E : ParallelAtlas (Ball d) H ι) where
  fiberMap : G → Ball d → H
  one_fiberMap : ∀ x, fiberMap 1 x = 1
  mul_fiberMap : ∀ g h x,
    fiberMap (g * h) x = fiberMap g (rotate h.val x) * fiberMap h x
  preserves_connection : ∀ g i j,
    LocallyConstantOn (actionInCharts E (rotate g.val) (fiberMap g) i j)
      (E.baseSet i ∩ (rotate g.val) ⁻¹' E.baseSet j)

/-- The local matrix of a frame, in the chart indexed by i. -/
def frameInChart {B H ι : Type*} [TopologicalSpace B] [Group H]
    (E : ParallelAtlas B H ι) (frame : B → H) (i : ι) (x : B) : H :=
  E.transition (E.indexAt x) i x * frame x

def EquivariantTrivialization {d : ℕ} {G : Subgroup (SpecialOrthogonal d)} {H ι : Type*}
    [Group H] {E : ParallelAtlas (Ball d) H ι} (a : InvariantAction G E) : Prop :=
  ∃ (ρ : G →* H) (frame : Ball d → H),
    (∀ i, LocallyConstantOn (frameInChart E frame i) (E.baseSet i)) ∧
    ∀ g x, a.fiberMap g x * frame x = frame (rotate g.val x) * ρ g

abbrev FiberAut (𝕜 : Type) [Field 𝕜] (r : ℕ) :=
  (Fin r → 𝕜) ≃ₗ[𝕜] (Fin r → 𝕜)

def Claim (𝕜 : Type) [Field 𝕜] (d : ℕ) (G : Subgroup (SpecialOrthogonal d)) : Prop :=
  ∀ (r : ℕ) (ι : Type*) (E : ParallelAtlas (Ball d) (FiberAut 𝕜 r) ι)
    (a : InvariantAction G E), EquivariantTrivialization a

theorem main : ∀ (d : ℕ) (G : Subgroup (SpecialOrthogonal d)) [Finite G],
    Claim ℝ d G ∧ Claim ℂ d G := by
  sorry

end OMA.S_mo_439671
