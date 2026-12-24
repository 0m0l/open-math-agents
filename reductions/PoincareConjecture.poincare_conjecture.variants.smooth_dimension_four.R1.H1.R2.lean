import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1

/-!
# Freedman's theorem along Freedman's own route: immerse the puncture, then use smoothness

Reduction PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R2 of the step
`ConjectureFor 4`, the topological Poincaré conjecture in dimension four.
Credit: @Dharmavati213.

The manifold `M` in `ConjectureFor 4` is only a topological manifold, while every tool behind
Freedman's theorem (handles, Whitney discs, Casson handles) lives in the smooth category. Freedman
(J. Differential Geom. 17 (1982), proof of Theorem 1.6) bridges the gap by puncturing:

* H1 is the soft, purely topological half. The complement of a point in a homotopy four-sphere is
  a contractible open four-manifold, so its tangent microbundle is trivial (Milnor), and by the
  immersion theorem for open topological manifolds (Lees 1969, with the dimension restriction
  removed by Gauld 1970 and Lashof 1971) it admits a local homeomorphism to `ℝ⁴`.
* H2 is the hard half, now with a smooth structure to work with: a topological homotopy
  four-sphere whose complement of a point is homeomorphic to a smooth manifold is homeomorphic to
  `S⁴`. This is Freedman's Theorem 1.2 (a smooth contractible open four-manifold that is simply
  connected at infinity is homeomorphic to `ℝ⁴`) followed by one-point compactification.

`main` pulls the smooth structure of `ℝ⁴` back along the local homeomorphism: the local inverses
of `f` form an atlas whose transition maps are restrictions of the identity.

Reduction R1 of the same step splits along the h-cobordism instead. The two leaves here ask for
less: H1 needs no four-dimensional input at all, and H2 is the smooth statement that Freedman's
paper proves directly.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2

open PoincareConjecture
open scoped Manifold ContDiff ContinuousMap Topology
open Set OpenPartialHomeomorph

/-- The punctured homotopy four-sphere immerses in `ℝ⁴` (Milnor, Lees, Gauld, Lashof): for some
point `p`, the complement of `p` admits a local homeomorphism to `ℝ⁴`. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
      ∃ (p : M) (f : ↥({p}ᶜ : Set M) → EuclideanSpace ℝ (Fin 4)), IsLocalHomeomorph f

/-- Freedman's theorem for almost smooth homotopy spheres: if the complement of a point in a
topological homotopy four-sphere `M` is homeomorphic to a smooth four-manifold `X`, then `M` is
homeomorphic to `S⁴`. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    [IsManifold (𝓡 4) ∞ X]
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (p : M),
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
      (X ≃ₜ ↥({p}ᶜ : Set M)) →
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- Two local inverses of the same map have the identity as transition map. -/
lemma transition_eqOn_id {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {f : X → E}
    {a b : OpenPartialHomeomorph X E} (ha : ∀ y ∈ a.source, a y = f y)
    (hb : ∀ y ∈ b.source, b y = f y) :
    (a.symm.trans b) ≈ OpenPartialHomeomorph.ofSet (a.symm.trans b).source
      (a.symm.trans b).open_source := by
  refine ⟨by simp, fun z hz => ?_⟩
  have hz' : z ∈ a.target ∧ a.symm z ∈ b.source := by simpa using hz
  change b (a.symm z) = z
  rw [hb _ hz'.2, ← ha _ (a.map_target hz'.1), a.right_inv hz'.1]

/-- A space with a local homeomorphism to `ℝ⁴` is homeomorphic to a smooth four-manifold:
the local inverses form a smooth atlas. So the second hypothesis applies to it. -/
lemma homeomorphic_sphere_of_isLocalHomeomorph (smooth : H2)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (p : M) (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (f : ↥({p}ᶜ : Set M) → EuclideanSpace ℝ (Fin 4)) (hf : IsLocalHomeomorph f) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin 4)
  let X := ↥({p}ᶜ : Set M)
  choose c hc using hf
  let _ : ChartedSpace E X :=
    { atlas := {a : OpenPartialHomeomorph X E | ∀ y ∈ a.source, a y = f y}
      chartAt := c
      mem_chart_source x := (hc x).1
      chart_mem_atlas x := fun y _ => (congrFun (hc x).2 y).symm }
  have : IsManifold (𝓡 4) ∞ X := by
    refine { compatible := ?_ }
    intro a b ha hb
    exact (contDiffGroupoid ∞ (𝓡 4)).mem_of_eqOnSource
      (ofSet_mem_contDiffGroupoid (a.symm.trans b).open_source) (transition_eqOn_id ha hb)
  exact smooth X M p h (Homeomorph.refl X)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H1 := by
  intro immerse smooth M _ _ _ h
  obtain ⟨p, f, hf⟩ := immerse M h
  exact homeomorphic_sphere_of_isLocalHomeomorph smooth M p h f hf

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2
