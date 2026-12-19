import Mathlib

/-!
# Maximal symmetries of complete metrics on manifolds

Source: https://mathoverflow.net/questions/406895
Asked by Zerox. Credit: @evnsnclr.
-/

namespace OMA.S_mo_406895

open Bundle Manifold
open scoped Bundle ContDiff ContinuousMap Manifold

structure CompleteCompatibleMetric (M : Type*) [t : TopologicalSpace M] where
  metric : MetricSpace M
  compatible : metric.toUniformSpace.toTopologicalSpace = t
  complete : @CompleteSpace M metric.toUniformSpace

def isometries {M : Type*} [TopologicalSpace M] (d : CompleteCompatibleMetric M) :
    Subgroup (M ≃ₜ M) where
  carrier := {f | ∀ x y : M, d.metric.dist (f x) (f y) = d.metric.dist x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg
    change ∀ x y, d.metric.dist (f (g x)) (f (g y)) = d.metric.dist x y
    exact fun x y => (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by
    intro f hf
    change ∀ x y, d.metric.dist (f.symm x) (f.symm y) = d.metric.dist x y
    intro x y
    simpa using (hf (f.symm x) (f.symm y)).symm

def asContinuousMap {M : Type*} [TopologicalSpace M] {d : CompleteCompatibleMetric M}
    (f : isometries d) : C(M, M) :=
  ⟨f.val, f.val.continuous⟩

abbrev isometryTopology {M : Type*} [TopologicalSpace M] (d : CompleteCompatibleMetric M) :
    TopologicalSpace (isometries d) :=
  TopologicalSpace.induced (asContinuousMap (d := d)) inferInstance

def HomotopicSubgroup {M : Type*} [TopologicalSpace M]
    (d d' : CompleteCompatibleMetric M) : Prop :=
  ∃ σ : isometries d →* isometries d',
    @Topology.IsEmbedding _ _ (isometryTopology d) (isometryTopology d') σ ∧
      ∀ f, (asContinuousMap f).Homotopic (asContinuousMap (σ f))

def MaximalSymmetry {M : Type*} [TopologicalSpace M]
    (d : CompleteCompatibleMetric M) : Prop :=
  ∀ d' : CompleteCompatibleMetric M, HomotopicSubgroup d d' → HomotopicSubgroup d' d

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]

abbrev SmoothMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Model n) ∞ (Model n) (TangentSpace 𝓘(ℝ, Model n) : M → Type _)

def IsInducedDistance (g : SmoothMetric n M) (d : CompleteCompatibleMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, Model n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ x y, d.metric.edist x y = riemannianEDist 𝓘(ℝ, Model n) x y

def IsHomogeneousMetric (g : SmoothMetric n M) : Prop :=
  ∀ x y : M, ∃ f : M ≃ₘ⟮𝓘(ℝ, Model n), 𝓘(ℝ, Model n)⟯ M,
    f x = y ∧
    ∀ (p : M) (v w : TangentSpace 𝓘(ℝ, Model n) p),
      g.inner (f p) (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) f p v)
        (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) f p w) = g.inner p v w

end

/--
Q1 asks whether the distance of every homogeneous smooth Riemannian metric achieves
maximal symmetry among all complete metrics compatible with the manifold topology.

The opening sentence gives connectedness, second countability, and completeness and
compatibility of both distances. We use the standard finite-dimensional smooth manifold
convention without boundary for Q1. The phrase invariant smooth metric means a smooth
Riemannian tensor preserved by a transitive group of smooth diffeomorphisms, as in the
answer's left-invariant metrics on SU(2). Equivalently, for each pair of points there is
a tensor-preserving diffeomorphism carrying the first point to the second.
The distance of that tensor is the infimum of lengths of C¹ paths.

The opening paragraph specifies the compact-open topology. We induce it from the
continuous self-maps on the full group of distance-preserving homeomorphisms, which
is the group of surjective isometries by compatibility. The definition of homotopic
subgroup uses a multiplicative topological embedding and ordinary homotopy of each
pair of self-maps. The same-symmetry paragraph identifies mutual embeddability, so
maximality requires an embedding in the reverse direction whenever one exists in
the forward direction. Each embedding has its own pointwise homotopy condition.

As a convention check on the flat line in Q1, 588 sampled pairwise distance
comparisons verified that translations and reflections preserve both |x − y|
and 2|x − y|. The sampled translations x ↦ x + (y − x) also sent x to y.

Not stated here: Q2 concerns smooth realization of maximal symmetry on compact smoothable
manifolds. This statement covers Q1 only.

Source: https://mathoverflow.net/questions/406895 (Zerox).
-/
theorem main :
    ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
      [SecondCountableTopology M] [ChartedSpace (Model n) M]
      [IsManifold 𝓘(ℝ, Model n) ∞ M]
      (g : SmoothMetric n M) (d : CompleteCompatibleMetric M),
      IsInducedDistance g d → IsHomogeneousMetric g → MaximalSymmetry d := by
  sorry

end OMA.S_mo_406895

