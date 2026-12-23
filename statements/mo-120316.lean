import Mathlib

/-!
# Is the given pointed smooth convergence topologizable?

Source: https://mathoverflow.net/questions/120316

For every positive real radius, the stated convergence requires a sequence of smooth embeddings
of the open ball about the limit base point into the corresponding sequence terms. Each embedding
takes the limit base point to that term's base point. The pullbacks of the Riemannian metrics
must converge smoothly to the limit metric in local charts. Does a topology induce exactly this
convergence of sequences?

We use the all-index embedding requirement in the question. The usual definition in
https://arxiv.org/html/1408.4779v8, Definition 1.1, allows the embeddings to start at a sufficiently
large index. The statement below uses representatives. Any topology on pointed isometry classes
that realizes the stated convergence would induce such a topology by pullback to representatives.
-/

open Filter Set Manifold Bundle
open scoped ContDiff Topology ENNReal

namespace OMA.S_mo_120316

/-- A pointed smooth finite dimensional Riemannian manifold with its intrinsic extended distance.
The distance can be infinite between different connected components. -/
structure PointedRiemannian where
  model : Type
  [modelNorm : NormedAddCommGroup model]
  [modelScalar : NormedSpace ℝ model]
  [modelFinite : FiniteDimensional ℝ model]
  carrier : Type
  [distance : EMetricSpace carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charts : ChartedSpace model carrier]
  [smooth : IsManifold (𝓘(ℝ, model)) ∞ carrier]
  point : carrier
  metric : ContMDiffRiemannianMetric (𝓘(ℝ, model)) ∞ model
    (fun x : carrier ↦ TangentSpace (𝓘(ℝ, model)) x)
  intrinsic :
    letI : RiemannianBundle (fun x : carrier ↦ TangentSpace (𝓘(ℝ, model)) x) :=
      ⟨metric.toRiemannianMetric⟩
    IsRiemannianManifold (𝓘(ℝ, model)) carrier

instance (M : PointedRiemannian) : NormedAddCommGroup M.model := M.modelNorm
instance (M : PointedRiemannian) : NormedSpace ℝ M.model := M.modelScalar
instance (M : PointedRiemannian) : EMetricSpace M.carrier := M.distance
instance (M : PointedRiemannian) : ChartedSpace M.model M.carrier := M.charts
instance (M : PointedRiemannian) : IsManifold (𝓘(ℝ, M.model)) ∞ M.carrier := M.smooth

def ball (M : PointedRiemannian) (r : ℝ) : Set M.carrier :=
  Metric.eball M.point (ENNReal.ofReal r)

/-- A smooth pointed embedding on the open ball. Values of the map outside the ball are unused. -/
def PointedEmbeddingOn (M N : PointedRiemannian) (r : ℝ)
    (f : M.carrier → N.carrier) : Prop :=
  f M.point = N.point ∧
  Topology.IsEmbedding (fun x : ball M r ↦ f x.val) ∧
  ContMDiffOn (𝓘(ℝ, M.model)) (𝓘(ℝ, N.model)) ∞ f (ball M r) ∧
  ∀ x ∈ ball M r,
    Function.Injective (mfderiv (𝓘(ℝ, M.model)) (𝓘(ℝ, N.model)) f x)

/-- The coordinate domain of a chart restricted to the pointed ball. -/
def chartDomain (M : PointedRiemannian) (r : ℝ) (x : M.carrier) :
    Set M.model :=
  (extChartAt (𝓘(ℝ, M.model)) x).target ∩
    (extChartAt (𝓘(ℝ, M.model)) x).symm ⁻¹' ball M r

/-- Evaluate the pulled-back metric on two constant vectors in source chart coordinates. -/
noncomputable def chartPullback (M N : PointedRiemannian) (f : M.carrier → N.carrier)
    (x : M.carrier) (v w z : M.model) : ℝ :=
  let e := (extChartAt (𝓘(ℝ, M.model)) x).symm
  let y := f (e z)
  let D := mfderiv (𝓘(ℝ, M.model)) (𝓘(ℝ, N.model)) (f ∘ e) z
  N.metric.inner y (D v) (D w)

/-- Convergence on every compact subset of each chart, uniformly in every derivative order.
Testing all constant vector pairs is equivalent to testing the finitely many pairs of basis vectors
that give the metric coefficients. -/
def SmoothConverges (seq : ℕ → PointedRiemannian) (M : PointedRiemannian) : Prop :=
  ∀ r : ℝ, 0 < r →
    ∃ f : ∀ n : ℕ, M.carrier → (seq n).carrier,
      (∀ n, PointedEmbeddingOn M (seq n) r (f n)) ∧
      ∀ (x : M.carrier) (v w : M.model) (k : ℕ) (K : Set M.model),
        IsCompact K → K ⊆ chartDomain M r x →
        TendstoUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (chartPullback M (seq n) (f n) x v w))
          (iteratedFDeriv ℝ k (chartPullback M M id x v w)) atTop K

/-- The question's weaker requirement, topologizability, already suffices to test its claim. -/
theorem main :
    ∃ t : TopologicalSpace PointedRiemannian, ∀ (seq : ℕ → PointedRiemannian) M,
      SmoothConverges seq M ↔ Tendsto seq atTop (@nhds _ t M) := by
  sorry

end OMA.S_mo_120316
