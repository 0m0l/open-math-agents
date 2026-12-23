import Mathlib

/-!
# Is the rectifiability of currents independent of the choice of Riemannian metric?

Source https://mathoverflow.net/questions/352985
Asked by Weekkola. Credit @evnsnclr.

On a fixed smooth Riemannian manifold, an integer-multiplicity rectifiable current
for one smooth Riemannian metric is rectifiable for any other smooth Riemannian metric.

The opening supposition uses the usual Hausdorff, second-countable smooth manifold
without boundary. The last question changes the metric on this same manifold.
The distance is the length distance, with infinite distance between components.
The degree is any natural number, including zero, as in the opening supposition.
Hausdorff measure is normalized to give Euclidean volume in its own dimension,
as in the Simon convention cited in the question.

The displayed representation uses compactly supported smooth differential forms.
Currents are linear functionals with the distribution continuity estimate in each
chart. The countable cover in the explanation of rectifiability uses patches of
embedded C¹ submanifolds. Hausdorff measurability is in the completion, and
measurability of the multivector section is expressed by its scalar components
in charts. The approximate tangent space is expressed by the Hausdorff measure
blow-up in a chart, with the spanning frame orthonormal for the chosen metric.
Signs include both orientations in degree zero. The multiplicity takes natural
values on the representing set and is locally integrable for the restricted
measure, as in the question. No finite total mass or boundary condition is imposed,
as clarified in the comments.

I compared the integral on flat pieces in degrees zero through three
using constant diagonal metrics and exact rational arithmetic. The coordinate-form
evaluations times the corresponding Hausdorff volumes, including orientation signs
and integer weights, agreed in all four cases.
-/

namespace OMA.S_mo_352985

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Model (n : ℕ) := 𝓘(ℝ, Space n)

abbrev Forms (n j : ℕ) (M : Type*) := M → Space n [⋀^Fin j]→L[ℝ] ℝ

variable {n j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (Model n) ∞ M]

def formInChart (p : M) (form : Forms n j M) (y : Space n) :
    Space n [⋀^Fin j]→L[ℝ] ℝ :=
  let e := chartAt (Space n) p
  ContinuousAlternatingMap.compContinuousLinearMapCLM
    (mfderiv (Model n) (Model n) e.symm y) (form (e.symm y))

def testForms (n j : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (Model n) ∞ M] : Submodule ℝ (Forms n j M) where
  carrier := {form | HasCompactSupport form ∧
    ∀ p : M, ContDiffOn ℝ ∞ (formInChart p form) (chartAt (Space n) p).target}
  zero_mem' := by
    refine ⟨HasCompactSupport.zero, fun p => ?_⟩
    change ContDiffOn ℝ ∞ (formInChart p (0 : Forms n j M)) _
    have h : formInChart p (0 : Forms n j M) = fun _ => 0 := by
      funext y
      let pullback := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin j) (F := ℝ)
        (mfderiv (Model n) (Model n) (chartAt (Space n) p).symm y)
      exact pullback.map_zero
    rw [h]
    exact contDiffOn_const
  add_mem' := by
    rintro form other ⟨hsupp, hsmooth⟩ ⟨hotherSupp, hotherSmooth⟩
    refine ⟨hsupp.add hotherSupp, fun p => ?_⟩
    change ContDiffOn ℝ ∞ (formInChart p (form + other)) _
    have h : formInChart p (form + other) =
        fun y => formInChart p form y + formInChart p other y := by
      funext y
      let pullback := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin j) (F := ℝ)
        (mfderiv (Model n) (Model n) (chartAt (Space n) p).symm y)
      exact pullback.map_add _ _
    rw [h]
    exact (hsmooth p).add (hotherSmooth p)
  smul_mem' := by
    rintro a form ⟨hsupp, hsmooth⟩
    refine ⟨HasCompactSupport.smul_left (f := fun _ : M => a) hsupp, fun p => ?_⟩
    change ContDiffOn ℝ ∞ (formInChart p (a • form)) _
    have h : formInChart p (a • form) = fun y => a • formInChart p form y := by
      funext y
      let pullback := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin j) (F := ℝ)
        (mfderiv (Model n) (Model n) (chartAt (Space n) p).symm y)
      exact pullback.map_smul a _
    rw [h]
    exact ContDiffOn.const_smul a (hsmooth p)

structure Current (n j : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (Model n) ∞ M] where
  toLinearMap : testForms n j M →ₗ[ℝ] ℝ
  distributionBound : ∀ (p : M) (K : Set (Space n)),
    IsCompact K → K ⊆ (chartAt (Space n) p).target →
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (form : testForms n j M), tsupport (form : Forms n j M) ⊆
        (chartAt (Space n) p).symm '' K →
      ∀ B : ℝ, 0 ≤ B →
        (∀ k ≤ r, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (formInChart p (form : Forms n j M)) y‖ ≤ B) →
        |toLinearMap form| ≤ C * B

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (Model n) ∞ M] :=
  ContMDiffRiemannianMetric (Model n) ∞ (Space n) (TangentSpace (Model n) (M := M))

variable [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

def metricHausdorff (g : Metric n M) (j : ℕ) : Measure M :=
  letI : RiemannianBundle (TangentSpace (Model n) (M := M)) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Space n) (TangentSpace (Model n) (M := M)) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Space n) M
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (Model n) M
  Measure.euclideanHausdorffMeasure j

def IsSubmanifoldPatch (j : ℕ) (S : Set M) : Prop :=
  ∃ (U : Set (Space j)) (f : Space j → M),
    IsOpen U ∧ ContMDiffOn (Model j) (Model n) 1 f U ∧
      Topology.IsEmbedding (fun u : U => f u) ∧
      (∀ u ∈ U, Function.Injective (mfderivWithin (Model j) (Model n) f U u)) ∧
      S = f '' U

def HasRectifiableCover (j : ℕ) (μ : Measure M) (A : Set M) : Prop :=
  ∃ sheets : Set (Set M), sheets.Countable ∧
    (∀ S ∈ sheets, IsSubmanifoldPatch (n := n) j S) ∧ μ (A \ ⋃₀ sheets) = 0

def IsApproximateTangent (A : Set M) (x : M) (v : Fin j → Space n) : Prop :=
  let e := chartAt (Space n) x
  let S := e '' (A ∩ e.source)
  let P : Submodule ℝ (Space n) := Submodule.span ℝ
    (range fun i => mfderiv (Model n) (Model n) e x (v i))
  let μ : Measure (Space n) := Measure.euclideanHausdorffMeasure j
  ∀ ψ : Space n → ℝ≥0, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun r : ℝ =>
      ENNReal.ofReal r⁻¹ ^ j *
        ∫⁻ y in S, (ψ (r⁻¹ • (y - e x)) : ℝ≥0∞) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ y in (P : Set (Space n)), (ψ y : ℝ≥0∞) ∂μ))

abbrev Multivector (n j : ℕ) := ⋀[ℝ]^j (Space n)

def pair (α : Space n [⋀^Fin j]→L[ℝ] ℝ) (v : Multivector n j) : ℝ :=
  exteriorPower.alternatingMapLinearEquiv α.toAlternatingMap v

def IsMeasurableOrientation (μ : Measure M) (ξ : M → Multivector n j) : Prop :=
  ∀ (p : M) (α : Space n [⋀^Fin j]→L[ℝ] ℝ),
    AEMeasurable (fun x => pair (α.compContinuousLinearMap
      (mfderiv (Model n) (Model n) (chartAt (Space n) p) x)) (ξ x))
      (μ.restrict (chartAt (Space n) p).source)

def IsRectifiable (g : Metric n M) (T : Current n j M) : Prop :=
  let μ := metricHausdorff g j
  ∃ (A : Set M) (ξ : M → Multivector n j) (θ : M → ℕ),
    NullMeasurableSet A μ ∧ HasRectifiableCover (n := n) j μ A ∧
    IsMeasurableOrientation (n := n) (j := j) (μ.restrict A) ξ ∧
    LocallyIntegrable (fun x => (θ x : ℝ)) (μ.restrict A) ∧
    (∀ᵐ x ∂μ.restrict A, ∃ v : Fin j → Space n,
      (∀ i k, g.inner x (v i) (v k) = if i = k then 1 else 0) ∧
      IsApproximateTangent A x v ∧
      (ξ x = exteriorPower.ιMulti ℝ j v ∨ ξ x = -exteriorPower.ιMulti ℝ j v)) ∧
    ∀ form : testForms n j M,
      T.toLinearMap form = ∫ x in A, pair (form.1 x) (ξ x) * (θ x : ℝ) ∂μ

theorem main : ∀ (n j : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (Model n) ∞ M] [SecondCountableTopology M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] (g g' : Metric n M) (T : Current n j M),
    IsRectifiable g T → IsRectifiable g' T := by
  sorry

end

end OMA.S_mo_352985
