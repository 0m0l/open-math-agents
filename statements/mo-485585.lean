import Mathlib

/-!
# Monotonic heat mass in large geodesic balls

On a complete noncompact Riemannian manifold of bounded geometry, the heat
started at a point should have nonincreasing mass in every sufficiently large
geodesic ball about that point. Bounded geometry is expressed by uniformly
controlled local metric coefficients. The kernel is specified by the weak heat
equation, nonnegativity, conservation of mass, and the initial point mass.

Source: https://mathoverflow.net/questions/485585
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_485585

open Bundle Filter MeasureTheory Set
open scoped Bundle ContDiff Manifold Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Space d) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]

/-- The pullback metric under the inverse chart, evaluated on coordinate vectors. -/
noncomputable def chartMetric (e : OpenPartialHomeomorph M (Space d))
    (z v w : Space d) : ℝ :=
  let D := mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) e.symm z
  inner ℝ (D v) (D w)

/-- Uniform chart radius, ellipticity and bounds for derivatives of the metric. -/
def boundedGeometry : Prop :=
  ∃ (r A : ℝ) (C : ℕ → ℝ), 0 < r ∧ 1 ≤ A ∧
    ∀ x : M, ∃ e : OpenPartialHomeomorph M (Space d),
      x ∈ e.source ∧ e x = 0 ∧ e.target = Metric.ball 0 r ∧
      ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e.symm e.target ∧
      (∀ z ∈ e.target, ∀ v : Space d,
        A⁻¹ * ‖v‖ ^ 2 ≤ chartMetric e z v v ∧ chartMetric e z v v ≤ A * ‖v‖ ^ 2) ∧
      ∀ (k : ℕ) (v w : Space d), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ∀ z ∈ e.target,
        ‖iteratedFDerivWithin ℝ k (fun q => chartMetric e q v w) e.target z‖ ≤ C k

/-- Riemannian gradient, obtained from the differential by fiberwise Riesz representation. -/
noncomputable def riemannianGradient (f : M → ℝ) (x : M) :
    TangentSpace (𝓘(ℝ, Space d)) x :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, Space d)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Space d))
  letI := FiniteDimensional.complete ℝ (TangentSpace (𝓘(ℝ, Space d)) x)
  (InnerProductSpace.toDual ℝ _).symm (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) f x)

variable [MeasurableSpace M] [BorelSpace M]

/-- Hausdorff measure is a fixed dimensional multiple of Riemannian volume.
Normalizing the kernel to mass one compensates for that multiple. -/
noncomputable def volumeMeasure : Measure M :=
  Measure.hausdorffMeasure (d : ℝ)

/-- The conservative heat kernel, with the pole in the second spatial argument. -/
def isHeatKernel (p : ℝ → M → M → ℝ) : Prop :=
  (∀ t > 0, ∀ y : M,
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (fun x => p t y x) ∧
    (∀ x, 0 ≤ p t y x) ∧ Integrable (fun x => p t y x) (volumeMeasure (d := d)) ∧
    (∫ x, p t y x ∂(volumeMeasure (d := d))) = 1) ∧
  ∀ (y : M) (φ : M → ℝ), ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ φ →
    IsCompact (tsupport φ) →
    let F := fun t => ∫ x, φ x * p t y x ∂(volumeMeasure (d := d))
    Tendsto F (𝓝[>] 0) (𝓝 (φ y)) ∧
      ∀ t > 0, HasDerivAt F
        (-(∫ x, inner ℝ (riemannianGradient (d := d) φ x)
          (riemannianGradient (d := d) (p t y) x)
          ∂(volumeMeasure (d := d)))) t

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (M : Type) [MetricSpace M] [CompleteSpace M]
      [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (Space d) M]
      [IsManifold (𝓘(ℝ, Space d)) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Space d)) ∞ (Space d)
        (fun x : M => TangentSpace (𝓘(ℝ, Space d)) x)]
      [IsRiemannianManifold (𝓘(ℝ, Space d)) M] [MeasurableSpace M] [BorelSpace M],
      ¬ IsCompact (univ : Set M) → boundedGeometry (d := d) (M := M) →
      ∀ p : ℝ → M → M → ℝ, isHeatKernel (d := d) p → ∀ y : M,
        ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, AntitoneOn
          (fun t => ∫ x in Metric.ball y r, p t y x ∂(volumeMeasure (d := d))) (Ioi 0) := by
  sorry

end OMA.S_mo_485585
